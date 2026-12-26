import IsingGraphBalls_B05
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef

/-!
# Graph balls on the Ising torus, Batch 06. The balanced Davies generator

Section 5 of *Rapid mixing on graph balls of the two-dimensional Ising torus* (v4).
We use complex matrices indexed by (active spins, frozen spins). The Heisenberg
semigroup is a Banach-algebra exponential. Its dual on states is the restricted
Schrödinger semigroup. The construction includes dephasing of frozen spins.

* `ballBath`, `freq_formula`, `balanced_gain`, `pauli_XY`, `pauli_Z`,
  `restricted_generator`, `davies_equation` and `davies_cp` specify the dynamics.
* `diagonal_law` and `twice_tv` identify the diagonal restriction exactly.
* `sector_decay` deletes one gain on an invariant subspace. First pinch every
  interior spin. Only then pinch the boundary fields. This gives coefficient
  4 for zero dephasing. With dephasing we instead pinch all spins, at cost 2.
* `matrix_supremum`, `trace_spectrum`, `matrix_semigroup` and `trace_convergence`
  connect the dual proof to density matrices and the trace norm.
* `rapid_bound` and `ball_lower` transfer the classical estimates.
  `section_five` combines the finite-set criterion and (2) in the rapid regime.
  Neither comparison estimate is taken as an external hypothesis.

Lean 4.37.1. Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Order-unit tests for complex matrices -/
abbrev Mat (W : Type) := W → W → ℂ
abbrev Op (W : Type) [Fintype W] := Mat W →L[ℝ] Mat W
variable {W : Type} [Fintype W]

def eye (W : Type) : Mat W := fun x y => if x = y then 1 else 0
def mass (v : W → ℂ) : ℝ := ∑ x, Complex.normSq (v x)
def form (O : Mat W) (v : W → ℂ) : ℝ :=
  ∑ x, ∑ y, ((conj (v x) * v y) * O x y).re

def Pos (O : Mat W) : Prop := ∀ v, 0 ≤ form O v
def Bound (O : Mat W) (b : ℝ) : Prop := ∀ v, |form O v| ≤ b * mass v

theorem mass_nn (v : W → ℂ) : 0 ≤ mass v := sum_nonneg fun _ _ => Complex.normSq_nonneg _

@[simp] theorem form_zero (v : W → ℂ) : form 0 v = 0 := by simp [form]

@[simp] theorem form_eye (v : W → ℂ) : form (eye W) v = mass v := by
  simp only [form,eye,mul_ite,mul_one,mul_zero,apply_ite Complex.re,Complex.zero_re,sum_ite_eq,
    mem_univ,ite_true,mass,mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re]

theorem form_add (O P : Mat W) (v : W → ℂ) : form (O+P) v = form O v + form P v := by
  simp [form,mul_add,sum_add_distrib]

theorem form_sub (O P : Mat W) (v : W → ℂ) : form (O-P) v = form O v - form P v := by
  simp [form,mul_sub,sum_sub_distrib]

theorem form_smul (r : ℝ) (O : Mat W) (v : W → ℂ) : form (r • O) v = r * form O v := by
  simp only [form,Pi.smul_apply,mul_smul_comm,Complex.smul_re,smul_eq_mul,mul_sum]

theorem form_sum {J : Type} (s : Finset J) (g : J → Mat W) (v : W → ℂ) :
    form (∑ i ∈ s, g i) v = ∑ i ∈ s, form (g i) v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,form_add,ih]

theorem pos_closed : IsClosed {O : Mat W | Pos O} := by
  rw [show {O : Mat W | Pos O} = ⋂ v, {O : Mat W | 0 ≤ form O v} by ext; simp [Pos]]
  apply isClosed_iInter
  intro v
  apply isClosed_le continuous_const
  unfold form
  fun_prop

theorem Pos.plus {O P : Mat W} (ho : Pos O) (hp : Pos P) : Pos (O+P) :=
  fun v => by rw [form_add]; exact add_nonneg (ho v) (hp v)
theorem Pos.scale {O : Mat W} (ho : Pos O) {c : ℝ} (hc : 0 ≤ c) : Pos (c • O) :=
  fun v => by rw [form_smul]; exact mul_nonneg hc (ho v)
theorem Pos.total {J : Type} {s : Finset J} {g : J → Mat W} (h : ∀ i ∈ s, Pos (g i)) :
    Pos (∑ i ∈ s, g i) :=
  fun v => by rw [form_sum]; exact sum_nonneg fun i hi => h i hi v

theorem bound_iff {O : Mat W} {b : ℝ} :
    Bound O b ↔ Pos (b • eye W + O) ∧ Pos (b • eye W - O) := by
  simp only [Bound,Pos,form_add,form_sub,form_smul,form_eye,abs_le,forall_and]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun v => by linarith only [h v],fun v => by linarith only [g v]⟩
  · rintro ⟨h,g⟩
    exact ⟨fun v => by linarith only [h v],fun v => by linarith only [g v]⟩

variable {O P : Mat W} {a b : ℝ}

theorem Bound.mono (h : Bound O a) (hab : a ≤ b) : Bound O b :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hab (mass_nn v))

theorem Bound.plus (h : Bound O a) (g : Bound P b) : Bound (O+P) (a+b) := by
  intro v
  rw [form_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h v) (g v))

theorem Bound.minus (h : Bound O a) (g : Bound P b) : Bound (O-P) (a+b) := by
  intro v
  rw [form_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h v) (g v))

theorem Bound.scale (h : Bound O a) (r : ℝ) : Bound (r • O) (|r| * a) := by
  intro v
  rw [form_smul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (abs_nonneg r)

theorem zero_bound : Bound (0 : Mat W) 0 := by intro v; simp

def basisVec (x y : W) : ℂ := if y = x then 1 else 0
theorem form_basis (O : Mat W) (x : W) : form O (basisVec x) = (O x x).re := by
  simp [form,basisVec,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,apply_ite Complex.re]
theorem mass_basis (x : W) : mass (basisVec x) = 1 := by
  rw [← form_eye, form_basis]; simp [eye]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Pinching and changes of basis -/
variable {W U : Type} [Fintype W]

def cut (l : W → U) (a : U) (v : W → ℂ) (x : W) : ℂ := if l x = a then v x else 0
def blocks (l : W → U) (g : U → Mat W) : Mat W :=
  fun x y => if l x = l y then g (l x) x y else 0
def pinch (l : W → U) (O : Mat W) : Mat W := blocks l (fun _ => O)

theorem form_blocks (l : W → U) (g : U → Mat W) (v : W → ℂ) :
    form (blocks l g) v = ∑ a ∈ univ.image l, form (g a) (cut l a v) := by
  unfold form
  rw [sum_comm (s := univ.image l)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ.image l)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (l x)]
  · by_cases h : l x = l y
    · simp [blocks,cut,h]
    · simp [blocks,cut,h,Ne.symm h]
  · intro a _ ha
    simp [cut,Ne.symm ha]
  · simp

theorem mass_cut (l : W → U) (v : W → ℂ) :
    ∑ a ∈ univ.image l, mass (cut l a v) = mass v := by
  have he : blocks l (fun _ => eye W) = eye W := by
    funext x y
    by_cases h : x = y <;> simp [blocks,eye,h]
  simpa only [he,form_eye] using (form_blocks l (fun _ => eye W) v).symm

theorem bound_blocks (l : W → U) (g : U → Mat W) {b : ℝ}
    (h : ∀ a ∈ univ.image l, Bound (g a) b) : Bound (blocks l g) b := by
  intro v
  rw [form_blocks,← mass_cut l v,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => h a ha _)

theorem Bound.pinched {O : Mat W} {b : ℝ} (h : Bound O b) (l : W → U) :
    Bound (pinch l O) b := bound_blocks _ _ fun _ _ => h

def perm (e : W ≃ W) (O : Mat W) : Mat W := fun x y => O (e x) (e y)
theorem form_perm (e : W ≃ W) (O : Mat W) (v : W → ℂ) :
    form (perm e O) v = form O (v ∘ e.symm) := by
  apply Fintype.sum_equiv e
  intro x
  apply Fintype.sum_equiv e
  intro y
  simp only [perm,Function.comp_apply,Equiv.symm_apply_apply]

theorem Bound.permuted {O : Mat W} {b : ℝ} (h : Bound O b) (e : W ≃ W) :
    Bound (perm e O) b := by
  intro v
  rw [form_perm]
  exact (h _).trans_eq (congrArg (b * ·)
    (e.symm.sum_comp (fun x => Complex.normSq (v x))))

def sandwich (a : W → ℝ) (O : Mat W) : Mat W := fun x y => (a x * a y) • O x y

theorem form_sandwich (a : W → ℝ) (O : Mat W) (v : W → ℂ) :
    form (sandwich a O) v = form O (fun x => a x • v x) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sandwich,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  congr 1
  ring

theorem Pos.sandwiched {O : Mat W} (h : Pos O) (a : W → ℝ) : Pos (sandwich a O) :=
  fun v => by rw [form_sandwich]; exact h _

theorem Pos.pinched {O : Mat W} (h : Pos O) (l : W → U) : Pos (pinch l O) := by
  intro v
  rw [pinch,form_blocks]
  exact sum_nonneg fun _ _ => h _

theorem Pos.permuted {O : Mat W} (h : Pos O) (e : W ≃ W) : Pos (perm e O) :=
  fun v => by rw [form_perm]; exact h _

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Matrix semigroups. Positivity from a second-order positive step -/
variable {W : Type} [Fintype W]

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
theorem exp_add_time (g : R) (s t : ℝ) :
    NormedSpace.exp ((s+t) • g) = NormedSpace.exp (s • g) * NormedSpace.exp (t • g) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl g).smul_left s).smul_right t)]
theorem exp_shift_time (g : R) (a t : ℝ) :
    NormedSpace.exp (t • (a • (1:R) + g)) = Real.exp (t*a) • NormedSpace.exp (t • g) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  rw [smul_add,smul_smul,NormedSpace.exp_add_of_commute
    (((Commute.one_left g).smul_left (t*a)).smul_right t)]
  rw [← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
theorem exp_perturb (g b : R) (t : ℝ) :
    Continuous (fun ε : ℝ => NormedSpace.exp (t • (g + ε • b))) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  fun_prop
end

def evolve (G : Op W) (t : ℝ) : Op W := NormedSpace.exp (t • G)

@[simp] theorem evolve_zero (G : Op W) (O : Mat W) : evolve G 0 O = O := by
  have h : (0:ℝ) • G = 0 := (show ∀ r : Op W, (0:ℝ) • r = 0 from
    fun r => by ext O x y; change (0:ℝ) • r O x y = 0; simp) _
  rw [evolve,h,NormedSpace.exp_zero]; rfl

theorem evolve_add (G : Op W) (s t : ℝ) (O : Mat W) :
    evolve G (s+t) O = evolve G s (evolve G t O) := by
  unfold evolve
  rw [exp_add_time G s t]
  rfl

theorem shifted (G : Op W) (a t : ℝ) (O : Mat W) :
    evolve (a • (1 : Op W) + G) t O = Real.exp (t*a) • evolve G t O := by
  unfold evolve
  rw [exp_shift_time]
  rfl

theorem power_series (G : Op W) (O : Mat W) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ • ((G ^ n) O)) (NormedSpace.exp G O) := by
  let f := ContinuousLinearMap.apply ℝ (Mat W) O
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) G).map f f.continuous

def Positive (G : Op W) : Prop := ∀ O, Pos O → Pos (G O)

theorem Positive.exponential {G : Op W} (hg : Positive G) {t : ℝ} (ht : 0 ≤ t) :
    Positive (evolve G t) := by
  intro O ho
  have hp (n : ℕ) : Pos (((t • G)^n) O) := by
    induction n with
    | zero => rw [pow_zero]; exact ho
    | succ n ih =>
      rw [pow_succ']
      exact (hg _ ih).scale ht
  apply pos_closed.mem_of_tendsto (power_series (t • G) O)
  exact Eventually.of_forall fun s => Pos.total fun n _ => (hp n).scale (by positivity)

/-- If I + εG + ε²B preserves the cone for all ε > 0, so does exp(tG).
Shift the generator by a scalar, expand the exponential, then let ε decrease to 0. -/
theorem positive_of_step (G B : Op W)
    (h : ∀ ε : ℝ, 0 < ε → ∀ O, Pos O → Pos (O + ε • (G O + ε • B O)))
    {t : ℝ} (ht : 0 ≤ t) : Positive (evolve G t) := by
  intro O ho
  have he (ε : ℝ) (hε : 0 < ε) : Pos (evolve (G + ε • B) t O) := by
    have hp : Positive (ε⁻¹ • (1 : Op W) + (G + ε • B)) := by
      intro M hM
      have hu := (h ε hε M hM).scale (inv_nonneg.mpr hε.le)
      rw [smul_add,inv_smul_smul₀ hε.ne'] at hu
      exact hu
    have hu := hp.exponential ht O ho
    rw [shifted] at hu
    have hz := hu.scale (inv_nonneg.mpr (exp_pos (t*ε⁻¹)).le)
    rwa [inv_smul_smul₀ (exp_pos _).ne'] at hz
  have hc : Continuous (fun ε : ℝ => evolve (G + ε • B) t O) := by
    unfold evolve
    exact (exp_perturb G B t).clm_apply continuous_const
  have hl := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hm : Pos (evolve (G + (0:ℝ) • B) t O) :=
    pos_closed.mem_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with ε hε using he ε hε)
  have hz : (0:ℝ) • B = 0 := by ext O x y; change (0:ℝ) • B O x y = 0; simp
  rwa [hz,add_zero] at hm

theorem evolve_deriv (G : Op W) (O : Mat W) (t : ℝ) :
    HasDerivAt (fun u => evolve G u O) (evolve G t (G O)) t := by
  have h := (hasDerivAt_exp_smul_const G t).clm_apply (hasDerivAt_const t O)
  rw [map_zero,add_zero] at h
  exact h

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Subunital and unital evolutions -/
variable {W : Type} [Fintype W]

def readForm (v : W → ℂ) : Mat W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun O => form O v
    map_add' := fun _ _ => form_add _ _ _
    map_smul' := fun _ _ => form_smul _ _ _ }

theorem subunit {G : Op W} (hp : ∀ t, 0 ≤ t → Positive (evolve G t))
    (hl : Pos (0 - G (eye W))) {t : ℝ} (ht : 0 ≤ t) (v : W → ℂ) :
    form (evolve G t (eye W)) v ≤ mass v := by
  let f := fun t => form (evolve G t (eye W)) v
  let g := fun t => form (evolve G t (G (eye W))) v
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    (readForm v).hasFDerivAt.comp_hasDerivAt t (evolve_deriv G (eye W) t)
  have ha : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
    intro s hs
    have h := hp s (interior_subset hs) _ hl v
    rw [map_sub,map_zero,form_sub,form_zero] at h
    exact sub_nonneg.mp h
  simpa only [f,evolve_zero,form_eye] using ha (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht

theorem evolved_bound {G : Op W} (hp : ∀ t, 0 ≤ t → Positive (evolve G t))
    (hl : Pos (0 - G (eye W))) {t : ℝ} (ht : 0 ≤ t)
    {O : Mat W} (ho : Bound O 1) : Bound (evolve G t O) 1 := by
  obtain ⟨h,g⟩ := bound_iff.mp ho
  intro v
  have ha := hp t ht _ h v
  have hb := hp t ht _ g v
  rw [one_smul,map_add,form_add] at ha
  rw [one_smul,map_sub,form_sub] at hb
  rw [one_mul]
  exact (abs_le.mpr ⟨by linarith only [ha],sub_nonneg.mp hb⟩ :
    |form (evolve G t O) v| ≤ form (evolve G t (eye W)) v).trans (subunit hp hl ht v)

theorem const_of_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (h : ∀ t : ℝ, 0 ≤ t → HasDerivAt f 0 t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  apply (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) _ ht (show (0:ℝ) ∈ Set.Ici 0 by simp)
  intro x hx
  rw [(h x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx)]
  simp

theorem unital {G : Op W} (h : G (eye W) = 0) {t : ℝ} (ht : 0 ≤ t) :
    evolve G t (eye W) = eye W := by
  have hd (s : ℝ) (_ : 0 ≤ s) : HasDerivAt (fun u => evolve G u (eye W)) 0 s := by
    simpa only [h,map_zero] using evolve_deriv G (eye W) s
  exact (const_of_zero _ hd ht).trans (evolve_zero _ _)

def sandOp (a : W → ℝ) : Op W :=
  LinearMap.toContinuousLinearMap {
    toFun := sandwich a
    map_add' := by intro x y; funext i j; simp [sandwich,smul_add]
    map_smul' := by intro c x; funext i j; simp [sandwich]; ring }

theorem no_jump_positive (G : Op W) (a : W → ℝ)
    (h : ∀ O, Pos O → Pos (fun x y => G O x y + (a x + a y) • O x y))
    {t : ℝ} (ht : 0 ≤ t) : Positive (evolve G t) := by
  apply positive_of_step G (sandOp a) _ ht
  intro ε hε O ho
  have hf := (ho.sandwiched (fun i => 1-ε*a i)).plus ((h O ho).scale hε.le)
  convert hf using 1
  funext x y
  change O x y + ε • (G O x y + ε • ((a x*a y) • O x y)) =
    ((1-ε*a x)*(1-ε*a y)) • O x y + ε • (G O x y + (a x + a y) • O x y)
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one]
  ring

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Balanced jumps in the Heisenberg picture -/
structure Jump (W : Type) where
  move : W ≃ W
  label : W → Bool × ℝ
  rate : W → ℝ
  nn : ∀ x, 0 ≤ rate x
  same : ∀ x y, label x = label y → rate x = rate y

variable {W I : Type} [Fintype W] [Fintype I]

def gain (j : Jump W) (O : Mat W) : Mat W := fun x y =>
  if j.label x = j.label y then j.rate x • O (j.move x) (j.move y) else 0

theorem gain_positive (j : Jump W) {O : Mat W} (h : Pos O) : Pos (gain j O) := by
  have he : gain j O = sandwich (fun x => √(j.rate x)) (pinch j.label (perm j.move O)) := by
    funext x y
    by_cases e : j.label x = j.label y
    · simp only [gain,e,ite_true,sandwich,pinch,blocks,perm,j.same x y e,
        Real.mul_self_sqrt (j.nn y)]
    · simp only [gain,e,ite_false,sandwich,pinch,blocks,smul_zero]
  rw [he]
  exact ((h.permuted _).pinched _).sandwiched _

variable (j : I → Jump W)
def halfLoss (x : W) := (∑ i, (j i).rate x) / 2

/-- Keep all loss terms, even if only a subset of the gains is retained. -/
def gen (s : Finset I) : Op W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun O x y => (∑ i ∈ s, gain (j i) O x y) - (halfLoss j x + halfLoss j y) • O x y
    map_add' := by
      intro O P
      funext x y
      simp only [Pi.add_apply,smul_add]
      rw [← add_sub_add_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold gain; split <;> simp only [Pi.add_apply,smul_add,add_zero]
    map_smul' := by
      intro c O
      funext x y
      change (∑ i ∈ s, gain (j i) (c • O) x y) - _ =
        c • ((∑ i ∈ s, gain (j i) O x y) - _)
      rw [smul_sub,smul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => by
          unfold gain; split
          · simp only [Pi.smul_apply]; exact smul_comm _ _ _
          · rw [smul_zero]
      · simp only [Pi.smul_apply]; exact smul_comm _ _ _ }

theorem gen_entry (s : Finset I) (O : Mat W) (x y : W) :
    gen j s O x y = (∑ i ∈ s, gain (j i) O x y) - (halfLoss j x + halfLoss j y) • O x y := rfl

theorem gen_positive (s : Finset I) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Positive (evolve (a • (1:Op W) + gen j s) t) := by
  apply no_jump_positive _ (fun x => halfLoss j x - a/2) _ ht
  intro O ho
  have hu : Pos (∑ i ∈ s, gain (j i) O) := Pos.total fun i _ => gain_positive _ ho
  convert hu using 1
  funext x y
  change (a • O x y + gen j s O x y) +
    ((halfLoss j x-a/2)+(halfLoss j y-a/2)) • O x y = _
  rw [gen_entry]
  simp only [Finset.sum_apply]
  rw [show (halfLoss j x-a/2)+(halfLoss j y-a/2) = (halfLoss j x+halfLoss j y)-a by ring,
    sub_smul]
  abel

omit [Fintype W] [Fintype I] in
theorem gain_eye (i : I) (x y : W) :
    gain (j i) (eye W) x y = if x = y then ((j i).rate x : ℂ) else 0 := by
  by_cases h : x = y <;> simp [gain,eye,h]

theorem gen_eye (s : Finset I) (x y : W) :
    gen j s (eye W) x y = if x = y then
      (((∑ i ∈ s, (j i).rate x) - ∑ i, (j i).rate x : ℝ) : ℂ) else 0 := by
  rw [gen_entry]
  by_cases h : x = y
  · subst y
    simp only [gain_eye,ite_true,eye,← Complex.ofReal_sum,Complex.ofReal_sub,
      Complex.real_smul,mul_one,halfLoss,add_halves]
  · simp [gain_eye,h,eye]

theorem normal : gen j univ (eye W) = 0 := by
  funext x y
  simp [gen_eye]

theorem full_positive {t : ℝ} (ht : 0 ≤ t) : Positive (evolve (gen j univ) t) := by
  intro O ho
  have h := gen_positive j univ 0 ht O ho
  simpa only [shifted,mul_zero,Real.exp_zero,one_smul] using h

theorem full_bound {t : ℝ} (ht : 0 ≤ t) {O : Mat W} (ho : Bound O 1) :
    Bound (evolve (gen j univ) t O) 1 := by
  apply evolved_bound (fun _ h => full_positive j h) _ ht ho
  rw [normal,sub_zero]
  intro v; simp

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Removing a forbidden jump gives exponential decay -/
variable {W I : Type} [Fintype W] [Fintype I] (j : I → Jump W)

theorem killed_bound (i : I) {a t : ℝ} (ha : ∀ x, a ≤ (j i).rate x)
    (ht : 0 ≤ t) {O : Mat W} (ho : Bound O 1) :
    Bound (evolve (gen j (univ.erase i)) t O) (exp (-a*t)) := by
  let G := gen j (univ.erase i)
  have he : 0 - (a • (1 : Op W) + G) (eye W) =
      sandwich (fun x => √((j i).rate x-a)) (eye W) := by
    funext x y
    change 0 - (a • eye W x y + gen j (univ.erase i) (eye W) x y) = _
    rw [gen_eye,sum_erase_eq_sub (mem_univ i)]
    by_cases e : x = y
    · subst y
      simp only [sandwich,eye,ite_true,Real.mul_self_sqrt (sub_nonneg.mpr (ha x)),
        Complex.real_smul,Complex.ofReal_sub,mul_one]
      ring
    · simp [sandwich,eye,e]
  have hh : Pos (0 - (a • (1 : Op W) + G) (eye W)) := by
    rw [he]
    exact Pos.sandwiched (fun v => by rw [form_eye]; exact mass_nn v) _
  have h := evolved_bound (fun _ h => gen_positive j _ a h) hh ht ho
  rw [shifted] at h
  have h' := h.scale (exp (t*a))⁻¹
  rw [inv_smul_smul₀ (exp_pos _).ne',abs_of_pos (inv_pos.mpr (exp_pos _)),mul_one,
    ← Real.exp_neg, mul_comm t,← neg_mul] at h'
  exact h'

def OnPairs (R : W → W → Prop) (O : Mat W) : Prop := ∀ x y, ¬R x y → O x y = 0

def Stable (R : W → W → Prop) : Prop :=
  ∀ i x y, R ((j i).move x) ((j i).move y) → R x y

variable {R : W → W → Prop} {O : Mat W}

theorem gen_stable (hr : Stable j R) (ho : OnPairs R O) : OnPairs R (gen j univ O) := by
  intro x y h
  rw [gen_entry,ho _ _ h,smul_zero,sub_zero]
  apply sum_eq_zero
  intro i _
  simp [gain,ho _ _ (mt (hr i x y) h)]

theorem forbidden (i : I) (hm : ∀ x y, R x y → (j i).label x ≠ (j i).label y)
    (hr : Stable j R) (ho : OnPairs R O) : gen j univ O = gen j (univ.erase i) O := by
  funext x y
  rw [gen_entry,gen_entry,sum_erase_eq_sub (mem_univ i)]
  have hz : gain (j i) O x y = 0 := by
    unfold gain
    split
    · next h =>
        have hz := ho ((j i).move x) ((j i).move y)
        rw [hz (fun hu => hm _ _ (hr i x y hu) h),smul_zero]
    · rfl
  rw [hz,sub_zero]

theorem sector_decay (i : I) {a t : ℝ} (ha : ∀ x, a ≤ (j i).rate x)
    (ht : 0 ≤ t) (hr : Stable j R)
    (hm : ∀ x y, R x y → (j i).label x ≠ (j i).label y)
    (ho : OnPairs R O) (hb : Bound O 1) :
    Bound (evolve (gen j univ) t O) (exp (-a*t)) := by
  have h (n : ℕ) :
      OnPairs R (((t • gen j univ)^n) O) ∧
      ((t • gen j univ)^n) O = ((t • gen j (univ.erase i))^n) O := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact ⟨ho,rfl⟩
    | succ n ih =>
      rw [pow_succ',pow_succ' (t • gen j (univ.erase i))]
      change OnPairs R (t • gen j univ (((t • gen j univ)^n) O)) ∧
        t • gen j univ (((t • gen j univ)^n) O) = t • gen j (univ.erase i) (((t • gen j (univ.erase i))^n) O)
      constructor
      · intro x y hn
        simp only [Pi.smul_apply,gen_stable j hr ih.1 x y hn,smul_zero]
      · rw [forbidden j i hm hr ih.1,ih.2]
  have he : evolve (gen j univ) t O = evolve (gen j (univ.erase i)) t O := by
    apply (power_series (t • gen j univ) O).unique
    exact (power_series (t • gen j (univ.erase i)) O).congr_fun
      (fun n => by rw [(h n).2])
  rw [he]
  exact killed_bound j i ha ht hb

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Telescoping over compatible pinches -/
variable {W I A U : Type} [Fintype W] [Fintype I]

def keep (l : A → W → U) (s : Finset A) (O : Mat W) :=
  pinch (fun x (a : ↥s) => l a x) O

omit [Fintype W] in
theorem keep_entry (l : A → W → U) (s : Finset A) (O : Mat W) (x y : W) :
    keep l s O x y = if ∀ a ∈ s, l a x = l a y then O x y else 0 := by
  simp only [keep,pinch,blocks,funext_iff,Subtype.forall]

omit [Fintype W] in
theorem keep_empty (l : A → W → U) (O : Mat W) : keep l ∅ O = O := by
  funext x y
  simp [keep_entry]

omit [Fintype W] in
theorem kept {P : W → W → Prop} {O : Mat W} (h : OnPairs P O)
    (l : A → W → U) (s : Finset A) : OnPairs P (keep l s O) := by
  intro x y hn
  simp [keep_entry,h x y hn]

theorem discard (j : I → Jump W) (l : A → W → U) (idx : A → I) (P : W → W → Prop)
    {a t : ℝ} (ha : ∀ i x, a ≤ (j (idx i)).rate x) (ht : 0 ≤ t)
    (hr : ∀ i, Stable j (fun x y => P x y ∧ l i x ≠ l i y))
    (hm : ∀ i x y, P x y → l i x ≠ l i y → (j (idx i)).label x ≠ (j (idx i)).label y)
    (s : Finset A) {O : Mat W} (ho : OnPairs P O) (hb : Bound O 1) :
    Bound (evolve (gen j univ) t O - evolve (gen j univ) t (keep l s O))
      (2*s.card*exp (-a*t)) := by
  induction s using Finset.induction_on with
  | empty => simp only [keep_empty,sub_self,card_empty,Nat.cast_zero,mul_zero,zero_mul]; exact zero_bound
  | @insert i s hi ih =>
    let H := keep l s O - keep l (insert i s) O
    have hh : OnPairs (fun x y => P x y ∧ l i x ≠ l i y) ((1/2:ℝ) • H) := by
      intro x y hn
      by_cases e : P x y
      · have h : l i x = l i y := by by_contra h'; exact hn ⟨e,h'⟩
        simp [H,keep_entry,h]
      · simp [H,keep_entry,ho _ _ e]
    have hks (u : Finset A) : Bound (keep l u O) 1 := hb.pinched _
    have hk : Bound ((1/2:ℝ) • H) 1 := by
      convert ((hks s).minus (hks (insert i s))).scale (1/2) using 1
      norm_num
    have hu := sector_decay j (idx i) (ha i) ht (hr i)
      (fun x y h => hm i x y h.1 h.2) hh hk
    have hv := hu.scale 2
    rw [map_smul,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at hv
    unfold H at hv
    rw [map_sub] at hv
    have hw := ih.plus hv
    rw [sub_add_sub_cancel] at hw
    apply hw.mono
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Site frequencies, balanced X and Y, and optional Z dephasing -/

abbrev Config (A B : Type) := State A × State B
abbrev Mark (A B : Type) := A ⊕ A ⊕ B

def gBeta (β ω : ℝ) := 1 / (1+exp (-β*ω))
theorem gBeta_pos (β ω : ℝ) : 0 < gBeta β ω := by unfold gBeta; positivity

/-- Abstract data for a family of chains. All fields are constructed for balls below.
The boundary label records the boundary contribution to each local field. -/
structure Bath (A B : Type) [Fintype A] [DecidableEq A] (D : ℝ) where
  q : State B → Chain A D
  β : ℝ
  κ : ℝ
  hk : 0 ≤ κ
  hd : 1 ≤ D
  freq : A → Config A B → ℝ
  field : A → State B → ℝ
  same : ∀ i x τ υ, freq i (x,τ) = freq i (x,υ) ↔ field i τ = field i υ
  rule : ∀ i x τ, gBeta β (freq i (x,τ)) =
    if x i then 1 - (q τ).p i x else (q τ).p i x
  floor : ∀ i x, 1 / D ≤ gBeta β (freq i x)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {D : ℝ}
variable (p : Bath A B D)

def turn (i : A) : Config A B ≃ Config A B :=
  ((Chain.inv_flip i).toPerm _).prodCongr (Equiv.refl _)

def jumpXY (i : A) : Jump (Config A B) where
  move := turn i
  label x := (x.1 i,p.freq i x)
  rate x := gBeta p.β (p.freq i x)
  nn _ := (gBeta_pos _ _).le
  same _ _ h := congrArg (gBeta p.β) (congrArg Prod.snd h)

def jumpZ (l : Config A B → Bool) : Jump (Config A B) where
  move := Equiv.refl _
  label x := (l x,0)
  rate _ := 2*p.κ
  nn _ := mul_nonneg (by norm_num) p.hk
  same _ _ _ := rfl

def jumps : Mark A B → Jump (Config A B)
  | .inl i => jumpXY p i
  | .inr (.inl i) => jumpZ p (fun x => x.1 i)
  | .inr (.inr b) => jumpZ p (fun x => x.2 b)

def generator := gen (jumps p) univ
def T (t : ℝ) := evolve (generator p) t

def pauliX (i : A) (O : Mat (Config A B)) := perm (turn i) O
def pauliY (i : A) (O : Mat (Config A B)) : Mat (Config A B) := fun x y =>
  (physical (x.1 i) * physical (y.1 i)) • pauliX i O x y

/-- The frequency projections on both sides implement Πᵢ^ω (Xᵢ O Xᵢ + Yᵢ O Yᵢ) Πᵢ^ω. -/
def spectralGain (i : A) (O : Mat (Config A B)) (x y : Config A B) : ℂ :=
  ∑ ω ∈ univ.image (p.freq i), if p.freq i x = ω ∧ p.freq i y = ω then
    (gBeta p.β ω / 2) • (pauliX i O x y + pauliY i O x y) else 0

theorem balanced_gain (i : A) (O : Mat (Config A B)) (x y : Config A B) :
    spectralGain p i O x y = gain (jumpXY p i) O x y := by
  rw [spectralGain,sum_eq_single (p.freq i x)]
  · by_cases h : p.freq i x = p.freq i y
    · cases he : x.1 i <;> cases hf : y.1 i <;>
        simp [gain,jumpXY,pauliY,pauliX,perm,h,he,hf,physical] <;> ring
    · simp [gain,jumpXY,h,Ne.symm h]
  · intro ω _ h; simp [Ne.symm h]
  · simp

omit [Fintype B] [DecidableEq B] in
theorem z_term (l : Config A B → Bool) (O : Mat (Config A B)) (x y : Config A B) :
    gain (jumpZ p l) O x y - (2*p.κ) • O x y =
    p.κ • ((physical (l x)*physical (l y)) • O x y - O x y) := by
  cases hx : l x <;> cases hy : l y <;> simp [gain,jumpZ,hx,hy,physical] <;> ring

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Surviving pairs -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def memory (τ : State B) : (A → ℝ) × State B :=
  (fun i => p.field i τ, if p.κ = 0 then ⊥ else τ)

def sector (x : Config A B) := (x.1,memory p x.2)

omit [Fintype B] in
theorem memory_iff (τ υ : State B) :
    memory p τ = memory p υ ↔ (∀ i, p.field i τ = p.field i υ) ∧ (p.κ = 0 ∨ τ = υ) := by
  by_cases h : p.κ = 0 <;> simp [memory,h,funext_iff]

omit [Fintype B] in
theorem sector_iff (x y : Config A B) :
    sector p x = sector p y ↔ x.1 = y.1 ∧ memory p x.2 = memory p y.2 := by simp only [sector,Prod.mk.injEq]

omit [Fintype B] in
theorem same_chain {τ υ : State B} (he : memory p τ = memory p υ) : p.q τ = p.q υ := by
  apply Chain.eq_of_p
  funext i x
  have hf := (p.same i x τ υ).mpr (((memory_iff p _ _).mp he).1 i)
  have h := congrArg (gBeta p.β) hf
  rw [p.rule,p.rule] at h
  split at h <;> linarith

omit [Fintype B] in
theorem moves_boundary (k : Mark A B) (x : Config A B) :
    ((jumps p k).move x).2 = x.2 := by
  rcases k with i|i|b <;> rfl

omit [Fintype B] in
theorem moves_equal (k : Mark A B) (x y : Config A B) :
    ((jumps p k).move x).1 = ((jumps p k).move y).1 ↔ x.1 = y.1 := by
  rcases k with i|i|b
  · exact (Chain.inv_flip i).injective.eq_iff
  · rfl
  · rfl

omit [Fintype B] in
theorem moves_spin (k : Mark A B) (i : A) (x y : Config A B) :
    ((jumps p k).move x).1 i = ((jumps p k).move y).1 i ↔ x.1 i = y.1 i := by
  rcases k with a|a|b
  · change Chain.flipAt a x.1 i = Chain.flipAt a y.1 i ↔ _
    by_cases h : i = a <;> simp [Chain.flipAt,setAt,h]
  · rfl
  · rfl

omit [Fintype B] in
theorem moves_sector (k : Mark A B) (x y : Config A B) :
    sector p ((jumps p k).move x) = sector p ((jumps p k).move y) ↔ sector p x = sector p y := by
  rw [sector_iff,sector_iff,moves_equal,moves_boundary,moves_boundary]

def inside (x : Config A B) := x.1
def interior (O : Mat (Config A B)) := pinch (inside (A := A) (B := B)) O
def survive (O : Mat (Config A B)) := pinch (sector p) O

omit [DecidableEq A] [Fintype B] in
theorem interior_eq (O : Mat (Config A B)) :
    keep (fun (i : A) (x : Config A B) => x.1 i) univ O = interior O := by
  funext x y
  simp [keep_entry,interior,pinch,blocks,inside,funext_iff]

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem after_interior (O : Mat (Config A B)) :
    OnPairs (fun x y => x.1 = y.1) (interior O) := by
  intro x y hn
  simp [interior,pinch,blocks,inside,hn]

omit [Fintype B] in
theorem survive_zero (hk : p.κ = 0) (O : Mat (Config A B)) :
    keep (fun i (x : Config A B) => p.field i x.2) univ (interior O) = survive p O := by
  funext x y
  simp only [keep_entry,mem_univ,forall_const,survive,interior,pinch,blocks,inside,sector_iff,
    memory_iff,hk,true_or,and_true]
  split_ifs <;> simp_all

theorem survive_pos (hk : 0 < p.κ) (O : Mat (Config A B)) :
    keep (fun (i : B) (x : Config A B) => x.2 i) univ (interior O) = survive p O := by
  funext x y
  have h : memory p x.2 = memory p y.2 ↔ x.2 = y.2 := by
    exact ⟨fun he => (((memory_iff p _ _).mp he).2).resolve_left hk.ne',
      fun he => congrArg _ he⟩
  simp only [keep_entry,mem_univ,forall_const,survive,interior,pinch,blocks,inside,sector_iff,
    h,← funext_iff]
  split_ifs <;> simp_all

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Decay outside the surviving sectors -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

variable {t : ℝ} {O : Mat (Config A B)}

theorem interior_decay (idx : A → Mark A B) {a : ℝ}
    (ha : ∀ i x, a ≤ (jumps p (idx i)).rate x)
    (hl : ∀ i x, ((jumps p (idx i)).label x).1 = x.1 i)
    (ht : 0 ≤ t) (ho : Bound O 1) :
    Bound (T p t O - T p t (interior O)) (2*Fintype.card A*exp (-a*t)) := by
  rw [← interior_eq]
  exact discard (jumps p) (fun i x => x.1 i) idx (fun _ _ => True) ha ht
    (fun i k x y h => ⟨trivial,mt (moves_spin p k i x y).mpr h.2⟩)
    (fun i x y _ h he => h ((hl i x).symm.trans ((congrArg Prod.fst he).trans (hl i y))))
    univ (fun _ _ hn => (hn trivial).elim) ho

theorem coherence_zero (hk : p.κ = 0) (ht : 0 ≤ t) (ho : Bound O 1) :
    Bound (T p t O - T p t (survive p O)) (4*Fintype.card A*exp (-(1/D)*t)) := by
  have h := interior_decay p Sum.inl p.floor (fun _ _ => rfl) ht ho
  have h' := discard (jumps p) (fun i x => p.field i x.2) Sum.inl
    (fun x y => x.1 = y.1) p.floor ht
    (fun _ k x y hu => ⟨(moves_equal p k x y).mp hu.1, by
      simpa only [moves_boundary] using hu.2⟩)
    (fun i x y he hn hl => by
      have hf : p.freq i x = p.freq i y := congrArg Prod.snd hl
      have hfx : p.freq i (y.1,x.2) = p.freq i (y.1,y.2) := by rw [← he]; rw [show p.freq i (x.1,x.2) = p.freq i (y.1,y.2) from hf,he]
      exact hn ((p.same _ _ _ _).mp hfx)) univ (after_interior O) (ho.pinched _)
  rw [survive_zero p hk,card_univ] at h'
  change Bound (T p t (interior O) - T p t (survive p O)) _ at h'
  have hu := h.plus h'
  rw [sub_add_sub_cancel] at hu
  exact hu.mono (by apply le_of_eq; ring)

theorem coherence_pos (hk : 0 < p.κ) (ht : 0 ≤ t) (ho : Bound O 1) :
    Bound (T p t O - T p t (survive p O))
      (2*((Fintype.card A:ℝ)+Fintype.card B)*exp (-(2*p.κ)*t)) := by
  have h := interior_decay p (fun i => .inr (.inl i)) (a := 2*p.κ)
    (fun _ _ => le_rfl) (fun _ _ => rfl) ht ho
  have h' := discard (jumps p) (fun (b : B) x => x.2 b) (fun b => .inr (.inr b))
    (fun x y => x.1 = y.1) (a := 2*p.κ) (fun _ _ => le_rfl) ht
    (fun _ k x y hu => ⟨(moves_equal p k x y).mp hu.1, by
      simpa only [moves_boundary] using hu.2⟩)
    (fun _ _ _ _ hn hl => hn (congrArg Prod.fst hl)) univ (after_interior O) (ho.pinched _)
  rw [survive_pos p hk,card_univ] at h'
  change Bound (T p t (interior O) - T p t (survive p O)) _ at h'
  have hu := h.plus h'
  rw [sub_add_sub_cancel] at hu
  exact hu.mono (by apply le_of_eq; ring)

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Matrix entries on a fixed classical block -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def term {W : Type} (j : Jump W) (O : Mat W) (x y : W) :=
  gain j O x y - ((j.rate x + j.rate y)/2) • O x y

theorem generator_entries (O : Mat (Config A B)) (x y : Config A B) :
    generator p O x y = ∑ k : Mark A B, term (jumps p k) O x y := by
  simp only [generator,gen_entry,term,sum_sub_distrib,halfLoss,← sum_smul,
    div_eq_mul_inv,sum_mul,sum_add_distrib,add_mul]

theorem xy_entries (i : A) (O : Mat (Config A B)) (x y : Config A B) :
    term (jumpXY p i) O x y = spectralGain p i O x y -
      ((gBeta p.β (p.freq i x)+gBeta p.β (p.freq i y))/2) • O x y := by
  rw [balanced_gain]; rfl

omit [Fintype B] in
theorem dephasing_entries (l : Config A B → Bool) (O : Mat (Config A B)) (x y : Config A B) :
    term (jumpZ p l) O x y = p.κ • ((physical (l x)*physical (l y)) • O x y - O x y) := by
  rw [term,show ((jumpZ p l).rate x + (jumpZ p l).rate y)/2 = 2*p.κ by
    change (2*p.κ+2*p.κ)/2 = _; ring,z_term]

omit [Fintype B] in
theorem z_vanish (l : Config A B → Bool) (O : Mat (Config A B)) (x y : Config A B)
    (h : p.κ = 0 ∨ l x = l y) : term (jumpZ p l) O x y = 0 := by
  rw [dephasing_entries]
  rcases h with h|h
  · rw [h,zero_smul]
  · rw [h]; cases h' : l y <;> simp [physical]

omit [Fintype B] in
theorem active_entries (i : A) (O : Mat (Config A B)) (x : State A) {τ υ : State B}
    (he : memory p τ = memory p υ) :
    term (jumpXY p i) O (x,τ) (x,υ) =
      gBeta p.β (p.freq i (x,τ)) •
        (O (Chain.flipAt i x,τ) (Chain.flipAt i x,υ) - O (x,τ) (x,υ)) := by
  have hf := (p.same i x τ υ).mpr (((memory_iff p _ _).mp he).1 i)
  simp only [term,gain,jumpXY,← hf,ite_true,add_self_div_two,smul_sub]
  rfl

theorem survivor_gen (O : Mat (Config A B)) (x : State A) {τ υ : State B}
    (he : memory p τ = memory p υ) :
    generator p O (x,τ) (x,υ) =
      ∑ i, gBeta p.β (p.freq i (x,τ)) •
        (O (Chain.flipAt i x,τ) (Chain.flipAt i x,υ) - O (x,τ) (x,υ)) := by
  rw [generator_entries,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have ha : ∀ i : A, term (jumps p (.inr (.inl i))) O (x,τ) (x,υ) = 0 :=
    fun _ => z_vanish p _ _ _ _ (.inr rfl)
  have hb : ∀ b : B, term (jumps p (.inr (.inr b))) O (x,τ) (x,υ) = 0 := by
    intro b
    apply z_vanish
    exact (((memory_iff p _ _).mp he).2).imp_right (fun h => congrFun h b)
  simp only [ha,hb,sum_const_zero,add_zero]
  exact sum_congr rfl fun i _ => active_entries p i O x he

omit [Fintype B] in
theorem bath_change (i : A) (x : State A) (τ : State B) (f : Obs A) :
    (p.q τ).bath i f x - f x =
      gBeta p.β (p.freq i (x,τ)) * (f (Chain.flipAt i x) - f x) := by
  rw [p.rule,Chain.bath,Chain.flipAt]
  cases h : x i <;> simp only [Bool.not_false,Bool.not_true,ite_true,ite_false,
    Bool.false_eq_true,at_self h] <;> ring

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Solving the surviving part by the rate-one classical kernel -/

theorem solve {W : Type} [Fintype W] (G : Op W) (f : ℝ → Mat W)
    (hf : ∀ s, 0 ≤ s → HasDerivAt f (G (f s)) s) {t : ℝ} (ht : 0 ≤ t) :
    evolve G t (f 0) = f t := by
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun u => evolve G (t-u) (f u)) 0 s := by
    have h := (hasDerivAt_exp_smul_const G (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    have h' := h.clm_apply (hf s hs)
    apply h'.congr_deriv
    change (-1:ℝ) • (evolve G (t-s) (G (f s))) + evolve G (t-s) (G (f s)) = 0
    rw [neg_one_smul]
    exact neg_add_cancel _
  simpa only [sub_self,sub_zero,evolve_zero] using (const_of_zero _ hd ht).symm

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

abbrev Weights (A B : Type) := State B → State A → State A → ℝ

def liftWeights (w : Weights A B) (O : Mat (Config A B)) : Mat (Config A B) :=
  fun x y => if sector p x = sector p y then
    ∑ z, w x.2 x.1 z • O (z,x.2) (z,y.2) else 0

def transition (t : ℝ) : Weights A B := fun τ => (p.q τ).kernel t
def equilibrium : Weights A B := fun τ _ => (p.q τ).π
def cq (t : ℝ) := liftWeights p (transition p t)
def limitMap := liftWeights p (equilibrium p)

theorem cq_initial (O : Mat (Config A B)) : cq p 0 O = survive p O := by
  funext x y
  by_cases he : sector p x = sector p y
  · obtain ⟨he',_⟩ := (sector_iff p _ _).mp he
    simp only [cq,liftWeights,survive,pinch,blocks,he,ite_true,transition,Chain.initial,
      ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ]
    rw [show (x.1,y.2) = y by rw [he']]
  · simp [cq,liftWeights,survive,pinch,blocks,he]

theorem lift_entry (w : Weights A B) (O : Mat (Config A B))
    (x : State A) {τ υ : State B} (he : memory p τ = memory p υ) :
    liftWeights p w O (x,τ) (x,υ) = ∑ z, w τ x z • O (z,τ) (z,υ) := by
  simp [liftWeights,sector,he]

theorem cq_deriv (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => cq p s O) (generator p (cq p t O)) t := by
  apply hasDerivAt_pi.mpr
  intro x
  apply hasDerivAt_pi.mpr
  intro y
  by_cases e : sector p x = sector p y
  · obtain ⟨x,τ⟩ := x
    obtain ⟨y,υ⟩ := y
    obtain ⟨hxy,he⟩ := (sector_iff p _ _).mp e
    change x = y at hxy
    subst y
    change memory p τ = memory p υ at he
    rw [survivor_gen p _ _ he]
    simp only [cq,lift_entry p _ _ _ he,transition]
    have hd := HasDerivAt.fun_sum (u := univ)
      (fun z _ => ((p.q τ).backward x z ht).smul_const (O (z,τ) (z,υ)))
    apply hd.congr_deriv
    simp only [bath_change p, sum_smul,← sum_sub_distrib,smul_sum,smul_sub, sub_smul, mul_smul]
    rw [sum_comm]
  · have hg : generator p (cq p t O) x y = 0 := by
      apply gen_stable (jumps p) (R := fun u v => sector p u = sector p v)
        (fun i u v => (moves_sector p i u v).mp) _ x y e
      intro u v h; simp [cq,liftWeights,h]
    rw [hg]
    simpa only [cq,liftWeights,e,ite_false] using (hasDerivAt_const t (0:ℂ))

theorem surviving_evolution (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    T p t (survive p O) = cq p t O := by
  rw [← cq_initial]
  exact solve (generator p) (fun s => cq p s O) (fun _ hs => cq_deriv p O hs) ht

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Exact evolution of diagonal entries and protected coherences -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem evolution_entry (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t)
    (x : State A) {τ υ : State B} (he : memory p τ = memory p υ) :
    T p t O (x,τ) (x,υ) = ∑ z, (p.q τ).kernel t x z • O (z,τ) (z,υ) := by
  let R := fun u v => sector p u ≠ sector p v
  let H := O - survive p O
  have hs : Stable (jumps p) R := fun k u v => mt (moves_sector p k u v).mpr
  have hh : OnPairs R H := by
    intro u v h
    have h' := not_not.mp h
    simp [H,survive,pinch,blocks,h']
  have hp (n : ℕ) : OnPairs R (((t • generator p)^n) H) := by
    induction n with
    | zero => rw [pow_zero]; exact hh
    | succ n ih =>
      rw [pow_succ']
      intro u v h
      change t • (gen (jumps p) univ (((t • generator p)^n) H) u v) = 0
      rw [gen_stable _ hs ih u v h,smul_zero]
  have hr : ¬ R (x,τ) (x,υ) := by simp [R,sector,he]
  have hz : T p t H (x,τ) (x,υ) = 0 := by
    have hc : IsClosed {M : Mat (Config A B) | M (x,τ) (x,υ) = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    apply hc.mem_of_tendsto (power_series (t • generator p) H)
    refine Eventually.of_forall fun s => ?_
    simp only [Set.mem_ofPred_eq,Finset.sum_apply,Pi.smul_apply,fun n => hp n _ _ hr,
      smul_zero,sum_const_zero]
  unfold H at hz
  rw [map_sub,surviving_evolution p O ht,Pi.sub_apply,Pi.sub_apply,sub_eq_zero] at hz
  exact hz.trans (lift_entry p _ _ x he)

theorem diagonal (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t)
    (x : State A) (τ : State B) :
    T p t O (x,τ) (x,τ) = ∑ z, (p.q τ).kernel t x z • O (z,τ) (z,τ) :=
  evolution_entry p O ht x rfl

theorem diagonal_limit (O : Mat (Config A B)) (x : State A) (τ : State B) :
    limitMap p O (x,τ) (x,τ) = ∑ z, (p.q τ).π z • O (z,τ) (z,τ) :=
  lift_entry p _ _ x rfl

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## The classical remainder in the operator bound -/
variable {W J : Type} [Fintype W] [Fintype J]

theorem weighted_test (O : Mat W) (ho : Bound O 1) (c : J → ℝ) (e : J → W ≃ W) :
    Bound (∑ z, c z • perm (e z) O) (∑ z, |c z|) := by
  intro v
  rw [form_sum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z _
  simpa only [mul_one] using ((ho.permuted (e z)).scale (c z)) v

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def classical (t : ℝ) := univ.sup' univ_nonempty (fun τ => (p.q τ).distance t)
theorem le_classical (t : ℝ) (τ : State B) : (p.q τ).distance t ≤ classical p t :=
  le_sup' (fun τ => (p.q τ).distance t) (mem_univ _)

def exchange (x z : State A) : Config A B ≃ Config A B :=
  (Equiv.swap x z).prodCongr (Equiv.refl _)

def representative (u : (A → ℝ) × State B) := Function.invFun (memory p) u

omit [Fintype B] in
theorem rep_ok (τ : State B) : p.q (representative p (memory p τ)) = p.q τ :=
  same_chain p (Function.invFun_eq ⟨τ,rfl⟩)

def residual (t : ℝ) (τ : State B) (x z : State A) := (p.q τ).kernel t x z - (p.q τ).π z

theorem classical_remainder (O : Mat (Config A B)) (ho : Bound O 1) (t : ℝ) :
    Bound (cq p t O - limitMap p O) (2*classical p t) := by
  let g := fun s : State A × ((A → ℝ) × State B) =>
    ∑ z, residual p t (representative p s.2) s.1 z • perm (exchange s.1 z) O
  have he : cq p t O - limitMap p O = blocks (sector p) g := by
    funext x y
    simp only [cq,limitMap,liftWeights,transition,equilibrium,Pi.sub_apply,blocks]
    by_cases h : sector p x = sector p y
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,← sum_sub_distrib]
      obtain ⟨hx,_⟩ := (sector_iff p _ _).mp h
      simp only [g,sector,residual,rep_ok,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,perm,
        exchange,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,← hx,Equiv.swap_apply_left,sub_smul]
    · simp [h]
  rw [he]
  apply bound_blocks
  intro s _
  apply (weighted_test O ho _ _).mono
  let τ := representative p s.2
  have h := (le_sup' ((p.q τ).tv t) (mem_univ s.1)).trans (le_classical p t τ)
  rw [Chain.tv] at h
  change (∑ z, |(p.q τ).kernel t s.1 z - (p.q τ).π z|) ≤ _
  linarith only [h]

def rate := if p.κ = 0 then 1/D else 2*p.κ
def prefactor := if p.κ = 0 then 4*(Fintype.card A:ℝ)
  else 2*((Fintype.card A:ℝ)+Fintype.card B)

omit [Fintype B] in
theorem rate_pos : 0 < rate p := by
  rw [rate]; split
  · exact div_pos one_pos (one_pos.trans_le p.hd)
  · next h => exact mul_pos (by norm_num) (lt_of_le_of_ne p.hk (Ne.symm h))

theorem offdiag (O : Mat (Config A B)) (ho : Bound O 1) {t : ℝ} (ht : 0 ≤ t) :
    Bound (T p t O - T p t (survive p O)) (prefactor p * exp (-rate p*t)) := by
  by_cases hk : p.κ = 0
  · simpa only [prefactor,rate,hk,ite_true] using coherence_zero p hk ht ho
  · simpa only [prefactor,rate,hk,ite_false] using coherence_pos p
      (lt_of_le_of_ne p.hk (Ne.symm hk)) ht ho

theorem comparison_test (O : Mat (Config A B)) (ho : Bound O 1) {t : ℝ} (ht : 0 ≤ t) :
    Bound (T p t O - limitMap p O) (prefactor p * exp (-rate p*t) + 2*classical p t) := by
  have h := (offdiag p O ho ht).plus (classical_remainder p O ho t)
  rwa [surviving_evolution p _ ht,sub_add_sub_cancel] at h

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## States and trace norm in dual form

The functional of a density matrix is O ↦ Re Tr(ρ O). Positivity on matrices
with positive Hermitian part makes it vanish on skew-Hermitian matrices.
The trace norm of a Hermitian difference is its order-unit dual norm. -/

variable {W : Type} [Fintype W]

structure Density (W : Type) [Fintype W] where
  read : Mat W →ₗ[ℝ] ℝ
  pos : ∀ O, Pos O → 0 ≤ read O
  unit : read (eye W) = 1

def pureAt (x : W) : Density W where
  read := (readForm (basisVec x)).toLinearMap
  pos _ h := h _
  unit := (form_eye _).trans (mass_basis _)

theorem pure_read (x : W) (O : Mat W) : (pureAt x).read O = (O x x).re := form_basis _ _

theorem Density.test (ρ : Density W) {O : Mat W} {b : ℝ} (h : Bound O b) :
    |ρ.read O| ≤ b := by
  obtain ⟨hp,hm⟩ := bound_iff.mp h
  have h1 := ρ.pos _ hp
  have h2 := ρ.pos _ hm
  rw [map_add,map_smul,ρ.unit,smul_eq_mul,mul_one] at h1
  rw [map_sub,map_smul,ρ.unit,smul_eq_mul,mul_one] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def traceNorm (f : Mat W → ℝ) := sSup {z : ℝ | ∃ O, Bound O 1 ∧ |f O| = z}

theorem trace_le (f : Mat W → ℝ) {b : ℝ} (h : ∀ O, Bound O 1 → |f O| ≤ b) :
    traceNorm f ≤ b := by
  apply csSup_le
  · exact ⟨_,0,zero_bound.mono zero_le_one,rfl⟩
  · rintro _ ⟨O,hO,rfl⟩; exact h O hO

theorem test_le_trace (f : Mat W → ℝ) {b : ℝ} (h : ∀ O, Bound O 1 → |f O| ≤ b)
    (O : Mat W) (ho : Bound O 1) : |f O| ≤ traceNorm f := by
  apply le_csSup _ (show |f O| ∈ {z : ℝ | ∃ X, Bound X 1 ∧ |f X| = z} from ⟨O,ho,rfl⟩)
  exact ⟨b,by rintro _ ⟨X,hX,rfl⟩; exact h X hX⟩

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def schrodinger (t : ℝ) (ρ : Density (Config A B)) (O : Mat (Config A B)) :=
  ρ.read (T p t O)

def Xi (ρ : Density (Config A B)) (O : Mat (Config A B)) := ρ.read (limitMap p O)

def atState (t : ℝ) (ρ : Density (Config A B)) :=
  traceNorm (schrodinger p t ρ - Xi p ρ)

def distance (t : ℝ) := sSup (Set.range (atState p t))

theorem atState_le (ρ : Density (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    atState p t ρ ≤ prefactor p * exp (-rate p*t) + 2*classical p t := by
  apply trace_le
  intro O ho
  simpa only [Pi.sub_apply,schrodinger,Xi,map_sub] using ρ.test (comparison_test p O ho ht)

theorem distance_upper {t : ℝ} (ht : 0 ≤ t) :
    distance p t ≤ prefactor p * exp (-rate p*t) + 2*classical p t := by
  apply csSup_le
  · exact ⟨_,pureAt (⊤,⊤),rfl⟩
  · rintro _ ⟨ρ,rfl⟩; exact atState_le p ρ ht

theorem state_le_distance {t : ℝ} (ht : 0 ≤ t) (ρ : Density (Config A B)) :
    atState p t ρ ≤ distance p t := by
  refine le_csSup ?_ (Set.mem_range_self (f := atState p t) ρ)
  exact ⟨_,by rintro _ ⟨σ,rfl⟩; exact atState_le p σ ht⟩

theorem diagonal_law {t : ℝ} (ht : 0 ≤ t) (x : State A) (τ : State B)
    (O : Mat (Config A B)) :
    schrodinger p t (pureAt (x,τ)) O = ∑ z, (p.q τ).kernel t x z * (O (z,τ) (z,τ)).re := by
  simp only [schrodinger,pure_read,diagonal p O ht,Complex.re_sum,Complex.smul_re,smul_eq_mul]

theorem diagonal_error {t : ℝ} (ht : 0 ≤ t) (x : State A) (τ : State B)
    (O : Mat (Config A B)) :
    (schrodinger p t (pureAt (x,τ)) - Xi p (pureAt (x,τ))) O =
      ∑ z, residual p t τ x z * (O (z,τ) (z,τ)).re := by
  simp only [Pi.sub_apply,diagonal_law p ht,Xi,pure_read,diagonal_limit,Complex.re_sum,
    Complex.smul_re,smul_eq_mul,residual,sub_mul,sum_sub_distrib]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## A diagonal pure input attains twice its total variation -/
variable {W : Type} [Fintype W]

def signTest (c : W → ℝ) : Mat W := fun x y =>
  if x = y then (if 0 ≤ c x then 1 else -1) else 0

theorem sign_bound (c : W → ℝ) : Bound (signTest c) 1 := by
  intro v
  rw [one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [sum_eq_single x]
  · rw [signTest,ite_eq_left rfl,mul_comm (conj _),Complex.mul_conj]
    split <;> simp [abs_of_nonneg (Complex.normSq_nonneg _)]
  · intro y _ h; simp [signTest,Ne.symm h]
  · simp

omit [Fintype W] in
theorem sign_value (c : W → ℝ) (x : W) : c x * (signTest c x x).re = |c x| := by
  rw [signTest,ite_eq_left rfl]
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem twice_tv {t : ℝ} (ht : 0 ≤ t) (x : State A) (τ : State B) :
    atState p t (pureAt (x,τ)) = 2*(p.q τ).tv t x := by
  let f := schrodinger p t (pureAt (x,τ)) - Xi p (pureAt (x,τ))
  have h (O : Mat (Config A B)) (ho : Bound O 1) :
      |f O| ≤ ∑ z, |residual p t τ x z| := by
    unfold f
    rw [diagonal_error p ht]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro z _
    have hz := ho (basisVec (z,τ))
    rw [form_basis,mass_basis,mul_one] at hz
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  rw [Chain.tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply le_antisymm (trace_le f h)
  let c := fun u : Config A B => residual p t τ x u.1
  have hh := test_le_trace f h _ (sign_bound c)
  have he (z : State A) : residual p t τ x z * (signTest c (z,τ) (z,τ)).re =
      |residual p t τ x z| := sign_value c (z,τ)
  unfold f at hh
  rw [diagonal_error p ht,sum_congr rfl (fun z _ => he z),
    abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hh
  exact hh

theorem distance_lower {t : ℝ} (ht : 0 ≤ t) : 2*classical p t ≤ distance p t := by
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply sup'_le
  intro τ _
  apply sup'_le
  intro x _
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,← twice_tv p ht]
  exact state_le_distance p ht _

theorem comparison {t : ℝ} (ht : 0 ≤ t) :
    2*classical p t ≤ distance p t ∧
    distance p t ≤ prefactor p * exp (-rate p*t) + 2*classical p t :=
  ⟨distance_lower p ht,distance_upper p ht⟩

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Existence of the limit and comparison of the two mixing times -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem distance_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ distance p t := by
  have h := (twice_tv p ht ⊤ ⊤).symm.trans_le (state_le_distance p ht _)
  exact le_trans (mul_nonneg (by norm_num)
    (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))) h

theorem exp_decay {a : ℝ} (ha : 0 < a) : Tendsto (fun t : ℝ => exp (-a*t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))

theorem convergence : Tendsto (distance p) atTop (𝓝 0) := by
  let k := Fintype.card A + 1
  have hk : 0 < k := Nat.succ_pos _
  have hr := rate_range hk p.hd
  have hl := ((exp_decay (rate_pos p)).const_mul (prefactor p)).add
    (((exp_decay hr.1).const_mul (Fintype.card A : ℝ)).const_mul 2)
  simp only [mul_zero,add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact (eventually_ge_atTop 0).mono fun _ ht => distance_nonneg p ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply (distance_upper p ht).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sup'_le _ _ fun τ _ => (p.q τ).distance_le hr.2
    ((p.q τ).whole p.hd hk (Nat.le_succ _)) ht

def halfSet := {t : ℝ | 0 ≤ t ∧ distance p t ≤ 1/2}
def halfTime := sInf (halfSet p)

theorem halfSet_nonempty : (halfSet p).Nonempty := by
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_order.mp (convergence p)).2 (1/2) (by norm_num))).exists
  exact ⟨t,ht,h.le⟩

theorem half_le {t : ℝ} (ht : 0 ≤ t) (h : distance p t ≤ 1/2) :
    halfTime p ≤ t := csInf_le (s := halfSet p) ⟨0,fun _ h => h.1⟩ ⟨ht,h⟩

theorem quarter_le_half (τ : State B) : mixTime (p.q τ) (1/4) ≤ halfTime p := by
  refine le_csInf (halfSet_nonempty p) ?_
  rintro t ⟨ht,hd⟩
  refine csInf_le (s := mixSet (p.q τ) (1/4)) ⟨0,fun _ h => h.1⟩ ⟨ht,?_⟩
  exact (le_classical p t τ).trans (by linarith only [distance_lower p ht,hd])

theorem semigroup (s t : ℝ) (O : Mat (Config A B)) :
    T p (s+t) O = T p s (T p t O) := evolve_add _ _ _ _

theorem unital_T {t : ℝ} (ht : 0 ≤ t) : T p t (eye (Config A B)) = eye _ :=
  unital (normal (jumps p)) ht

def atTime (t : ℝ) (ht : 0 ≤ t) (ρ : Density (Config A B)) : Density (Config A B) where
  read := ρ.read.comp (T p t).toLinearMap
  pos O ho := ρ.pos _ (full_positive (jumps p) ht O ho)
  unit := show ρ.read (T p t (eye _)) = 1 by rw [unital_T p ht,ρ.unit]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## The asymptotic state is normalized and positive -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem limit_positive (O : Mat (Config A B)) (ho : Pos O) : Pos (limitMap p O) := by
  let g := fun s : State A × ((A → ℝ) × State B) =>
    ∑ z, (p.q (representative p s.2)).π z • perm (exchange s.1 z) O
  have he : limitMap p O = blocks (sector p) g := by
    funext x y
    simp only [limitMap,liftWeights,equilibrium,blocks]
    by_cases h : sector p x = sector p y
    · rw [ite_eq_left h,ite_eq_left h]
      obtain ⟨hx,_⟩ := (sector_iff p _ _).mp h
      simp only [g,sector,rep_ok,Finset.sum_apply,Pi.smul_apply,perm,
        exchange,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,← hx,Equiv.swap_apply_left]
    · simp [h]
  rw [he]
  intro v
  rw [form_blocks]
  exact sum_nonneg fun s _ =>
    (show Pos (g s) from Pos.total fun z _ => (ho.permuted _).scale ((p.q _).pos z).le) _

theorem limit_unit : limitMap p (eye (Config A B)) = eye _ := by
  funext x y
  by_cases h : x = y
  · subst y
    simp [limitMap,liftWeights,equilibrium,eye,← Complex.ofReal_sum,(p.q x.2).mass]
  by_cases e : sector p x = sector p y
  · have hn : x.2 ≠ y.2 := fun g => h (Prod.ext ((sector_iff p _ _).mp e).1 g)
    simp [limitMap,liftWeights,e,eye,hn,h]
  · simp [limitMap,liftWeights,e,eye,h]

def projection : Mat (Config A B) →ₗ[ℝ] Mat (Config A B) where
  toFun := limitMap p
  map_add' := by
    intro O H; funext x y
    by_cases h : sector p x = sector p y <;>
      simp [limitMap,liftWeights,h,sum_add_distrib]
  map_smul' := by
    intro c O; funext x y
    by_cases h : sector p x = sector p y
    · simp [limitMap,liftWeights,h,mul_sum]
      apply sum_congr rfl
      intro z _; ring
    · simp [limitMap,liftWeights,h]

def limitState (ρ : Density (Config A B)) : Density (Config A B) where
  read := ρ.read.comp (projection p)
  pos O ho := ρ.pos _ (limit_positive p O ho)
  unit := show ρ.read (limitMap p (eye _)) = 1 by rw [limit_unit,ρ.unit]

theorem trace_convergence (ρ : Density (Config A B)) :
    Tendsto (fun t => traceNorm (schrodinger p t ρ - Xi p ρ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (convergence p)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have h (O : Mat (Config A B)) (ho : Bound O 1) :
        |(schrodinger p t ρ - Xi p ρ) O| ≤ prefactor p * exp (-rate p*t) + 2*classical p t := by
      simpa only [Pi.sub_apply,schrodinger,Xi,map_sub] using ρ.test (comparison_test p O ho ht)
    exact (abs_nonneg _).trans (test_le_trace _ h _ (zero_bound.mono zero_le_one))
  · exact (eventually_ge_atTop 0).mono fun _ ht => state_le_distance p ht ρ

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## The Ising Hamiltonian and the sign of the Bohr frequency -/
variable {L : ℕ} [NeZero L] {o : Torus L} {r : ℕ}
variable (m : Model) (hL : 3 ≤ L)

def bare (m : Model) : Model := {m with β := 1, beta_nonneg := zero_le_one}

/-- The fixed part of the energy cancels in each allowed difference. -/
def energy (x : Config (Site o r) (Boundary o r)) :=
  -energyLog (bare m) (extend (freeze x.2) x.1)

def frequency (i : Site o r) (x : Config (Site o r) (Boundary o r)) :=
  energy m x - energy m (turn i x)

def boundarySum (i : Site o r) (τ : State (Boundary o r)) := nbrSum (freeze τ) i.val

theorem energy_formula (x : Config (Site o r) (Boundary o r)) :
    let σ := extend (freeze x.2) x.1
    energy m x = -m.J/2 * cross σ σ - m.h * (∑ a, physical (σ a)) := by
  simp only [energy,bare,energyLog,one_mul]
  ring

include hL in
theorem freq_formula (i : Site o r) (x : State (Site o r)) (τ : State (Boundary o r)) :
    frequency m i (x,τ) = -2 * physical (x i) *
      (m.h + m.J * nbrSum (extend (freeze τ) x) i.val) := by
  have h := field_change (bare m) hL (freeze τ) i x
  simp only [localField,bare,one_mul] at h
  change -energyLog (bare m) (extend (freeze τ) x) -
    -energyLog (bare m) (extend (freeze τ) (Chain.flipAt i x)) = _
  unfold Chain.flipAt
  cases he : x i
  · rw [at_self he] at h
    simp only [Bool.not_false,physical,Bool.false_eq_true,ite_false]
    unfold bare
    linarith only [h]
  · rw [at_self he] at h
    simp only [Bool.not_true,physical,ite_true]
    unfold bare
    linarith only [h]

omit [NeZero L] in
theorem boundary_diff (i : Site o r) (x : State (Site o r)) (τ υ : State (Boundary o r)) :
    nbrSum (extend (freeze τ) x) i.val - nbrSum (extend (freeze υ) x) i.val =
      boundarySum i τ - boundarySum i υ := by
  simp only [boundarySum,nbrSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : Active o r a
  · simp [extend,h,freeze]
  · simp [extend,h]

include hL in
theorem same_frequency (i : Site o r) (x : State (Site o r)) (τ υ : State (Boundary o r)) :
    frequency m i (x,τ) = frequency m i (x,υ) ↔ boundarySum i τ = boundarySum i υ := by
  rw [freq_formula m hL,freq_formula m hL]
  have hn : -2 * physical (x i) ≠ 0 := by cases e : x i <;> norm_num [physical]
  rw [mul_right_inj' hn,add_right_inj,mul_right_inj' m.ferromagnetic.ne',
    ← sub_eq_zero,boundary_diff,sub_eq_zero]

include hL in
theorem rate_matches (i : Site o r) (x : State (Site o r)) (τ : State (Boundary o r)) :
    gBeta m.β (frequency m i (x,τ)) = if x i then
      1 - (ising m hL o r (freeze τ)).p i x else (ising m hL o r (freeze τ)).p i x := by
  let u := localField m (freeze τ) i x
  have he : -m.β * frequency m i (x,τ) = physical (x i) * (2*u) := by
    rw [freq_formula m hL]; unfold u localField; ring
  change gBeta _ _ = if x i then 1-logistic u else logistic u
  rw [gBeta,he,logistic]
  cases e : x i
  · rw [show physical false = -1 from rfl,neg_one_mul,exp_neg]
    simp only [Bool.false_eq_true,ite_false]
    have hp := exp_pos (2*u)
    field_simp
    ring
  · simp [physical]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Instantiate the full restricted generator, including boundary dephasing -/
variable {L : ℕ} [NeZero L] {o : Torus L} {r : ℕ}
variable (m : Model) (hL : 3 ≤ L)

theorem physical_abs (u : Bool) : |physical u| = 1 := by cases u <;> norm_num [physical]

omit [NeZero L] in
theorem sum_abs_four (u : Outside L) (a : Torus L) : |nbrSum u a| ≤ 4 := by
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [physical_abs,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast near_size a

include hL in
theorem rate_floor (i : Site o r) (x : Config (Site o r) (Boundary o r)) :
    1 / cost m ≤ gBeta m.β (frequency m i x) := by
  obtain ⟨x,τ⟩ := x
  rw [Dynamics.cost,gBeta,freq_formula m hL]
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add le_rfl
  apply exp_le_exp.mpr
  let s := nbrSum (extend (freeze τ) x) i.val
  have hu : |m.h + m.J * s| ≤ |m.h| + m.J * 4 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos m.ferromagnetic]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_abs_four _ _) m.ferromagnetic.le)
  have hh : physical (x i) * (m.h + m.J * s) ≤ |m.h| + m.J * 4 := by
    apply (le_abs_self _).trans
    rw [abs_mul,physical_abs,one_mul]; exact hu
  unfold budget
  unfold s at hh
  linarith only [mul_le_mul_of_nonneg_left hh m.beta_nonneg]

def ballBath (o : Torus L) (r : ℕ) (κ : ℝ) (hk : 0 ≤ κ) :
    Bath (Site o r) (Boundary o r) (cost m) where
  q τ := ising m hL o r (freeze τ)
  β := m.β
  κ := κ
  hk := hk
  hd := cost_ge m
  freq := frequency m
  field := boundarySum
  same := same_frequency m hL
  rule := rate_matches m hL
  floor := rate_floor m hL

theorem count_ball (o : Torus L) (r : ℕ) :
    Fintype.card (Site o r) + Fintype.card (Boundary o r) = ballSize o r := by
  unfold ballSize Site Boundary
  simp only [Fintype.card_subtype]
  have h := card_filter_add_card_filter_not (s := univ.filter (Ball o r)) (Active o r)
  rw [filter_filter,filter_filter] at h
  have he : (fun a => Ball o r a ∧ Active o r a) = Active o r := by
    funext a; exact propext ⟨And.right,fun h => ⟨h.1,h⟩⟩
  simpa only [he] using h

def ballDistance (o : Torus L) (r : ℕ) (κ : ℝ) (hk : 0 ≤ κ) :=
  distance (ballBath m hL o r κ hk)

def ballTime (o : Torus L) (r : ℕ) (κ : ℝ) (hk : 0 ≤ κ) :=
  halfTime (ballBath m hL o r κ hk)

def classicalMax (o : Torus L) (r : ℕ) (t : ℝ) :=
  univ.sup' univ_nonempty (fun τ : State (Boundary o r) => (ising m hL o r (freeze τ)).distance t)

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Both comparison inequalities in section 5 -/
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L)
variable (o : Torus L) (r : ℕ) (κ : ℝ) (hk : 0 ≤ κ)

theorem max_classical (t : ℝ) :
    classical (ballBath m hL o r κ hk) t = classicalMax m hL o r t := by
  apply le_antisymm
  · apply sup'_le
    intro τ _
    exact le_sup' (fun υ : State (Boundary o r) =>
      (ising m hL o r (freeze υ)).distance t) (mem_univ τ)
  · apply sup'_le
    intro τ _
    exact le_classical (ballBath m hL o r κ hk) t τ

theorem factor_two {t : ℝ} (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ ballDistance m hL o r κ hk t := by
  rw [← max_classical m hL o r κ hk]
  exact distance_lower (ballBath m hL o r κ hk) ht

theorem no_dephasing {t : ℝ} (ht : 0 ≤ t) :
    ballDistance m hL o r 0 le_rfl t ≤
      4*Fintype.card (Site o r)*exp (-(1/Dynamics.cost m)*t) + 2*classicalMax m hL o r t := by
  apply (distance_upper (ballBath m hL o r 0 le_rfl) ht).trans
  rw [max_classical]
  exact le_of_eq (by simp only [prefactor,rate,ballBath,ite_true])

theorem with_dephasing (h : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    ballDistance m hL o r κ h.le t ≤
      2*ballSize o r*exp (-(2*κ)*t) + 2*classicalMax m hL o r t := by
  apply (distance_upper (ballBath m hL o r κ h.le) ht).trans
  rw [max_classical]
  apply le_of_eq
  simp only [prefactor,rate,ballBath,h.ne',ite_false,
    ← count_ball,Nat.cast_add]

def damp (m : Model) (κ : ℝ) := if κ = 0 then 1/Dynamics.cost m else 2*κ
include hk in
theorem damp_pos : 0 < damp m κ := by
  unfold damp
  split
  · exact div_pos one_pos (one_pos.trans_le (cost_ge m))
  · next h => exact mul_pos (by norm_num) (lt_of_le_of_ne hk (Ne.symm h))

theorem ball_comparison {t : ℝ} (ht : 0 ≤ t) :
    ballDistance m hL o r κ hk t ≤
      4*ballSize o r*exp (-damp m κ*t) + 2*classicalMax m hL o r t := by
  rcases hk.eq_or_lt with he|hp
  · subst κ
    rw [damp,ite_eq_left rfl]
    apply (no_dephasing m hL o r ht).trans
    rw [← count_ball,Nat.cast_add]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rw [damp,ite_eq_right hp.ne']
    apply (with_dephasing m hL o r κ hp ht).trans
    gcongr
    norm_num

theorem fixed_boundary (τ : State (Boundary o r)) :
    mixTime (ising m hL o r (freeze τ)) (1/4) ≤ ballTime m hL o r κ hk :=
  quarter_le_half (ballBath m hL o r κ hk) τ

theorem ball_lower {βc : ℝ} (h : m.h = 0) (hc : FiniteSetCriterion m.J βc)
    (hβ : βc ≤ m.β) {R : ℕ} (hR : 1 ≤ R) (hw : 2*R+5 ≤ L) :
    max (log (4/3)) ((log 2 / 448)*R / log ((R:ℝ)+2)) ≤
      ballTime m hL o (R+1) κ hk :=
  (explicit_lower m h (phi_ge_one m hc hβ) hR hL hw o).trans
    (fixed_boundary m hL o (R+1) κ hk ⊥)

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Uniform statements for all graph balls -/
variable (m : Model) (κ : ℝ) (hk : 0 ≤ κ)

def QuantumRapid : Prop :=
  ∃ C p γ : ℝ, 0 < C ∧ 0 ≤ p ∧ 0 < γ ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (o : Torus L) (r : ℕ) (t : ℝ), 0 ≤ t →
    ballDistance m hL o r κ hk t ≤ C*(ballSize o r:ℝ)^p * exp (-γ*t)

def QuantumPolylog : Prop :=
  ∃ p C : ℝ, 0 ≤ p ∧ 0 < C ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (o : Torus L) (r : ℕ), ballTime m hL o r κ hk ≤ C * log ((ballSize o r:ℝ)+2)^p

theorem rapid_bound (hr : Rapid m) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
      (o : Torus L) (r : ℕ) (t : ℝ), 0 ≤ t →
      ballDistance m hL o r κ hk t ≤ 6 * ballSize o r * exp (-γ*t) := by
  obtain ⟨c,hc,h⟩ := hr
  let γ := min (damp m κ) c
  refine ⟨γ,lt_min (damp_pos m κ hk) hc,?_⟩
  intro L _ hL o r t ht
  have hs : (Fintype.card (Site o r):ℝ) ≤ ballSize o r := by
    rw [← count_ball,Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he (a : ℝ) (ha : γ ≤ a) : exp (-a*t) ≤ exp (-γ*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) ht)
  have hd : classicalMax m hL o r t ≤ (ballSize o r:ℝ) * exp (-γ*t) := by
    apply sup'_le
    intro τ _
    exact (h L hL o r (freeze τ) t ht).trans
      (mul_le_mul hs (he c (min_le_right _ _)) (exp_pos _).le (Nat.cast_nonneg _))
  apply (ball_comparison m hL o r κ hk ht).trans
  have hh := mul_le_mul_of_nonneg_left (he _ (min_le_left _ _))
    (by positivity : 0 ≤ 4*(ballSize o r:ℝ))
  linarith only [hd,hh]

theorem rapid_from_square
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) : QuantumRapid m κ hk := by
  obtain ⟨γ,hγ,h⟩ := rapid_bound m κ hk (rapid_of_eq2 m h₂)
  refine ⟨6,1,γ,by norm_num,zero_le_one,hγ,?_⟩
  intro L _ hL o r t ht
  rw [rpow_one]
  exact h L hL o r t ht

theorem no_polylog {βc : ℝ} (h : m.h = 0) (hc : FiniteSetCriterion m.J βc)
    (hβ : βc ≤ m.β) : ¬QuantumPolylog m κ hk := by
  rintro ⟨p,C,hp,hC,hu⟩
  apply not_uniform_polylog m h hc hβ
  refine ⟨p,C,hp,hC,?_⟩
  intro L _ hL o r τ
  exact (fixed_boundary m hL o r κ hk τ).trans (hu L hL o r)

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Polynomial prefactors and the phase classification -/
variable (m : Model) (κ : ℝ) (hk : 0 ≤ κ)

theorem polynomial_to_log (hr : QuantumRapid m κ hk) : QuantumPolylog m κ hk := by
  obtain ⟨C,p,γ,hC,hp,hγ,hu⟩ := hr
  let a := |log (2*C)| + p + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨1,a/γ,zero_le_one,div_pos ha hγ,?_⟩
  intro L _ hL o r
  rw [rpow_one]
  let b : ℝ := ballSize o r
  let t := a/γ*log (b+2)
  have hn : Ball o r o := by
    induction r with
    | zero => rfl
    | succ r ih => exact Or.inl ih
  have hb : 0 < b := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨o,hn⟩⟩)
  have hl : 1 ≤ log (b+2) := log_ball_ge_one _ _
  have ht : 0 ≤ t := mul_nonneg (div_pos ha hγ).le (zero_le_one.trans hl)
  apply half_le (ballBath m hL o r κ hk) ht
  apply (hu L hL o r t ht).trans
  change C * b^p * exp (-γ*t) ≤ _
  have he : -γ*t = -(a*log (b+2)) := by unfold t; field_simp
  have h1 := mul_le_mul_of_nonneg_right (log_le_log hb (by linarith : b ≤ b+2)) hp
  have h2 := mul_le_mul_of_nonneg_left hl (abs_nonneg (log (2*C)))
  have h3 : log (2*C) + log b*p + -γ*t ≤ 0 := by
    rw [he]; unfold a
    linarith only [h1,h2,le_abs_self (log (2*C)),hl]
  have h4 := exp_le_one_iff.mpr h3
  rw [exp_add,exp_add,exp_log (by positivity),← rpow_def_of_pos hb] at h4
  linarith only [h4]

theorem no_polynomial {βc : ℝ} (h : m.h = 0) (hc : FiniteSetCriterion m.J βc)
    (hβ : βc ≤ m.β) : ¬QuantumRapid m κ hk :=
  fun hr => no_polylog m κ hk h hc hβ (polynomial_to_log m κ hk hr)

theorem section_five {βc : ℝ} (hc : FiniteSetCriterion m.J βc)
    (h₂ : m.β < βc ∨ m.h ≠ 0 → ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    (QuantumRapid m κ hk ↔ m.β < βc ∨ m.h ≠ 0) ∧
    (QuantumPolylog m κ hk ↔ m.β < βc ∨ m.h ≠ 0) := by
  have hf (h : m.β < βc ∨ m.h ≠ 0) := rapid_from_square m κ hk (h₂ h)
  have hb (u : QuantumPolylog m κ hk) : m.β < βc ∨ m.h ≠ 0 := by
    by_contra! hn
    exact no_polylog m κ hk hn.2 hc hn.1 u
  exact ⟨⟨fun h => hb (polynomial_to_log m κ hk h),hf⟩,
    ⟨hb,fun h => polynomial_to_log m κ hk (hf h)⟩⟩

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Concrete matrices and the variational trace norm -/
open Matrix
open scoped Matrix ComplexOrder
variable {W : Type} [Fintype W] [DecidableEq W]

def pairing (R : Matrix W W ℂ) (O : Mat W) := (R * Matrix.of O).trace.re
def changeBasis (U : Matrix W W ℂ) (O : Mat W) : Mat W :=
  Matrix.of.symm (Uᴴ * Matrix.of O * U)

omit [DecidableEq W] in
theorem form_matrix (O : Mat W) (v : W → ℂ) :
    form O v = (star v ⬝ᵥ ((Matrix.of O) *ᵥ v)).re := by
  simp only [form,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,Matrix.of_apply,
    mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ring

omit [DecidableEq W] in
theorem change_form (U : Matrix W W ℂ) (O : Mat W) (v : W → ℂ) :
    form (changeBasis U O) v = form O (U *ᵥ v) := by
  rw [form_matrix,form_matrix,changeBasis,Equiv.apply_symm_apply,Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

omit [Fintype W] in
theorem eye_matrix : Matrix.of (eye W) = (1 : Matrix W W ℂ) := by
  ext i j
  simp [Matrix.one_apply,eye]

theorem mass_unitary (U : Matrix W W ℂ) (hu : Uᴴ * U = 1) (v : W → ℂ) :
    mass (U *ᵥ v) = mass v := by
  rw [← form_eye,← change_form,changeBasis,eye_matrix,mul_one,hu,← eye_matrix,
    Equiv.symm_apply_apply,form_eye]

theorem Bound.change {O : Mat W} {b : ℝ} (ho : Bound O b)
    {U : Matrix W W ℂ} (hu : Uᴴ * U = 1) : Bound (changeBasis U O) b := by
  intro v
  rw [change_form,← mass_unitary U hu v]
  exact ho _

def weightedDiag (d : W → ℝ) := Matrix.diagonal (fun i => (d i : ℂ))
omit [DecidableEq W] in
theorem pairing_entries (R : Matrix W W ℂ) (O : Mat W) :
    pairing R O = ∑ i, ∑ j, (R j i * O i j).re := by
  simp only [pairing,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,Complex.re_sum]
  rw [sum_comm]

theorem pairing_rotated (d : W → ℝ) (U : Matrix W W ℂ) (O : Mat W) :
    pairing (U * weightedDiag d * Uᴴ) O = ∑ i, d i * (changeBasis U O i i).re := by
  rw [pairing,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
  simp [Matrix.trace,Matrix.diagonal_mul,weightedDiag,changeBasis]

theorem eigen_pairing (R : Matrix W W ℂ) (h : R.IsHermitian) (O : Mat W) :
    pairing R O = ∑ i, h.eigenvalues i * (changeBasis h.eigenvectorUnitary O i i).re := by
  have he : R = (h.eigenvectorUnitary : Matrix W W ℂ) * weightedDiag h.eigenvalues *
      (h.eigenvectorUnitary : Matrix W W ℂ)ᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def,weightedDiag] using h.spectral_theorem
  exact (congrArg (fun T => pairing T O) he).trans (pairing_rotated _ _ _)

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ### Spectral formula for the dual norm -/
open Matrix
open scoped Matrix ComplexOrder
variable {W : Type} [Fintype W] [DecidableEq W]

theorem unitary_sides (U : ↥(unitaryGroup W ℂ)) :
    (U : Matrix W W ℂ)ᴴ * U = 1 ∧ (U : Matrix W W ℂ) * (U : Matrix W W ℂ)ᴴ = 1 := U.property

theorem change_back (U : Matrix W W ℂ) (hu : Uᴴ * U = 1) (O : Mat W) :
    changeBasis U (changeBasis Uᴴ O) = O := by
  unfold changeBasis
  rw [Equiv.apply_symm_apply,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one,
    Equiv.symm_apply_apply]

theorem trace_spectrum (R : Matrix W W ℂ) (h : R.IsHermitian) :
    traceNorm (pairing R) = ∑ i, |h.eigenvalues i| := by
  let U : Matrix W W ℂ := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := unitary_sides _
  have hu' : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,hu.2]
  have hb (O : Mat W) (ho : Bound O 1) : |pairing R O| ≤ ∑ i, |h.eigenvalues i| := by
    rw [eigen_pairing R h]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hi := ho.change hu.1 (basisVec i)
    rw [form_basis,mass_basis,mul_one] at hi
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  apply le_antisymm (trace_le _ hb)
  have hl := test_le_trace _ hb _ ((sign_bound h.eigenvalues).change hu')
  rw [eigen_pairing R h,change_back U hu.1,sum_congr rfl (fun i _ => sign_value _ i),
    abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hl
  exact hl

theorem pairing_pos {R : Matrix W W ℂ} (h : R.PosSemidef) {O : Mat W} (ho : Pos O) :
    0 ≤ pairing R O := by
  rw [eigen_pairing R h.isHermitian]
  apply sum_nonneg
  intro i _
  apply mul_nonneg (h.eigenvalues_nonneg _)
  rw [← form_basis,change_form]
  exact ho _

omit [DecidableEq W] in
theorem pairing_eye (R : Matrix W W ℂ) : pairing R (eye W) = R.trace.re := by
  classical
  rw [pairing,eye_matrix,mul_one]

def asDensity (R : Matrix W W ℂ) (h : R.PosSemidef) (hu : R.trace = 1) : Density W where
  read := {
    toFun := pairing R
    map_add' := by intro O H; simp [pairing_entries,mul_add,sum_add_distrib]
    map_smul' := by
      intro r O
      change pairing R (r • O) = r * pairing R O
      simp only [pairing_entries,Pi.smul_apply,mul_smul_comm,Complex.smul_re,smul_eq_mul,mul_sum] }
  pos _ ho := pairing_pos h ho
  unit := show pairing R (eye W) = 1 by rw [pairing_eye,hu,Complex.one_re]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ### Reconstruction of a density matrix from its functional -/
open Matrix
open scoped Matrix ComplexOrder
variable {W : Type} [Fintype W]

def unitEntry (i j : W) (a : ℂ) : Mat W := fun x y =>
  if i = x then (if j = y then a else 0) else 0

def matrixOf (ρ : Density W) : Matrix W W ℂ := Matrix.of fun i j =>
  ⟨ρ.read (unitEntry j i 1),-ρ.read (unitEntry j i Complex.I)⟩

theorem entry_pair (ρ : Density W) (i j : W) (z : ℂ) :
    (matrixOf ρ j i * z).re = ρ.read (unitEntry i j z) := by
  have he : unitEntry i j z = z.re • unitEntry i j 1 + z.im • unitEntry i j Complex.I := by
    funext x y
    by_cases e : i = x <;> by_cases h : j = y <;> simp [unitEntry,e,h,Complex.re_add_im]
  rw [he,map_add,map_smul,map_smul]
  simp only [matrixOf,Matrix.of_apply,Complex.mul_re,smul_eq_mul]
  ring

theorem reconstruct (ρ : Density W) (O : Mat W) :
    pairing (matrixOf ρ) O = ρ.read O := by
  rw [pairing_entries]
  simp only [entry_pair,← map_sum]
  congr 1
  funext x y
  simp only [Finset.sum_apply,unitEntry]
  simp

theorem form_entry (i j : W) (z : ℂ) (v : W → ℂ) :
    form (unitEntry i j z) v = ((conj (v i)*v j)*z).re := by
  simp only [form,unitEntry,mul_ite,mul_zero,apply_ite Complex.re,Complex.zero_re]
  simp

theorem self_conjugate (ρ : Density W) (i j : W) (z : ℂ) :
    ρ.read (unitEntry i j z) = ρ.read (unitEntry j i (conj z)) := by
  have he (v : W → ℂ) :
      form (unitEntry i j z) v = form (unitEntry j i (conj z)) v := by
    rw [form_entry,form_entry,← Complex.conj_re ((conj (v i)*v j)*z),
      map_mul,map_mul,starRingEnd_self_apply,mul_comm (v i)]
  have hp := ρ.pos (unitEntry i j z - unitEntry j i (conj z))
    (fun v => by rw [form_sub,he,sub_self])
  have hm := ρ.pos (unitEntry j i (conj z) - unitEntry i j z)
    (fun v => by rw [form_sub,he,sub_self])
  rw [map_sub] at hp hm
  exact le_antisymm (sub_nonneg.mp hm) (sub_nonneg.mp hp)

theorem matrix_hermitian (ρ : Density W) : (matrixOf ρ).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  apply Complex.ext
  · simpa only [matrixOf,Matrix.of_apply,Complex.conj_re,map_one] using self_conjugate ρ i j 1
  · have h := self_conjugate ρ i j Complex.I
    rw [Complex.conj_I,show unitEntry j i (-Complex.I) = -unitEntry j i Complex.I by
      funext x y; unfold unitEntry; simp only [Pi.neg_apply]; split_ifs <;> simp,map_neg] at h
    simp only [matrixOf,Matrix.of_apply,Complex.conj_im,neg_neg]
    exact h

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ### Positivity, trace one and the exact density-matrix correspondence -/
open Matrix
open scoped Matrix ComplexOrder
variable {W : Type} [Fintype W] [DecidableEq W]

def rankOne (v : W → ℂ) : Mat W := fun x y => v x * conj (v y)

omit [DecidableEq W] in
theorem rank_positive (v : W → ℂ) : Pos (rankOne v) := by
  intro w
  let z := ∑ i, conj (w i)*v i
  have he : form (rankOne v) w = (z*conj z).re := by
    simp only [form,rankOne,z,map_sum,map_mul,starRingEnd_self_apply,
      sum_mul_sum,Complex.re_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [he,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [DecidableEq W] in
theorem rank_pair (R : Matrix W W ℂ) (v : W → ℂ) :
    pairing R (rankOne v) = (star v ⬝ᵥ (R *ᵥ v)).re := by
  rw [pairing_entries,sum_comm]
  simp only [rankOne,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem matrix_positive (ρ : Density W) : (matrixOf ρ).PosSemidef := by
  rw [(matrix_hermitian ρ).posSemidef_iff_eigenvalues_nonneg]
  intro i
  rw [(matrix_hermitian ρ).eigenvalues_eq i]
  let v := ((matrix_hermitian ρ).eigenvectorBasis i).ofLp
  change 0 ≤ (star v ⬝ᵥ (matrixOf ρ *ᵥ v)).re
  rw [← rank_pair,reconstruct]
  exact ρ.pos _ (rank_positive _)

omit [DecidableEq W] in
theorem matrix_trace (ρ : Density W) : (matrixOf ρ).trace = 1 := by
  have hr : (matrixOf ρ).trace.re = 1 := by rw [← pairing_eye,reconstruct,ρ.unit]
  have h := Matrix.trace_conjTranspose (matrixOf ρ)
  rw [show (matrixOf ρ)ᴴ = matrixOf ρ from matrix_hermitian ρ,Complex.star_def] at h
  rw [← Complex.conj_eq_iff_re.mp h.symm,hr,Complex.ofReal_one]

theorem density_iff (f : Mat W → ℝ) :
    (∃ ρ : Density W, ∀ O, f O = ρ.read O) ↔
    ∃ R : Matrix W W ℂ, R.PosSemidef ∧ R.trace = 1 ∧ ∀ O, f O = pairing R O := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨matrixOf ρ,matrix_positive ρ,matrix_trace ρ,fun O => (h O).trans (reconstruct ρ O).symm⟩
  · rintro ⟨R,hR,hT,h⟩
    exact ⟨asDensity R hR hT,h⟩

theorem difference_norm (ρ σ : Density W) :
    traceNorm (fun O => ρ.read O - σ.read O) =
      ∑ i, |((matrix_hermitian ρ).sub (matrix_hermitian σ)).eigenvalues i| := by
  rw [← trace_spectrum]
  congr 1
  funext O
  rw [← reconstruct ρ,← reconstruct σ]
  simp only [pairing,sub_mul,Matrix.trace_sub,Complex.sub_re]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ### The supremum in the comparison is the literal density-matrix supremum -/
open Matrix
open scoped Matrix ComplexOrder
variable {W : Type} [Fintype W] [DecidableEq W]

abbrev DensityMatrix (W : Type) [Fintype W] := {R : Matrix W W ℂ // R.PosSemidef ∧ R.trace = 1}
def functional (R : DensityMatrix W) : Density W := asDensity R.val R.property.1 R.property.2
def asMatrix (ρ : Density W) : DensityMatrix W := ⟨matrixOf ρ,matrix_positive ρ,matrix_trace ρ⟩

theorem functional_matrix (ρ : Density W) : functional (asMatrix ρ) = ρ := by
  have he : (functional (asMatrix ρ)).read = ρ.read :=
    LinearMap.ext (fun O => reconstruct ρ O)
  generalize functional (asMatrix ρ) = σ at *
  cases ρ; cases σ
  congr

theorem matrix_functional (R : DensityMatrix W) : asMatrix (functional R) = R := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have h (z : ℂ) : pairing R.val (unitEntry j i z) = (R.val i j * z).re := by
    rw [pairing_entries]
    simp only [unitEntry,mul_ite,mul_zero,apply_ite Complex.re,Complex.zero_re]
    simp
  change (⟨pairing R.val (unitEntry j i 1),-pairing R.val (unitEntry j i Complex.I)⟩ : ℂ) = _
  rw [h,h,mul_one,Complex.mul_I_re,neg_neg]

def spectralDistance (R S : DensityMatrix W) : ℝ :=
  ∑ i, |(R.property.1.isHermitian.sub S.property.1.isHermitian).eigenvalues i|

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def Tmatrix (t : ℝ) (ht : 0 ≤ t) (R : DensityMatrix (Config A B)) :=
  asMatrix (atTime p t ht (functional R))

def Ximatrix (R : DensityMatrix (Config A B)) := asMatrix (limitState p (functional R))

theorem spectral_error {t : ℝ} (ht : 0 ≤ t) (R : DensityMatrix (Config A B)) :
    atState p t (functional R) = spectralDistance (Tmatrix p t ht R) (Ximatrix p R) :=
  difference_norm (atTime p t ht (functional R)) (limitState p (functional R))

theorem matrix_supremum {t : ℝ} (ht : 0 ≤ t) :
    distance p t = sSup (Set.range (fun R : DensityMatrix (Config A B) =>
      spectralDistance (Tmatrix p t ht R) (Ximatrix p R))) := by
  unfold distance
  congr 1
  ext a
  constructor
  · rintro ⟨ρ,rfl⟩
    refine ⟨asMatrix ρ,?_⟩
    exact (spectral_error p ht (asMatrix ρ)).symm.trans (congrArg _ (functional_matrix ρ))
  · rintro ⟨R,rfl⟩
    exact ⟨functional R,spectral_error p ht R⟩

theorem matrix_semigroup (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (R : DensityMatrix (Config A B)) :
    Tmatrix p (s+t) (add_nonneg hs ht) R = Tmatrix p t ht (Tmatrix p s hs R) := by
  unfold Tmatrix
  rw [functional_matrix]
  have he : (atTime p (s+t) (add_nonneg hs ht) (functional R)).read =
      (atTime p t ht (atTime p s hs (functional R))).read := by
    apply LinearMap.ext
    intro O
    exact congrArg (functional R).read (semigroup p s t O)
  apply Subtype.ext
  apply Matrix.ext
  intro x y
  simp only [asMatrix,matrixOf,Matrix.of_apply,he]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Adjoint symmetry and complex linearity -/
open Matrix
open scoped Matrix ComplexOrder
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]

theorem left_deriv (G : Op W) (O : Mat W) (t : ℝ) :
    HasDerivAt (fun s => evolve G s O) (G (evolve G t O)) t := by
  have h := (hasDerivAt_exp_smul_const' G t).clm_apply (hasDerivAt_const t O)
  rw [map_zero,add_zero] at h
  exact h

theorem intertwine (G : Op W) (H : Op V) (F : Mat W →L[ℝ] Mat V)
    (h : ∀ O, H (F O) = F (G O)) (O : Mat W) {t : ℝ} (ht : 0 ≤ t) :
    evolve H t (F O) = F (evolve G t O) := by
  have hd (s : ℝ) (_ : 0 ≤ s) :
      HasDerivAt (fun u => F (evolve G u O)) (H (F (evolve G s O))) s := by
    rw [h]
    exact F.hasFDerivAt.comp_hasDerivAt s (left_deriv G O s)
  simpa only [evolve_zero] using solve H _ hd ht

def dagger : Op W := LinearMap.toContinuousLinearMap {
  toFun := fun O x y => conj (O y x)
  map_add' := by intro O H; funext x y; simp
  map_smul' := by intro c O; funext x y; simp }

def scalar (z : ℂ) : Op W := LinearMap.toContinuousLinearMap {
  toFun := fun O x y => z * O x y
  map_add' := by intro O H; funext x y; simp [mul_add]
  map_smul' := by intro c O; funext x y; simp; ring }

variable (j : I → Jump W)
theorem respects_star (O : Mat W) {t : ℝ} (ht : 0 ≤ t) :
    evolve (gen j univ) t (dagger O) = dagger (evolve (gen j univ) t O) := by
  apply intertwine _ _ _ _ _ ht
  intro P
  funext x y
  change gen j univ (dagger P) x y = conj (gen j univ P y x)
  rw [gen_entry,gen_entry,map_sub,map_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    by_cases h : (j i).label x = (j i).label y
    · simp only [gain,h,ite_true,(j i).same _ _ h,Complex.real_smul,map_mul,Complex.conj_ofReal]
      rfl
    · simp [gain,h,Ne.symm h]
  · rw [add_comm,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]; rfl

theorem complex_linear (O : Mat W) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    evolve (gen j univ) t (z • O) = z • evolve (gen j univ) t O := by
  change evolve (gen j univ) t (scalar z O) = scalar z (evolve (gen j univ) t O)
  apply intertwine _ _ _ _ _ ht
  intro P
  funext x y
  change gen j univ (scalar z P) x y = z * gen j univ P x y
  rw [gen_entry,gen_entry,mul_sub,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    unfold gain
    split
    · change _ • (z * P _ _) = _
      rw [mul_smul_comm]
    · rw [mul_zero]
  · change _ • (z * P x y) = _
    rw [mul_smul_comm]

theorem preserves_psd (R : Matrix W W ℂ) (hr : R.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of (evolve (gen j univ) t R)).PosSemidef := by
  have hs : dagger (W := W) R = R := by
    funext x y
    exact hr.isHermitian.apply x y
  have he : (Matrix.of (evolve (gen j univ) t R)).IsHermitian := by
    have hh := respects_star j R ht
    rw [hs] at hh
    exact congrArg Matrix.of hh.symm
  have ho : Pos (W := W) R := by
    intro v
    change 0 ≤ form (Matrix.of.symm R) v
    rw [form_matrix,Equiv.apply_symm_apply]
    exact hr.re_dotProduct_nonneg _
  rw [he.posSemidef_iff_eigenvalues_nonneg]
  intro i
  rw [he.eigenvalues_eq]
  have h := full_positive j ht _ ho (he.eigenvectorBasis i).ofLp
  rw [form_matrix] at h
  exact h

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Complete positivity, with arbitrary finite ancilla -/
open Matrix
open scoped Matrix ComplexOrder
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]

def ancillary (V : Type) (k : Jump W) : Jump (V × W) where
  move := (Equiv.refl V).prodCongr k.move
  label x := k.label x.2
  rate x := k.rate x.2
  nn _ := k.nn _
  same _ _ h := k.same _ _ h

def slice (a b : V) : Mat (V × W) →L[ℝ] Mat W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun O x y => O (a,x) (b,y)
    map_add' := by intro _ _; rfl
    map_smul' := by intro _ _; rfl }

def amplify (V : Type) [Fintype V] (G : Op W) (R : Matrix (V × W) (V × W) ℂ) :
    Matrix (V × W) (V × W) ℂ :=
  Matrix.of fun x y => G (slice x.1 y.1 R) x.2 y.2

theorem completely_positive (j : I → Jump W) {t : ℝ} (ht : 0 ≤ t)
    (R : Matrix (V × W) (V × W) ℂ) (hr : R.PosSemidef) :
    (amplify V (evolve (gen j univ) t) R).PosSemidef := by
  let k := fun i => ancillary V (j i)
  have he : amplify V (evolve (gen j univ) t) R =
      Matrix.of (evolve (gen k univ) t R) := by
    apply Matrix.ext
    rintro ⟨a,x⟩ ⟨b,y⟩
    have h (O : Mat (V × W)) : gen j univ (slice a b O) = slice a b (gen k univ O) := by
      funext u v
      rfl
    exact congrFun (congrFun (intertwine _ _ _ h R ht) x) y
  rw [he]
  exact preserves_psd k R hr ht

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem davies_cp {t : ℝ} (ht : 0 ≤ t) (R : Matrix (V × Config A B) (V × Config A B) ℂ)
    (hr : R.PosSemidef) : (amplify V (T p t) R).PosSemidef :=
  completely_positive (jumps p) ht R hr

theorem matrix_initial (R : DensityMatrix (Config A B)) : Tmatrix p 0 le_rfl R = R := by
  have he : atTime p 0 le_rfl (functional R) = functional R := by
    have hu : (atTime p 0 le_rfl (functional R)).read = (functional R).read := by
      apply LinearMap.ext
      intro O
      exact congrArg (functional R).read (evolve_zero _ O)
    generalize atTime p 0 le_rfl (functional R) = ρ at *
    generalize functional R = σ at *
    cases σ; cases ρ; congr
  rw [Tmatrix,he,matrix_functional]

/-- A limit state is fixed by all later evolutions. -/
theorem fixed_limit (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    limitMap p (T p t O) = limitMap p O := by
  funext x y
  by_cases e : sector p x = sector p y
  · have he := ((sector_iff p x y).mp e).2
    simp only [limitMap,liftWeights,e,ite_true,equilibrium,evolution_entry p O ht _ he,
      smul_sum,smul_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← sum_smul,(p.q x.2).stationary ht]
  · simp [limitMap,liftWeights,e]

end
end IsingGraphBalls.Davies

namespace IsingGraphBalls.Davies
open Finset Real FiniteShell Gibbs Dynamics Slow Filter Topology
open scoped Classical ComplexConjugate
noncomputable section

/-! ## Pauli matrices and the restricted evolution equation -/
open Matrix
open scoped Matrix ComplexOrder
variable {W : Type} [Fintype W]

def signedMove (f : W → W) (a : W → ℂ) := Matrix.of fun x y => if y = f x then a x else 0

theorem conjugation (f : W → W) (a : W → ℂ) (O : Mat W) (x y : W) :
    (signedMove f a * Matrix.of O * (signedMove f a)ᴴ) x y =
      a x * O (f x) (f y) * conj (a y) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,signedMove,
    Matrix.of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
    apply_ite (starRingEnd ℂ),map_zero,mul_ite,mul_zero]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def X (i : A) := signedMove (turn (B := B) i) (fun _ => 1)
def Y (i : A) := signedMove (turn (B := B) i) (fun x => -Complex.I * (physical (x.1 i) : ℂ))
def Z (l : Config A B → Bool) := signedMove id (fun x => (physical (l x) : ℂ))

theorem pauli_XY (i : A) (O : Mat (Config A B)) (x y : Config A B) :
    (X (B := B) i * Matrix.of O * (X (B := B) i)ᴴ) x y = pauliX i O x y ∧
    (Y (B := B) i * Matrix.of O * (Y (B := B) i)ᴴ) x y = pauliY i O x y := by
  rw [X,Y,conjugation,conjugation]
  simp only [pauliY,pauliX,perm,one_mul,map_one,mul_one,Complex.real_smul,
    map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul]
  refine ⟨trivial,?_⟩
  linear_combination -(↑(physical (x.1 i)) * ↑(physical (y.1 i)) *
    O (turn i x) (turn i y)) * Complex.I_sq

theorem pauli_Z (l : Config A B → Bool) (O : Mat (Config A B)) (x y : Config A B) :
    (Z l * Matrix.of O * (Z l)ᴴ) x y = (physical (l x)*physical (l y)) • O x y := by
  rw [Z,conjugation]
  simp only [Complex.conj_ofReal,id_eq,Complex.real_smul,Complex.ofReal_mul]
  ring

def lindbladEntry (O : Mat (Config A B)) (x y : Config A B) :=
  (∑ i, (spectralGain p i O x y -
      ((gBeta p.β (p.freq i x)+gBeta p.β (p.freq i y))/2) • O x y)) +
  ((∑ i : A, p.κ • ((physical (x.1 i)*physical (y.1 i)) • O x y - O x y)) +
   (∑ b : B, p.κ • ((physical (x.2 b)*physical (y.2 b)) • O x y - O x y)))

theorem restricted_generator (O : Mat (Config A B)) (x y : Config A B) :
    generator p O x y = lindbladEntry p O x y := by
  rw [generator_entries,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [lindbladEntry,jumps,xy_entries,dephasing_entries]

theorem davies_equation (O : Mat (Config A B)) (t : ℝ) (x y : Config A B) :
    HasDerivAt (fun s => T p s O x y) (lindbladEntry p (T p t O) x y) t := by
  rw [← restricted_generator]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (left_deriv (generator p) O t) x) y

end
end IsingGraphBalls.Davies

-- Axiom reports for the principal results.
#print axioms IsingGraphBalls.Davies.balanced_gain
#print axioms IsingGraphBalls.Davies.pauli_XY
#print axioms IsingGraphBalls.Davies.pauli_Z
#print axioms IsingGraphBalls.Davies.restricted_generator
#print axioms IsingGraphBalls.Davies.davies_equation
#print axioms IsingGraphBalls.Davies.davies_cp
#print axioms IsingGraphBalls.Davies.matrix_initial
#print axioms IsingGraphBalls.Davies.matrix_semigroup
#print axioms IsingGraphBalls.Davies.matrix_positive
#print axioms IsingGraphBalls.Davies.matrix_trace
#print axioms IsingGraphBalls.Davies.density_iff
#print axioms IsingGraphBalls.Davies.trace_spectrum
#print axioms IsingGraphBalls.Davies.difference_norm
#print axioms IsingGraphBalls.Davies.matrix_supremum
#print axioms IsingGraphBalls.Davies.diagonal_law
#print axioms IsingGraphBalls.Davies.twice_tv
#print axioms IsingGraphBalls.Davies.evolution_entry
#print axioms IsingGraphBalls.Davies.coherence_zero
#print axioms IsingGraphBalls.Davies.coherence_pos
#print axioms IsingGraphBalls.Davies.comparison
#print axioms IsingGraphBalls.Davies.convergence
#print axioms IsingGraphBalls.Davies.fixed_limit
#print axioms IsingGraphBalls.Davies.trace_convergence
#print axioms IsingGraphBalls.Davies.quarter_le_half
#print axioms IsingGraphBalls.Davies.freq_formula
#print axioms IsingGraphBalls.Davies.rate_matches
#print axioms IsingGraphBalls.Davies.rate_floor
#print axioms IsingGraphBalls.Davies.factor_two
#print axioms IsingGraphBalls.Davies.no_dephasing
#print axioms IsingGraphBalls.Davies.with_dephasing
#print axioms IsingGraphBalls.Davies.rapid_bound
#print axioms IsingGraphBalls.Davies.ball_lower
#print axioms IsingGraphBalls.Davies.no_polylog
#print axioms IsingGraphBalls.Davies.no_polynomial
#print axioms IsingGraphBalls.Davies.section_five
