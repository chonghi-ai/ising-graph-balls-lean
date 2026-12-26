import IsingGraphBalls_B06
import Lean.Util.FoldConsts

/-!
# Batch 08. Independent review and sharp coherence prefactor

Rapid mixing on graph balls of the two-dimensional Ising torus (v4), section 5.
Lean 4.37.1, mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

Only B06 and its predecessors are needed. In particular the proof has no
dependency on the marked evolution or the comparison estimate from B07.

* `pinching_cost` charges 9/5 for a pinching with at most ten blocks.
* `step_eq` splits a shifted, perturbed generator into positive terms.
  `account` charges each outstanding site at its rate once per step.
  `powers_agree` compares terminal data on compatible matrix entries.
  `unmarked_decay` sums the bounds on the original matrix algebra.
* `complete_iff` justifies pinching only the sites not yet used.
  `comparison_nine_fifths` is the two-sided inequality on density matrices.
* `one_ball` uses a single active spin and one boundary configuration per field.
  `coefficient_necessary` has no dependency on the proof of sufficiency.
* `coefficient_iff` characterizes all universal coefficients in the stated
  normalization. The rate, the active volume and the classical term are fixed.
  `coefficient_two` recovers the inequality under review.
-/

set_option autoImplicit false

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## A pinching with at most ten blocks -/

abbrev Label := Bool × Fin 5
theorem card_label : Fintype.card Label = 10 := by simp [Label]

variable {W : Type} [Fintype W]

def offset (l : W → Label) (a : Label) (x : W) : ℝ :=
  (if l x = a then 10 else 0) - 1

omit [Fintype W] in
theorem offset_sum (l : W → Label) (x y : W) :
    ∑ a : Label, offset l a x * offset l a y = (if l x = l y then (100:ℝ) else 0) - 10 := by
  simp only [offset,sub_mul,mul_sub,mul_one,one_mul,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,card_label]
  by_cases e : l x = l y
  · norm_num [e]
  · norm_num [e,Ne.symm e]

omit [Fintype W] in
theorem offset_matrix (l : W → Label) (O : Mat W) :
    (∑ a : Label, sandwich (offset l a) O) =
      (100:ℝ) • pinch l O - (10:ℝ) • O := by
  funext x y
  simp only [Finset.sum_apply,sandwich,← sum_smul,offset_sum,sub_smul,Pi.sub_apply,
    Pi.smul_apply,pinch,blocks]
  by_cases he : l x = l y <;> simp [he]

theorem pinching_order (l : W → Label) {O : Mat W} (ho : Pos O) (v : W → ℂ) :
    Davies.form O v ≤ 10 * Davies.form (pinch l O) v := by
  have h : Pos (∑ a : Label, sandwich (offset l a) O) :=
    Pos.total fun a _ => ho.sandwiched _
  rw [offset_matrix] at h
  have hv := h v
  rw [form_sub,form_smul,form_smul] at hv
  linarith only [hv]

theorem pinching_cost (l : W → Label) {O : Mat W} (ho : Bound O 1) :
    Bound (O - pinch l O) (9/5) := by
  have hp : pinch l (eye W + O) = eye W + pinch l O := by
    funext x y
    by_cases h : x = y <;> simp [pinch,blocks,eye,h]
  have hn : pinch l (eye W - O) = eye W - pinch l O := by
    funext x y
    by_cases h : x = y <;> simp [pinch,blocks,eye,h]
    split <;> simp
  intro v
  have h := bound_iff.mp ho
  simp only [one_smul] at h
  have p := pinching_order l h.1 v
  have n := pinching_order l h.2 v
  rw [hp,form_add,form_add,form_eye] at p
  rw [hn,form_sub,form_sub,form_eye] at n
  have f := abs_le.mp (ho v)
  rw [form_sub,abs_le]
  constructor <;> linarith only [p,n,f.1,f.2]

variable {A : Type}

theorem keep_cost (l : A → W → Label) (s : Finset A) {O : Mat W} (ho : Bound O 1) :
    Bound (O - keep l s O) (9/5*s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa [keep_empty] using (zero_bound (W := W))
  | @insert a s ha ih =>
    have h : keep l (insert a s) O = pinch (l a) (keep l s O) := by
      funext x y
      simp only [keep_entry,pinch,blocks,forall_mem_insert]
      by_cases eq : l a x = l a y <;> simp [eq]
    have e := ih.plus (pinching_cost (l a) (show Bound (keep l s O) 1 from ho.pinched _))
    rw [← h,sub_add_sub_cancel] at e
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact e

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## A positive one-step expansion on the original matrix space -/

variable {W I : Type} [Fintype W] [Fintype I] (j : I → Jump W)

def step (ε : ℝ) : Op W :=
  ε⁻¹ • (1:Op W) + (gen j univ + ε • sandOp (halfLoss j))

def quiet (ε : ℝ) (O : Mat W) : Mat W :=
  ε⁻¹ • sandwich (fun x => 1 - ε * halfLoss j x) O

theorem step_eq (ε : ℝ) (he : 0 < ε) (O : Mat W) :
    step j ε O = quiet j ε O + ∑ i, gain (j i) O := by
  funext x y
  change ε⁻¹ • O x y + (gen j univ O x y + ε • ((halfLoss j x*halfLoss j y) • O x y)) =
    ε⁻¹ • (((1-ε*halfLoss j x)*(1-ε*halfLoss j y)) • O x y) + _
  rw [gen_entry,Finset.sum_apply,Finset.sum_apply]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_one]
  have h : (ε:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp
  ring

omit [Fintype I] in
theorem gain_bound (i : I) {O : Mat W} {c : ℝ} (ho : Bound O c) (v : W → ℂ) :
    |Davies.form (gain (j i) O) v| ≤ c * Davies.form (gain (j i) (eye W)) v := by
  obtain ⟨h,g⟩ := bound_iff.mp ho
  have p := gain_positive (j i) h v
  have n := gain_positive (j i) g v
  have eq (r : ℝ) : gain (j i) (r • eye W + O) =
      r • gain (j i) (eye W) + gain (j i) O := by
    funext x y
    simp only [gain,Pi.add_apply,Pi.smul_apply,smul_add]
    split
    · rw [smul_comm]
    · simp
  have en (r : ℝ) : gain (j i) (r • eye W - O) =
      r • gain (j i) (eye W) - gain (j i) O := by
    funext x y
    simp only [gain,Pi.sub_apply,Pi.smul_apply,smul_sub]
    split
    · rw [smul_comm]
    · simp
  rw [eq,form_add,form_smul] at p
  rw [en,form_sub,form_smul] at n
  exact abs_le.mpr ⟨by linarith only [p],by linarith only [n]⟩

omit [Fintype I] in
theorem gain_floor (i : I) {a : ℝ} (ha : ∀ x, a ≤ (j i).rate x) (v : W → ℂ) :
    a * mass v ≤ Davies.form (gain (j i) (eye W)) v := by
  have e : gain (j i) (eye W) - a • eye W =
      sandwich (fun x => √((j i).rate x-a)) (eye W) := by
    funext x y
    by_cases h : x = y
    · subst y
      simp [gain_eye,eye,sandwich,Complex.real_smul,Real.mul_self_sqrt (sub_nonneg.mpr (ha x))]
    · simp [gain_eye,eye,h,sandwich]
  have h := Pos.sandwiched (O := eye W) (fun w => by rw [form_eye]; exact mass_nn w)
    (fun x => √((j i).rate x-a)) v
  rw [← e,form_sub,form_smul,form_eye] at h
  exact sub_nonneg.mp h

theorem quiet_bound {ε : ℝ} (he : 0 < ε) {O : Mat W} {c : ℝ} (ho : Bound O c) (v : W → ℂ) :
    |Davies.form (quiet j ε O) v| ≤ c * Davies.form (quiet j ε (eye W)) v := by
  rw [quiet,quiet,form_smul,form_smul,form_sandwich,form_sandwich,form_eye,abs_mul,
    abs_of_pos (inv_pos.mpr he),mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (ho _) (inv_nonneg.mpr he.le)

def budgetSq : ℝ := ∑ x, (halfLoss j x)^2

theorem step_unit {ε : ℝ} (he : 0 < ε) (v : W → ℂ) :
    Davies.form (step j ε (eye W)) v ≤ (ε⁻¹ + ε * budgetSq j) * mass v := by
  change Davies.form (ε⁻¹ • eye W +
    (gen j univ (eye W) + ε • sandwich (halfLoss j) (eye W))) v ≤ _
  rw [normal,zero_add,form_add,form_smul,form_smul,form_eye,form_sandwich,form_eye,
    add_mul,mul_assoc ε]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ he.le
  rw [mass,mass,mul_sum]
  apply sum_le_sum
  intro x _
  have h : (halfLoss j x)^2 ≤ budgetSq j :=
    single_le_sum (f := fun y => (halfLoss j y)^2) (fun y _ => sq_nonneg _) (mem_univ x)
  simp only [Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  simpa only [sq] using mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg (v x))

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## Direct induction for the powers of a positive step -/
variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq I] (j : I → Jump W)

theorem charge (s : Finset I) (g : I → ℝ) :
    ∑ k, ((s.erase k).card:ℝ) * g k = s.card * (∑ k, g k) - ∑ k ∈ s, g k := by
  have e (k : I) : ((s.erase k).card:ℝ) * g k =
      s.card * g k - (if k ∈ s then g k else 0) := by
    by_cases h : k ∈ s
    · have he : ((s.erase k).card:ℝ) + 1 = s.card := by
        exact_mod_cast card_erase_add_one h
      rw [ite_eq_left h,← he]
      ring
    · simp [h]
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum]
  simp

def expandStep (ε : ℝ) (F : Finset I → Mat W) (s : Finset I) : Mat W :=
  quiet j ε (F s) + ∑ k, gain (j k) (F (s.erase k))

theorem account (s : Finset I) {ε a : ℝ} (he : 0 < ε)
    (ha : ∀ i ∈ s, ∀ x, a ≤ (j i).rate x) (v : W → ℂ) :
    s.card * Davies.form (quiet j ε (eye W)) v +
      (∑ k, ((s.erase k).card:ℝ) * Davies.form (gain (j k) (eye W)) v) ≤
    (s.card:ℝ) * (ε⁻¹ + ε * budgetSq j - a) * mass v := by
  have m := step_unit j he v
  rw [step_eq j _ he,form_add,form_sum] at m
  have n := sum_le_sum (s := s) (fun i hi => gain_floor j i (ha i hi) v)
  rw [sum_const,nsmul_eq_mul] at n
  rw [charge s (fun k => Davies.form (gain (j k) (eye W)) v)]
  linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg s.card),n]

theorem expand_bound {ε a c : ℝ} (he : 0 < ε) (hc : 0 ≤ c)
    {F : Finset I → Mat W} {s : Finset I}
    (ha : ∀ i ∈ s, ∀ x, a ≤ (j i).rate x)
    (hf : ∀ u ⊆ s, Bound (F u) (c * u.card)) :
    Bound (expandStep j ε F s) (c*(ε⁻¹ + ε * budgetSq j - a)*s.card) := by
  intro v
  rw [expandStep,form_add,form_sum]
  apply (abs_add_le _ _).trans
  apply (add_le_add (quiet_bound j he (hf s (Subset.refl s)) v)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ =>
      gain_bound j k (hf (s.erase k) (erase_subset k s)) v)))).trans
  simp only [mul_assoc c,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (account j s he ha v) hc]

def descend (ε : ℝ) (F : Finset I → Mat W) : ℕ → Finset I → Mat W
  | 0 => F
  | n+1 => expandStep j ε (descend ε F n)

theorem powers_bound {ε a c : ℝ} (he : 0 < ε) (hc : 0 ≤ c)
    (hr : 0 ≤ ε⁻¹ + ε * budgetSq j - a)
    (F : Finset I → Mat W) (hf : ∀ u, Bound (F u) (c * u.card))
    (s : Finset I) (ha : ∀ i ∈ s, ∀ x, a ≤ (j i).rate x) (n : ℕ) :
    Bound (descend j ε F n s) (c*(ε⁻¹ + ε * budgetSq j - a)^n * s.card) := by
  induction n generalizing s with
  | zero => simpa [descend] using hf s
  | succ n ih =>
    rw [descend,pow_succ,← mul_assoc c]
    apply expand_bound j he (mul_nonneg hc (pow_nonneg hr n)) ha
    exact fun u hu => ih u fun i hi => ha i (hu hi)

theorem powers_agree {ε : ℝ} (he : 0 < ε) (R : Finset I → W → W → Prop)
    (next : ∀ s i x y, R s x y → (j i).label x = (j i).label y →
      R (s.erase i) ((j i).move x) ((j i).move y))
    (O : Mat W) (F : Finset I → Mat W)
    (base : ∀ s x y, R s x y → F s x y = O x y) (n : ℕ)
    (s : Finset I) (x y : W) (h : R s x y) :
    descend j ε F n s x y = ((step j ε)^n) O x y := by
  induction n generalizing s x y with
  | zero => rw [pow_zero]; exact base s x y h
  | succ n ih =>
    rw [pow_succ']
    change _ = step j ε (((step j ε)^n) O) x y
    rw [step_eq j _ he,descend,expandStep]
    simp only [Pi.add_apply,Finset.sum_apply,quiet,Pi.smul_apply,sandwich,ih s x y h]
    congr 1
    apply sum_congr rfl
    intro k _
    unfold gain
    split
    · next e => rw [ih _ _ _ (next s k x y h e)]
    · rfl

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## Sum the power bounds, cancel the scalar shift and remove the perturbation -/
variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq I] (j : I → Jump W)

theorem sum_powers (P : Op W) (O : Mat W) {t r b : ℝ} (ht : 0 ≤ t)
    (h : ∀ n : ℕ, Bound ((P^n) O) (b*r^n)) :
    Bound (evolve P t O) (b*exp (t*r)) := by
  intro v
  have x := (power_series (t • P) O).map (readForm v) (readForm v).continuous
  have y := ((NormedSpace.expSeries_div_hasSum_exp (t*r)).mul_left b).mul_right (mass v)
  rw [← Real.exp_eq_exp_ℝ] at y
  have le (n : ℕ) :
      |readForm v ((n.factorial:ℝ)⁻¹ • (((t • P)^n) O))| ≤
        (b*((t*r)^n/(n.factorial:ℝ))) * mass v := by
    have eq (k : ℕ) : ((t • P)^k) O = (t^k) • ((P^k) O) := by
      induction k with
      | zero => rw [pow_zero,pow_zero,pow_zero,one_smul]
      | succ k ih =>
        rw [pow_succ',pow_succ',pow_succ']
        change t • P (((t • P)^k) O) = (t*t^k) • P ((P^k) O)
        rw [ih,map_smul,smul_smul]
    rw [eq]
    change |Davies.form ((n.factorial:ℝ)⁻¹ • (t^n • ((P^n) O))) v| ≤ _
    rw [form_smul,form_smul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht n),
        abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h n v) (pow_nonneg ht n)) (by positivity :
        0 ≤ (n.factorial:ℝ)⁻¹)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  rw [abs_le]
  exact ⟨neg_le.mp (hasSum_le (fun n => neg_le.mp (abs_le.mp (le n)).1) x.neg y),
         hasSum_le (fun n => (abs_le.mp (le n)).2) x y⟩

omit [DecidableEq I] in
theorem unshift {a c ε t : ℝ} (ht : 0 ≤ t)
    (O : Mat W)
    (h : ∀ n : ℕ, Bound (((step j ε)^n) O) (c*(ε⁻¹+ε*budgetSq j-a)^n)) :
    Bound (evolve (gen j univ + ε • sandOp (halfLoss j)) t O)
      (c*exp (t*(ε*budgetSq j-a))) := by
  have hu := sum_powers _ _ ht h
  rw [step,shifted] at hu
  intro v
  have hv := hu v
  rw [form_smul,abs_mul,abs_of_pos (exp_pos _),
    show t*(ε⁻¹+ε*budgetSq j-a) = t*ε⁻¹ + t*(ε*budgetSq j-a) by ring,exp_add] at hv
  apply (mul_le_mul_iff_right₀ (exp_pos (t*ε⁻¹))).mp
  exact hv.trans_eq (by ring)

theorem unmarked_decay (K : Finset I) {a c t : ℝ} (h1 : a ≤ 1) (hc : 0 ≤ c)
    (ha : ∀ i ∈ K, ∀ x, a ≤ (j i).rate x) (ht : 0 ≤ t)
    (R : Finset I → W → W → Prop) (start : ∀ x y, R K x y)
    (next : ∀ s i x y, R s x y → (j i).label x = (j i).label y →
      R (s.erase i) ((j i).move x) ((j i).move y))
    (O : Mat W) (F : Finset I → Mat W)
    (base : ∀ s x y, R s x y → F s x y = O x y)
    (hf : ∀ s, Bound (F s) (c*s.card)) :
    Bound (evolve (gen j univ) t O) (c*K.card*exp (-a*t)) := by
  let B := sandOp (halfLoss j)
  have aux (ε : ℝ) (he : 0 < ε) (hl : ε ≤ 1) :
      Bound (evolve (gen j univ + ε • B) t O) (c*K.card*exp (t*(ε*budgetSq j-a))) := by
    apply unshift j ht
    intro n
    have h : 0 ≤ ε⁻¹+ε*budgetSq j-a := by
      have hn : 0 ≤ budgetSq j := sum_nonneg fun x _ => sq_nonneg _
      linarith only [(one_le_inv₀ he).mpr hl,mul_nonneg he.le hn,h1]
    have eq : descend j ε F n K = ((step j ε)^n) O :=
      funext fun x => funext fun y => powers_agree j he R next O F base n K x y (start x y)
    rw [← eq,mul_right_comm c]
    exact powers_bound j he hc h F hf K ha n
  intro v
  have l : Continuous (fun ε : ℝ => |Davies.form (evolve (gen j univ + ε • B) t O) v|) :=
    ((readForm v).continuous.comp ((exp_perturb (gen j univ) B t).clm_apply
      (continuous_const (y := O)))).abs
  have r : Continuous (fun ε : ℝ => c*K.card*exp (t*(ε*budgetSq j-a))*mass v) := by fun_prop
  have lim := le_of_tendsto_of_tendsto
    (l.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    (r.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    (by filter_upwards [self_mem_nhdsWithin,
          (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with ε he hl using aux ε he hl.le v)
  have hz : (0:ℝ) • B = 0 := by ext O x y; change (0:ℝ) • B O x y = 0; simp
  simpa only [hz,add_zero,zero_mul,zero_sub,mul_comm t (-a)] using lim

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## Equality on the unused labels completes the sector test. -/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)
variable (code : A → State B → Fin 5)
variable (spec : ∀ i τ υ, code i τ = code i υ ↔ p.field i τ = p.field i υ)

def localLabel (k : Mark A B) (x : Config A B) : Label :=
  match k with
  | .inl i => (x.1 i,code i x.2)
  | .inr _ => (false,0)

def needed (A B : Type) [Fintype A] [DecidableEq A] : Finset (Mark A B) :=
  univ.image Sum.inl

/-- Only the sites outside s have been used. Their spins must agree.
A field constraint is valid only conditional on equality of the active configurations. -/
def compatible (s : Finset (Mark A B)) (x y : Config A B) : Prop :=
  (∀ i, Sum.inl i ∉ s → x.1 i = y.1 i) ∧
  (x.1 = y.1 → ∀ i, Sum.inl i ∉ s → p.field i x.2 = p.field i y.2)

omit [Fintype B] in
theorem erase_compatible (s : Finset (Mark A B)) (k : Mark A B)
    (x y : Config A B) (h : compatible p s x y)
    (he : (jumps p k).label x = (jumps p k).label y) :
    compatible p (s.erase k) ((jumps p k).move x) ((jumps p k).move y) := by
  constructor
  · intro i hi
    apply (moves_spin p k i x y).mpr
    by_cases g : Sum.inl i = k
    · subst k; exact congrArg Prod.fst he
    · exact h.1 i (fun hm => hi (mem_erase.mpr ⟨g,hm⟩))
  · intro hx i hi
    have e := (moves_equal p k x y).mp hx
    rw [moves_boundary,moves_boundary]
    by_cases g : Sum.inl i = k
    · subst k
      have hf : p.freq i (x.1,x.2) = p.freq i (y.1,y.2) := congrArg Prod.snd he
      rw [e] at hf
      exact (p.same i y.1 _ _).mp hf
    · exact h.2 e i (fun hm => hi (mem_erase.mpr ⟨g,hm⟩))

include spec in
omit [Fintype B] in
theorem complete_iff (hk : p.κ = 0) (s : Finset (Mark A B))
    (x y : Config A B) (hr : compatible p s x y) :
    (∀ k ∈ s, localLabel code k x = localLabel code k y) ↔
      sector p x = sector p y := by
  simp only [sector_iff,memory_iff,hk,true_or,and_true]
  constructor
  · intro h
    have e (i : A) (hi : Sum.inl i ∈ s) :
        x.1 i = y.1 i ∧ code i x.2 = code i y.2 := Prod.mk.inj (h (.inl i) hi)
    have hx : x.1 = y.1 := by
      funext i
      by_cases hi : Sum.inl i ∈ s
      · exact (e i hi).1
      · exact hr.1 i hi
    refine ⟨hx,fun i => ?_⟩
    by_cases hi : Sum.inl i ∈ s
    · exact (spec i _ _).mp (e i hi).2
    · exact hr.2 hx i hi
  · rintro ⟨hx,hf⟩ (i|k) _
    · simp only [localLabel,hx,(spec i _ _).mpr (hf i)]
    · rfl

include spec in
theorem coherence_nine_fifths (hk : p.κ = 0) {t : ℝ} (ht : 0 ≤ t)
    {O : Mat (Config A B)} (ho : Bound O 1) :
    Bound (T p t O - T p t (survive p O)) (9/5*Fintype.card A*exp (-(1/D)*t)) := by
  let K := needed A B
  have hc : K.card = Fintype.card A := by
    rw [show K = univ.image (Sum.inl : A → Mark A B) from rfl,
        card_image_of_injective _ Sum.inl_injective,card_univ]
  have h1 : 1/D ≤ 1 := by simpa only [one_div] using inv_le_one_of_one_le₀ p.hd
  have ha (k : Mark A B) (h : k ∈ K) (x : Config A B) : 1/D ≤ (jumps p k).rate x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact p.floor i x
  have start : ∀ x y, compatible p K x y := by
    have hh (i : A) : Sum.inl i ∈ K := mem_image_of_mem _ (mem_univ i)
    simp [compatible,hh]
  rw [← map_sub,← hc]
  refine unmarked_decay (jumps p) K h1 (by norm_num : (0:ℝ) ≤ 9/5)
    ha ht (compatible p) start (erase_compatible p) (O - survive p O)
    (fun s => O - keep (localLabel code) s O) ?_ (fun s => keep_cost _ _ ho)
  intro s x y hr
  simp only [Pi.sub_apply,keep_entry,complete_iff p code spec hk s x y hr,survive,pinch,blocks]

include spec in
theorem comparison_abstract (hk : p.κ = 0) {t : ℝ} (ht : 0 ≤ t) :
    2*Davies.classical p t ≤ distance p t ∧
    distance p t ≤ 9/5*Fintype.card A*exp (-(1/D)*t) + 2*Davies.classical p t := by
  have ub (ρ : Density (Config A B)) : atState p t ρ ≤
      9/5*Fintype.card A*exp (-(1/D)*t) + 2*Davies.classical p t := by
    apply trace_le
    intro O ho
    have h := (coherence_nine_fifths p code spec hk ht ho).plus (classical_remainder p O ho t)
    rw [surviving_evolution p O ht,sub_add_sub_cancel] at h
    simpa only [Pi.sub_apply,schrodinger,Xi,map_sub] using ρ.test h
  have hu : ∀ z ∈ Set.range (atState p t),
      z ≤ 9/5*Fintype.card A*exp (-(1/D)*t) + 2*Davies.classical p t := by
    rintro _ ⟨ρ,rfl⟩; exact ub ρ
  constructor
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply sup'_le
    intro τ _
    apply sup'_le
    intro x _
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,← twice_tv p ht]
    exact le_csSup ⟨_,hu⟩ (Set.mem_range_self _)
  · exact csSup_le ⟨_,pureAt (⊤,⊤),rfl⟩ hu

/-- Supremum over all trace-one positive matrices, with the full trace norm. -/
def spectralSup (t : ℝ) (ht : 0 ≤ t) :=
  sSup (Set.range (fun R : DensityMatrix (Config A B) =>
    ∑ i, |((Tmatrix p t ht R).property.1.isHermitian.sub
      (Ximatrix p R).property.1.isHermitian).eigenvalues i|))

/-! ## The concrete two-dimensional Ising graph ball -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

def fieldCode (i : Site o r) (τ : State (Boundary o r)) : Fin 5 :=
  ⟨((near i.val).filter fun j => freeze τ j = true).card,
    lt_of_le_of_lt (card_filter_le _ _) (Nat.lt_succ_of_le (near_size i.val))⟩

omit [NeZero L] in
theorem code_value (i : Site o r) (τ : State (Boundary o r)) :
    boundarySum i τ = 2 * ((fieldCode o r i τ).val:ℝ) - (near i.val).card := by
  have h (j : Torus L) : physical (freeze τ j) =
      (if freeze τ j = true then (2:ℝ) else 0) - 1 := by
    cases hj : freeze τ j <;> norm_num [physical]
  simp only [boundarySum,nbrSum,h,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,fieldCode]
  ring

omit [NeZero L] in
theorem code_spec (i : Site o r) (τ υ : State (Boundary o r)) :
    fieldCode o r i τ = fieldCode o r i υ ↔ boundarySum i τ = boundarySum i υ := by
  rw [code_value,code_value,Fin.ext_iff]
  constructor
  · intro h; rw [h]
  · intro h
    have e : ((fieldCode o r i τ).val:ℝ) = (fieldCode o r i υ).val := by linarith
    exact_mod_cast e

theorem comparison_nine_fifths {t : ℝ} (ht : 0 ≤ t) :
    let q := ballBath m hL o r 0 le_rfl
    let δ := 2 * classicalMax m hL o r t
    δ ≤ spectralSup q t ht ∧
    spectralSup q t ht ≤
      9/5*Fintype.card (Site o r)*exp (-(1/(1+exp (2*m.β*(4*m.J+|m.h|))))*t) + δ := by
  have h := comparison_abstract (ballBath m hL o r 0 le_rfl) (fieldCode o r)
    (code_spec o r) rfl ht
  rw [max_classical,matrix_supremum _ ht] at h
  exact h

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## A single resampled spin at inverse temperature zero -/

variable {A : Type} [Fintype A] [DecidableEq A] [Subsingleton A] (i : A)
variable {D : ℝ} (q : Chain A D)

include i in
omit [DecidableEq A] in
theorem sum_unique_spin {M : Type} [AddCommMonoid M] (f : A → M) : ∑ j, f j = f i :=
  sum_eq_single_of_mem i (mem_univ _) fun j _ h => (h (Subsingleton.elim j i)).elim

include i in
theorem pair_sum {M : Type} [AddCommMonoid M] (x : State A) (f : State A → M) :
    ∑ z, f z = f (setAt i true x) + f (setAt i false x) := by
  have ne : setAt i true x ≠ setAt i false x := by
    intro e
    have h := congrFun e i
    simp at h
  have he : (univ : Finset (State A)) = {setAt i true x,setAt i false x} := by
    ext y
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    have e : y = setAt i (y i) x := by
      funext j
      rw [Subsingleton.elim j i,at_same]
    cases h : y i
    · exact .inr (h ▸ e)
    · exact .inl (h ▸ e)
  rw [he,sum_insert (by simpa using ne),sum_singleton]

include i in
omit [DecidableEq A] in
theorem single_card : Fintype.card A = 1 := by
  have h := sum_unique_spin i (fun _ => (1:ℕ))
  simpa using h

variable (fair : ∀ x, q.p i x = 1/2)

include fair in
theorem single_pi (x : State A) : q.π x = 1/2 := by
  have h := q.mass
  rw [pair_sum i x] at h
  have he := fair x
  rw [q.ratio,h,div_one] at he
  cases e : x i
  · rw [at_self e] at h
    linarith
  · rw [at_self e] at he
    exact he

include fair in
theorem single_kernel (x y : State A) {t : ℝ} (ht : 0 ≤ t) :
    q.kernel t x y - q.π y = exp (-t) * ((if x = y then 1 else 0) - 1/2) := by
  have der (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun u => exp u * (q.kernel u x y - q.π y)) 0 s := by
    have h := q.backward x y hs
    have u := q.stationary hs y
    rw [pair_sum i x,single_pi i q fair,single_pi i q fair,single_pi i q fair] at u
    rw [sum_unique_spin i,Chain.bath,fair] at h
    apply ((hasDerivAt_exp s).mul (h.sub_const (q.π y))).congr_deriv
    rw [single_pi i q fair]
    linarith only [congrArg (fun z => exp s * z) u]
  have c := const_of_zero _ der ht
  rw [exp_zero,one_mul,q.initial] at c
  rw [single_pi i q fair] at c ⊢
  rw [exp_neg,← c,inv_mul_cancel_left₀ (exp_pos _).ne']

include fair in
theorem single_distance {t : ℝ} (ht : 0 ≤ t) : q.distance t = exp (-t)/2 := by
  have h (x : State A) : q.tv t x = exp (-t)/2 := by
    have a (y : State A) : |q.kernel t x y - q.π y| = exp (-t)/2 := by
      rw [single_kernel i q fair x y ht,abs_mul,abs_of_pos (exp_pos _)]
      split <;> norm_num <;> ring
    simp only [Chain.tv,a]
    rw [pair_sum i x]
    ring
  apply le_antisymm
  · exact sup'_le _ _ fun x _ => (h x).le
  · rw [← h ⊤]
    exact le_sup' _ (mem_univ _)

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## The radius-one ball has one active site and five possible neighbour sums. -/

variable {L : ℕ} {o : Torus L}

theorem unique_center (hw : 5 ≤ L) (i : Site o 1) : i.val = o := by
  obtain ⟨u,hu,h⟩ := active_surj (R := 0) hw i
  have e : u = 0 := by
    have hh := mem_diamond.mp hu
    obtain ⟨a,b⟩ := u
    simp only [l1,abs_eq_max_neg] at hh
    exact Prod.ext (show a = 0 by omega) (show b = 0 by omega)
  simpa only [e,project_zero] using h.symm

theorem one_site (hw : 5 ≤ L) (a : Torus L) : Subsingleton (Site a 1) :=
  ⟨fun i j => Subtype.ext ((unique_center hw i).trans (unique_center hw j).symm)⟩

theorem four_near (hw : 5 ≤ L) (a : Torus L) : (near a).card = 4 := by
  have hx {u : Point} (hu : u ∈ nbrs 0) : supNorm u ≤ 1 := by
    have h := mem_nbrs.mp hu
    rw [Neighbors,sub_zero] at h
    exact (sup_le_taxicab u).trans h.le
  have hi : Set.InjOn (project a) (↑(nbrs 0) : Set Point) :=
    fun _ hu _ hv h => project_inj (by omega : (2:ℤ)*1 < L) (hx hu) (hx hv) h
  rw [near,card_image_of_injOn hi]
  decide

theorem five_fields (hw : 5 ≤ L) (i : Site o 1) :
    ∃ b : Fin 5 → State (Boundary o 1), Function.Injective (fun k => boundarySum i (b k)) := by
  have hb (j : Torus L) (hj : j ∈ near i.val) : Ball o 1 j ∧ ¬ Active o 1 j := by
    refine ⟨i.property.2 j (mem_near.mp hj),fun h => ?_⟩
    have e := (unique_center hw (⟨j,h⟩ : Site o 1)).trans (unique_center hw i).symm
    exact no_loop (by omega) i.val (e ▸ hj)
  have ex (k : Fin 5) : ∃ τ, (fieldCode o 1 i τ).val = k.val := by
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq (s := near i.val) (n := k.val)
      (by rw [four_near hw]; omega)
    let τ : State (Boundary o 1) := fun b => decide (b.val ∈ s)
    have h : (near i.val).filter (fun j => freeze τ j = true) = s := by
      ext j
      rw [mem_filter]
      by_cases h : j ∈ near i.val
      · simp [h,freeze,hb j h,τ]
      · exact iff_of_false (fun g => h g.1) (fun g => h (hs g))
    exact ⟨τ,congrArg Finset.card h |>.trans he⟩
  choose b h using ex
  refine ⟨b,fun x y he => ?_⟩
  have eq := (code_spec o 1 i _ _).mpr he
  exact Fin.ext ((h x).symm.trans ((congrArg Fin.val eq).trans (h y)))

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## A trace-norm witness. Use the reflection in the uniform vector on ten states. -/

variable {W : Type} [Fintype W] (s : Finset W)

def packet (x : W) : ℂ := if x ∈ s then 1 else 0
def reflection : Mat W := (1/5:ℝ) • rankOne (packet s) - eye W

theorem packet_mass : mass (packet s) = s.card := by
  simp [mass,packet,apply_ite Complex.normSq]

theorem packet_form (O : Mat W) :
    Davies.form O (packet s) = ∑ x ∈ s, ∑ y ∈ s, (O x y).re := by
  have e (t : W → ℝ) : (∑ x, if x ∈ s then t x else 0) = ∑ x ∈ s, t x := by
    simp
  rw [Davies.form,← e (fun x => ∑ y ∈ s, (O x y).re)]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx,← e (fun y => (O x y).re)]
    exact sum_congr rfl fun y _ => by by_cases hy : y ∈ s <;> simp [packet,hx,hy]
  · simp [packet,hx]

theorem rank_form (v : W → ℂ) :
    Davies.form (rankOne (packet s)) v =
    ∑ x ∈ s, ∑ y ∈ s, (conj (v x) * v y).re := by
  have e (t : W → ℝ) : (∑ x, if x ∈ s then t x else 0) = ∑ x ∈ s, t x := by
    simp
  rw [Davies.form,← e (fun x => ∑ y ∈ s, (conj (v x) * v y).re)]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx,← e (fun y => (conj (v x) * v y).re)]
    exact sum_congr rfl fun y _ => by by_cases hy : y ∈ s <;> simp [rankOne,packet,hx,hy]
  · simp [rankOne,packet,hx]

theorem reflection_bound (hs : s.card = 10) : Bound (reflection s) 1 := by
  intro v
  have hi (x y : W) :
      (conj (v x) * v y).re ≤ Complex.normSq (v x)/2 + Complex.normSq (v y)/2 := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    nlinarith [sq_nonneg ((v x).re - (v y).re),sq_nonneg ((v x).im - (v y).im)]
  have hh : ∑ x ∈ s, Complex.normSq (v x) ≤ mass v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => Complex.normSq_nonneg _
  have up : Davies.form (rankOne (packet s)) v ≤ 10 * mass v := by
    rw [rank_form]
    apply (sum_le_sum (s := s) fun x _ => sum_le_sum (s := s) fun y _ => hi x y).trans
    simp only [sum_add_distrib,sum_const,hs,nsmul_eq_mul,← sum_div,← mul_sum]
    push_cast
    linarith only [hh]
  have lo := rank_positive (packet s) v
  rw [reflection,form_sub,form_smul,form_eye,abs_le]
  constructor <;> linarith only [lo,up]

def packetState (hs : s.card = 10) : Density W where
  read := (1/10:ℝ) • (readForm (packet s)).toLinearMap
  pos _ h := mul_nonneg (by norm_num : 0 ≤ (1/10:ℝ)) (h (packet s))
  unit := by
    change (1/10:ℝ) * Davies.form (eye W) (packet s) = _
    rw [form_eye,packet_mass,hs]
    norm_num

theorem packet_value (hs : s.card = 10) {U : Type} (l : W → U) (hinj : Set.InjOn l s) :
    (packetState s hs).read (reflection s - pinch l (reflection s)) = 9/5 := by
  change (1/10:ℝ) * Davies.form _ (packet s) = _
  have a : Davies.form (rankOne (packet s)) (packet s) = 100 := by
    rw [packet_form]
    have h (x : W) (hx : x ∈ s) :
        (∑ y ∈ s, (rankOne (packet s) x y).re) = ∑ _y ∈ s, (1:ℝ) :=
      sum_congr rfl fun y hy => by simp [rankOne,packet,hx,hy]
    rw [sum_congr rfl h]
    norm_num [hs]
  have b : Davies.form (pinch l (reflection s)) (packet s) = -8 := by
    rw [packet_form]
    have h (x : W) (hx : x ∈ s) :
        (∑ y ∈ s, (pinch l (reflection s) x y).re) = -4/5 := by
      rw [sum_eq_single_of_mem x hx]
      · norm_num [pinch,blocks,reflection,rankOne,packet,eye,hx,Complex.real_smul]
      · intro y hy hn
        have ne : l x ≠ l y := fun e => hn (hinj hx hy e).symm
        simp [pinch,blocks,ne]
    rw [sum_congr rfl h]
    norm_num [hs]
  rw [form_sub,b,reflection,form_sub,form_smul,a,form_eye,packet_mass,hs]
  norm_num

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## Exact damping of the complement of the limiting pinching -/

variable {W : Type} [Fintype W]

theorem evolve_eigen (G : Op W) (O : Mat W) (a : ℝ) (he : G O = a • O)
    {t : ℝ} (ht : 0 ≤ t) : evolve G t O = exp (t*a) • O := by
  have der (s : ℝ) (_ : 0 ≤ s) :
      HasDerivAt (fun u => exp (u*a) • O) (G (exp (s*a) • O)) s := by
    have h := (((hasDerivAt_id' s).mul_const a).exp).smul_const O
    apply h.congr_deriv
    rw [map_smul,he,smul_smul,one_mul]
  simpa using solve G _ der ht

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Subsingleton A] {D : ℝ}
variable (p : Bath A B D) (i : A)

omit [Fintype B] in
theorem label_forces_sector (hk : p.κ = 0) (x y : Config A B)
    (h : (jumpXY p i).label x = (jumpXY p i).label y) : sector p x = sector p y := by
  have e : x.1 = y.1 := by
    funext j
    rw [Subsingleton.elim j i]
    exact congrArg Prod.fst h
  have hf : p.freq i (x.1,x.2) = p.freq i (y.1,y.2) := congrArg Prod.snd h
  rw [e] at hf
  refine (sector_iff p _ _).mpr ⟨e,(memory_iff p _ _).mpr ⟨?_,.inl hk⟩⟩
  intro j
  rw [Subsingleton.elim j i]
  exact (p.same i y.1 _ _).mp hf

include i in
theorem single_decay (hk : p.κ = 0) (hb : p.β = 0)
    (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    T p t (O - survive p O) = exp (-(t/2)) • (O - survive p O) := by
  let Z := O - survive p O
  have hg (x y : Config A B) : gain (jumpXY p i) Z x y = 0 := by
    unfold gain
    split
    · next he =>
      have eq := (moves_sector p (.inl i) x y).mpr (label_forces_sector p i hk x y he)
      change sector p ((jumpXY p i).move x) = sector p ((jumpXY p i).move y) at eq
      simp [Z,survive,pinch,blocks,eq]
    · rfl
  have he : generator p Z = (-1/2:ℝ) • Z := by
    funext x y
    rw [generator_entries,Fintype.sum_sum_type,Fintype.sum_sum_type,sum_unique_spin i]
    have hz (l : Config A B → Bool) : term (jumpZ p l) Z x y = 0 :=
      z_vanish p _ _ _ _ (.inl hk)
    simp only [jumps,hz,sum_const_zero,add_zero]
    rw [term,hg]
    simp only [jumpXY,gBeta,hb,neg_zero,zero_mul,exp_zero,Pi.smul_apply,zero_sub]
    norm_num [Complex.real_smul]
  change evolve (generator p) t Z = _
  rw [evolve_eigen _ _ _ he ht,show t*(-1/2:ℝ) = -(t/2) by ring]

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## All central spins with one representative per field value -/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D) (i : A) (b : Fin 5 → State B)

def chosen (A : Type) [Fintype A] [DecidableEq A] (b : Fin 5 → State B) : Finset (Config A B) :=
  univ ×ˢ (univ.image b)

theorem chosen_uniq
    (hinj : Function.Injective (fun k => p.field i (b k))) :
    Set.InjOn (sector p) (chosen A b) := by
  rintro ⟨x,τ⟩ hτ ⟨y,υ⟩ hυ he
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_product.mp hτ).2
  obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_product.mp hυ).2
  have h := (sector_iff p _ _).mp he
  have e : j = k := hinj (((memory_iff p _ _).mp h.2).1 i)
  exact Prod.ext h.1 (congrArg b e)

theorem chosen_size [Subsingleton A]
    (hinj : Function.Injective (fun k => p.field i (b k))) :
    (chosen A b).card = 10 := by
  have hb : Function.Injective b := fun x y h => hinj (congrArg (p.field i) h)
  have ha : Fintype.card (State A) = 2 := by
    simpa using (pair_sum i ⊤ (fun _ => (1:ℕ)))
  rw [chosen,card_product,card_image_of_injective _ hb,card_univ,card_univ,ha]
  norm_num

theorem chosen_const (z x : State A) (τ υ : State B) :
    reflection (chosen A b) (z,τ) (z,υ) = reflection (chosen A b) (x,τ) (x,υ) := by
  simp [reflection,rankOne,packet,chosen,eye]

theorem chosen_remainder {t : ℝ} (ht : 0 ≤ t) :
    T p t (survive p (reflection (chosen A b))) = limitMap p (reflection (chosen A b)) := by
  rw [surviving_evolution _ _ ht]
  funext x y
  rw [cq,limitMap,liftWeights,liftWeights]
  split
  · have h (w : State A → ℝ) (hw : ∑ z, w z = 1) :
        (∑ z, w z • reflection (chosen A b) (z,x.2) (z,y.2)) =
          reflection (chosen A b) (x.1,x.2) (x.1,y.2) := by
      calc
        _ = ∑ z, w z • reflection (chosen A b) (x.1,x.2) (x.1,y.2) :=
          sum_congr rfl fun z _ => by rw [chosen_const b z x.1]
        _ = _ := by rw [← sum_smul,hw,one_smul]
    exact (h _ ((p.q x.2).stochastic ht x.1).2).trans (h _ (p.q x.2).mass).symm
  · rfl

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-! ## Lower bound by a single input state and a contraction.
Boundedness of the two suprema uses only normalized states. -/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem test_lower {t : ℝ} (ht : 0 ≤ t) (ρ : Density (Config A B))
    (O : Mat (Config A B)) (ho : Bound O 1) :
    ρ.read (T p t O - limitMap p O) ≤ distance p t := by
  have ub (σ : Density (Config A B)) (M : Mat (Config A B)) (hm : Bound M 1) :
      |(schrodinger p t σ - Xi p σ) M| ≤ 2 := by
    change |(atTime p t ht σ).read M - (limitState p σ).read M| ≤ 2
    exact (abs_sub _ _).trans ((add_le_add ((atTime p t ht σ).test hm)
      ((limitState p σ).test hm)).trans (by norm_num))
  have h : BddAbove (Set.range (atState p t)) := by
    refine ⟨2,?_⟩
    rintro _ ⟨σ,rfl⟩
    exact trace_le _ (ub σ)
  rw [map_sub]
  exact le_trans (le_abs_self _) ((test_le_trace _ (ub ρ) O ho).trans
    (le_csSup h (Set.mem_range_self ρ)))

theorem packet_lower [Subsingleton A] (i : A) (b : Fin 5 → State B)
    (hinj : Function.Injective (fun k => p.field i (b k)))
    (hk : p.κ = 0) (hb : p.β = 0) {t : ℝ} (ht : 0 ≤ t) :
    9/5 * exp (-(t/2)) ≤ distance p t := by
  let s := chosen A b
  have hs : s.card = 10 := chosen_size p i b hinj
  have h := test_lower p ht (packetState s hs) (reflection s) (reflection_bound s hs)
  have hd := single_decay p i hk hb (reflection s) ht
  rw [map_sub,chosen_remainder p b ht] at hd
  rw [hd,map_smul,smul_eq_mul,survive,packet_value _ _ _ (chosen_uniq p i b hinj),mul_comm] at h
  exact h

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)

theorem one_ball (hw : 5 ≤ L) (hb : m.β = 0) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (Site o 1) = 1 ∧
    2 * classicalMax m hL o 1 t = exp (-t) ∧
    9/5 * exp (-(t/2)) ≤ spectralSup (ballBath m hL o 1 0 le_rfl) t ht := by
  let _ : Subsingleton (Site o 1) := one_site hw o
  let i : Site o 1 := projectSite o 0 ⟨0,origin_in 0⟩
  obtain ⟨b,hb'⟩ := five_fields hw i
  refine ⟨single_card i,?_,?_⟩
  · have e (τ : State (Boundary o 1)) :
        (ising m hL o 1 (freeze τ)).distance t = exp (-t)/2 := by
      apply single_distance i _ _ ht
      intro x
      rw [heat_rule,hb]
      norm_num
    have eq : classicalMax m hL o 1 t = exp (-t)/2 := by
      apply le_antisymm
      · exact sup'_le _ _ fun τ _ => (e τ).le
      · rw [← e ⊤]
        exact le_sup' (fun τ => (ising m hL o 1 (freeze τ)).distance t) (mem_univ ⊤)
    rw [eq]
    ring
  · have h := packet_lower (ballBath m hL o 1 0 le_rfl) i b hb' rfl hb ht
    rw [matrix_supremum _ ht] at h
    exact h

end
end IsingGraphBalls.Review

namespace IsingGraphBalls.Review
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder ComplexConjugate
noncomputable section

/-- The unrestricted family in the paper. The exponential rate and the full
classical remainder are fixed. The size in the coherence term is the number
of active sites, including zero, and the norm is the full trace norm. -/
def UniformCoefficient (C : ℝ) : Prop :=
  ∀ (m : Model) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
    (t : ℝ) (ht : 0 ≤ t), spectralSup (ballBath m hL o r 0 le_rfl) t ht ≤
      C*Fintype.card (Site o r)*exp (-(1/(1+exp (2*m.β*(4*m.J+|m.h|))))*t) +
        2*classicalMax m hL o r t

theorem sharp_scalar {C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → 9/5*exp (-(t/2)) ≤ C*exp (-(t/2)) + exp (-t)) :
    9/5 ≤ C := by
  by_contra! e
  have g := (exp_decay (a := 1/2) (by norm_num)).eventually
    (gt_mem_nhds (sub_pos.mpr e))
  obtain ⟨t,ht,hs⟩ := ((eventually_ge_atTop (0:ℝ)).and g).exists
  change exp (-(1/2)*t) < 9/5-C at hs
  rw [show -(1/2:ℝ)*t = -(t/2) by ring] at hs
  have u := h t ht
  have eq : exp (-t) = exp (-(t/2)) * exp (-(t/2)) := by
    rw [← exp_add]; congr 1; ring
  rw [eq] at u
  linarith only [u,mul_lt_mul_of_pos_right hs (exp_pos (-(t/2)))]

theorem coefficient_necessary {C : ℝ} (h : UniformCoefficient C) : 9/5 ≤ C := by
  let m : Model := ⟨0,1,0,le_rfl,by norm_num⟩
  let o : Torus 5 := 0
  have hl : 3 ≤ 5 := by decide
  apply sharp_scalar
  intro t ht
  obtain ⟨hc,hd,hq⟩ := one_ball m hl o le_rfl rfl ht
  have u := hq.trans (h m 5 hl o 1 t ht)
  rw [hc,hd,show m.β = 0 from rfl] at u
  norm_num at u
  convert u using 2
  congr 2
  ring

theorem coefficient_sufficient {C : ℝ} (hc : 9/5 ≤ C) : UniformCoefficient C := by
  intro m L _ hL o r t ht
  apply (comparison_nine_fifths m hL o r ht).2.trans
  gcongr

/-- Optimality on the full family, with beta zero and radius one included. -/
theorem coefficient_iff (C : ℝ) : UniformCoefficient C ↔ 9/5 ≤ C :=
  ⟨coefficient_necessary,coefficient_sufficient⟩

theorem coefficient_two : UniformCoefficient 2 :=
  coefficient_sufficient (by norm_num)

end
end IsingGraphBalls.Review

#print axioms IsingGraphBalls.Review.pinching_cost
#print axioms IsingGraphBalls.Review.unmarked_decay
#print axioms IsingGraphBalls.Review.complete_iff
#print axioms IsingGraphBalls.Review.comparison_nine_fifths
#print axioms IsingGraphBalls.Review.one_ball
#print axioms IsingGraphBalls.Review.coefficient_necessary
#print axioms IsingGraphBalls.Review.coefficient_sufficient
#print axioms IsingGraphBalls.Review.coefficient_iff
#print axioms IsingGraphBalls.Review.coefficient_two

namespace IsingGraphBalls.Review
open Lean Gibbs Dynamics Slow Davies

/-- Elaboration-time audit only. Follow project-local references in types and proofs. -/
private partial def closure08 (env : Environment) (todo : List Name) (seen : NameSet) :
    NameSet := Id.run do
  match todo with
  | [] => return seen
  | n :: ns =>
    if seen.contains n then return closure08 env ns seen
    let some v := env.find? n | return closure08 env ns (seen.insert n)
    let deps := v.getUsedConstantsAsSet.toList.filter fun k =>
      (`IsingGraphBalls).isPrefixOf (privateToUserName k)
    return closure08 env (deps ++ ns) (seen.insert n)

set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let check := fun (root : Name) (yes no : List Name) => do
    let s := closure08 env [root] {}
    for k in yes do
      unless s.contains k do throwError "Missing dependency {k} in {root}"
    for k in no do
      if s.contains k then throwError "Unexpected dependency {k} in {root}"
  let excluded := [``no_dephasing, ``coherence_zero, ``coherence_pos, ``comparison_test,
    ``comparison, ``distance_upper, ``sector_decay, ``Davies.discard, ``killed_bound,
    ``SquareEstimate, ``FiniteSetCriterion]
  check ``coefficient_sufficient [``comparison_nine_fifths, ``unmarked_decay, ``account,
    ``powers_agree, ``pinching_cost, ``complete_iff, ``rate_floor, ``classical_remainder,
    ``matrix_supremum, ``trace_spectrum] (``coefficient_necessary :: excluded)
  check ``coefficient_necessary [``one_ball, ``packet_value, ``single_decay, ``single_distance,
    ``five_fields, ``test_lower, ``sharp_scalar, ``matrix_supremum, ``trace_spectrum]
    ([``comparison_nine_fifths, ``unmarked_decay, ``coefficient_sufficient] ++ excluded)
  logInfo "Batch 08 dependency checks passed."
end IsingGraphBalls.Review
