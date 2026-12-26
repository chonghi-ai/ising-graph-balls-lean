import IsingGraphBalls_B06

/-!
# Batch 10. A direct certificate for weighted pinching

Part I checks (B11) => (B12) from Batch 09 B on any finite complex
matrix space, including zero blocks, arbitrary multiplicities and
unnormalized inputs. The label map is not required to be onto.
The proof uses a sum of positive sandwiches.
Part II checks the rational weights and the cyclic sum.
Part III integrates the missing-gain estimate with boundary weights
for the Batch 06 bath. The geometry and the passage from individual
histories to the comparison theorem are proved in the accompanying text.
-/

set_option autoImplicit false

namespace IsingGraphBalls.WeightedPinching
open Finset Real Davies
open scoped Classical ComplexOrder Matrix
noncomputable section

variable {A W : Type} [Fintype A]

def Criterion (d : A → ℝ) : Prop :=
  ((Fintype.card A : ℝ) - 1) * (2 + ∑ j, d j) ≤ (∑ j, √(d j)) ^ 2

def coeff (u : A → ℝ) (t : ℝ) (j : A) : ℝ := 1 - t * u j

theorem scalar_certificate (d : A → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hc : Criterion d) :
    ∃ t : ℝ, (∑ j, coeff (fun i => √(d i)) t j ^ 2) + 2*t^2 ≤ 1 := by
  let S := ∑ j, √(d j)
  let B := 2 + ∑ j, d j
  have hB : 0 < B := add_pos_of_pos_of_nonneg (by norm_num)
    (sum_nonneg fun j _ => hd j)
  let t := S / B
  refine ⟨t, ?_⟩
  have he (j : A) : coeff (fun i => √(d i)) t j ^ 2 =
      1 - (2*t) * √(d j) + t^2 * d j := by
    unfold coeff
    rw [sub_sq, mul_pow, Real.sq_sqrt (hd j)]
    ring
  have eq : (∑ j, coeff (fun i => √(d i)) t j ^ 2) + 2*t^2 =
      (Fintype.card A : ℝ) - 2*t*S + t^2*B := by
    simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one, ← mul_sum]
    unfold B S
    ring
  rw [eq]
  change ((Fintype.card A : ℝ) - 1) * B ≤ S^2 at hc
  have ht : t * B = S := div_mul_cancel₀ _ hB.ne'
  rw [← ht]
  rw [← ht] at hc
  apply le_of_mul_le_mul_right _ hB
  linarith only [hc]

def shift (l : W → A) (b : A → ℝ) (j : A) (x : W) : ℝ :=
  (if l x = j then 1 else 0) - b j

theorem shift_sum (l : W → A) (b : A → ℝ) (x y : W) :
    ∑ j, shift l b j x * shift l b j y =
      (if l x = l y then 1 else 0) - b (l x) - b (l y) + ∑ j, b j ^ 2 := by
  simp only [shift, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero, one_mul,
    mul_one, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sq]
  by_cases h : l x = l y
  · simp only [h, ite_true]; ring
  · simp only [h, ite_false]; ring

theorem sandwich_identity (l : W → A) (u : A → ℝ) (t : ℝ) (O : Mat W) :
    (∑ j, sandwich (shift l (coeff u t) j) O) +
        (1/2:ℝ) • sandwich (fun x => u (l x) - 2*t) O +
        (1-((∑ j, coeff u t j ^ 2)+2*t^2)) • O =
      pinch l O + (1/2:ℝ) • sandwich (fun x => u (l x)) O - O := by
  funext x y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, sandwich,
    ← sum_smul, shift_sum, smul_smul, ← add_smul]
  rw [show pinch l O x y = ((if l x = l y then 1 else 0):ℝ) • O x y by
    simp only [pinch,blocks]; split <;> simp]
  rw [← add_smul, ← one_smul ℝ (O x y)] -- normalize the last subtraction
  simp only [smul_smul, ← sub_smul, mul_one]
  congr 1
  simp only [coeff]
  ring

variable [Fintype W]

theorem sandwich_positive (l : W → A) (d : A → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hc : Criterion d) {O : Mat W} (ho : Pos O) :
    Pos (pinch l O + (1/2:ℝ) • sandwich (fun x => √(d (l x))) O - O) := by
  obtain ⟨t,ht⟩ := scalar_certificate d hd hc
  let u : A → ℝ := fun i => √(d i)
  rw [← sandwich_identity l u t]
  exact ((Pos.total (fun j _ => ho.sandwiched _)).plus
      ((ho.sandwiched _).scale (by norm_num : (0:ℝ) ≤ 1/2))).plus
    (ho.scale (sub_nonneg.mpr ht))

def charge (l : W → A) (d : A → ℝ) : Mat W :=
  sandwich (fun x => √(d (l x))) (eye W)

theorem dual_order (l : W → A) (d : A → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hc : Criterion d) {O : Mat W} (ho : Bound O 1) :
    Pos (charge l d + (O - pinch l O)) ∧ Pos (charge l d - (O - pinch l O)) := by
  have h := bound_iff.mp ho
  simp only [one_smul] at h
  let u := fun x => √(d (l x))
  have h1 : pinch l (eye W + O) = eye W + pinch l O := by
    funext x y
    by_cases e : x = y <;> simp [pinch,blocks,eye,e]
  have h2 : pinch l (eye W - O) = eye W - pinch l O := by
    funext x y
    by_cases e : x = y <;> simp [pinch,blocks,eye,e]
    split <;> simp
  have s1 : sandwich u (eye W + O) = charge l d + sandwich u O := by
    funext x y; simp only [sandwich, Pi.add_apply, smul_add, charge, u]
  have s2 : sandwich u (eye W - O) = charge l d - sandwich u O := by
    funext x y; simp only [sandwich, Pi.sub_apply, smul_sub, charge, u]
  have p := sandwich_positive l d hd hc h.1
  have n := sandwich_positive l d hd hc h.2
  rw [h1, s1] at p
  rw [h2, s2] at n
  constructor
  · intro v
    have q := (h.1.sandwiched u) v
    have r := n v
    rw [s1,form_add] at q
    simp only [form_add,form_sub,form_smul] at r ⊢
    linarith only [q,r]
  · intro v
    have q := (h.2.sandwiched u) v
    have r := p v
    rw [s2,form_sub] at q
    simp only [form_add,form_sub,form_smul] at r ⊢
    linarith only [q,r]



/-- Matrix of the discarded entries, in a basis adapted to the blocks. -/
def discard (l : W → A) (R : Matrix W W ℂ) : Matrix W W ℂ :=
  Matrix.of (fun i j => if l i = l j then 0 else R i j)

omit [Fintype W] [Fintype A] in
theorem discard_hermitian (l : W → A) {R : Matrix W W ℂ} (hr : R.PosSemidef) :
    (discard l R).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : l i = l j
  · simp [discard,h]
  · simp [discard,h,Ne.symm h,hr.isHermitian.apply]

omit [Fintype A] in
theorem discard_pair (l : W → A) (R : Matrix W W ℂ) (O : Mat W) :
    pairing (discard l R) O = pairing R (O - pinch l O) := by
  rw [pairing_entries,pairing_entries]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : l x = l y
  · simp [discard,pinch,blocks,h]
  · simp [discard,pinch,blocks,h,Ne.symm h]

omit [Fintype A] in
theorem charge_pair (l : W → A) (d : A → ℝ) (hd : ∀ j, 0 ≤ d j) (R : Matrix W W ℂ) :
    pairing R (charge l d) = ∑ i, d (l i) * (R i i).re := by
  rw [pairing_entries]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp [charge,sandwich,eye,Real.mul_self_sqrt (hd _),Complex.real_smul,mul_comm]
  · intro j _ hj
    simp [charge,sandwich,eye,Ne.symm hj]
  · simp

variable [DecidableEq W]

/-- Weighted trace-norm bound for positive inputs. No trace normalization required. -/
theorem weighted_pinching (l : W → A) (d : A → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hc : Criterion d) {R : Matrix W W ℂ} (hr : R.PosSemidef) :
    (∑ i, |(discard_hermitian l hr).eigenvalues i|) ≤ ∑ i, d (l i) * (R i i).re := by
  rw [← trace_spectrum, ← charge_pair l d hd]
  apply trace_le
  intro O ho
  rw [discard_pair]
  have p := dual_order l d hd hc ho
  have h := pairing_pos hr p.1
  have k := pairing_pos hr p.2
  simp only [pairing_entries,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,Complex.add_re,
    Complex.sub_re,sum_add_distrib,sum_sub_distrib] at h k ⊢
  rw [abs_le]
  constructor <;> linarith only [h,k]


/-! ## Finite tests for the four arms -/

def four (u v : ℝ) : Fin 4 → ℝ := ![u,u,v,v]
def three (u v : ℝ) : Fin 3 → ℝ := ![u,u,v]

theorem root_test {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (h : a^2 ≤ 16*u*v) : a ≤ 4 * √u * √v := by
  apply (mul_self_le_mul_self_iff ha (by positivity : 0 ≤ 4 * √u * √v)).mpr
  rw [← sq, ← sq, mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith only [h]

theorem four_ok {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (3+u+v)^2 ≤ 16*u*v) : Criterion (four u v) := by
  have hr := root_test hu hv (by positivity) h
  simp [Criterion,four,Fin.sum_univ_four]
  nlinarith only [hr,Real.sq_sqrt hu,Real.sq_sqrt hv]

theorem three_ok {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (4+v)^2 ≤ 16*u*v) : Criterion (three u v) := by
  have hr := root_test hu hv (by positivity) h
  simp [Criterion,three,Fin.sum_univ_three]
  nlinarith only [hr,Real.sq_sqrt hu,Real.sq_sqrt hv]

theorem binary_ok : Criterion (fun _ : Fin 2 => 1) := by
  norm_num [Criterion,Fin.sum_univ_two]

/-- Each bit tells whether the corresponding arm has absolute field three.
The order is the arm itself, the next arm, the opposite and the previous arm.
The parameter t is zero for the review table. -/
def weight (t : ℝ) (a b c d : Bool) : ℝ :=
  if b && d then 1 else
  (if b || d then
      if c then (if a then 7/4 else 6/5) else (if a then 31/20 else 5/4)
   else
      if c then (if a then 7/4 else 4/3) else (if a then 5/3 else 11/8)) - t

def totalWeight (t : ℝ) (a b c d : Bool) : ℝ :=
  1 + weight t a b c d + weight t b c d a + weight t c d a b + weight t d a b c

def armCriterion (t : ℝ) (b c d : Bool) : Prop :=
  let u := weight t false b c d
  let v := weight t true b c d
  if b && d then Criterion ![u,v] else
  if b || d then Criterion (three u v) else Criterion (four u v)

theorem table_check (t : ℝ) (ht : t = 0 ∨ t = 1/200) (b c d : Bool) :
    armCriterion t b c d := by
  have h0 : Criterion (four (11/8-t) (5/3-t)) := by
    rcases ht with rfl | rfl <;> apply four_ok <;> norm_num
  have h1 : Criterion (four (4/3-t) (7/4-t)) := by
    rcases ht with rfl | rfl <;> apply four_ok <;> norm_num
  have h2 : Criterion (three (5/4-t) (31/20-t)) := by
    rcases ht with rfl | rfl <;> apply three_ok <;> norm_num
  have h3 : Criterion (three (6/5-t) (7/4-t)) := by
    rcases ht with rfl | rfl <;> apply three_ok <;> norm_num
  have h4 : Criterion ![(1:ℝ),1] := by norm_num [Criterion,Fin.sum_univ_two]
  cases b <;> cases c <;> cases d <;> simp [armCriterion,weight,h0,h1,h2,h3,h4]

theorem cycle_check (a b c d : Bool) :
    1 ≤ weight 0 a b c d ∧ totalWeight 0 a b c d ≤ 5 * (13/10) ∧
    1 ≤ weight (1/200) a b c d ∧ totalWeight (1/200) a b c d ≤ 5 * (649/500) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [totalWeight,weight]

#print axioms weighted_pinching
#print axioms table_check
#print axioms cycle_check


/-! ## Weighted missing-gain estimate, with all losses retained -/

section Frozen

variable {Y K : Type} [Fintype Y] [Fintype K]

def scaleMap (u : Y → ℝ) : Op Y := LinearMap.toContinuousLinearMap {
  toFun := sandwich u
  map_add' := by intro O P; funext x y; simp only [sandwich,Pi.add_apply,smul_add]
  map_smul' := by
    intro a O
    funext x y
    change (u x * u y) • (a • O x y) = a • ((u x * u y) • O x y)
    exact smul_comm _ _ _ }

theorem commute_frozen (j : K → Jump Y) (s : Finset K) (u : Y → ℝ)
    (hu : ∀ i x, u ((j i).move x) = u x) (t : ℝ) (O : Mat Y) :
    evolve (gen j s) t (sandwich u O) = sandwich u (evolve (gen j s) t O) := by
  let M := scaleMap u
  have h (P : Mat Y) : gen j s (M P) = M (gen j s P) := by
    change gen j s (sandwich u P) = sandwich u (gen j s P)
    funext x y
    simp only [gen_entry,sandwich,smul_sub,smul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      unfold gain
      split
      · simp only [sandwich,hu]
        exact smul_comm _ _ _
      · rw [smul_zero]
    · exact smul_comm _ _ _
  have hp (n : ℕ) : ((t • gen j s)^n) (M O) = M (((t • gen j s)^n) O) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      change t • gen j s (((t • gen j s)^n) (M O)) = M (t • gen j s (((t • gen j s)^n) O))
      rw [ih,h,map_smul]
  change evolve (gen j s) t (M O) = M (evolve (gen j s) t O)
  apply (power_series (t • gen j s) (M O)).unique
  apply ((power_series (t • gen j s) O).map M M.continuous).congr_fun
  intro n
  simp only [Function.comp_apply,map_smul,hp]

theorem weighted_killed (j : K → Jump Y) (i : K) (u : Y → ℝ)
    (hu : ∀ k x, u ((j k).move x) = u x) (ρ : Density Y)
    {a t : ℝ} (ha : ∀ x, a ≤ (j i).rate x) (ht : 0 ≤ t) :
    ρ.read (evolve (gen j (univ.erase i)) t (sandwich u (eye Y))) ≤
      exp (-a*t) * ρ.read (sandwich u (eye Y)) := by
  have he : Bound (eye Y) 1 := by
    intro v
    rw [form_eye,abs_of_nonneg (mass_nn v),one_mul]
  have hz := ((bound_iff.mp (killed_bound j i ha ht he)).2).sandwiched u
  let P := evolve (gen j (univ.erase i)) t (eye Y)
  have h : sandwich u (exp (-a*t) • eye Y - P) =
      exp (-a*t) • sandwich u (eye Y) - sandwich u P :=
    (map_sub (scaleMap u) _ _).trans (by rw [map_smul]; rfl)
  rw [h] at hz
  have hb := ρ.pos _ hz
  rw [map_sub,map_smul,smul_eq_mul] at hb
  rw [commute_frozen j _ u hu]
  exact sub_nonneg.mp hb

variable {B : Type} {Index : Type} [Fintype Index]

/-- Accumulate the diagonal charges before taking the supremum over states. -/
theorem charge_sum (l : Y → B) (d : Index → B → ℝ) (hd : ∀ i τ, 0 ≤ d i τ)
    (ρ : Density Y) {b : ℝ} (hb : ∀ τ, (∑ i, d i τ) ≤ b) :
    ∑ i, ρ.read (charge l (d i)) ≤ b := by
  let u := fun x : Y => √(b - ∑ i, d i (l x))
  have e : b • eye Y - ∑ i, charge l (d i) = sandwich u (eye Y) := by
    funext x y
    by_cases he : x = y
    · subst y
      simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,charge,sandwich,u,
        Real.mul_self_sqrt (sub_nonneg.mpr (hb _)),Real.mul_self_sqrt (hd _ _),
        sub_smul,sum_smul]
    · simp [charge,sandwich,eye,he]
  have h : Pos (b • eye Y - ∑ i, charge l (d i)) := by
    rw [e]
    exact Pos.sandwiched (fun v => by rw [form_eye]; exact mass_nn v) _
  have hh := ρ.pos _ h
  rw [map_sub,map_smul,smul_eq_mul,ρ.unit,mul_one,map_sum] at hh
  exact sub_nonneg.mp hh

/-- Each weight may depend on the entire conserved label. -/
theorem frozen_sum (j : K → Jump Y) (choose : Index → K) (l : Y → B)
    (hl : ∀ k x, l ((j k).move x) = l x)
    (d : Index → B → ℝ) (hd : ∀ i τ, 0 ≤ d i τ) (ρ : Density Y)
    {a t b : ℝ} (ha : ∀ i x, a ≤ (j (choose i)).rate x) (ht : 0 ≤ t)
    (hb : ∀ τ, (∑ i, d i τ) ≤ b) :
    (∑ i, ρ.read (evolve (gen j (univ.erase (choose i))) t (charge l (d i)))) ≤
      exp (-a*t) * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_sum l d hd ρ hb) (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact weighted_killed j (choose i) (fun x => √(d i (l x)))
    (fun k x => by rw [hl]) ρ (ha i) ht

end Frozen

#print axioms frozen_sum


section Application
open Dynamics
variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {D : ℝ}

def exceptGain {K : Type} [Fintype K] (k : K) : Finset K := univ.erase k

/-- Integrated weighted cost for the XY jumps of a Batch 06 bath.
The deletion applies only to gains. All loss terms remain in gen. -/
theorem bath_sum (p : Bath X Z D) (d : X → State Z → ℝ) (hd : ∀ i τ, 0 ≤ d i τ)
    (ρ : Density (Config X Z)) {t B : ℝ} (ht : 0 ≤ t) (hB : ∀ τ, (∑ i, d i τ) ≤ B) :
    (∑ i : X, ρ.read (evolve (gen (jumps p) (exceptGain (Sum.inl i))) t
      (charge Prod.snd (d i)))) ≤ exp (-(1/D)*t) * B :=
  frozen_sum (jumps p) Sum.inl Prod.snd (moves_boundary p) d hd ρ
    (a := 1/D) (fun i x => p.floor i x) ht hB

end Application

/-- Scalar count for a proper ball of radius at least three. -/
theorem outer_count (s p k : ℝ) (hs : 2 ≤ s) (hp : 5*s/2 ≤ p) (hk : k ≤ 4*s) :
    (p+k)+(k+2)/3 ≤ 49/39*(p+k) := by
  linarith only [hs,hp,hk]

#print axioms bath_sum
#print axioms outer_count


end
end IsingGraphBalls.WeightedPinching
