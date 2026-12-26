import IsingGraphBalls_B26

/-!
# Batch 27. The fixed positive inverse temperature limit

Rapid mixing on graph balls of the two-dimensional Ising torus, v6,
last paragraph of Appendix B. Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* minimum_iff and surviving_pair classify the slow labels at β > 0.
  The exponent delta is positive and depends only on the fixed model.
* entry_error and entry_uniform control the normalized complex matrix
  entries. The only possible surviving ordered pairs are (up,down) and
  (down,up) at zero field.
* form_maximum, trace_error and trace_uniform give the limiting full
  trace norm for each pure input. The error bound is uniform in the input.
  balanced_value and profile_maximum optimize the limiting expression.
* supremum_error uses the convex reduction to transfer the uniform bound
  to all density matrices. F_error includes the classical correction.
* fixed_positive proves both limits of the original LayerBound.F,
  including periods three and four. varying_balls also allows the periods
  and centres to vary while the model is eventually fixed.
-/

set_option autoImplicit false
namespace IsingGraphBalls.FixedField
open Finset Matrix Real Gibbs Dynamics Davies RadiusOne Rayleigh LayerBound
  BallLayers OneBounds Sharpness Filter Topology
open scoped Classical ComplexOrder ComplexConjugate Matrix
noncomputable section

local instance bd {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

section

/-! ## Minimum rates and a positive residual exponent -/

def up : Label := (true,4)
def down : Label := (false,0)

theorem distinct : up ≠ down := by decide

variable (m : Model) (hb : 0 < m.β)

include hb in
theorem rate_eq (i : Label) :
    c m i = cStar m ↔ physical i.1 * (m.h + m.J * field i.2) = 4*m.J + |m.h| := by
  rw [c, gBeta, cStar_formula, one_div, one_div, _root_.inv_inj, add_right_inj, exp_eq_exp]
  rw [show -m.β * omegaAt m i = 2*m.β * (physical i.1 * (m.h + m.J * field i.2)) by
    unfold omegaAt; ring]
  exact mul_right_inj' (by positivity : 2*m.β ≠ 0)

include hb in
theorem minimum_iff (i : Label) :
    c m i = cStar m ↔ (i = up ∧ 0 ≤ m.h) ∨ (i = down ∧ m.h ≤ 0) := by
  rw [rate_eq m hb]
  have hJ := m.ferromagnetic
  rcases i with ⟨s,k⟩
  cases s <;> fin_cases k <;> norm_num [field,physical,up,down] <;>
    rcases le_or_gt 0 m.h with h|h <;>
    first | rw [abs_of_nonneg h] | rw [abs_of_neg h]
  all_goals first | constructor <;> intro <;> linarith | intro; linarith

theorem mean_ge (i j : Label) : cStar m ≤ meanRate m i j := by
  unfold meanRate
  linarith only [c_lower m i,c_lower m j]

theorem mean_eq (i j : Label) :
    meanRate m i j = cStar m ↔ c m i = cStar m ∧ c m j = cStar m := by
  unfold meanRate
  constructor
  · intro h
    constructor <;> linarith only [h,c_lower m i,c_lower m j]
  · rintro ⟨hi,hj⟩
    rw [hi,hj]
    ring

include hb in
theorem surviving_pair {i j : Label} (hn : i ≠ j) :
    meanRate m i j = cStar m ↔
      m.h = 0 ∧ ((i = up ∧ j = down) ∨ (i = down ∧ j = up)) := by
  rw [mean_eq,minimum_iff m hb,minimum_iff m hb]
  constructor
  · rintro ⟨(⟨rfl,hi⟩|⟨rfl,hi⟩),(⟨rfl,hj⟩|⟨rfl,hj⟩)⟩
    · exact (hn rfl).elim
    · exact ⟨le_antisymm hj hi,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨le_antisymm hi hj,Or.inr ⟨rfl,rfl⟩⟩
    · exact (hn rfl).elim
  · rintro ⟨hh,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;> simp [hh]

/-- Use the diagonal exponent for the diagonal and for pairs with zero residual. -/
def exponent (b : Label × Label) : ℝ :=
  if b.1 = b.2 ∨ meanRate m b.1 b.2 = cStar m then p m
  else meanRate m b.1 b.2 - cStar m

theorem exponent_pos (b : Label × Label) : 0 < exponent m b := by
  rw [exponent]
  split
  · exact p_pos m
  · rename_i h
    exact sub_pos.mpr ((mean_ge m b.1 b.2).lt_of_ne (Ne.symm fun e => h (Or.inr e)))

theorem finite_minimum {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, d ≤ f i) ∧ ∃ i, d = f i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty f
  refine ⟨univ.inf' univ_nonempty f,?_,fun j => inf'_le _ (mem_univ j),i,hi⟩
  rw [hi]
  exact hf i

def delta : ℝ := (finite_minimum (exponent m) (exponent_pos m)).choose

theorem delta_pos : 0 < delta m :=
  (finite_minimum (exponent m) (exponent_pos m)).choose_spec.1

theorem delta_le (i j : Label) : delta m ≤ exponent m (i,j) :=
  (finite_minimum (exponent m) (exponent_pos m)).choose_spec.2.1 (i,j)

theorem delta_le_p : delta m ≤ p m := by
  simpa [exponent] using delta_le m up up

def remExp (t : ℝ) := exp (-(delta m * t))

theorem rem_pos (t : ℝ) : 0 < remExp m t := exp_pos _

theorem rem_tendsto : Tendsto (remExp m) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    (show Tendsto (fun t => delta m * t) atTop atTop from
      (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop (delta_pos m))

variable {t : ℝ} (ht : 0 ≤ t)

include ht in
theorem diag_decay :
    exp (cStar m*t) * exp (-t) ≤ remExp m t := by
  rw [← exp_add,remExp,exp_le_exp]
  have h := mul_le_mul_of_nonneg_right (delta_le_p m) ht
  unfold p at h
  linarith only [h]

include ht in
theorem off_decay {i j : Label} (hn : i ≠ j) (hg : meanRate m i j ≠ cStar m) :
    exp (cStar m*t) * decay m t i j ≤ remExp m t := by
  rw [decay,← exp_add,remExp,exp_le_exp]
  have h := delta_le m i j
  simp only [exponent,hn,hg,or_self,ite_false] at h
  linarith only [mul_le_mul_of_nonneg_right h ht]

theorem slow_decay (t : ℝ) {i j : Label} (hg : meanRate m i j = cStar m) :
    exp (cStar m*t) * decay m t i j = 1 := by
  rw [decay,hg,scale_star]

end

section

/-! ## Component norms and the two surviving coordinates -/

theorem overlap_sq {I : Type} [Fintype I] (u v : I → ℂ) :
    ‖overlap u v‖^2 ≤ mass u * mass v := by
  have h : ‖overlap u v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    unfold overlap dotProduct
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,Pi.star_apply,norm_star,le_refl]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simp only [mass,Complex.normSq_eq_norm_sq]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖)

variable {L : ℕ} [NeZero L] {o : Torus L} (hL : 3 ≤ L)
variable (v w : UnitVec (Cfg o))

def sizeAt (i : Label) := √(mass (component i v.val))

theorem size_nn (i : Label) : 0 ≤ sizeAt v i := sqrt_nonneg _

theorem size_sq (i : Label) : sizeAt v i ^ 2 = mass (component i v.val) :=
  sq_sqrt (mass_nn _)

theorem z_bound (i : Label) : z v w i ≤ sizeAt w i * sizeAt v i := by
  have h := overlap_sq (component i w.val) (component i v.val)
  rw [← size_sq,← size_sq,← mul_pow] at h
  change z v w i ^ 2 ≤ _ at h
  exact le_of_sq_le_sq h (mul_nonneg (size_nn _ _) (size_nn _ _))

include hL in
theorem mass_le_one (i : Label) : mass (component i v.val) ≤ 1 := by
  calc
    _ ≤ ∑ j : Label, mass (component j v.val) :=
      single_le_sum (f := fun j => mass (component j v.val))
        (fun j _ => mass_nn _) (mem_univ i)
    _ = 1 := by rw [← mass_blocks hL,v.property]

include hL in
theorem pair_budget : 2 * (sizeAt v up * sizeAt v down) ≤ 1 := by
  have h : mass (component up v.val) + mass (component down v.val) ≤ 1 := by
    have e := sum_le_sum_of_subset_of_nonneg (f := fun i => mass (component i v.val))
      (subset_univ ({up,down} : Finset Label)) (fun i _ _ => mass_nn _)
    rwa [Finset.sum_pair distinct,← mass_blocks hL,v.property] at e
  rw [← size_sq,← size_sq] at h
  nlinarith only [h,sq_nonneg (sizeAt v up - sizeAt v down)]

def interference (i j : Label) : ℝ := (amp v w i * conj (amp v w j)).re

theorem cross_swap (i j : Label) : interference v w i j = interference v w j i := by
  unfold interference
  rw [← Complex.conj_re (amp v w i * conj (amp v w j)),map_mul,starRingEnd_self_apply,mul_comm]

theorem cross_bound (i j : Label) : |interference v w i j| ≤ z v w i * z v w j := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]
  exact le_rfl

include hL in
theorem cross_extreme : |2 * interference v w up down| ≤ sizeAt v up * sizeAt v down := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * ((sizeAt w up * sizeAt v up) * (sizeAt w down * sizeAt v down)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (cross_bound v w up down).trans (mul_le_mul (z_bound v w up)
        (z_bound v w down) (z_nonneg _ _ _) (mul_nonneg (size_nn _ _) (size_nn _ _)))
    _ = 2 * (sizeAt w up * sizeAt w down) * (sizeAt v up * sizeAt v down) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (size_nn _ _) (size_nn _ _)) (pair_budget hL w)

end

section

/-! ## A unit test attaining the limiting quadratic form -/

variable {L : ℕ} [NeZero L] {o : Torus L} (hL : 3 ≤ L)
variable (v : UnitVec (Cfg o))

def onPair (i : Label) : ℝ :=
  (if i = up then 1/2 else 0) + (if i = down then 1/2 else 0)

theorem onPair_sum : ∑ i, onPair i = 1 := by
  simp [onPair,sum_add_distrib]
  norm_num

theorem onPair_at {i : Label} (hi : i = up ∨ i = down) : onPair i = 1/2 := by
  rcases hi with rfl|rfl <;> simp [onPair,distinct,distinct.symm]

def factorAt (i : Label) : ℝ :=
  if i = up ∨ i = down then √(1/2 : ℝ) / sizeAt v i else 0

def testVec (x : Cfg o) : ℂ :=
  (factorAt v (label x) : ℂ) * v.val x

theorem test_at (i : Label) (x : Fibre o i.2) :
    component i (testVec v) x = (factorAt v i : ℂ) * component i v.val x := by
  rw [component,testVec,label_place]
  rfl

theorem test_mass (i : Label) :
    mass (component i (testVec v)) = (factorAt v i * sizeAt v i)^2 := by
  rw [mul_pow, size_sq]
  simp only [mass,test_at,Complex.normSq_mul,Complex.normSq_ofReal,← Finset.mul_sum,sq]

def Regular (v : UnitVec (Cfg o)) : Prop := 0 < sizeAt v up ∧ 0 < sizeAt v down

variable (hv : Regular v)

include hv in
theorem test_scale {i : Label} (hi : i = up ∨ i = down) :
    factorAt v i * sizeAt v i = √(1/2 : ℝ) := by
  have hp : 0 < sizeAt v i := hi.elim (fun h => h.symm ▸ hv.1) (fun h => h.symm ▸ hv.2)
  rw [factorAt,ite_eq_left hi,div_mul_cancel₀ _ hp.ne']

include hv hL in
theorem test_normalized : mass (testVec v) = 1 := by
  rw [mass_blocks hL,← onPair_sum]
  apply sum_congr rfl
  intro i _
  rw [test_mass]
  by_cases h : i = up ∨ i = down
  · rw [test_scale v hv h,sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),onPair_at h]
  · simp [factorAt,onPair,(not_or.mp h).1,(not_or.mp h).2]

def testUnit : UnitVec (Cfg o) := ⟨testVec v,test_normalized hL v hv⟩

theorem scaled_overlap (i : Label) :
    amp v (testUnit hL v hv) i = ((factorAt v i * mass (component i v.val) : ℝ) : ℂ) := by
  rw [amp, Complex.ofReal_mul,← overlap_self]
  change overlap (component i (testVec v)) (component i v.val) = _
  simp only [overlap,dotProduct,Pi.star_apply,test_at,star_mul',Complex.star_def,
    Complex.conj_ofReal,Finset.mul_sum,mul_assoc]

theorem test_amp {i : Label} (hi : i = up ∨ i = down) :
    amp v (testUnit hL v hv) i = ((√(1/2 : ℝ) * sizeAt v i : ℝ) : ℂ) := by
  rw [scaled_overlap,← size_sq,sq,← mul_assoc,test_scale v hv hi]

theorem test_cross :
    2 * interference v (testUnit hL v hv) up down = sizeAt v up * sizeAt v down := by
  rw [interference,test_amp _ _ _ (Or.inl rfl),test_amp _ _ _ (Or.inr rfl),
    Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  have he := sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  linear_combination 2 * sizeAt v up * sizeAt v down * he

end

section

/-! ## Limiting quadratic form and its exact maximum over test vectors -/

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L) (hb : 0 < m.β)
variable (v w : UnitVec (Cfg o))

def slowTerm (i j : Label) : ℝ :=
  if i ≠ j ∧ meanRate m i j = cStar m then interference v w i j else 0

def slowForm : ℝ := if m.h = 0 then 2 * interference v w up down else 0

def profile : ℝ := if m.h = 0 then 2 * (sizeAt v up * sizeAt v down) else 0

def target (m : Model) : ℝ := if m.h = 0 then 1 else 0

include hb in
theorem slow_iff (i j : Label) :
    (i ≠ j ∧ meanRate m i j = cStar m) ↔
    m.h = 0 ∧ ((i = up ∧ j = down) ∨ (i = down ∧ j = up)) := by
  refine ⟨fun h => (surviving_pair m hb h.1).mp h.2,fun h => ?_⟩
  have hn : i ≠ j := by
    rcases h.2 with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact distinct
    · exact distinct.symm
  exact ⟨hn,(surviving_pair m hb hn).mpr h⟩

include hb in
theorem slow_zero (hh : m.h = 0) (i j : Label) :
    slowTerm m v w i j =
    (if j = down then (if i = up then interference v w up down else 0) else 0) +
    (if j = up then (if i = down then interference v w down up else 0) else 0) := by
  simp only [slowTerm,slow_iff m hb,hh,true_and]
  by_cases h : j = down
  · subst j
    by_cases hi : i = up <;> simp [hi,distinct.symm]
  · by_cases h' : j = up
    · subst j
      by_cases hi : i = down <;> simp [hi,distinct]
    · simp [h,h']

include hb in
theorem slow_sum : ∑ i, ∑ j, slowTerm m v w i j = slowForm m v w := by
  by_cases hh : m.h = 0
  · simp only [slow_zero m hb v w hh, sum_add_distrib]
    simp [slowForm,hh,cross_swap v w down up,two_mul]
  · simp [slowTerm,slow_iff m hb,hh,slowForm]

include hL in
theorem form_le : 2 * slowForm m v w ≤ profile m v := by
  unfold slowForm profile
  split
  · exact mul_le_mul_of_nonneg_left (le_of_abs_le (cross_extreme hL v w)) (by norm_num)
  · simp

include hL in
theorem form_attains : ∃ u, 2 * slowForm m v u = profile m v := by
  by_cases hh : m.h = 0
  · by_cases hv : Regular v
    · exact ⟨testUnit hL v hv,by simp only [slowForm,profile,hh,ite_true,test_cross]⟩
    · have hz : sizeAt v up * sizeAt v down = 0 := by
        unfold Regular at hv
        rcases not_and_or.mp hv with hu|hd
        · rw [le_antisymm (le_of_not_gt hu) (size_nn _ _),zero_mul]
        · rw [le_antisymm (le_of_not_gt hd) (size_nn _ _),mul_zero]
      have h := cross_extreme hL v v
      rw [hz,abs_nonpos_iff] at h
      exact ⟨v,by simp [slowForm,profile,hh,h,hz]⟩
  · exact ⟨v,by simp [slowForm,profile,hh]⟩

include hL in
theorem form_maximum :
    IsGreatest (Set.range fun u => 2 * slowForm m v u) (profile m v) := by
  refine ⟨form_attains m hL v,?_⟩
  rintro _ ⟨u,rfl⟩
  exact form_le m hL v u

include hL in
theorem profile_le : profile m v ≤ target m := by
  unfold profile target
  split
  · exact pair_budget hL v
  · exact le_rfl

end

section

/-! ## An initial vector on the actual radius-one ball -/

variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 3 ≤ L)

theorem onPair_nn (i : Label) : 0 ≤ onPair i := by
  unfold onPair
  split_ifs <;> norm_num

/-- Equal positive amplitudes at the all-plus and all-minus labels. -/
def balancedEntries (x : Cfg o) : ℂ :=
  if x.2 = (sample o hL (label x).2).val then (√(onPair (label x)) : ℂ) else 0

theorem balanced_at (i : Label) (τ : Fibre o i.2) :
    component i (balancedEntries o hL) τ =
      if τ = sample o hL i.2 then (√(onPair i) : ℂ) else 0 := by
  rw [component,balancedEntries,label_place]
  simp only [place,point,Subtype.ext_iff]
  split <;> simp_all

theorem balanced_mass (i : Label) :
    mass (component i (balancedEntries o hL)) = onPair i := by
  rw [mass,sum_eq_single (sample o hL i.2)]
  · rw [balanced_at,ite_eq_left rfl,root_mass _ (onPair_nn i)]
  · intro τ _ hn
    rw [balanced_at,ite_eq_right hn,map_zero]
  · simp

theorem balanced_normalized : mass (balancedEntries o hL) = 1 := by
  rw [mass_blocks hL]
  simp only [balanced_mass,onPair_sum]

def balanced : UnitVec (Cfg o) := ⟨balancedEntries o hL,balanced_normalized o hL⟩

theorem balanced_value (m : Model) : profile m (balanced o hL) = target m := by
  unfold profile target
  split
  · simp only [sizeAt,balanced,balanced_mass,onPair_at (Or.inl rfl : up = up ∨ up = down),
      onPair_at (Or.inr rfl : down = up ∨ down = down),
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  · rfl

include hL in
theorem profile_maximum (m : Model) :
    IsGreatest (Set.range (fun v : UnitVec (Cfg o) => profile m v)) (target m) := by
  refine ⟨⟨balanced o hL,balanced_value o hL m⟩,?_⟩
  rintro _ ⟨v,rfl⟩
  exact profile_le m hL v

end

section

/-! ## Uniform error for each term of the quadratic form -/

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)
variable (v w : UnitVec (Cfg o)) {t : ℝ} (ht : 0 ≤ t)

theorem rate_unit (i : Label) : 0 ≤ c m i ∧ c m i ≤ 1 := by
  have hp := (star_interval m).1
  constructor <;> linarith only [hp,c_lower m i,c_upper m i]

theorem overlap_part (i : Label) (f : Fibre o i.2 → ℂ) (hf : mass f ≤ 1) :
    ‖overlap (component i w.val) f‖ ^ 2 ≤ mass (component i w.val) :=
  (overlap_sq _ _).trans (mul_le_of_le_one_right (mass_nn _) hf)

include hL in
theorem diag_control (i : Label) :
    |c m i * z v w i ^ 2 - c m (opp i) * between v w i ^ 2| ≤ mass (component i w.val) := by
  have hz : z v w i ^ 2 ≤ mass (component i w.val) := overlap_part w i _ (mass_le_one hL v i)
  have hu : between v w i ^ 2 ≤ mass (component i w.val) := overlap_part w i _ (mass_le_one hL v (opp i))
  have hc := rate_unit m i
  have hd := rate_unit m (opp i)
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg hc.1 (sq_nonneg (z v w i)),
      (mul_le_of_le_one_left (sq_nonneg _) hd.2).trans hu]
  · exact (sub_le_self _ (mul_nonneg hd.1 (sq_nonneg _))).trans
      ((mul_le_of_le_one_left (sq_nonneg _) hc.2).trans hz)

/-- The diagonal uses its test-vector mass. Distinct labels use
products of the absolute overlaps from Batch 24. -/
def budget (i j : Label) : ℝ :=
  z v w i * z v w j + if i = j then mass (component i w.val) else 0

include hL in
theorem budget_sum : ∑ i, ∑ j, budget v w i j ≤ 2 := by
  have hn : 0 ≤ ∑ i, z v w i := sum_nonneg fun i _ => z_nonneg _ _ i
  have hz : (∑ i, z v w i)^2 ≤ 1 := by nlinarith only [hn,total_z hL v w]
  simp only [budget,sum_add_distrib]
  rw [total_mul]
  simp only [sum_ite_eq,mem_univ,ite_true,← mass_blocks hL,w.property]
  linarith only [hz]

theorem diag_error (i : Label) :
    |exp (cStar m*t) * contribution m hL v w t ht i i| ≤
      remExp m t * mass (component i w.val) := by
  rw [diag_contribution,← mul_assoc,abs_mul,abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
  exact mul_le_mul (diag_decay m ht) (diag_control m hL v w i)
    (abs_nonneg _) (rem_pos _ _).le

theorem off_error {i j : Label} (hn : i ≠ j) :
    |exp (cStar m*t) * contribution m hL v w t ht i j - slowTerm m v w i j| ≤
      remExp m t * (z v w i * z v w j) := by
  rw [off_contribution m hL ht v w hn,← mul_assoc,slowTerm]
  by_cases hg : meanRate m i j = cStar m
  · rw [ite_eq_left ⟨hn,hg⟩,slow_decay m t hg,one_mul,interference,sub_self,abs_zero]
    exact mul_nonneg (rem_pos _ _).le (mul_nonneg (z_nonneg _ _ _) (z_nonneg _ _ _))
  · rw [ite_eq_right (fun h => hg h.2),sub_zero,abs_mul,
      abs_of_pos (mul_pos (exp_pos _) (show 0 < decay m t i j from exp_pos _))]
    exact mul_le_mul (off_decay m ht hn hg) (cross_bound v w i j)
      (abs_nonneg _) (rem_pos _ _).le

theorem term_error (i j : Label) :
    |exp (cStar m*t) * contribution m hL v w t ht i j - slowTerm m v w i j| ≤
      remExp m t * budget v w i j := by
  by_cases hij : i = j
  · subst j
    simp only [slowTerm,ne_eq,not_true_eq_false,false_and,ite_false,sub_zero,budget,ite_true]
    exact (diag_error m hL v w ht i).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_self_nonneg _)) (rem_pos _ _).le)
  · simpa only [budget,ite_eq_right hij,add_zero] using off_error m hL v w ht hij

end

section

/-! ## Uniform convergence of the actual complex matrix entries -/

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)
variable (v : UnitVec (Cfg o)) {t : ℝ} (ht : 0 ≤ t)

def retained (i j : Label) : Matrix (Fibre o i.2) (Fibre o j.2) ℂ :=
  if i ≠ j ∧ meanRate m i j = cStar m then
    dyad (component i v.val) (component j v.val) else 0

theorem component_le (i : Label) (x : Fibre o i.2) :
    ‖component i v.val x‖ ≤ 1 := by
  have h : Complex.normSq (v.val (place i x)) ≤ mass v.val :=
    single_le_sum (f := fun y => Complex.normSq (v.val y)) (fun _ _ => Complex.normSq_nonneg _)
      (mem_univ _)
  rw [v.property,Complex.normSq_eq_norm_sq] at h
  exact le_of_sq_le_sq (h.trans (by norm_num : (1:ℝ) ≤ 1^2)) zero_le_one

theorem dyad_le (i j : Label) (x : Fibre o i.2) (y : Fibre o j.2) :
    ‖dyad (component i v.val) (component j v.val) x y‖ ≤ 1 := by
  rw [dyad_apply,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (component_le v j y)).trans (component_le v i x)

theorem diag_entry (i : Label) (x y : Fibre o i.2) :
    ‖exp (cStar m*t) • (block i i (Y m hL t ht (projector v)) x y)‖ ≤ remExp m t := by
  unfold projector
  rw [pure_same,Matrix.smul_apply,smul_smul,norm_smul,
    Real.norm_of_nonneg (mul_pos (exp_pos _) (exp_pos _)).le,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.smul_apply]
  apply (mul_le_of_le_one_right (mul_pos (exp_pos _) (exp_pos _)).le _).trans (diag_decay m ht)
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (rate_unit m i).1,
    Real.norm_of_nonneg (rate_unit m (opp i)).1]
  exact (add_le_add (mul_le_of_le_one_right (rate_unit m i).1 (dyad_le v i i x y))
    (mul_le_of_le_one_right (rate_unit m (opp i)).1
      (dyad_le v (opp i) (opp i) x y))).trans (c_pair m i).le

theorem entry_error (i j : Label) (x : Fibre o i.2) (y : Fibre o j.2) :
    ‖exp (cStar m*t) • (block i j (Y m hL t ht (projector v)) x y) -
      retained m v i j x y‖ ≤ remExp m t := by
  by_cases hn : i = j
  · subst j
    simpa [retained] using diag_entry m hL v ht i x y
  unfold projector
  rw [pure_off m hL ht v.val v.property hn,Matrix.smul_apply,smul_smul,retained]
  change ‖(exp (cStar m*t) * decay m t i j) • _ - _‖ ≤ _
  by_cases hg : meanRate m i j = cStar m
  · rw [ite_eq_left ⟨hn,hg⟩,slow_decay m t hg,one_smul,sub_self,norm_zero]
    exact (rem_pos _ _).le
  · rw [ite_eq_right (fun h => hg h.2),Matrix.zero_apply,sub_zero,norm_smul,
      Real.norm_of_nonneg (mul_pos (exp_pos _) (show 0 < decay m t i j from exp_pos _)).le]
    exact (mul_le_of_le_one_right (mul_pos (exp_pos _) (exp_pos _)).le
      (dyad_le v i j x y)).trans (off_decay m ht hn hg)

end

section

/-! ## From the uniform quadratic estimate to the full trace norm -/

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L) (hb : 0 < m.β)
variable {t : ℝ} (ht : 0 ≤ t)
variable (v w : UnitVec (Cfg o))

include hb in
theorem quad_error :
    |exp (cStar m*t) * quad (Y m hL t ht (projector v)) w.val - slowForm m v w| ≤
      2 * remExp m t := by
  rw [sum_contributions,← slow_sum m hb v w,Finset.mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ i, remExp m t * ∑ j, budget v w i j := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      rw [Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => term_error m hL v w ht i j)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (budget_sum hL v w) (rem_pos _ _).le

/-- Stability of a maximum under an error uniform over all tests. -/
theorem maximum_error {I : Type} {f g : I → ℝ} {a b r ε : ℝ}
    (hf : IsGreatest (Set.range f) a) (hg : IsGreatest (Set.range g) b)
    (hr : 0 ≤ r) (he : ∀ u, |r * f u - g u| ≤ ε) : |r * a - b| ≤ ε := by
  obtain ⟨x,hx⟩ := hf.1
  obtain ⟨y,hy⟩ := hg.1
  have h₁ : f y ≤ a := hf.2 (Set.mem_range_self y)
  have h₂ : g x ≤ b := hg.2 (Set.mem_range_self x)
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (he y)).1,hy,mul_le_mul_of_nonneg_left h₁ hr]
  · rw [← hx]
    linarith only [(abs_le.mp (he x)).2,h₂]

include hb in
theorem pure_error :
    |exp (cStar m*t) * err (bath m hL o 1) t ht (projector v) - profile m v| ≤
      4 * remExp m t := by
  apply maximum_error (pure_rayleigh m hL ht v) (form_maximum m hL v) (exp_pos _).le
  intro u
  have h := mul_le_mul_of_nonneg_left (quad_error m hL hb ht v u) (show (0:ℝ) ≤ 2 by norm_num)
  rw [mul_left_comm,← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [h]

include hb in
theorem trace_error :
    |exp (cStar m*t) * traceNorm (pairing (Y m hL t ht (projector v))) - profile m v| ≤
      4 * remExp m t := by
  rw [Y_norm,← Y_spectral]
  exact pure_error m hL hb ht v

end

section

/-! ## Optimization over all density matrices and the classical correction -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (hb : 0 < m.β)
variable (o : Torus L) {t : ℝ} (ht : 0 ≤ t)

include hb in
theorem supremum_error :
    |exp (cStar m*t) * Audit.spectralSup (bath m hL o 1) t ht - target m| ≤
      4 * remExp m t := by
  rw [all_to_pure,abs_le]
  have hp := exp_pos (cStar m*t)
  constructor
  · have h := (abs_le.mp (pure_error m hL hb ht (balanced o hL))).1
    rw [balanced_value] at h
    have he := le_csSup (err_bound (bath m hL o 1) ht projector)
      (Set.mem_range_self (balanced o hL))
    exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left he hp.le) le_rfl)
  · rw [sub_le_iff_le_add,← le_div_iff₀' hp]
    refine csSup_le ⟨_,balanced o hL,rfl⟩ ?_
    rintro _ ⟨v,rfl⟩
    rw [le_div_iff₀' hp]
    linarith only [(abs_le.mp (pure_error m hL hb ht v)).2,profile_le m hL v]

include hb ht in
theorem distance_error :
    |exp (cStar m*t) * ballDistance m hL o 1 0 le_rfl t - target m| ≤
      4 * remExp m t := by
  have e : ballDistance m hL o 1 0 le_rfl t =
      Audit.spectralSup (bath m hL o 1) t ht := matrix_supremum _ ht
  rw [e]
  exact supremum_error m hL hb o ht

theorem normalized_one (hV : Nonempty (Site o 1)) :
    F m hL o 1 t ht hV = exp (cStar m*t) * Audit.spectralSup (bath m hL o 1) t ht -
      2 * tailTerm m t := by
  rw [F,(geometry o hL).1,Nat.cast_one,div_one,classical_exact m hL o ht,
    mul_sub,mul_left_comm _ (2:ℝ),scale_classical]

include ht in
theorem tail_le_rem : tailTerm m t ≤ remExp m t := by
  rw [← scale_classical, mul_left_comm]
  exact (mul_le_of_le_one_left (mul_pos (exp_pos _) (exp_pos _)).le
    (p_bounds m).2.le).trans (diag_decay m ht)

include hb in
theorem F_error (hV : Nonempty (Site o 1)) :
    |F m hL o 1 t ht hV - target m| ≤ 6 * remExp m t := by
  rw [normalized_one]
  obtain ⟨hl,hu⟩ := abs_le.mp (supremum_error m hL hb o ht)
  rw [abs_le]
  constructor <;> linarith only [hl,hu,tail_pos m t,tail_le_rem m ht]

end

section

/-! ## Uniform and scalar limits -/

variable (m : Model)

theorem time_limit : Tendsto (Subtype.val : Set.Ici (0 : ℝ) → ℝ) atTop atTop :=
  tendsto_Ici_atTop.mp tendsto_id

theorem uniform_limit {U E : Type} [PseudoMetricSpace E]
    (f : Set.Ici (0 : ℝ) → U → E) (g₀ : U → E) (C : ℝ)
    (he : ∀ t x, dist (f t x) (g₀ x) ≤ C * remExp m t.val) :
    TendstoUniformly f g₀ atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have h := ((rem_tendsto m).comp time_limit).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with t ht x
  rw [dist_comm]
  exact (he t x).trans_lt ht

theorem limit_from_error {I : Type*} {l : Filter I} {T f : I → ℝ} {y : ℝ}
    (hT : Tendsto T l atTop) (C : ℝ)
    (he : ∀ᶠ n in l, |f n - y| ≤ C * remExp m (T n)) :
    Tendsto f l (𝓝 y) := by
  have h := ((rem_tendsto m).comp hT).const_mul C
  rw [mul_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) he

variable {L : ℕ} [NeZero L] (hL : 3 ≤ L) (hb : 0 < m.β) (o : Torus L)

theorem entry_uniform (i j : Label) (x : Fibre o i.2) (y : Fibre o j.2) :
    TendstoUniformly (fun (t : Set.Ici (0 : ℝ)) (v : UnitVec (Cfg o)) =>
      exp (cStar m*t.val) • (block i j (Y m hL t.val t.property (projector v)) x y))
      (fun v => retained m v i j x y) atTop := by
  apply uniform_limit m _ _ 1
  intro t v
  rw [dist_eq_norm,one_mul]
  exact entry_error m hL v t.property i j x y

include hb

theorem trace_uniform :
    TendstoUniformly (fun (t : Set.Ici (0 : ℝ)) (v : UnitVec (Cfg o)) =>
      exp (cStar m*t.val) * traceNorm (pairing (Y m hL t.val t.property (projector v))))
      (fun v => profile m v) atTop := by
  apply uniform_limit m _ _ 4
  intro t v
  rw [Real.dist_eq]
  exact trace_error m hL hb t.property v

theorem scaled_distance_limit :
    Tendsto (fun t : Set.Ici (0 : ℝ) =>
      exp (cStar m*t.val) * ballDistance m hL o 1 0 le_rfl t.val)
      atTop (𝓝 (target m)) :=
  limit_from_error m time_limit 4 (Eventually.of_forall fun t => distance_error m hL hb o t.property)

theorem F_limit (hV : Nonempty (Site o 1)) :
    Tendsto (fun t : Set.Ici (0 : ℝ) => F m hL o 1 t.val t.property hV)
      atTop (𝓝 (target m)) :=
  limit_from_error m time_limit 6 (Eventually.of_forall fun t => F_error m hL hb o t.property hV)

theorem F_zero (hh : m.h = 0) (hV : Nonempty (Site o 1)) :
    Tendsto (fun t : Set.Ici (0 : ℝ) => F m hL o 1 t.val t.property hV) atTop (𝓝 1) := by
  simpa only [target,ite_eq_left hh] using F_limit m hL hb o hV

theorem F_nonzero (hh : m.h ≠ 0) (hV : Nonempty (Site o 1)) :
    Tendsto (fun t : Set.Ici (0 : ℝ) => F m hL o 1 t.val t.property hV) atTop (𝓝 0) := by
  simpa only [target,ite_eq_right hh] using F_limit m hL hb o hV

/-- Both branches in Appendix B, using the original normalized quantity. -/
theorem fixed_positive (hV : Nonempty (Site o 1)) :
    (m.h = 0 → Tendsto (fun t : Set.Ici (0 : ℝ) =>
      F m hL o 1 t.val t.property hV) atTop (𝓝 1)) ∧
    (m.h ≠ 0 → Tendsto (fun t : Set.Ici (0 : ℝ) =>
      F m hL o 1 t.val t.property hV) atTop (𝓝 0)) :=
  ⟨fun hh => F_zero m hL hb o hh hV,fun hh => F_nonzero m hL hb o hh hV⟩

/-- A fixed model also permits periods and centres changing with time. -/
theorem varying_balls {I : Type*} {l : Filter I} (s : I → Sharpness.Trial)
    (hm : ∀ᶠ n in l, (s n).m = m) (hr : ∀ᶠ n in l, (s n).r = 1)
    (ht : Tendsto (fun n => (s n).t) l atTop) :
    Tendsto (fun n => (s n).excess) l (𝓝 (if m.h = 0 then 1 else 0)) := by
  apply limit_from_error m ht 6
  filter_upwards [hm,hr] with n hn hn'
  generalize s n = x at hn hn' ⊢
  rcases x with ⟨m',L',hL',o',r,t,ht',hV⟩
  change m' = m at hn
  change r = 1 at hn'
  subst m' r
  let _ : NeZero L' := ⟨by omega⟩
  exact F_error m hL' hb o' ht' hV

end

end
end IsingGraphBalls.FixedField
