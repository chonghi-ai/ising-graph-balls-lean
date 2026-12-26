import IsingGraphBalls_B23

/-!
# Batch 24. The two bounds at arbitrary inverse temperature

Rapid mixing on graph balls of the two-dimensional Ising torus, v6,
Appendix B, Proposition 7, equation (14). Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* eq14 gives the bounds for the original ballDistance. eq14_spectral uses
  the spectral supremum of the preceding batches. Both use the full trace
  norm, radius one, L ≥ 3, the balanced X,Y bath and κ = 0.
* sum_contributions, off_contribution and diag_contribution evaluate
  the Rayleigh quotient on the actual label spaces of Batch 22.
* upper uses separate Cauchy--Schwarz estimates on five fields and ten
  labels. No positivity of U-q or q-d beyond nonnegativity is needed.
* product_lower uses one centre-boundary product input for all times and
  parameters. diag_cancel and jensen_pairs give the bound even for the
  separable supremum (sep_lower).
* collision_iff and collision_block treat coincident frequencies.
  eq14_zero and eq14_beta_zero record the two distinct specializations.
-/

set_option autoImplicit false
namespace IsingGraphBalls.OneBounds
open Finset Matrix Real Gibbs Dynamics Davies RadiusOne Rayleigh LayerBound
open scoped Classical ComplexOrder ComplexConjugate Matrix
noncomputable section

local instance bd {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

section

/-! ## Ordered pairs and the two Cauchy--Schwarz estimates -/

variable {I : Type} [Fintype I]

/-- Ordered pairs of distinct indices, each counted once. -/
def offSum (f : I → I → ℝ) : ℝ :=
  (∑ i, ∑ j, f i j) - ∑ i, f i i

theorem offSum_ite [DecidableEq I] (f : I → I → ℝ) :
    offSum f = ∑ i, ∑ j, if i = j then 0 else f i j := by
  unfold offSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have he : f i i = ∑ j, if i = j then f i j else 0 := by simp
  rw [he,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem offSum_mono {f g : I → I → ℝ} (h : ∀ i j, i ≠ j → f i j ≤ g i j) :
    offSum f ≤ offSum g := by
  rw [offSum_ite,offSum_ite]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact h i j ‹_›

theorem offSum_const (r : ℝ) :
    offSum (fun _ _ : Label => r) = 90 * r := by
  simp only [offSum,sum_const,card_univ,ten,nsmul_eq_mul]
  norm_num
  ring

theorem offSum_scale (r : ℝ) (f : I → I → ℝ) :
    offSum (fun i j => r * f i j) = r * offSum f := by
  simp only [offSum,← Finset.mul_sum,mul_sub]

theorem offSum_add (f g : I → I → ℝ) :
    offSum (fun i j => f i j + g i j) = offSum f + offSum g := by
  simp only [offSum,sum_add_distrib]
  ring

theorem offSum_sub (f g : I → I → ℝ) :
    offSum (fun i j => f i j - g i j) = offSum f - offSum g := by
  simp only [offSum,sum_sub_distrib]
  ring

theorem total_mul (x : I → ℝ) :
    ∑ i, ∑ j, x i * x j = (∑ i, x i)^2 := by
  rw [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem offSum_product (x : I → ℝ) :
    offSum (fun i j => x i * x j) = (∑ i, x i)^2 - ∑ i, (x i)^2 := by
  rw [offSum,total_mul]
  simp only [sq]

theorem squares_cs (x : I → ℝ) :
    (∑ i, x i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, (x i)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) x)

theorem ten_cs (x : Label → ℝ) :
    offSum (fun i j => x i * x j) ≤ (9/10) * (∑ i, x i)^2 := by
  have h := squares_cs x
  rw [ten] at h
  rw [offSum_product]
  norm_num at h
  linarith only [h]

theorem five_cs (x : Fin 5 → ℝ) :
    offSum (fun i j => x i * x j) ≤ (4/5) * (∑ i, x i)^2 := by
  have h := squares_cs x
  rw [Fintype.card_fin] at h
  rw [offSum_product]
  norm_num at h
  linarith only [h]

/-- Add the two centre labels within each field. -/
def grouped (x : Label → ℝ) (k : Fin 5) : ℝ := ∑ s : Bool, x (s,k)

theorem by_field {M : Type} [AddCommMonoid M] (f : Label → M) :
    (∑ i, f i) = ∑ k : Fin 5, ∑ s : Bool, f (s,k) := by
  rw [Fintype.sum_prod_type,sum_comm]

theorem grouped_total (x : Label → ℝ) : ∑ k, grouped x k = ∑ i, x i :=
  (by_field x).symm

theorem grouped_pairs (x : Label → ℝ) :
    (∑ i, ∑ j, if i.2 = j.2 then 0 else x i * x j) =
      offSum (fun k l => grouped x k * grouped x l) := by
  rw [offSum_ite,by_field]
  apply sum_congr rfl
  intro k _
  simp only [by_field (fun j : Label => _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases h : k = l
  · simp [h]
  · simp only [h,ite_false,grouped,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]

end

section

/-! ## Matching fields and the three decay factors -/

variable (m : Model) {t : ℝ} (ht : 0 ≤ t)

def meanRate (m : Model) (i j : Label) : ℝ := (c m i + c m j) / 2

def decay (m : Model) (t : ℝ) (i j : Label) : ℝ := exp (-meanRate m i j * t)

theorem opp_of_field {i j : Label} (hn : i ≠ j) (he : i.2 = j.2) : j = opp i := by
  rcases i with ⟨s,k⟩
  rcases j with ⟨r,l⟩
  change k = l at he
  subst l
  cases s <;> cases r <;> first | rfl | exact (hn rfl).elim

theorem decay_same_field (t : ℝ) {i j : Label} (hn : i ≠ j) (he : i.2 = j.2) :
    decay m t i j = exp (-t/2) := by
  rw [opp_of_field hn he,decay,meanRate,c_pair]
  congr 1
  ring

include ht in
theorem decay_le (i j : Label) : decay m t i j ≤ exp (-cStar m * t) := by
  rw [decay,exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ ht
  unfold meanRate
  linarith only [c_lower m i,c_lower m j]

theorem star_interval : 0 < cStar m ∧ cStar m ≤ 1/2 := by
  constructor
  · rw [cStar_formula]
    positivity
  · let i : Label := (true,0)
    linarith only [c_lower m i,c_upper m i]

include ht in
theorem ordered_factors :
    0 ≤ (1-cStar m)*exp (-t) ∧ (1-cStar m)*exp (-t) ≤ exp (-t/2) ∧
      exp (-t/2) ≤ exp (-cStar m * t) := by
  obtain ⟨hp,hu⟩ := star_interval m
  refine ⟨mul_nonneg (by linarith only [hu]) (exp_pos _).le,?_,?_⟩
  · calc
      _ ≤ 1 * exp (-t) := mul_le_mul_of_nonneg_right (by linarith only [hp]) (exp_pos _).le
      _ ≤ _ := by rw [one_mul,exp_le_exp]; linarith only [ht]
  · rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hu ht]

end

section

/-! ## The 90 ordered pairs and the exponential Jensen bound -/

variable (m : Model)

theorem rate_total : ∑ i, c m i = 5 := by
  rw [by_field]
  have h (k : Fin 5) : ∑ s : Bool, c m (s,k) = 1 := by
    rw [Fintype.sum_bool]
    exact c_pair m (true,k)
  simp_rw [h]
  norm_num

theorem mean_rate_total : offSum (meanRate m) = 45 := by
  have hl : offSum (fun i _ => c m i) = 45 := by
    simp only [offSum,sum_const,card_univ,ten,nsmul_eq_mul,← Finset.mul_sum,rate_total]
    norm_num
  have hr : offSum (fun _ j => c m j) = 45 := by
    simp only [offSum,rate_total,sum_const,card_univ,ten,nsmul_eq_mul]
    norm_num
  have he : meanRate m = (fun i j => (1/2) * (c m i + c m j)) := by
    funext i j
    unfold meanRate
    ring
  rw [he,offSum_scale,offSum_add (fun i _ => c m i) (fun _ j => c m j),hl,hr]
  norm_num

/-- The supporting line at -t/2 gives Jensen with no division by t. -/
theorem tangent (t r : ℝ) :
    exp (-t/2) * ((1+t/2) - t*r) ≤ exp (-r*t) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-r*t + t/2))
    (exp_pos (-t/2)).le
  rw [← exp_add,show -t/2 + (-r*t + t/2) = -r*t by ring] at h
  rwa [show (1+t/2) - t*r = -r*t + t/2 + 1 by ring]

theorem jensen_pairs (t : ℝ) : 90 * exp (-t/2) ≤ offSum (decay m t) := by
  let f := fun i j => exp (-t/2) * ((1+t/2) - t * meanRate m i j)
  have h : offSum f = 90 * exp (-t/2) := by
    unfold f
    rw [offSum_scale,offSum_sub (fun _ _ : Label => 1+t/2) (fun i j => t * meanRate m i j),
      offSum_const,offSum_scale,mean_rate_total]
    ring
  rw [← h]
  exact offSum_mono (fun i j _ => tangent t (meanRate m i j))

end

section

/-! ## Rectangular blocks of a quadratic form -/

variable {I J : Type} [Fintype I] [Fintype J]

def overlap (w v : I → ℂ) : ℂ := star w ⬝ᵥ v

theorem overlap_self (v : I → ℂ) : overlap v v = (mass v : ℂ) := by
  simp only [overlap,dotProduct,Pi.star_apply,Complex.star_def,mass,
    Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem overlap_le (w v : I → ℂ) : ‖overlap w v‖ ≤ (mass w + mass v) / 2 := by
  rw [overlap,dotProduct]
  apply (norm_sum_le _ _).trans
  rw [mass,mass,← sum_add_distrib,Finset.sum_div]
  apply sum_le_sum
  intro i _
  rw [norm_mul,Pi.star_apply,norm_star,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  nlinarith only [sq_nonneg (‖w i‖ - ‖v i‖)]

def bilinear (M : Matrix I J ℂ) (w : I → ℂ) (z : J → ℂ) : ℝ :=
  (star w ⬝ᵥ (M *ᵥ z)).re

theorem bilinear_smul (r : ℝ) (M : Matrix I J ℂ) (w : I → ℂ) (z : J → ℂ) :
    bilinear (r • M) w z = r * bilinear M w z := by
  rw [bilinear,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rfl

theorem bilinear_sub (M N : Matrix I J ℂ) (w : I → ℂ) (z : J → ℂ) :
    bilinear (M - N) w z = bilinear M w z - bilinear N w z := by
  rw [bilinear,sub_mulVec,dotProduct_sub,Complex.sub_re]
  rfl

theorem bilinear_dyad (u w : I → ℂ) (v z : J → ℂ) :
    bilinear (dyad u v) w z = (overlap w u * conj (overlap z v)).re := by
  have he : star v ⬝ᵥ z = conj (overlap z v) := Matrix.star_dotProduct v z
  unfold bilinear overlap
  rw [dyad,vecMulVec_mulVec,he,dotProduct_smul]
  rfl

theorem bilinear_square (u w : I → ℂ) :
    bilinear (dyad u u) w w = ‖overlap w u‖^2 := by
  rw [bilinear_dyad,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

end

section

/-! ## The actual 32-dimensional quadratic form in ten label coordinates -/
variable {L : ℕ} [NeZero L] {o : Torus L}

theorem quad_blocks (hL : 3 ≤ L) (M : Sq o) (w : Cfg o → ℂ) :
    quad M w = ∑ i : Label, ∑ j : Label,
      bilinear (block i j M) (component i w) (component j w) := by
  simp only [quad,bilinear,mulVec,dotProduct,Pi.star_apply]
  rw [sum_blocks hL,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Complex.re_sum]
  rw [sum_comm (f := fun (j : Label) (τ : Fibre o i.2) =>
    (star (component i w τ) * ∑ υ, block i j M τ υ * component j w υ).re)]
  apply sum_congr rfl
  intro τ _
  rw [sum_blocks hL (fun y => M (place i τ) y * w y),Finset.mul_sum,Complex.re_sum]
  rfl

variable (hL : 3 ≤ L)
variable (v w : UnitVec (Cfg o))

/-- The complex overlap, its absolute value z_i and the opposite-spin overlap. -/
def amp (i : Label) : ℂ := overlap (component i w.val) (component i v.val)

def z (i : Label) : ℝ := ‖amp v w i‖

def between (i : Label) : ℝ :=
  ‖overlap (component i w.val) (component (opp i) v.val)‖

theorem z_nonneg (i : Label) : 0 ≤ z v w i := norm_nonneg _

include hL in
theorem total_z : (∑ i, z v w i) ≤ 1 := by
  calc
    _ ≤ ∑ i : Label, (mass (component i w.val) + mass (component i v.val)) / 2 :=
      sum_le_sum fun i _ => overlap_le _ _
    _ = 1 := by
      rw [← Finset.sum_div,sum_add_distrib,← mass_blocks hL,← mass_blocks hL,
        w.property,v.property]
      norm_num

end

section

/-! ## Exact label contributions, including the subtracted diagonal term -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t)
variable (v w : UnitVec (Cfg o))

def contribution (t : ℝ) (ht : 0 ≤ t) (i j : Label) : ℝ :=
  bilinear (block i j (RadiusOne.Y m hL t ht (projector v)))
    (component i w.val) (component j w.val)

theorem sum_contributions :
    quad (RadiusOne.Y m hL t ht (projector v)) w.val =
      ∑ i, ∑ j, contribution m hL v w t ht i j :=
  quad_blocks hL _ _

theorem off_contribution {i j : Label} (hne : i ≠ j) :
    contribution m hL v w t ht i j =
      decay m t i j * (amp v w i * conj (amp v w j)).re := by
  unfold contribution projector
  rw [pure_off m hL ht v.val v.property hne,bilinear_smul,bilinear_dyad]
  rfl

theorem diag_contribution (i : Label) :
    contribution m hL v w t ht i i =
      exp (-t) * (c m i * (z v w i)^2 - c m (opp i) * (between v w i)^2) := by
  unfold contribution projector
  rw [pure_same,bilinear_smul,bilinear_sub,bilinear_smul,bilinear_smul,
    bilinear_square,bilinear_square]
  rfl

theorem off_le {i j : Label} (hne : i ≠ j) :
    contribution m hL v w t ht i j ≤ decay m t i j * (z v w i * z v w j) := by
  rw [off_contribution m hL ht v w hne]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]
  exact le_rfl

theorem diag_le (i : Label) :
    contribution m hL v w t ht i i ≤
      ((1-cStar m) * exp (-t)) * (z v w i * z v w i) := by
  rw [diag_contribution,← sq,mul_comm (1 - cStar m),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (sub_le_self _ (mul_nonneg (gBeta_pos _ _).le (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (c_upper m i) (sq_nonneg _))

end

section

/-! ## Two levels of grouping in the upper estimate -/

variable (U q d : ℝ) (x : Label → ℝ)

/-- Three costs for different fields, opposite spins in one field and one label. -/
def majorant (i j : Label) : ℝ :=
  (U-q) * (if i.2 = j.2 then 0 else x i * x j) +
  (q-d) * (if i = j then 0 else x i * x j) + d * (x i * x j)

theorem majorant_diag (i : Label) : majorant U q d x i i = d * (x i * x i) := by
  simp [majorant]

theorem majorant_pair {i j : Label} (hne : i ≠ j) (he : i.2 = j.2) :
    majorant U q d x i j = q * (x i * x j) := by
  simp only [majorant,hne,he,ite_true,ite_false]
  ring

theorem majorant_other {i j : Label} (he : i.2 ≠ j.2) :
    majorant U q d x i j = U * (x i * x j) := by
  have hn : i ≠ j := fun h => he (congrArg Prod.snd h)
  simp only [majorant,hn,he,ite_false]
  ring

theorem majorant_sum :
    (∑ i, ∑ j, majorant U q d x i j) =
    (U-q) * offSum (fun k l => grouped x k * grouped x l) +
    (q-d) * offSum (fun i j => x i * x j) + d * (∑ i, x i)^2 := by
  simp only [majorant,sum_add_distrib,← Finset.mul_sum]
  rw [grouped_pairs,offSum_ite (fun i j => x i * x j),sq,Finset.sum_mul]

theorem majorant_bound (h : 0 ≤ d ∧ d ≤ q ∧ q ≤ U)
    (hx : 0 ≤ ∑ i, x i) (hx' : (∑ i, x i) ≤ 1) :
    2 * (∑ i, ∑ j, majorant U q d x i j) ≤ 8/5 * U + 1/5 * q + d/5 := by
  obtain ⟨hd,hq,hU⟩ := h
  have h₁ := five_cs (grouped x)
  rw [grouped_total] at h₁
  have hs : (∑ i, x i)^2 ≤ 1 := by nlinarith only [hx,hx']
  have hq₀ := hd.trans hq
  have hU₀ := hq₀.trans hU
  rw [majorant_sum]
  calc
    _ ≤ 2 * ((U-q) * (4/5 * (∑ i, x i)^2) +
        (q-d) * (9/10 * (∑ i, x i)^2) + d * (∑ i, x i)^2) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hU))
          (mul_le_mul_of_nonneg_left (ten_cs x) (sub_nonneg.mpr hq))) le_rfl) (by norm_num)
    _ = (8/5 * U + 1/5 * q + d/5) * (∑ i, x i)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs

end

section

/-! ## The upper bound on the actual ball -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t)
variable (v w : UnitVec (Cfg o))

theorem term_bound (i j : Label) :
    contribution m hL v w t ht i j ≤
      majorant (exp (-cStar m * t)) (exp (-t/2)) ((1-cStar m)*exp (-t)) (z v w) i j := by
  by_cases hn : i = j
  · subst j
    rw [majorant_diag]
    exact diag_le m hL ht v w i
  apply (off_le m hL ht v w hn).trans
  by_cases he : i.2 = j.2
  · rw [majorant_pair _ _ _ _ hn he,decay_same_field m t hn he]
  · rw [majorant_other _ _ _ _ he]
    exact mul_le_mul_of_nonneg_right (decay_le m ht i j)
      (mul_nonneg (z_nonneg _ _ _) (z_nonneg _ _ _))

theorem quad_upper :
    2 * quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤
      8/5 * exp (-cStar m * t) + 1/5 * exp (-t/2) + (1-cStar m)/5 * exp (-t) := by
  rw [sum_contributions,div_mul_eq_mul_div (1-cStar m)]
  refine le_trans ?_ (majorant_bound _ _ _ (z v w) (ordered_factors m ht)
    (sum_nonneg fun i _ => z_nonneg v w i) (total_z hL v w))
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
    sum_le_sum fun j _ => term_bound m hL ht v w i j)) (by norm_num)

theorem upper (o : Torus L) :
    Audit.spectralSup (BallLayers.bath m hL o 1) t ht ≤
      8/5 * exp (-cStar m * t) + 1/5 * exp (-t/2) + (1-cStar m)/5 * exp (-t) :=
  (all_rayleigh_iff m hL o ht _).mpr (quad_upper m hL ht)

end

section

/-! ## A normalized product input on the true centre and boundary -/

theorem root_mass (a : ℝ) (ha : 0 ≤ a) : Complex.normSq (√a : ℂ) = a := by
  rw [Complex.normSq_ofReal,Real.mul_self_sqrt ha]

variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 3 ≤ L)

def centreVec : UnitVec (State (Spin o)) :=
  ⟨fun _ => (√(1/2 : ℝ) : ℂ), by
    have hcard : Fintype.card (State (Spin o)) = 2 := by
      rw [Fintype.card_fun,(geometry o hL).1]
      simp
    simp only [mass,root_mass _ (by norm_num : (0 : ℝ) ≤ 1/2),sum_const,
      card_univ,hcard,nsmul_eq_mul]
    norm_num⟩

/-- Select one actual boundary configuration at each of the five fields. -/
def sample (k : Fin 5) : Fibre o k :=
  ⟨(all_buckets o hL k).choose,(all_buckets o hL k).choose_spec⟩

def rimEntry (τ : State (Rim o)) : ℂ :=
  if τ = (sample o hL (bucket τ)).val then (√(1/5 : ℝ) : ℂ) else 0

theorem rim_at (k : Fin 5) (τ : Fibre o k) :
    rimEntry o hL τ.val = if τ = sample o hL k then (√(1/5 : ℝ) : ℂ) else 0 := by
  rw [rimEntry,τ.property]
  simp only [Subtype.ext_iff]

theorem rim_weight (k : Fin 5) :
    mass (fun τ : Fibre o k => rimEntry o hL τ.val) = 1/5 := by
  rw [mass,sum_eq_single (sample o hL k)]
  · rw [rim_at,ite_eq_left rfl,root_mass _ (by norm_num)]
  · intro τ _ hn
    rw [rim_at,ite_eq_right hn,map_zero]
  · simp

theorem rim_mass : mass (rimEntry o hL) = 1 := by
  rw [mass,← Equiv.sum_comp (Equiv.sigmaFiberEquiv (bucket (o := o)))
    (fun τ => Complex.normSq (rimEntry o hL τ)),Fintype.sum_sigma]
  change (∑ k : Fin 5, mass (fun τ : Fibre o k => rimEntry o hL τ.val)) = 1
  simp_rw [rim_weight]
  norm_num

def rimVec : UnitVec (State (Rim o)) := ⟨rimEntry o hL,rim_mass o hL⟩

def factors : PairVec (State (Spin o)) (State (Rim o)) :=
  (centreVec o hL,rimVec o hL)

def witness : UnitVec (Cfg o) := tensorVec (centreVec o hL) (rimVec o hL)

theorem witness_product : projector (witness o hL) = productInput (factors o hL) := rfl

theorem witness_separable : Separable (projector (witness o hL)) :=
  product_separable (factors o hL)

theorem witness_opp (i : Label) :
    component (opp i) (witness o hL).val = component i (witness o hL).val := rfl

theorem witness_weight (i : Label) :
    mass (component i (witness o hL).val) = 1/10 := by
  change (∑ τ : Fibre o i.2, Complex.normSq
    ((√(1/2 : ℝ) : ℂ) * rimEntry o hL τ.val)) = 1/10
  simp only [map_mul,← Finset.mul_sum]
  change Complex.normSq (√(1/2 : ℝ) : ℂ) *
    mass (fun τ : Fibre o i.2 => rimEntry o hL τ.val) = 1/10
  rw [rim_weight,root_mass _ (by norm_num)]
  norm_num

end

section

/-! ## Evaluation on the product input -/
variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 3 ≤ L)

theorem witness_amp (i : Label) :
    amp (witness o hL) (witness o hL) i = ((1/10 : ℝ) : ℂ) := by
  rw [amp,overlap_self,witness_weight]

theorem witness_z (i : Label) :
    z (witness o hL) (witness o hL) i = 1/10 := by
  rw [z,witness_amp,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]

theorem witness_between (i : Label) :
    between (witness o hL) (witness o hL) i = 1/10 := by
  rw [between,witness_opp]
  exact witness_z o hL i

variable (m : Model) {t : ℝ} (ht : 0 ≤ t)

theorem witness_diag (i : Label) :
    contribution m hL (witness o hL) (witness o hL) t ht i i =
      exp (-t) * ((c m i - c m (opp i)) / 100) := by
  rw [diag_contribution,witness_z,witness_between]
  ring

theorem witness_off {i j : Label} (hn : i ≠ j) :
    contribution m hL (witness o hL) (witness o hL) t ht i j =
      1/100 * decay m t i j := by
  rw [off_contribution m hL ht _ _ hn,witness_amp,witness_amp,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- Cancellation holds within each individual field. -/
theorem diag_cancel (k : Fin 5) :
    (∑ s : Bool, contribution m hL (witness o hL) (witness o hL) t ht (s,k) (s,k)) = 0 := by
  rw [Fintype.sum_bool,witness_diag,witness_diag]
  simp only [opp,Bool.not_true,Bool.not_false]
  ring

theorem witness_eval :
    quad (RadiusOne.Y m hL t ht (projector (witness o hL))) (witness o hL).val =
      1/100 * offSum (decay m t) := by
  let f := contribution m hL (witness o hL) (witness o hL) t ht
  have hd : ∑ i, f i i = 0 := by
    rw [by_field]
    exact sum_eq_zero fun k _ => diag_cancel o hL m ht k
  rw [sum_contributions,← offSum_scale]
  change (∑ i, ∑ j, f i j) = _
  rw [show (∑ i, ∑ j, f i j) = offSum f by rw [offSum,hd,sub_zero]]
  exact le_antisymm (offSum_mono fun i j hn => (witness_off o hL m ht hn).le)
    (offSum_mono fun i j hn => (witness_off o hL m ht hn).ge)

theorem witness_lower :
    9/5 * exp (-t/2) ≤
    2 * quad (RadiusOne.Y m hL t ht (projector (witness o hL))) (witness o hL).val := by
  rw [witness_eval]
  linarith only [jensen_pairs m t]

theorem sep_lower :
    9/5 * exp (-t/2) ≤ sepDistance (BallLayers.bath m hL o 1) t ht :=
  (witness_lower o hL m ht).trans
    ((sep_rayleigh_iff m hL o ht _).mp le_rfl (factors o hL) (witness o hL))

theorem lower :
    9/5 * exp (-t/2) ≤ Audit.spectralSup (BallLayers.bath m hL o 1) t ht :=
  (sep_lower o hL m ht).trans (sep_le_all m hL o ht)

end

section

/-! ## Equal frequencies on distinct labels -/

variable (m : Model)

/-- Cross-spin frequency collisions are allowed for every field pair. -/
theorem collision_iff {i j : Label} (hn : i ≠ j) :
    omegaAt m i = omegaAt m j ↔ i.1 ≠ j.1 ∧
      2*m.h + m.J*(field i.2 + field j.2) = 0 := by
  rcases i with ⟨s,k⟩
  rcases j with ⟨r,l⟩
  by_cases hs : s = r
  · subst r
    have hk : k ≠ l := fun h => hn (congrArg (fun a => (s,a)) h)
    have hp : -2 * physical s ≠ 0 := by cases s <;> norm_num [physical]
    constructor
    · intro he
      have he' : m.h + m.J * field k = m.h + m.J * field l :=
        mul_left_cancel₀ hp he
      exact (hk (field_inj (mul_left_cancel₀ m.ferromagnetic.ne' (add_left_cancel he')))).elim
    · exact fun h => (h.1 rfl).elim
  · have hr : physical r = -physical s := by
      cases r <;> cases s <;> simp_all [physical]
    change -2 * physical s * (m.h + m.J * field k) =
      -2 * physical r * (m.h + m.J * field l) ↔
      s ≠ r ∧ 2*m.h + m.J * (field k + field l) = 0
    rw [hr,and_iff_right hs]
    cases s <;> norm_num [physical] <;> constructor <;> intro h <;> linarith only [h]

variable {L : ℕ} [NeZero L] {o : Torus L} (hL : 3 ≤ L)

/-- At a collision the gain still separates the labels. The off-diagonal
decay specializes to one rate, for every density matrix. -/
theorem collision_block (x y : Cfg o) (hn : label x ≠ label y)
    (he : frequency m (center o) x = frequency m (center o) y)
    {t : ℝ} (ht : 0 ≤ t) (R : DensityMatrix (Cfg o)) :
    (label x).1 ≠ (label y).1 ∧
    (jumpXY (BallLayers.bath m hL o 1) (center o)).label x ≠
      (jumpXY (BallLayers.bath m hL o 1) (center o)).label y ∧
    block (label x) (label y) (RadiusOne.Y m hL t ht R) =
      exp (-c m (label x) * t) • block (label x) (label y) R.val := by
  rw [frequency_label m hL,frequency_label m hL] at he
  have hc : c m (label x) = c m (label y) := congrArg (gBeta m.β) he
  refine ⟨((collision_iff m hn).mp he).1,mt (jump_label m hL x y).mp hn,?_⟩
  rw [Y_off m hL ht R hn,← hc,add_self_div_two]

end

section

/-! ## Appendix B, equation (14) -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

include ht in
/-- A single product input works for all inverse temperatures and all times. -/
theorem product_lower :
    9/5 * exp (-t/2) ≤ atState (BallLayers.bath m hL o 1) t
      (functional (productInput (factors o hL))) := by
  rw [spectral_error _ ht,← witness_product]
  exact (witness_lower o hL m ht).trans
    ((pure_rayleigh m hL ht (witness o hL)).2 (Set.mem_range_self (witness o hL)))

theorem eq14_spectral :
    9/5 * exp (-t/2) ≤ Audit.spectralSup (BallLayers.bath m hL o 1) t ht ∧
    Audit.spectralSup (BallLayers.bath m hL o 1) t ht ≤
      8/5 * exp (-cStar m*t) + 1/5 * exp (-t/2) + (1-cStar m)/5 * exp (-t) :=
  ⟨lower o hL m ht,upper m hL ht o⟩

include ht in
/-- Equation (14) with the original full trace norm over all input states. -/
theorem eq14 :
    9/5 * exp (-t/2) ≤ ballDistance m hL o 1 0 le_rfl t ∧
    ballDistance m hL o 1 0 le_rfl t ≤
      8/5 * exp (-cStar m*t) + 1/5 * exp (-t/2) + (1-cStar m)/5 * exp (-t) := by
  have he : ballDistance m hL o 1 0 le_rfl t =
      Audit.spectralSup (BallLayers.bath m hL o 1) t ht := matrix_supremum _ ht
  rw [he]
  exact eq14_spectral m hL o ht

theorem eq14_zero :
    9/5 ≤ ballDistance m hL o 1 0 le_rfl 0 ∧
    ballDistance m hL o 1 0 le_rfl 0 ≤ 2 - cStar m / 5 := by
  have h := eq14 m hL o (le_refl 0)
  norm_num at h
  constructor <;> linarith only [h.1,h.2]

include ht in
/-- The specialization of (14) at zero inverse temperature. -/
theorem eq14_beta_zero (hb : m.β = 0) :
    9/5 * exp (-t/2) ≤ ballDistance m hL o 1 0 le_rfl t ∧
    ballDistance m hL o 1 0 le_rfl t ≤ 9/5 * exp (-t/2) + 1/10 * exp (-t) := by
  obtain ⟨hl,hu⟩ := eq14 m hL o ht
  have hc : cStar m = 1/2 := by norm_num [cStar_formula,hb]
  rw [hc,show -(1/2 : ℝ)*t = -t/2 by ring] at hu
  exact ⟨hl,by linarith only [hu]⟩

end

end
end IsingGraphBalls.OneBounds
