import IsingGraphBalls_B17

/-!
# Batch 18. The two-layer estimate for the Ising graph ball

Rapid mixing on graph balls of the two-dimensional Ising torus, v6.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* constant_order specializes the B10 certificate to scalar weights.
* inner_order and outer_order discharge both tests from B17.
* coherence_layers uses B16 on individual words. layer_comparison uses
  the direct marked argument and the matrix supremum.
* equation_six gives Proposition 5, equation (6), with the two sums
  displayed in the statement, for every radius at least two.
* F_le_saving, F_le_three_halves and F_full concern the normalization
  in Appendix B. The denominator is the number of active sites.
-/

set_option autoImplicit false
namespace IsingGraphBalls.LayerBound
open Finset Real Gibbs Dynamics Davies Audit WeightedPinching WeightedHistory BallLayers
open scoped Classical ComplexOrder
noncomputable section

/-! ## Constant weights in the B10 order inequality -/

section Constant

/-- For a constant charge B10's sufficient condition reduces to one
scalar inequality. This equivalence concerns the criterion itself. -/
theorem constant_criterion (J : Type) [Fintype J] {c : ℝ} (hc : 0 ≤ c) :
    Criterion (fun _ : J => c) ↔
      2 * ((Fintype.card J : ℝ) - 1) ≤ (Fintype.card J : ℝ) * c := by
  simp only [Criterion, sum_const, card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt hc]
  constructor <;> intro h <;> linarith only [h]

theorem constant_charge {J W : Type} (l : W → J) {c : ℝ} (hc : 0 ≤ c) :
    charge l (fun _ => c) = c • eye W := by
  funext x y
  simp only [charge, sandwich, Real.mul_self_sqrt hc, Pi.smul_apply]

/-- The label map need not be onto. Empty blocks are allowed. -/
theorem constant_order {J W : Type} [Fintype J] [Fintype W]
    (l : W → J) {c : ℝ} (hc : 0 ≤ c)
    (h : 2 * ((Fintype.card J : ℝ) - 1) ≤ (Fintype.card J : ℝ) * c)
    {O : Mat W} (ho : Bound O 1) :
    Pos (c • eye W + (O - pinch l O)) ∧ Pos (c • eye W - (O - pinch l O)) := by
  have he := dual_order l (fun _ => c) (fun _ => hc) ((constant_criterion J hc).mpr h) ho
  rw [constant_charge l hc] at he
  exact he

theorem spin_order {W : Type} [Fintype W] (l : W → Bool) {O : Mat W} (ho : Bound O 1) :
    Pos (eye W + (O - pinch l O)) ∧ Pos (eye W - (O - pinch l O)) := by
  simpa only [one_smul] using
    constant_order l (c := 1) zero_le_one (by norm_num) ho

def outerCost (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)

theorem outerCost_nonneg (n : ℕ) : 0 ≤ outerCost n := by
  unfold outerCost
  positivity

theorem outerCost_identity (n : ℕ) :
    ((n : ℝ) + 1) * outerCost n = 2 * (n : ℝ) := by
  rw [outerCost, mul_div_cancel₀ _ (by positivity)]

/-- A pinching with n+1 possible field labels costs 2n/(n+1). -/
theorem field_order {W : Type} [Fintype W] {n : ℕ} (l : W → Fin (n+1))
    {O : Mat W} (ho : Bound O 1) :
    Pos (outerCost n • eye W + (O - pinch l O)) ∧
      Pos (outerCost n • eye W - (O - pinch l O)) := by
  apply constant_order l (outerCost_nonneg n) _ ho
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    outerCost_identity]

/-- At q=0 the remaining label is binary. At positive q it is the field. -/
def siteCost (n : ℕ) : ℝ := if n = 0 then 1 else outerCost n

@[simp] theorem siteCost_zero : siteCost 0 = 1 := by simp [siteCost]

theorem siteCost_pos_index {n : ℕ} (hn : 0 < n) : siteCost n = outerCost n :=
  ite_eq_right hn.ne'

theorem siteCost_ge_one (n : ℕ) : 1 ≤ siteCost n := by
  by_cases h : n = 0
  · simp [h]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero h
  rw [siteCost_pos_index hn, outerCost, le_div_iff₀ (by positivity)]
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [he]

theorem siteCost_le_three_halves {n : ℕ} (hn : n ≤ 3) : siteCost n ≤ 3/2 := by
  by_cases h : n = 0
  · norm_num [h]
  rw [siteCost_pos_index (Nat.pos_of_ne_zero h), outerCost, div_le_iff₀ (by positivity)]
  have he : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [he]

end Constant

/-! ## The two tests on actual ball configurations -/

-- Keep the same instance for a frozen configuration as in B16 and B17.
local instance boundaryDec {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

section Tests
variable {L : ℕ} {o : Torus L} {r : ℕ}

def layerWeight (o : Torus L) (r : ℕ) (i : Site o r) (_τ : State (Boundary o r)) : ℝ :=
  siteCost (BallLayers.q i)

theorem weight_ge_one (i : Site o r) (τ : State (Boundary o r)) :
    1 ≤ layerWeight o r i τ := siteCost_ge_one _

theorem weight_nonneg (i : Site o r) (τ : State (Boundary o r)) :
    0 ≤ layerWeight o r i τ := zero_le_one.trans (weight_ge_one i τ)

theorem scalar_diagonal {d : Site o r → State (Boundary o r) → ℝ}
    (i : Site o r) {c : ℝ} (hc : 0 ≤ c) (h : ∀ τ, d i τ = c) :
    WeightedHistory.diagonal d i = c • eye (BallConfig o r) := by
  unfold WeightedHistory.diagonal
  rw [show d i = fun _ => c from funext h]
  exact constant_charge _ hc

theorem weight_diagonal (i : Site o r) :
    WeightedHistory.diagonal (layerWeight o r) i = siteCost (BallLayers.q i) • eye (BallConfig o r) :=
  scalar_diagonal i (zero_le_one.trans (siteCost_ge_one _)) (fun _ => rfl)

variable [NeZero L]

/-- Also applies when the outer weights depend on the frozen spins. -/
theorem inner_of_unit {d : Site o r → State (Boundary o r) → ℝ}
    (hu : ∀ i, BallLayers.q i = 0 → ∀ τ, d i τ = 1) : InnerTest d := by
  intro i hi O ho
  rw [scalar_diagonal i zero_le_one (hu i hi), one_smul]
  exact spin_order (spinLabel i) ho

theorem inner_order (o : Torus L) (r : ℕ) : InnerTest (layerWeight o r) := by
  apply inner_of_unit
  intro i hi τ
  simp only [layerWeight, hi, siteCost_zero]

/-- All q_i+1 labels can be used at once. The same H works even on entries
connecting different values of otherFields. -/
theorem outer_order (o : Torus L) (r : ℕ) : OuterTest (layerWeight o r) := by
  intro i hi O ho
  refine ⟨O - pinch (fieldLabel i) O, fun _ _ _ => rfl, ?_⟩
  rw [weight_diagonal, siteCost_pos_index hi]
  exact field_order (fieldLabel i) ho

theorem local_layers (m : Model) (hL : 3 ≤ L) (hr : 2 ≤ r) :
    LocalBound (bath m hL o r) (layerWeight o r) aligned :=
  reduce_local m hL hr weight_ge_one (inner_order o r) (outer_order o r)

/-- Equation (8) for these specific weights, with no order hypotheses. -/
theorem word_layers (m : Model) (hL : 3 ≤ L) (hr : 2 ≤ r)
    (ρ : Density (BallConfig o r)) (t : ℝ) :
    WordBound (bath m hL o r) (layerWeight o r) ρ t :=
  eq8_of_tests m hL hr weight_ge_one (inner_order o r) (outer_order o r) ρ t

end Tests

/-! ## Counting the two layers without discarding their multiplicities -/

section Counts
variable {L : ℕ} [NeZero L]

def innerSites (o : Torus L) (r : ℕ) : Finset (Site o r) :=
  univ.filter fun i => BallLayers.q i = 0

def outerSites (o : Torus L) (r : ℕ) : Finset (Site o r) :=
  univ.filter fun i => 0 < BallLayers.q i

def layerSum (o : Torus L) (r : ℕ) : ℝ :=
  ∑ i : Site o r, siteCost (BallLayers.q i)

theorem weight_sum (o : Torus L) (r : ℕ) (τ : State (Boundary o r)) :
    (∑ i, layerWeight o r i τ) = layerSum o r := rfl

theorem outer_complement (o : Torus L) (r : ℕ) :
    outerSites o r = univ.filter (fun i : Site o r => ¬BallLayers.q i = 0) := by
  ext i
  simp [outerSites, Nat.pos_iff_ne_zero]

theorem card_layers (o : Torus L) (r : ℕ) :
    (innerSites o r).card + (outerSites o r).card = Fintype.card (Site o r) := by
  rw [innerSites, outer_complement, card_filter_add_card_filter_not, card_univ]

theorem layer_formula (o : Torus L) (r : ℕ) :
    layerSum o r = ((innerSites o r).card : ℝ) +
      ∑ i ∈ outerSites o r, 2 * (BallLayers.q i : ℝ) / ((BallLayers.q i : ℝ) + 1) := by
  unfold layerSum
  simp only [siteCost]
  rw [sum_ite, sum_const, nsmul_eq_mul, mul_one, outer_complement]
  rfl

theorem active_card_pos (o : Torus L) {r : ℕ} (hr : 1 ≤ r) :
    0 < (Fintype.card (Site o r) : ℝ) := by
  have h : Nonempty (Site o r) := ⟨⟨o, center_active o hr⟩⟩
  exact_mod_cast Fintype.card_pos_iff.mpr h

theorem inner_nonempty (o : Torus L) {r : ℕ} (hr : 2 ≤ r) : (innerSites o r).Nonempty := by
  let i : Site o r := ⟨o, center_active o (by omega)⟩
  exact ⟨i, mem_filter.mpr ⟨mem_univ i, center_q hr i rfl⟩⟩

theorem layer_lower (o : Torus L) (r : ℕ) :
    (Fintype.card (Site o r) : ℝ) ≤ layerSum o r := by
  calc
    _ = ∑ _i : Site o r, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun _ _ => siteCost_ge_one _

theorem layer_upper (o : Torus L) {r : ℕ} (hr : 2 ≤ r) :
    layerSum o r ≤ (innerSites o r).card + (3/2:ℝ) * (outerSites o r).card := by
  rw [layer_formula]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i ∈ outerSites o r, (3/2:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hp : 0 < BallLayers.q i := (mem_filter.mp hi).2
      have h := siteCost_le_three_halves (q_le_three hr i)
      rw [siteCost_pos_index hp] at h
      exact h
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Each q=0 site saves one half compared with the uniform 3/2 bound. -/
theorem layer_saving (o : Torus L) {r : ℕ} (hr : 2 ≤ r) :
    layerSum o r ≤ 3/2 * Fintype.card (Site o r) - (innerSites o r).card / 2 := by
  have h := layer_upper o hr
  rw [← card_layers o r, Nat.cast_add]
  linarith only [h]

theorem layer_strict (o : Torus L) {r : ℕ} (hr : 2 ≤ r) :
    layerSum o r < 3/2 * Fintype.card (Site o r) := by
  have hi : (0:ℝ) < (innerSites o r).card := by
    exact_mod_cast card_pos.mpr (inner_nonempty o hr)
  exact (layer_saving o hr).trans_lt (sub_lt_self _ (half_pos hi))

theorem full_sum (o : Torus L) {r : ℕ} (hf : diam L ≤ r) :
    layerSum o r = (Fintype.card (Site o r) : ℝ) := by
  simp [layerSum, full_q hf]

end Counts

/-! ## Coherence and the spectral distance of v6 -/

section Distance
variable {L : ℕ} [NeZero L]

/-- The single-site lower rate used throughout revision 6. -/
def cStar (m : Model) : ℝ := 1 / cost m

theorem cStar_formula (m : Model) :
    cStar m = 1 / (1 + Real.exp (2 * m.β * (4 * m.J + |m.h|))) := rfl

theorem summed_diagonal (o : Torus L) (r : ℕ) :
    ∑ i, WeightedHistory.diagonal (layerWeight o r) i =
      layerSum o r • eye (BallConfig o r) := by
  simp only [weight_diagonal, layerSum, sum_smul]

variable (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

/-- First route, for a single input. Use the actual word inequality in B16. -/
theorem coherence_layers (hr : 2 ≤ r) (ρ : Density (BallConfig o r))
    {t : ℝ} (ht : 0 ≤ t) :
    coherence (bath m hL o r) ρ t ≤ Real.exp (-cStar m * t) * layerSum o r := by
  have h := eq8_to_eq9 (bath m hL o r) rfl (layerWeight o r) ρ ht
    (word_layers m hL hr ρ t)
  rw [summed_diagonal, map_smul, smul_eq_mul, ρ.unit, mul_one] at h
  exact h

/-- Second route, via the marked semigroup and the actual matrix supremum.
Both estimates use the full trace norm. -/
theorem layer_comparison (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ Audit.spectralSup (bath m hL o r) t ht ∧
    Audit.spectralSup (bath m hL o r) t ht ≤
      2 * classicalMax m hL o r t + Real.exp (-cStar m * t) * layerSum o r := by
  have h := weighted_ball_comparison m hL o r (d := layerWeight o r)
    weight_nonneg ht (fun τ => (weight_sum o r τ).le) (ball_reach m hL o r)
    (local_layers m hL hr)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  change layerSum o r * Real.exp (-cStar m * t) + 2 * classicalMax m hL o r t = _
  rw [mul_comm (layerSum o r), add_comm]

/-- Proposition 5, equation (6), including balls covering the whole torus.
All local order and support conditions have been discharged. -/
theorem equation_six (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    Audit.spectralSup (ballBath m hL o r 0 le_rfl) t ht ≤ 2 * classicalMax m hL o r t +
      Real.exp (-(1 / (1 + Real.exp (2 * m.β * (4 * m.J + |m.h|)))) * t) *
        (((univ.filter (fun i : Site o r => BallLayers.q i = 0)).card : ℝ) +
          ∑ i : Site o r with 0 < BallLayers.q i,
            2 * (BallLayers.q i : ℝ) / ((BallLayers.q i : ℝ) + 1)) := by
  have h := (layer_comparison m hL o r hr ht).2
  rw [layer_formula] at h
  exact h

end Distance

/-! ## The normalized quantity of Appendix B -/

section Ratio
variable {L : ℕ} [NeZero L]

theorem active_of_two (o : Torus L) {r : ℕ} (hr : 2 ≤ r) : Nonempty (Site o r) :=
  ⟨⟨o, center_active o (by omega)⟩⟩

theorem two_of_full (hL : 3 ≤ L) (o : Torus L) {r : ℕ} (hf : ∀ x, Ball o r x) :
    2 ≤ r := by
  have h := (full_iff o r).mp hf
  unfold diam at h
  omega

variable (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

/-- The full trace norm, with the classical term subtracted before scaling.
Keep the domain V ≠ ∅ explicit even when using this definition at radius one. -/
def F (t : ℝ) (ht : 0 ≤ t) (_hV : Nonempty (Site o r)) : ℝ :=
  Real.exp (cStar m * t) *
    (Audit.spectralSup (bath m hL o r) t ht - 2 * classicalMax m hL o r t) /
      Fintype.card (Site o r)

theorem F_nonneg {t : ℝ} (ht : 0 ≤ t) (hV : Nonempty (Site o r)) :
    0 ≤ F m hL o r t ht hV := by
  have h := distance_lower (ballBath m hL o r 0 le_rfl) ht
  rw [max_classical, matrix_supremum _ ht] at h
  exact div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr h)) (Nat.cast_nonneg _)

/-- Convert a bound on F into a comparison estimate or conversely. -/
theorem F_le_iff {t b : ℝ} (ht : 0 ≤ t) (hV : Nonempty (Site o r)) :
    F m hL o r t ht hV ≤ b ↔
    Audit.spectralSup (bath m hL o r) t ht ≤ 2 * classicalMax m hL o r t +
      Real.exp (-cStar m * t) * (b * Fintype.card (Site o r)) := by
  have hv : 0 < (Fintype.card (Site o r) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hV
  rw [F, div_le_iff₀ hv, ← sub_le_iff_le_add', neg_mul, exp_neg, le_inv_mul_iff₀ (exp_pos _)]

/-- Apply equation (6) before relaxing the individual costs. -/
theorem F_le_layers (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) ≤ layerSum o r / Fintype.card (Site o r) := by
  have hv := active_card_pos o (show 1 ≤ r by omega)
  rw [F_le_iff, div_mul_cancel₀ _ hv.ne', layer_formula]
  exact equation_six m hL o r hr ht

theorem F_le_saving (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) ≤
      3/2 - (innerSites o r).card / (2 * (Fintype.card (Site o r) : ℝ)) := by
  have hv := active_card_pos o (show 1 ≤ r by omega)
  apply (F_le_layers m hL o r hr ht).trans
  rw [div_le_iff₀ hv, sub_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hv.ne']
  exact layer_saving o hr

theorem F_lt_three_halves (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) < 3/2 :=
  (F_le_layers m hL o r hr ht).trans_lt
    ((div_lt_iff₀ (active_card_pos o (by omega : 1 ≤ r))).mpr (layer_strict o hr))

theorem F_le_three_halves (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) ≤ 3/2 :=
  (F_lt_three_halves m hL o r hr ht).le

/-- The gap from 9/5 is uniform on the entire subfamily r ≥ 2. -/
theorem F_gap (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    3/10 ≤ 9/5 - F m hL o r t ht (active_of_two o hr) := by
  linarith only [F_le_three_halves m hL o r hr ht]

/-- When the ball covers the torus every weight is one. -/
theorem F_full (hf : ∀ x, Ball o r x) {t : ℝ} (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o (two_of_full hL o hf)) ≤ 1 := by
  have hr := two_of_full hL o hf
  have hv := active_card_pos o (show 1 ≤ r by omega)
  have h := F_le_layers m hL o r hr ht
  rw [full_sum o ((full_iff o r).mp hf), div_self hv.ne'] at h
  exact h

theorem full_comparison (hf : ∀ x, Ball o r x) {t : ℝ} (ht : 0 ≤ t) :
    Audit.spectralSup (ballBath m hL o r 0 le_rfl) t ht ≤ 2 * classicalMax m hL o r t +
      Real.exp (-cStar m * t) * Fintype.card (Site o r) := by
  have h := F_full m hL o r hf ht
  rw [F_le_iff, one_mul] at h
  exact h

end Ratio

/-! ## The full torus, stated using the exact diameter -/

section FullTorus
variable {L : ℕ} [NeZero L]

theorem full_card (o : Torus L) {r : ℕ} (hf : 2 * (L / 2) ≤ r) :
    Fintype.card (Site o r) = L ^ 2 := by
  calc
    _ = Fintype.card (Torus L) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv (full_active o hf))
    _ = L ^ 2 := by
      change Fintype.card (ZMod L × ZMod L) = _
      rw [Fintype.card_prod, ZMod.card, sq]

theorem full_boundary_empty (o : Torus L) {r : ℕ} (hf : 2 * (L / 2) ≤ r) :
    IsEmpty (Boundary o r) :=
  ⟨fun a => a.property.2 (full_active o hf a.val)⟩

theorem full_torus_bound (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
    (hf : 2 * (L / 2) ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    Audit.spectralSup (ballBath m hL o r 0 le_rfl) t ht ≤
      2 * classicalMax m hL o r t + Real.exp (-cStar m * t) * (L : ℝ)^2 := by
  have h := full_comparison m hL o r ((full_iff o r).mpr hf) ht
  rw [full_card o hf, Nat.cast_pow] at h
  exact h

end FullTorus

end
end IsingGraphBalls.LayerBound
