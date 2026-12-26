import IsingGraphBalls_B19

/-!
# Batch 20. Weighted pinching on the four arms of a radius-two ball

Rapid mixing on graph balls of the two-dimensional Ising torus, v6, Appendix A.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* geometry_three, geometry_four and geometry_large separate the three sizes.
  arm_rim and arm_field use the actual torus and the frozen field of B17.
  realize_iff checks the only identification at period four.
* field_embedding gives the four-, three- or two-label certificate on a
  fixed block. assemble_order patches the dual inequalities by extreme flags.
* both_totals bounds the two tables pointwise. table_endpoints realizes
  the two budgets at one configuration, without a claim of optimality for F.
* word_prices and matrix_prices give (8) and (9) for these weights.
* F_two and comparison_two_tables give the two radius-two bounds for the
  balanced bath. The large-radius branch is in B19.
* F_four_unit is an additional bound from the even parity of the total
  count at period four. Its proof does not require either price table.
-/

set_option autoImplicit false
namespace IsingGraphBalls.FourArms
open Finset Real Gibbs Dynamics Davies Audit WeightedPinching WeightedHistory BallLayers LayerBound LargeBalls
open scoped Classical ComplexOrder
noncomputable section

/-! ## Four cyclic directions and the five actual active sites -/

abbrev Arm := Fin 4

def dir : Arm → Point := ![(1,0),(0,1),(-1,0),(0,-1)]
def tip (i : Arm) : Point := dir i + dir i
def corner (i : Arm) : Point := dir i + dir (i+1)

theorem dir_small : ∀ i, supNorm (dir i) ≤ 1 := by decide
theorem dir_unit : ∀ i, l1 (dir i) = 1 := by decide
theorem dir_inj : ∀ i j, dir i = dir j → i = j := by decide
theorem tip_length : ∀ i, l1 (tip i) = 2 := by decide
theorem corner_length : ∀ i, l1 (corner i) = 2 := by decide

theorem prev_corner : ∀ i : Arm, corner (i+3) = dir i + dir (i+3) := by decide
theorem arm_ne : ∀ i : Arm, i+1 ≠ i ∧ i+2 ≠ i ∧ i+3 ≠ i := by decide
theorem back_next : ∀ i : Arm, i+1+3 = i := by decide

section Sites
variable {L : ℕ} [NeZero L] (o : Torus L)

def centerSite : Site o 2 := ⟨o, center_active o (by decide)⟩

omit [NeZero L] in
theorem proper_two (hL : 4 ≤ L) : 2 < diam L := by unfold diam; omega

theorem arm_level (hL : 4 ≤ L) (i : Arm) : radius o (project o (dir i)) = 1 := by
  have hu := dir_unit i
  simp only [l1, Int.abs_eq_natAbs] at hu
  rw [radius_project _ _ (by omega) (by omega)]
  omega

def arm (hL : 4 ≤ L) (i : Arm) : Site o 2 :=
  ⟨project o (dir i), (active_radius _ _ _).mpr (Or.inr (by rw [arm_level o hL]; decide))⟩

theorem arm_injective (hL : 4 ≤ L) : Function.Injective (arm o hL) := by
  intro i j h
  exact dir_inj i j (project_inj (z := o) (by omega : (2:ℤ)*1 < L)
    (dir_small i) (dir_small j) (congrArg Subtype.val h))

theorem arm_not_center (hL : 4 ≤ L) (i : Arm) : arm o hL i ≠ centerSite o := by
  intro he
  have h : project o (dir i) = o := congrArg Subtype.val he
  have := (radius_zero o _).mpr h
  have := arm_level o hL i
  omega

theorem card_active_two (hL : 4 ≤ L) : Fintype.card (Site o 2) = 5 := by
  have hp := proper_two hL
  rw [← card_layers, p_eq o (s := 1) hp (by decide) (by omega),
    outer_card o (s := 1) hp, level_card_eq o (by decide) (by omega)]

theorem site_set (hL : 4 ≤ L) :
    univ = insert (centerSite o) (univ.image (arm o hL)) := by
  have hn : centerSite o ∉ univ.image (arm o hL) := by
    simp only [mem_image, not_exists]
    exact fun i h => arm_not_center o hL i h.2
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_insert_of_notMem hn, card_image_of_injective _ (arm_injective o hL),
    card_univ, card_univ, card_active_two o hL, Fintype.card_fin]

theorem site_cases (hL : 4 ≤ L) (x : Site o 2) :
    x = centerSite o ∨ ∃ i, arm o hL i = x := by
  have h := mem_univ x
  rw [site_set o hL] at h
  simpa only [mem_insert, mem_image, mem_univ, true_and] using h

theorem site_sum (hL : 4 ≤ L) (f : Site o 2 → ℝ) :
    (∑ x, f x) = f (centerSite o) + ∑ i, f (arm o hL i) := by
  have hn : centerSite o ∉ univ.image (arm o hL) := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact arm_not_center o hL i e
  rw [site_set o hL, sum_insert hn, sum_image (arm_injective o hL).injOn]

end Sites

/-! ## Identifications at the rim -/

section Rim
variable {L : ℕ} [NeZero L] (o : Torus L)

def axial (o : Torus L) (i : Arm) := project o (tip i)
def shared (o : Torus L) (i : Arm) := project o (corner i)

omit [NeZero L] in
theorem erase_origin (u v : Point) :
    project o u = project o v ↔ project (0 : Torus L) u = project 0 v := by
  simp [project]

omit [NeZero L] in
theorem project_two_inj (hL : 5 ≤ L) {u v : Point} (hu : l1 u = 2) (hv : l1 v = 2) :
    project o u = project o v ↔ u = v := by
  refine ⟨project_inj (by omega : (2:ℤ)*2 < L) ?_ ?_, congrArg _⟩ <;>
    simp only [l1, supNorm, abs_eq_max_neg] at * <;> omega

omit [NeZero L] in
theorem axial_eq (hL : 4 ≤ L) (i j : Arm) :
    axial o i = axial o j ↔ i = j ∨ (L = 4 ∧ j = i+2) := by
  unfold axial
  rcases eq_or_lt_of_le hL with he|ht
  · subst L
    rw [erase_origin]
    exact (by decide : ∀ a b : Arm,
      project (0 : Torus 4) (tip a) = project 0 (tip b) ↔ a = b ∨ (4 = 4 ∧ b = a+2)) i j
  · rw [project_two_inj o ht (tip_length i) (tip_length j)]
    simp only [show L ≠ 4 by omega, false_and, or_false]
    exact (by decide : ∀ a b : Arm, tip a = tip b ↔ a = b) i j

omit [NeZero L] in
theorem shared_eq (hL : 4 ≤ L) (i j : Arm) :
    shared o i = shared o j ↔ i = j := by
  unfold shared
  rcases eq_or_lt_of_le hL with he|ht
  · subst L
    rw [erase_origin]
    exact (by decide : ∀ a b : Arm,
      project (0 : Torus 4) (corner a) = project 0 (corner b) ↔ a = b) i j
  · rw [project_two_inj o ht (corner_length i) (corner_length j)]
    exact (by decide : ∀ a b : Arm, corner a = corner b ↔ a = b) i j

omit [NeZero L] in
theorem axial_ne_shared (hL : 4 ≤ L) (i j : Arm) :
    axial o i ≠ shared o j := by
  unfold axial shared
  rcases eq_or_lt_of_le hL with he|ht
  · subst L
    rw [ne_eq, erase_origin]
    exact (by decide : ∀ a b : Arm,
      project (0 : Torus 4) (tip a) ≠ project 0 (corner b)) i j
  · rw [ne_eq, project_two_inj o ht (tip_length i) (corner_length j)]
    exact (by decide : ∀ a b : Arm, tip a ≠ corner b) i j

theorem on_rim (hL : 4 ≤ L) {u : Point} (hu : l1 u = 2) :
    Ball o 2 (project o u) ∧ ¬Active o 2 (project o u) := by
  simp only [l1, Int.abs_eq_natAbs] at hu
  rw [boundary_radius, radius_project _ _ (by omega) (by omega)]
  exact ⟨proper_two hL, by omega⟩

theorem boundary_card (hL : 4 ≤ L) :
    Fintype.card (Boundary o 2) = if L = 4 then 6 else 8 := by
  have h : Fintype.card (Boundary o 2) = (level o 2).card := by
    unfold Dynamics.Boundary
    rw [Fintype.card_subtype]
    congr 1
    ext x
    rw [mem_filter, mem_level, boundary_radius]
    simp only [mem_univ, proper_two hL, true_and]
  rw [h]
  split
  · subst L
    have hc := level_mid o (by decide)
    exact hc
  · rw [level_card_eq o (by decide) (by omega)]

end Rim

section Fields
variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 4 ≤ L)

omit [NeZero L] in
theorem rim_distinct (h : 4 ≤ L) (i : Arm) :
    axial o i ∉ ({shared o i, shared o (i+3)} : Finset _) ∧ shared o i ≠ shared o (i+3) := by
  exact ⟨by simp [axial_ne_shared o h],
    fun e => (arm_ne i).2.2 ((shared_eq o h _ _).mp e).symm⟩

/-- Each arm has three distinct frozen neighbours even when opposite arms
see the same axial vertex. -/
theorem arm_rim (i : Arm) :
    frozenNear (arm o hL i) = {axial o i, shared o i, shared o (i+3)} := by
  have step (j : Arm) (hu : l1 (dir i + dir j) = 2) :
      project o (dir i + dir j) ∈ frozenNear (arm o hL i) := by
    apply mem_filter.mpr
    refine ⟨mem_near.mpr ⟨dir j, dir_unit j, (project_add o _ _).symm⟩, on_rim o hL hu⟩
  have ha : axial o i ∈ frozenNear (arm o hL i) := step i (tip_length i)
  have hb : shared o i ∈ frozenNear (arm o hL i) := step (i+1) (corner_length i)
  have hc : shared o (i+3) ∈ frozenNear (arm o hL i) := by
    rw [shared, prev_corner]
    exact step (i+3) (by rw [← prev_corner, corner_length])
  obtain ⟨hd,hn⟩ := rim_distinct o hL i
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  · rw [card_insert_of_notMem hd, card_pair hn]
    exact q_le_three (by decide) (arm o hL i)

theorem arm_q (i : Arm) : BallLayers.q (arm o hL i) = 3 := by
  obtain ⟨hd,hn⟩ := rim_distinct o hL i
  rw [BallLayers.q, arm_rim, card_insert_of_notMem hd, card_pair hn]

def ySpin (i : Arm) (τ : State (Boundary o 2)) : Bool := freeze τ (axial o i)
def zSpin (i : Arm) (τ : State (Boundary o 2)) : Bool := freeze τ (shared o i)

theorem arm_field (i : Arm) (τ : State (Boundary o 2)) :
    fieldOnRim (arm o hL i) τ = physical (ySpin o i τ) +
      physical (zSpin o i τ) + physical (zSpin o (i+3) τ) := by
  obtain ⟨hd,hn⟩ := rim_distinct o hL i
  rw [field_sum, arm_rim, sum_insert hd, sum_pair hn, ← add_assoc]
  rfl

theorem axial_four (a : Torus 4) (i : Arm) (τ : State (Boundary a 2)) :
    ySpin a (i+2) τ = ySpin a i τ := by
  have he := (axial_eq a (by decide) i (i+2)).mpr (Or.inr ⟨rfl,rfl⟩)
  rw [ySpin, ySpin, he]

omit [NeZero L] in
theorem axial_distinct (h : 5 ≤ L) : Function.Injective (axial o) := by
  intro i j he
  exact ((axial_eq o (by omega) i j).mp he).resolve_right (by omega)

end Fields

/-! ## Exactly which axial and diagonal assignments are possible -/

section Assignments
variable {L : ℕ} [NeZero L] (o : Torus L)

/-- The constraint on opposite axial spins is the only relation needed to
realize arbitrary spin data at the eight named positions. -/
theorem realize_iff (hL : 4 ≤ L) (Y Z : Arm → Bool) :
    (∃ τ : State (Boundary o 2), (∀ i, ySpin o i τ = Y i) ∧
      (∀ i, zSpin o i τ = Z i)) ↔ (L = 4 → ∀ i, Y (i+2) = Y i) := by
  constructor
  · rintro ⟨τ,hY,_⟩ rfl i
    rw [← hY, ← hY, axial_four]
  intro h
  let f (a : Torus L) : Bool :=
    if hy : ∃ i, axial o i = a then Y hy.choose
    else if hz : ∃ i, shared o i = a then Z hz.choose else false
  let τ : State (Boundary o 2) := fun a => f a.val
  have he (u : Point) (hu : l1 u = 2) : freeze τ (project o u) = f (project o u) :=
    freeze_val τ ⟨project o u, on_rim o hL hu⟩
  refine ⟨τ, ?_, ?_⟩
  · intro i
    change freeze τ (project o (tip i)) = Y i
    rw [he _ (tip_length i)]
    have hy : ∃ j, axial o j = axial o i := ⟨i,rfl⟩
    change f (axial o i) = _
    dsimp only [f]
    rw [dite_eq_left hy]
    rcases (axial_eq o hL _ _).mp hy.choose_spec with heq | ⟨h4,heq⟩
    · exact congrArg Y heq
    · exact (h h4 hy.choose).symm.trans (congrArg Y heq.symm)
  · intro i
    change freeze τ (project o (corner i)) = Z i
    rw [he _ (corner_length i)]
    have hn : ¬∃ j, axial o j = shared o i := fun ⟨j,hj⟩ => axial_ne_shared o hL j i hj
    have hz : ∃ j, shared o j = shared o i := ⟨i,rfl⟩
    change f (shared o i) = _
    dsimp only [f]
    rw [dite_eq_right hn, dite_eq_left hz]
    exact congrArg Z ((shared_eq o hL _ _).mp hz.choose_spec)

theorem realize_four (a : Torus 4) (Y Z : Arm → Bool) :
    (∃ τ : State (Boundary a 2), (∀ i, ySpin a i τ = Y i) ∧
      (∀ i, zSpin a i τ = Z i)) ↔ ∀ i, Y (i+2) = Y i := by
  rw [realize_iff a (by decide), imp_iff_right rfl]

theorem realize_large (hL : 5 ≤ L) (Y Z : Arm → Bool) :
    ∃ τ : State (Boundary o 2), (∀ i, ySpin o i τ = Y i) ∧
      (∀ i, zSpin o i τ = Z i) :=
  (realize_iff o (by omega) Y Z).mpr (fun h => False.elim (by omega))

end Assignments

/-! ## A field and its three possible encodings

The triple is ordered as (axial spin, spin shared with the next arm,
spin shared with the previous arm). A label needs to distinguish fields
only inside a fixed block. The first two positions in the three- and
four-entry tables are reserved for the two nonextreme fields. -/

abbrev Triple := Bool × Bool × Bool
abbrev RowBits := Bool × Bool × Bool

def plusCount (u : Triple) : ℕ := u.1.toNat + u.2.1.toNat + u.2.2.toNat
def extreme (u : Triple) : Bool := decide (plusCount u = 0 ∨ plusCount u = 3)

def label4 (u : Triple) : Fin 4 :=
  match plusCount u with
  | 1 => 0
  | 2 => 1
  | 0 => 2
  | _ => 3

def label3 (u : Triple) : Fin 3 :=
  match plusCount u with
  | 1 => 0
  | 2 => 1
  | _ => 2

def label2 (u : Triple) : Fin 2 := if u.1 then 1 else 0

theorem extreme_fixes : ∀ u v : Triple, plusCount u = plusCount v →
    extreme u = true → u = v := by decide

theorem label4_iff : ∀ u v : Triple,
    label4 u = label4 v ↔ plusCount u = plusCount v := by decide

theorem label3_iff : ∀ u v : Triple, u.2.1 = v.2.1 ∨ u.2.2 = v.2.2 →
    (label3 u = label3 v ↔ plusCount u = plusCount v) := by decide

theorem label2_iff : ∀ u v : Triple, u.2.1 = v.2.1 → u.2.2 = v.2.2 →
    (label2 u = label2 v ↔ plusCount u = plusCount v) := by decide

theorem triple_sum (u : Triple) :
    physical u.1 + physical u.2.1 + physical u.2.2 = 2*(plusCount u : ℝ)-3 := by
  rcases u with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [physical, plusCount]

theorem extreme_iff (u : Triple) :
    extreme u = true ↔ |2*(plusCount u : ℝ)-3| = 3 := by
  rcases u with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [extreme, plusCount]

def Pinned (r : RowBits) (u v : Triple) : Prop :=
  (r.1 = true → u.2.1 = v.2.1) ∧ (r.2.2 = true → u.2.2 = v.2.2)

section Pins
variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 4 ≤ L)

def spins (i : Arm) (τ : State (Boundary o 2)) : Triple :=
  (ySpin o i τ, zSpin o i τ, zSpin o (i+3) τ)

def flagAt (i : Arm) (τ : State (Boundary o 2)) := extreme (spins o i τ)

def rowAt (i : Arm) (τ : State (Boundary o 2)) : RowBits :=
  (flagAt o (i+1) τ, flagAt o (i+2) τ, flagAt o (i+3) τ)

theorem arm_value (i : Arm) (τ : State (Boundary o 2)) :
    fieldOnRim (arm o hL i) τ = 2*(plusCount (spins o i τ) : ℝ)-3 := by
  rw [arm_field]
  exact triple_sum (spins o i τ)

theorem flag_iff (i : Arm) (τ : State (Boundary o 2)) :
    flagAt o i τ = true ↔ |fieldOnRim (arm o hL i) τ| = 3 := by
  rw [arm_value]
  exact extreme_iff _

theorem field_iff_count (i : Arm) (τ υ : State (Boundary o 2)) :
    fieldOnRim (arm o hL i) τ = fieldOnRim (arm o hL i) υ ↔
      plusCount (spins o i τ) = plusCount (spins o i υ) := by
  rw [arm_value, arm_value, sub_left_inj, mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
    Nat.cast_inj]

theorem label_iff_count (i : Arm) (x y : BallConfig o 2) :
    fieldLabel (arm o hL i) x = fieldLabel (arm o hL i) y ↔
      plusCount (spins o i x.2) = plusCount (spins o i y.2) := by
  rw [fieldLabel, fieldLabel, code_eq, field_iff_count]

theorem other_count (i : Arm) {x y : BallConfig o 2}
    (h : otherFields (arm o hL i) x = otherFields (arm o hL i) y)
    (j : Arm) (hj : j ≠ i) :
    plusCount (spins o j x.2) = plusCount (spins o j y.2) := by
  apply (field_iff_count o hL j _ _).mp
  exact congrFun (congrArg Prod.snd h)
    ⟨arm o hL j, fun he => hj (arm_injective o hL he)⟩

/-- Equal values of the other fields fix the row. An extreme neighbour
also fixes the sign of the spin it shares with i. -/
theorem pins_of_other (i : Arm) {x y : BallConfig o 2}
    (h : otherFields (arm o hL i) x = otherFields (arm o hL i) y) :
    rowAt o i x.2 = rowAt o i y.2 ∧
    Pinned (rowAt o i x.2) (spins o i x.2) (spins o i y.2) := by
  have hc := other_count o hL i h
  have he (j : Arm) (hj : j ≠ i) : flagAt o j x.2 = flagAt o j y.2 := by
    simp only [flagAt, extreme, hc j hj]
  obtain ⟨hn,ho,hp⟩ := arm_ne i
  refine ⟨?_,?_,?_⟩
  · rw [rowAt, rowAt, he _ hn, he _ ho, he _ hp]
  · intro hnext
    have ht := extreme_fixes _ _ (hc _ hn) hnext
    have hz := congrArg (fun u : Triple => u.2.2) ht
    change zSpin o (i+1+3) x.2 = zSpin o (i+1+3) y.2 at hz
    rw [back_next] at hz
    exact hz
  · intro hprev
    have ht := extreme_fixes _ _ (hc _ hp) hprev
    exact congrArg (fun u : Triple => u.2.1) ht

end Pins

/-! ## The two tables, including absent labels -/

def rowPrice (δ : ℝ) (r : RowBits) (a : Bool) :=
  WeightedPinching.weight δ a r.1 r.2.1 r.2.2

def arity (r : RowBits) : ℕ :=
  if r.1 && r.2.2 then 2 else if r.1 || r.2.2 then 3 else 4

theorem price_ge_one {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200) (r : RowBits) (a : Bool) :
    1 ≤ rowPrice δ r a := by
  have h := cycle_check a r.1 r.2.1 r.2.2
  rcases hδ with rfl | rfl
  · exact h.1
  · exact h.2.2.1

theorem four_price (u v : ℝ) (x : Triple) :
    four u v (label4 x) = if extreme x then v else u := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem three_price (u v : ℝ) (x : Triple) :
    three u v (label3 x) = if extreme x then v else u := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def RowCertificate (δ : ℝ) (r : RowBits) (n : ℕ) : Prop :=
    ∃ (l : Triple → Fin n) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ Criterion w ∧
      (∀ x, w (l x) = rowPrice δ r (extreme x)) ∧
      ∀ x y, Pinned r x y → (l x = l y ↔ plusCount x = plusCount y)

/-- There is no surjectivity requirement. Equal labels detect equal fields
on every pinned pair, and the assigned charge is exactly the tabulated one. -/
theorem row_certificate {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200) (r : RowBits) :
    RowCertificate δ r (arity r) := by
  rcases r with ⟨b,c,d⟩
  let u := rowPrice δ (b,c,d) false
  let v := rowPrice δ (b,c,d) true
  have hu : 0 ≤ u := zero_le_one.trans (price_ge_one hδ _ _)
  have hv : 0 ≤ v := zero_le_one.trans (price_ge_one hδ _ _)
  have ht := table_check δ hδ b c d
  have price (x : Triple) :
      (if extreme x then v else u) = rowPrice δ (b,c,d) (extreme x) := by
    cases extreme x <;> rfl
  simp only [arity, armCriterion] at *
  split at ht
  · rename_i hb
    rw [ite_eq_left hb]
    obtain ⟨eb,ed⟩ := Bool.and_eq_true _ _ |>.mp hb
    subst b; subst d
    refine ⟨label2, ![u,v], ?_, ht, ?_, ?_⟩
    · intro j; fin_cases j
      · exact hu
      · exact hv
    · intro x
      rcases x with ⟨a,e,f⟩
      cases a <;> rfl
    · intro x y h
      exact label2_iff x y (h.1 rfl) (h.2 rfl)
  · rename_i hb
    rw [ite_eq_right hb]
    split at ht
    · rename_i he
      rw [ite_eq_left he]
      refine ⟨label3, three u v, ?_, ht, fun x => (three_price u v x).trans (price x), ?_⟩
      · intro j; fin_cases j
        · exact hu
        · exact hu
        · exact hv
      · intro x y h
        apply label3_iff
        exact (Bool.or_eq_true _ _ |>.mp he).imp h.1 h.2
    · rename_i he
      rw [ite_eq_right he]
      refine ⟨label4, four u v, ?_, ht, fun x => (four_price u v x).trans (price x),
        fun x y _ => label4_iff x y⟩
      intro j; fin_cases j
      · exact hu
      · exact hu
      · exact hv
      · exact hv

/-! ## Positive order on a row and assembly across rows -/

section Assembly
variable {W U : Type} [Fintype W]

theorem blocks_pos (l : W → U) (G : U → Mat W) (h : ∀ a, Pos (G a)) :
    Pos (blocks l G) := by
  intro v
  rw [form_blocks]
  exact sum_nonneg fun a _ => h a _

/-- Restrict both order inequalities to the same partition and add them
as orthogonal blocks. The diagonal charges are allowed to vary by block. -/
theorem blocks_order (l : W → U) (D H : U → Mat W)
    (h : ∀ a, Pos (D a + H a) ∧ Pos (D a - H a)) :
    Pos (blocks l D + blocks l H) ∧ Pos (blocks l D - blocks l H) := by
  have hp : blocks l D + blocks l H = blocks l (fun a => D a + H a) := by
    funext x y
    by_cases he : l x = l y <;> simp [blocks, he]
  have hm : blocks l D - blocks l H = blocks l (fun a => D a - H a) := by
    funext x y
    by_cases he : l x = l y <;> simp [blocks, he]
  rw [hp, hm]
  exact ⟨blocks_pos _ _ (fun a => (h a).1), blocks_pos _ _ (fun a => (h a).2)⟩

/-- A single row acts on the entire matrix space. Agreement with the
actual field pinching is needed only on pairs satisfying Pinned. -/
theorem row_order {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200) (T : W → Triple)
    (r : RowBits) {O : Mat W} (ho : Bound O 1) :
    ∃ H : Mat W,
      (∀ x y, Pinned r (T x) (T y) →
        H x y = (O - pinch (fun z => plusCount (T z)) O) x y) ∧
      Pos (charge T (fun u => rowPrice δ r (extreme u)) + H) ∧
      Pos (charge T (fun u => rowPrice δ r (extreme u)) - H) := by
  obtain ⟨l,w,hw,hc,he,hf⟩ := row_certificate hδ r
  have hd : charge T (fun u => rowPrice δ r (extreme u)) = charge (l ∘ T) w := by
    funext x y
    simp only [charge, sandwich, Function.comp_apply, he]
  rw [hd]
  refine ⟨O - pinch (l ∘ T) O, ?_, dual_order _ _ hw hc ho⟩
  intro x y hp
  simp only [pinch, blocks, Pi.sub_apply, Function.comp_apply, hf (T x) (T y) hp]

/-- Partition by the three other extreme flags. This partition may be
coarser than equality of all the other fields. The required entries are
recovered on the latter relation, where the shared signs really are fixed. -/
theorem assemble_order {B J : Type} {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200)
    (T : W → Triple) (row : W → RowBits) (test : W → B) (field : W → J)
    (hpin : ∀ x y, test x = test y →
      row x = row y ∧ Pinned (row x) (T x) (T y))
    (hf : ∀ x y, field x = field y ↔ plusCount (T x) = plusCount (T y))
    {O : Mat W} (ho : Bound O 1) :
    ∃ H : Mat W,
      (∀ x y, test x = test y → H x y = (O - pinch field O) x y) ∧
      Pos (charge id (fun x => rowPrice δ (row x) (extreme (T x))) + H) ∧
      Pos (charge id (fun x => rowPrice δ (row x) (extreme (T x))) - H) := by
  let D := fun r => charge T (fun u => rowPrice δ r (extreme u))
  choose H hH hOrd using fun r => row_order hδ T r ho
  have hd : charge id (fun x => rowPrice δ (row x) (extreme (T x))) =
      blocks row D := by
    funext x y
    by_cases he : x = y
    · subst y; simp [D, blocks, charge, sandwich]
    · by_cases hr : row x = row y <;> simp [D, blocks, charge, sandwich, eye, he, hr]
  rw [hd]
  refine ⟨blocks row H, ?_, blocks_order row D H hOrd⟩
  intro x y he
  obtain ⟨hr,hp⟩ := hpin x y he
  rw [blocks, ite_eq_left hr, hH _ x y hp]
  simp only [pinch, blocks, Pi.sub_apply, hf x y]

end Assembly

/-! ## The two frozen-configuration weights on the actual ball -/

-- Match the instance used by the B16 and B17 bath.
local instance boundaryDec {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

section Weights
variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 4 ≤ L)

def armPrice (δ : ℝ) (i : Arm) (τ : State (Boundary o 2)) : ℝ :=
  rowPrice δ (rowAt o i τ) (flagAt o i τ)

def sitePrice (δ : ℝ) (x : Site o 2) (τ : State (Boundary o 2)) : ℝ :=
  if x = centerSite o then 1 else
    ∑ i : Arm, if arm o hL i = x then armPrice o δ i τ else 0

theorem price_center (δ : ℝ) (τ : State (Boundary o 2)) :
    sitePrice o hL δ (centerSite o) τ = 1 := by simp [sitePrice]

theorem price_arm (δ : ℝ) (i : Arm) (τ : State (Boundary o 2)) :
    sitePrice o hL δ (arm o hL i) τ = armPrice o δ i τ := by
  simp only [sitePrice, arm_not_center, ite_false, (arm_injective o hL).eq_iff]
  simp

theorem site_ge_one {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200)
    (x : Site o 2) (τ : State (Boundary o 2)) : 1 ≤ sitePrice o hL δ x τ := by
  rcases site_cases o hL x with rfl | ⟨i,rfl⟩
  · exact (price_center o hL δ τ).ge
  · rw [price_arm]
    exact price_ge_one hδ _ _

theorem price_total (δ : ℝ) (τ : State (Boundary o 2)) :
    (∑ x, sitePrice o hL δ x τ) =
      totalWeight δ (flagAt o 0 τ) (flagAt o 1 τ) (flagAt o 2 τ) (flagAt o 3 τ) := by
  rw [site_sum o hL, price_center, Fin.sum_univ_four]
  simp only [price_arm, ← add_assoc]
  rfl

/-- Both estimates are pointwise on the same frozen configuration.
The table reduction is never applied to the binary row. -/
theorem both_totals (τ : State (Boundary o 2)) :
    (∑ x, sitePrice o hL 0 x τ) ≤ 13/2 ∧
    (∑ x, sitePrice o hL (1/200) x τ) ≤ 649/100 := by
  rw [price_total, price_total]
  have hc := cycle_check (flagAt o 0 τ) (flagAt o 1 τ) (flagAt o 2 τ) (flagAt o 3 τ)
  constructor
  · linarith only [hc.2.1]
  · linarith only [hc.2.2.2]

theorem inner_prices (δ : ℝ) : InnerTest (sitePrice o hL δ) := by
  apply inner_of_unit
  intro x hx τ
  rcases site_cases o hL x with rfl | ⟨i,rfl⟩
  · exact price_center o hL δ τ
  · rw [arm_q] at hx
    contradiction

theorem arm_diagonal (δ : ℝ) (i : Arm) :
    WeightedHistory.diagonal (sitePrice o hL δ) (arm o hL i) =
    charge id (fun x : BallConfig o 2 => rowPrice δ (rowAt o i x.2)
      (extreme (spins o i x.2))) := by
  funext x y
  simp only [WeightedHistory.diagonal, charge, sandwich, price_arm, id_eq]
  rfl

theorem outer_prices {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200) :
    OuterTest (sitePrice o hL δ) := by
  intro x hx O ho
  rcases site_cases o hL x with rfl | ⟨i,rfl⟩
  · have hc := center_q (by decide : 2 ≤ 2) (centerSite o) rfl
    omega
  · rw [arm_diagonal]
    exact assemble_order hδ (fun a : BallConfig o 2 => spins o i a.2)
      (fun a => rowAt o i a.2) (otherFields (arm o hL i)) (fieldLabel (arm o hL i))
      (fun _ _ he => pins_of_other o hL i he) (label_iff_count o hL i) ho


/-- A separate, directly usable version of the fixed-block statement of
Appendix A. The representative fixes the number of labels and the costs.
On its block the code distinguishes precisely the actual field values. -/
theorem field_embedding {δ : ℝ} (hδ : δ = 0 ∨ δ = 1/200)
    (i : Arm) (x₀ : BallConfig o 2) :
    let a := arm o hL i
    let n := arity (rowAt o i x₀.2)
    ∃ (l : BallConfig o 2 → Fin n) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ Criterion w ∧
      (∀ x, otherFields a x₀ = otherFields a x → w (l x) = sitePrice o hL δ a x.2) ∧
      ∀ x y, otherFields a x₀ = otherFields a x → otherFields a x₀ = otherFields a y →
        (l x = l y ↔ fieldOnRim a x.2 = fieldOnRim a y.2) := by
  obtain ⟨l,w,hw,hc,he,hf⟩ := row_certificate hδ (rowAt o i x₀.2)
  refine ⟨fun x => l (spins o i x.2), w, hw, hc, ?_, ?_⟩
  · intro x hx
    rw [he, (pins_of_other o hL i hx).1, price_arm]
    rfl
  · intro x y hx hy
    have hp := (pins_of_other o hL i (hx.symm.trans hy)).2
    rw [← (pins_of_other o hL i hx).1] at hp
    exact (hf _ _ hp).trans (field_iff_count o hL i _ _).symm

end Weights

/-! ## Pointwise endpoints of the two weight sums -/

section Totals
variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 4 ≤ L)

/-- Opposite extreme arms occur even when L = 4. This simultaneously
saturates the two table budgets. No equality for the distance is inferred. -/
theorem attained_totals :
    ∃ τ : State (Boundary o 2), ∀ δ : ℝ, (∑ x, sitePrice o hL δ x τ) = 13/2 - 2*δ := by
  let Y : Arm → Bool := ![true,false,true,false]
  obtain ⟨τ,hy,hz⟩ := (realize_iff o hL Y (fun _ => true)).mpr
    (fun _ => by unfold Y; decide)
  have hf (i : Arm) : flagAt o i τ = Y i := by
    simp only [flagAt, spins, hy, hz]
    cases Y i <;> rfl
  refine ⟨τ, fun δ => ?_⟩
  rw [price_total, hf, hf, hf, hf]
  change totalWeight δ true false true false = _
  norm_num [totalWeight, WeightedPinching.weight]
  ring

/-- In particular the original and improved bounds on the sums are exact
on the frozen configuration space itself. -/
theorem table_endpoints :
    ∃ τ : State (Boundary o 2), (∑ x, sitePrice o hL 0 x τ) = 13/2 ∧
      (∑ x, sitePrice o hL (1/200) x τ) = 649/100 := by
  obtain ⟨τ,h⟩ := attained_totals o hL
  exact ⟨τ, by rw [h]; norm_num, by rw [h]; norm_num⟩

/-- The unweighted geometric coefficient of (6) is strictly larger. -/
theorem unweighted_two (h : 4 ≤ L) : coefficient o 2 = 7/5 := by
  have hp := proper_two h
  have hh := layer_short o (by omega) (s := 1) hp (by omega) (by decide)
  rw [p_eq o hp (by decide) (by omega), outer_card o hp,
    level_card_eq o (by decide) (by omega)] at hh
  rw [coefficient, hh, card_active_two o h]
  norm_num

end Totals

/-! ## The history inequality, its weighted decay and the comparison -/

section History
variable {L : ℕ} [NeZero L] (m : Model) (o : Torus L) (hL : 4 ≤ L)
variable {δ t : ℝ}

theorem price_nonneg (hδ : δ = 0 ∨ δ = 1/200)
    (x : Site o 2) (τ : State (Boundary o 2)) : 0 ≤ sitePrice o hL δ x τ :=
  zero_le_one.trans (site_ge_one o hL hδ x τ)

theorem total_bound (hδ : δ = 0 ∨ δ = 1/200) (τ : State (Boundary o 2)) :
    (∑ x, sitePrice o hL δ x τ) ≤ 13/2 - 2*δ := by
  obtain ⟨h₀,h₁⟩ := both_totals o hL τ
  rcases hδ with rfl | rfl
  · linarith only [h₀]
  · linarith only [h₁]

theorem local_prices (hδ : δ = 0 ∨ δ = 1/200) :
    LocalBound (bath m ((by decide : 3 ≤ 4).trans hL) o 2) (sitePrice o hL δ) aligned :=
  reduce_local m (by omega) (by decide) (site_ge_one o hL hδ)
    (inner_prices o hL δ) (outer_prices o hL hδ)

/-- Equation (8) for the two tables and every input, without postulating
an estimate on the history outputs. -/
theorem word_prices (hδ : δ = 0 ∨ δ = 1/200) (ρ : Density (BallConfig o 2)) (t : ℝ) :
    WordBound (bath m ((by decide : 3 ≤ 4).trans hL) o 2) (sitePrice o hL δ) ρ t :=
  eq8_of_tests m (by omega) (by decide) (site_ge_one o hL hδ)
    (inner_prices o hL δ) (outer_prices o hL hδ) ρ t

/-- Keep the trace of each weight on this input in (9). -/
theorem coherence_prices (hδ : δ = 0 ∨ δ = 1/200)
    (ρ : Density (BallConfig o 2)) (ht : 0 ≤ t) :
    coherence (bath m ((by decide : 3 ≤ 4).trans hL) o 2) ρ t ≤ Real.exp (-cStar m*t) *
      ρ.read (∑ i, WeightedHistory.diagonal (sitePrice o hL δ) i) :=
  eq8_to_eq9 (bath m (by omega) o 2) rfl (sitePrice o hL δ) ρ ht (word_prices m o hL hδ ρ t)

theorem matrix_prices (hδ : δ = 0 ∨ δ = 1/200)
    (R : DensityMatrix (BallConfig o 2)) (ht : 0 ≤ t) :
    let p := bath m ((by decide : 3 ≤ 4).trans hL) o 2
    spectralDistance (Tmatrix p t ht R) (Tmatrix p t ht (pinchedMatrix p R)) ≤
      Real.exp (-cStar m*t) *
        ∑ i, ∑ x : BallConfig o 2, sitePrice o hL δ i x.2 * (R.val x x).re := by
  have hw := word_prices m o hL hδ (functional R) t
  exact ball_eq8_to_eq9 m (by omega) o 2 _ (site_ge_one o hL hδ) ht R
    ((matrix_word_iff _ (price_nonneg o hL hδ) _ _).mpr hw)

/-- Apply the pointwise sum on the frozen configuration, keeping the
classical remainder and the full trace norm. -/
theorem comparison_prices (hδ : δ = 0 ∨ δ = 1/200) (ht : 0 ≤ t) :
    let h : 3 ≤ L := (by decide : 3 ≤ 4).trans hL
    Audit.spectralSup (bath m h o 2) t ht ≤
      2 * classicalMax m h o 2 t + Real.exp (-cStar m*t) * (13/2 - 2*δ) := by
  have h := weighted_ball_comparison m (by omega) o 2 (d := sitePrice o hL δ)
    (price_nonneg o hL hδ) ht (total_bound o hL hδ) (ball_reach m (by omega) o 2)
    (local_prices m o hL hδ)
  refine h.2.trans_eq ?_
  change (13/2 - 2*δ)*Real.exp (-cStar m*t) + 2*classicalMax m _ o 2 t = _
  rw [mul_comm (13/2 - 2*δ), add_comm]

theorem F_prices (hδ : δ = 0 ∨ δ = 1/200) (ht : 0 ≤ t) :
    F m ((by decide : 3 ≤ 4).trans hL) o 2 t ht (active_of_two o (by decide)) ≤ (13/2 - 2*δ)/5 := by
  rw [F_le_iff, card_active_two o hL, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  exact comparison_prices m o hL hδ ht

/-- Each part uses its own table. -/
theorem F_both (ht : 0 ≤ t) :
    let f := F m ((by decide : 3 ≤ 4).trans hL) o 2 t ht (active_of_two o (by decide))
    f ≤ 13/10 ∧ f ≤ 649/500 := by
  constructor
  · exact (F_prices m o hL (δ := 0) (Or.inl rfl) ht).trans_eq (by norm_num)
  · exact (F_prices m o hL (δ := 1/200) (Or.inr rfl) ht).trans_eq (by norm_num)

end History

/-! ## The three sizes in Appendix A -/

section Sizes
variable (m : Model) {t : ℝ}

theorem geometry_three (o : Torus 3) :
    (∀ x, Ball o 2 x) ∧ IsEmpty (Boundary o 2) ∧ Fintype.card (Site o 2) = 9 :=
  ⟨(full_iff o 2).mpr (by decide), full_boundary_empty o (by decide), full_card o (by decide)⟩

theorem F_three (o : Torus 3) (ht : 0 ≤ t) :
    F m (by decide) o 2 t ht (active_of_two o (by decide)) ≤ 1 :=
  F_full m (by decide) o 2 (geometry_three o).1 ht

theorem comparison_three (o : Torus 3) (ht : 0 ≤ t) :
    Audit.spectralSup (bath m (by decide) o 2) t ht ≤
      2 * classicalMax m (by decide) o 2 t + Real.exp (-cStar m*t) * 9 := by
  have h := full_torus_bound m (by decide) o 2 (by decide) ht
  norm_num only [Nat.cast_ofNat, show (3:ℝ)^2 = 9 by norm_num] at h
  exact h

theorem geometry_four (o : Torus 4) :
    Fintype.card (Site o 2) = 5 ∧ Fintype.card (Boundary o 2) = 6 ∧
    (∀ i j, axial o i = axial o j ↔ i = j ∨ j = i+2) ∧
    (∀ i : Arm, ∀ τ, ySpin o (i+2) τ = ySpin o i τ) := by
  refine ⟨card_active_two o (by decide), boundary_card o (by decide), ?_, axial_four o⟩
  intro i j
  rw [axial_eq o (by decide), and_iff_right rfl]

theorem F_four (o : Torus 4) (ht : 0 ≤ t) :
    let f := F m (by decide) o 2 t ht (active_of_two o (by decide))
    f ≤ 13/10 ∧ f ≤ 649/500 :=
  F_both m o (by decide) ht

variable {L : ℕ} [NeZero L]

theorem geometry_large (hL : 5 ≤ L) (o : Torus L) :
    Fintype.card (Site o 2) = 5 ∧ Fintype.card (Boundary o 2) = 8 ∧
    Function.Injective (axial o) ∧ Function.Injective (shared o) ∧
    (∀ i j, axial o i ≠ shared o j) := by
  refine ⟨card_active_two o (by omega), ?_, axial_distinct o hL,
    fun i j => (shared_eq o (by omega) i j).mp, axial_ne_shared o (by omega)⟩
  rw [boundary_card o (by omega), ite_eq_right (by omega)]

theorem F_five_up (hL : 5 ≤ L) (o : Torus L) (ht : 0 ≤ t) :
    let f := F m ((by decide : 3 ≤ 5).trans hL) o 2 t ht (active_of_two o (by decide))
    f ≤ 13/10 ∧ f ≤ 649/500 :=
  F_both m o (by omega) ht

/-- The radius-two branch for use with the large-ball theorem of B19. -/
theorem F_two (hL : 3 ≤ L) (o : Torus L) (ht : 0 ≤ t) :
    let f := F m hL o 2 t ht (active_of_two o (by decide))
    f ≤ 13/10 ∧ f ≤ 649/500 := by
  rcases eq_or_lt_of_le hL with he|hu
  · subst L
    have h := F_three m o ht
    exact ⟨h.trans (by norm_num),h.trans (by norm_num)⟩
  rcases eq_or_lt_of_le (show 4 ≤ L by omega) with he|hv
  · subst L
    exact F_four m o ht
  · exact F_five_up m hv o ht

theorem comparison_two_tables (hL : 3 ≤ L) (o : Torus L) (ht : 0 ≤ t) :
    let D := Audit.spectralSup (bath m hL o 2) t ht
    let d := 2 * classicalMax m hL o 2 t
    let n := (Fintype.card (Site o 2) : ℝ)
    D ≤ d + Real.exp (-cStar m*t) * (13/10 * n) ∧
    D ≤ d + Real.exp (-cStar m*t) * (649/500 * n) := by
  obtain ⟨h₀,h₁⟩ := F_two m hL o ht
  exact ⟨(F_le_iff m hL o 2 ht _).mp h₀, (F_le_iff m hL o 2 ht _).mp h₁⟩

end Sizes

/-! ## A period-four refinement

Each boundary spin occurs twice in the four triples. Once three fields
are fixed, the parity of the last plus count is fixed too. On either
parity class, the extreme flag separates the two possible counts. -/

section Parity
variable (o : Torus 4)

theorem count_even (i : Arm) (τ : State (Boundary o 2)) :
    (plusCount (spins o i τ) + plusCount (spins o (i+1) τ) +
     plusCount (spins o (i+2) τ) + plusCount (spins o (i+3) τ)) % 2 = 0 := by
  have h₁ : i+2+3 = i+1 := (by decide : ∀ j : Arm, j+2+3 = j+1) i
  have h₂ : i+3+3 = i+2 := (by decide : ∀ j : Arm, j+3+3 = j+2) i
  have h₃ : ySpin o (i+3) τ = ySpin o (i+1) τ := by
    rw [show i+3 = i+1+2 from (by decide : ∀ j : Arm, j+3 = j+1+2) i]
    exact axial_four o (i+1) τ
  simp only [plusCount, spins, back_next, h₁, h₂, axial_four, h₃]
  omega

theorem parity_flag : ∀ u v : Triple, plusCount u % 2 = plusCount v % 2 →
    (extreme u = extreme v ↔ plusCount u = plusCount v) := by decide

theorem parity_of_other (i : Arm) {x y : BallConfig o 2}
    (he : otherFields (arm o (by decide) i) x = otherFields (arm o (by decide) i) y) :
    plusCount (spins o i x.2) % 2 = plusCount (spins o i y.2) % 2 := by
  have hc := other_count o (by decide) i he
  obtain ⟨hn,ho,hp⟩ := arm_ne i
  have ha := count_even o i x.2
  have hb := count_even o i y.2
  rw [hc _ hn, hc _ ho, hc _ hp] at ha
  omega

theorem flag_label_four (i : Arm) {x y : BallConfig o 2}
    (he : otherFields (arm o (by decide) i) x = otherFields (arm o (by decide) i) y) :
    flagAt o i x.2 = flagAt o i y.2 ↔
    fieldLabel (arm o (by decide) i) x = fieldLabel (arm o (by decide) i) y :=
  (parity_flag _ _ (parity_of_other o i he)).trans (label_iff_count o (by decide) i x y).symm

end Parity

section FourComparison
variable (o : Torus 4)

/-- One bit is enough within each fixed block at period four. -/
theorem binary_outer_four : OuterTest (o := o) (r := 2) (fun _ _ => 1) := by
  intro x hx O ho
  rcases site_cases o (by decide) x with rfl | ⟨i,rfl⟩
  · have hc := center_q (by decide : 2 ≤ 2) (centerSite o) rfl
    exact False.elim (hx.ne' hc)
  · let l := fun x : BallConfig o 2 => flagAt o i x.2
    refine ⟨O - pinch l O, ?_, ?_⟩
    · intro x y hxy
      have hl : l x = l y ↔
          fieldLabel (arm o (by decide) i) x = fieldLabel (arm o (by decide) i) y :=
        flag_label_four o i hxy
      simp only [Pi.sub_apply, pinch, blocks, hl]
    · rw [scalar_diagonal _ zero_le_one (fun _ => rfl), one_smul]
      exact spin_order l ho

variable (m : Model) {t : ℝ}

theorem local_four :
    LocalBound (bath m (by decide) o 2) (fun _ _ => 1) aligned :=
  reduce_local m (by decide) (by decide) (fun _ _ => le_rfl)
    (inner_of_unit (fun _ _ _ => rfl)) (binary_outer_four o)

theorem comparison_four_unit (ht : 0 ≤ t) :
    Audit.spectralSup (bath m (by decide) o 2) t ht ≤
      2 * classicalMax m (by decide) o 2 t + Real.exp (-cStar m*t) * 5 := by
  have hsum (τ : State (Boundary o 2)) :
      (∑ _i : Site o 2, (fun _ : State (Boundary o 2) => (1:ℝ)) τ) ≤ 5 := by
    simp only [sum_const, card_univ, card_active_two o (by decide), nsmul_eq_mul]
    norm_num
  have h := weighted_ball_comparison m (by decide) o 2 (d := fun _ _ => 1)
    (fun _ _ => zero_le_one) ht hsum (ball_reach m (by decide) o 2) (local_four o m)
  refine h.2.trans_eq ?_
  change 5*Real.exp (-cStar m*t) + 2*classicalMax m _ o 2 t = _
  rw [mul_comm (5:ℝ), add_comm]

/-- This improves the radius-two result at period four only. -/
theorem F_four_unit (ht : 0 ≤ t) :
    F m (by decide) o 2 t ht (active_of_two o (by decide)) ≤ 1 := by
  rw [F_le_iff, one_mul, (geometry_four o).1, Nat.cast_ofNat]
  exact comparison_four_unit o m ht

end FourComparison

end
end IsingGraphBalls.FourArms
