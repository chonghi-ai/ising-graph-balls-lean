import IsingGraphBalls_B16

/-!
# Batch 17. Graph-ball geometry and the support of marked jumps

Rapid mixing on graph balls of the two-dimensional Ising torus, v6, Section 5.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* ball_radius, active_radius, q_zero_iff and q_pos_iff include wrapped balls.
* field_value and boundary_offset separate the physical field from the
  fixed contribution of the default spins used by the B06 bath.
* ball_reach checks the B16 invariant for the actual frequency labels.
* single_outer_spin and single_outer_support give the single-omission
  argument. word_outer_matrix expresses it on a positive word output.
* reduce_local and eq8_of_tests isolate the two order estimates for B18.
  No such estimate is assumed by the geometric or support theorems.
-/

set_option autoImplicit false
namespace IsingGraphBalls.BallLayers
open Finset Gibbs Dynamics Slow Davies Audit WeightedHistory
open scoped Classical ComplexOrder
noncomputable section

/-! ## Exact distance on the torus, with no embedding hypothesis -/

section Distance
variable {L : ℕ} [NeZero L]

/-- A shortest integer representative. At an even antipode take the
positive representative. Only the absolute value is used for distances. -/
def centered (a : ZMod L) : ℤ :=
  if a.val ≤ L / 2 then a.val else (a.val : ℤ) - L

theorem centered_cast (a : ZMod L) : (centered a : ZMod L) = a := by
  unfold centered
  split <;> simp

theorem centered_small (a : ZMod L) : (centered a).natAbs ≤ L / 2 := by
  have := ZMod.val_lt a
  unfold centered
  split <;> omega

theorem centered_le (a : ZMod L) (n : ℤ) (h : a = (n : ZMod L)) :
    (centered a).natAbs ≤ n.natAbs :=
  ZMod.natAbs_min_of_le_div_two L _ _ ((centered_cast a).trans h) (centered_small a)

theorem centered_abs (n : ℤ) (hn : n.natAbs ≤ L / 2) :
    (centered (n : ZMod L)).natAbs = n.natAbs :=
  le_antisymm (centered_le _ _ rfl)
    (ZMod.natAbs_min_of_le_div_two L _ _ (centered_cast _).symm hn)

def shortLift (o x : Torus L) : Point :=
  (centered (x.1 - o.1), centered (x.2 - o.2))

def radius (o x : Torus L) : ℕ :=
  (shortLift o x).1.natAbs + (shortLift o x).2.natAbs

def diam (L : ℕ) : ℕ := 2 * (L / 2)

theorem lift_back (o x : Torus L) : project o (shortLift o x) = x := by
  simp [shortLift, project, centered_cast]

omit [NeZero L] in
theorem length_lift (o x : Torus L) : l1 (shortLift o x) = (radius o x : ℤ) := by
  simp only [l1, radius, Int.abs_eq_natAbs, Nat.cast_add]

theorem radius_le_diam (o x : Torus L) : radius o x ≤ diam L := by
  have ha := centered_small (x.1 - o.1)
  have hb := centered_small (x.2 - o.2)
  simp only [radius, shortLift, diam]
  omega

theorem radius_project (o : Torus L) (u : Point)
    (ha : u.1.natAbs ≤ L / 2) (hb : u.2.natAbs ≤ L / 2) :
    radius o (project o u) = u.1.natAbs + u.2.natAbs := by
  simp only [radius, shortLift, project, add_sub_cancel_left, centered_abs u.1 ha,
    centered_abs u.2 hb]

/-- The level function agrees with the original graph reachability predicate. -/
theorem ball_radius (o x : Torus L) (r : ℕ) : Ball o r x ↔ radius o x ≤ r := by
  rw [ball_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [radius, shortLift, project, add_sub_cancel_left]
    have h : u.1.natAbs + u.2.natAbs ≤ r := by
      simp only [l1, Int.abs_eq_natAbs] at hu
      omega
    exact (Nat.add_le_add (centered_le _ u.1 rfl) (centered_le _ u.2 rfl)).trans h
  · intro h
    exact ⟨shortLift o x, by rw [length_lift]; omega, lift_back o x⟩

theorem radius_zero (o x : Torus L) : radius o x = 0 ↔ x = o := by
  simpa [Ball] using (ball_radius o x 0).symm

theorem full_iff (o : Torus L) (r : ℕ) :
    (∀ x, Ball o r x) ↔ diam L ≤ r := by
  constructor
  · intro h
    let a : ℤ := ↑(L / 2)
    have ha : a.natAbs = L / 2 := rfl
    have he : radius o (project o (a,a)) = a.natAbs + a.natAbs :=
      radius_project o _ ha.le ha.le
    have hx := (ball_radius o _ r).mp (h (project o (a,a)))
    rw [he, ha] at hx
    simpa [diam, two_mul] using hx
  · exact fun h x => (ball_radius o x r).mpr ((radius_le_diam o x).trans h)

theorem proper_iff (o : Torus L) (r : ℕ) :
    (∃ x, ¬ Ball o r x) ↔ r < diam L := by
  rw [← not_forall, full_iff, not_le]

theorem near_radius (o : Torus L) {x y : Torus L} (h : y ∈ near x) :
    radius o y ≤ radius o x + 1 := by
  apply (ball_radius o y _).mp
  rw [Ball]
  exact Or.inr ⟨x, (ball_radius o x _).mpr le_rfl, mem_near.mp h⟩

theorem inward (o x : Torus L) (hx : 0 < radius o x) :
    ∃ y ∈ near x, radius o y + 1 = radius o x := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  have hb := (ball_radius o x (r+1)).mpr hr.le
  rw [Ball] at hb
  rcases hb with h | ⟨y, hy, ha⟩
  · have := (ball_radius o x r).mp h
    omega
  · have hxy := mem_near.mpr ha
    have := near_radius o hxy
    have := (ball_radius o y r).mp hy
    exact ⟨y, (near_symm _ _).mp hxy, by omega⟩

end Distance

section Levels
variable {L : ℕ} [NeZero L]

private theorem raise_coord (a : ℤ) :
    ∃ e : ℤ, |e| = 1 ∧ (a+e).natAbs = a.natAbs + 1 := by
  by_cases h : 0 ≤ a
  · exact ⟨1, by norm_num, by omega⟩
  · exact ⟨-1, by norm_num, by omega⟩

/-- Below the diameter one coordinate has room for a step outwards.
The endpoint may be a cyclic antipode. -/
theorem outward (o x : Torus L) (hx : radius o x < diam L) :
    ∃ y ∈ near x, radius o y = radius o x + 1 := by
  let a := (shortLift o x).1
  let b := (shortLift o x).2
  have ha : a.natAbs ≤ L / 2 := centered_small _
  have hb : b.natAbs ≤ L / 2 := centered_small _
  have hs : a.natAbs + b.natAbs < 2 * (L / 2) := hx
  have step (e : Point) (he : l1 e = 1) : project o (shortLift o x + e) ∈ near x :=
    mem_near.mpr ⟨e, he, by rw [project_add, lift_back]⟩
  by_cases hc : a.natAbs < L / 2
  · obtain ⟨z, hz, hi⟩ := raise_coord a
    refine ⟨_, step (z,0) (by simpa [l1] using hz), ?_⟩
    have h : (a+z).natAbs ≤ L / 2 := by omega
    change radius o (project o (a+z,b+0)) = a.natAbs + b.natAbs + 1
    rw [add_zero, radius_project o (a+z,b) h hb]
    omega
  · obtain ⟨z, hz, hi⟩ := raise_coord b
    refine ⟨_, step (0,z) (by simpa [l1] using hz), ?_⟩
    have h : (b+z).natAbs ≤ L / 2 := by omega
    change radius o (project o (a+0,b+z)) = a.natAbs + b.natAbs + 1
    rw [add_zero, radius_project o (a,b+z) ha h]
    omega

theorem active_radius (o x : Torus L) (r : ℕ) :
    Active o r x ↔ diam L ≤ r ∨ radius o x < r := by
  constructor
  · intro h
    have hle := (ball_radius o x r).mp h.1
    by_cases hfull : diam L ≤ r
    · exact Or.inl hfull
    obtain ⟨y, hy, hd⟩ := outward o x (by omega)
    have := (ball_radius o y r).mp (h.2 y (mem_near.mp hy))
    omega
  · rintro (hf | hi)
    · have h := (full_iff o r).mpr hf
      exact ⟨h x, fun y _ => h y⟩
    · refine ⟨(ball_radius o x r).mpr hi.le, fun y hy => (ball_radius o y r).mpr ?_⟩
      exact (near_radius o (mem_near.mpr hy)).trans hi

theorem proper_active (o x : Torus L) {s : ℕ} (hp : s+1 < diam L) :
    Active o (s+1) x ↔ Ball o s x := by
  rw [active_radius, ball_radius]
  omega

theorem boundary_radius (o x : Torus L) (r : ℕ) :
    Ball o r x ∧ ¬Active o r x ↔ r < diam L ∧ radius o x = r := by
  rw [active_radius, ball_radius]
  omega

theorem full_active (o : Torus L) {r : ℕ} (hf : diam L ≤ r) (x : Torus L) :
    Active o r x := (active_radius o x r).mpr (.inl hf)

theorem center_active (o : Torus L) {r : ℕ} (hr : 1 ≤ r) : Active o r o :=
  (active_radius o o r).mpr (.inr (by rw [(radius_zero o o).mpr rfl]; exact hr))

theorem empty_zero (hL : 3 ≤ L) (o : Torus L) : IsEmpty (Site o 0) := by
  refine ⟨fun i => ?_⟩
  have h := (active_radius o i.val 0).mp i.property
  unfold diam at h
  omega

omit [NeZero L] in
theorem four_neighbors (hL : 3 ≤ L) (x : Torus L) : (near x).card = 4 := by
  have small (u : Point) (hu : u ∈ nbrs 0) : supNorm u ≤ 1 := by
    have h := mem_nbrs.mp hu
    rw [Neighbors, sub_zero] at h
    simp only [l1, supNorm, abs_eq_max_neg] at *
    omega
  have inj : Set.InjOn (project x) (↑(nbrs 0) : Set Point) :=
    fun u hu v hv h => project_inj (by omega : (2:ℤ)*1 < L) (small u hu) (small v hv) h
  rw [near, card_image_of_injOn inj]
  decide

end Levels

/-! ## Literal frozen neighbors and the two layers of active sites -/

section Layers
variable {L : ℕ} {o : Torus L} {r : ℕ}

def frozenNear (i : Site o r) : Finset (Torus L) :=
  (near i.val).filter (fun a => Ball o r a ∧ ¬Active o r a)

def q (i : Site o r) : ℕ := (frozenNear i).card

theorem frozen_iff (i : Site o r) (a : Torus L) :
    a ∈ frozenNear i ↔ a ∈ near i.val ∧ ¬Active o r a := by
  rw [frozenNear, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, i.property.2 _ (mem_near.mp h.1), h.2⟩⟩

theorem q_le_four (i : Site o r) : q i ≤ 4 :=
  (card_filter_le _ _).trans (near_size _)

theorem q_zero (i : Site o r) :
    q i = 0 ↔ ∀ a ∈ near i.val, Active o r a := by
  rw [q, card_eq_zero]
  constructor
  · intro h a ha
    by_contra he
    have := (frozen_iff i a).mpr ⟨ha, he⟩
    simp [h] at this
  · intro h
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hn, he⟩ := (frozen_iff i a).mp ha
    exact he (h a hn)

variable [NeZero L]

theorem q_zero_iff (i : Site o r) :
    q i = 0 ↔ diam L ≤ r ∨ radius o i.val + 1 < r := by
  rw [q_zero]
  constructor
  · intro h
    by_cases hf : diam L ≤ r
    · exact Or.inl hf
    have hi := (active_radius o i.val r).mp i.property
    obtain ⟨a, ha, hd⟩ := outward o i.val (by omega)
    have := (active_radius o a r).mp (h a ha)
    omega
  · intro h a ha
    rw [active_radius]
    have := near_radius o ha
    omega

theorem q_pos_iff (i : Site o r) :
    0 < q i ↔ r < diam L ∧ radius o i.val + 1 = r := by
  have hz := q_zero_iff i
  have ha := (active_radius o i.val r).mp i.property
  omega

theorem inner_ball {s : ℕ} (hp : s+1 < diam L) (hs : 1 ≤ s) (i : Site o (s+1)) :
    q i = 0 ↔ Ball o (s-1) i.val := by
  rw [q_zero_iff, ball_radius]
  omega

theorem full_q (hf : diam L ≤ r) (i : Site o r) : q i = 0 :=
  (q_zero_iff i).mpr (.inl hf)

theorem center_q (hr : 2 ≤ r) (i : Site o r) (hi : i.val = o) : q i = 0 := by
  rw [q_zero_iff, hi, (radius_zero o o).mpr rfl]
  omega

/-- Every noncentral active site has an inward active neighbor with no
frozen neighbors of its own. This also works on the full torus. -/
theorem inner_neighbor (i : Site o r) (hi : i.val ≠ o) :
    ∃ j : Site o r, j ≠ i ∧ i.val ∈ near j.val ∧
      radius o j.val + 1 = radius o i.val ∧ q j = 0 := by
  have hi' : 0 < radius o i.val := Nat.pos_of_ne_zero (mt (radius_zero o i.val).mp hi)
  obtain ⟨a, ha, hd⟩ := inward o i.val hi'
  have ha' := (active_radius o i.val r).mp i.property
  have he : Active o r a := (active_radius o a r).mpr (by omega)
  refine ⟨⟨a, he⟩, ?_, (near_symm _ _).mp ha, hd, (q_zero_iff _).mpr ?_⟩
  · intro h
    have hv : a = i.val := congrArg Subtype.val h
    rw [hv] at hd
    omega
  · change diam L ≤ r ∨ radius o a + 1 < r
    omega

theorem outer_neighbor (hr : 2 ≤ r) (i : Site o r) (hi : 0 < q i) :
    ∃ j : Site o r, j ≠ i ∧ i.val ∈ near j.val ∧
      radius o j.val + 1 = radius o i.val ∧ q j = 0 :=
  inner_neighbor i (fun h => hi.ne' (center_q hr i h))

theorem q_le_three (hr : 2 ≤ r) (i : Site o r) : q i ≤ 3 := by
  by_cases h : q i = 0
  · omega
  obtain ⟨j, _, he, _, _⟩ := outer_neighbor hr i (Nat.pos_of_ne_zero h)
  have hji := (near_symm _ _).mp he
  have hp : frozenNear i ⊂ near i.val := by
    refine ⟨filter_subset _ _, fun hc => ?_⟩
    exact ((frozen_iff _ _).mp (hc hji)).2 j.property
  exact Nat.le_of_lt_succ ((card_lt_card hp).trans_le (near_size _))

theorem radius_one (hL : 3 ≤ L) (i : Site o 1) : i.val = o ∧ q i = 4 := by
  have hi : i.val = o := by
    apply (radius_zero o i.val).mp
    have ha := (active_radius o i.val 1).mp i.property
    unfold diam at ha
    omega
  have he : frozenNear i = near i.val := by
    ext a
    rw [frozen_iff]
    refine ⟨And.left, fun h => ⟨h, fun hc => ?_⟩⟩
    have ha := (active_radius o a 1).mp hc
    unfold diam at ha
    have e := (radius_zero o a).mp (by omega)
    rw [e, hi] at h
    exact no_loop hL o h
  exact ⟨hi, by rw [q, he, four_neighbors hL]⟩

end Layers

/-! ## Codes for the literal frozen field

The field used in the bath stores a fixed offset at each site.
The code counts only frozen plus spins and is independent of that offset.
-/

section Fields
variable {L : ℕ} {o : Torus L} {r : ℕ}

theorem field_sum (i : Site o r) (τ : State (Boundary o r)) :
    fieldOnRim i τ = ∑ a ∈ frozenNear i, physical (freeze τ a) := by
  unfold fieldOnRim frozenNear
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : Ball o r a ∧ ¬Active o r a <;> simp [freeze, ha]

theorem field_zero (i : Site o r) (hi : q i = 0) (τ : State (Boundary o r)) :
    fieldOnRim i τ = 0 := by
  have h : frozenNear i = ∅ := card_eq_zero.mp hi
  rw [field_sum, h, sum_empty]

def code (i : Site o r) (τ : State (Boundary o r)) : Fin (q i + 1) :=
  ⟨((frozenNear i).filter (fun a => freeze τ a = true)).card,
    Nat.lt_succ_of_le (card_filter_le _ _)⟩

private theorem physical_sum (s : Finset (Torus L)) (τ : State (Boundary o r)) :
    (∑ a ∈ s, physical (freeze τ a)) =
      2 * (((s.filter (fun a => freeze τ a = true)).card) : ℝ) - s.card := by
  have h (a : Torus L) : physical (freeze τ a) =
      (if freeze τ a = true then (2:ℝ) else 0) - 1 := by
    cases he : freeze τ a <;> norm_num [physical]
  simp only [h, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

theorem field_value (i : Site o r) (τ : State (Boundary o r)) :
    fieldOnRim i τ = 2 * ((code i τ).val : ℝ) - (q i : ℝ) := by
  rw [field_sum, physical_sum]
  rfl

theorem code_eq (i : Site o r) (τ υ : State (Boundary o r)) :
    code i τ = code i υ ↔ fieldOnRim i τ = fieldOnRim i υ := by
  rw [field_value, field_value, Fin.ext_iff]
  constructor
  · intro h; rw [h]
  · intro h
    have e : ((code i τ).val : ℝ) = (code i υ).val := by linarith
    exact_mod_cast e

/-- Every code occurs if the remaining frozen fields are unrestricted. -/
theorem code_onto (i : Site o r) : Function.Surjective (code i) := by
  intro k
  have hk : k.val ≤ (frozenNear i).card := Nat.le_of_lt_succ k.isLt
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hk
  let τ : State (Boundary o r) := fun a => decide (a.val ∈ s)
  have he : (frozenNear i).filter (fun a => freeze τ a = true) = s := by
    ext a
    rw [mem_filter]
    by_cases ha : a ∈ frozenNear i
    · have hb := (mem_filter.mp ha).2
      simp [ha, freeze, hb, τ]
    · exact iff_of_false (fun h => ha h.1) (fun h => ha (hs h))
  refine ⟨τ, Fin.ext ?_⟩
  change ((frozenNear i).filter (fun a => freeze τ a = true)).card = k.val
  rw [he, hcard]

theorem boundary_offset (hL : 3 ≤ L) (i : Site o r) (τ : State (Boundary o r)) :
    boundarySum i τ = fieldOnRim i τ - (4 - (q i : ℝ)) := by
  have he : (near i.val).filter (fun a => freeze τ a = true) =
      (frozenNear i).filter (fun a => freeze τ a = true) := by
    ext a
    simp only [frozenNear, mem_filter]
    by_cases ha : Ball o r a ∧ ¬Active o r a <;> simp [freeze, ha]
  rw [boundarySum, nbrSum, physical_sum, he, four_neighbors hL, field_value]
  simp only [code, Nat.cast_ofNat]
  ring

end Fields

/-! ## Coupled jumps and agreement at used sites -/

abbrev BallConfig {L : ℕ} (o : Torus L) (r : ℕ) :=
  Config (Site o r) (Boundary o r)

abbrev BallMark {L : ℕ} (o : Torus L) (r : ℕ) :=
  Mark (Site o r) (Boundary o r)

section Transport
variable {L : ℕ} {o : Torus L} {r : ℕ}

/-- Total spin of the neighbors, including both active and frozen spins. -/
def totalAt (i : Site o r) (x : BallConfig o r) : ℝ :=
  nbrSum (extend (freeze x.2) x.1) i.val

/-- The two active spins at a used site agree, as do their total fields.
No separate agreement of the frozen contributions is assumed. -/
def aligned (s : Finset (BallMark o r)) (x y : BallConfig o r) : Prop :=
  ∀ i : Site o r, Sum.inl i ∈ s →
    x.1 i = y.1 i ∧ totalAt i x = totalAt i y

theorem total_diff (i : Site o r) (x y : BallConfig o r) (hx : x.1 = y.1) :
    totalAt i x - totalAt i y = fieldOnRim i x.2 - fieldOnRim i y.2 := by
  unfold totalAt
  rw [hx, boundary_diff]
  simp only [boundarySum, nbrSum, fieldOnRim, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : Ball o r a ∧ ¬Active o r a <;> simp [freeze, h]

theorem aligned.field {s : Finset (BallMark o r)} {x y : BallConfig o r}
    (h : aligned s x y) (hx : x.1 = y.1) (i : Site o r) (hi : Sum.inl i ∈ s) :
    fieldOnRim i x.2 = fieldOnRim i y.2 := by
  rw [← sub_eq_zero, ← total_diff i x y hx, (h i hi).2, sub_self]

variable [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

abbrev bath := ballBath m hL o r 0 le_rfl

theorem label_iff (i : Site o r) (x y : BallConfig o r) :
    (jumps (bath m hL o r) (.inl i)).label x = (jumps (bath m hL o r) (.inl i)).label y ↔
      x.1 i = y.1 i ∧ totalAt i x = totalAt i y := by
  change (x.1 i, frequency m i (x.1,x.2)) = (y.1 i, frequency m i (y.1,y.2)) ↔ _
  rw [Prod.mk.injEq, freq_formula m hL, freq_formula m hL]
  by_cases h : x.1 i = y.1 i
  · have hn : -2 * physical (y.1 i) ≠ 0 := by cases he : y.1 i <;> norm_num [physical]
    rw [h, mul_right_inj' hn, add_right_inj, mul_right_inj' m.ferromagnetic.ne']
    rfl
  · simp only [h, false_and]

/-- A legal simultaneous flip leaves every difference of total neighbor
sums unchanged, including differences at earlier, already used sites. -/
theorem total_difference_preserved (k : BallMark o r) (x y : BallConfig o r)
    (he : (jumps (bath m hL o r) k).label x = (jumps (bath m hL o r) k).label y)
    (i : Site o r) :
    totalAt i ((jumps (bath m hL o r) k).move x) -
        totalAt i ((jumps (bath m hL o r) k).move y) = totalAt i x - totalAt i y := by
  rcases k with a | a | b
  · have hs := ((label_iff m hL o r a x y).mp he).1
    change nbrSum (extend (freeze x.2) (Chain.flipAt a x.1)) i.val -
        nbrSum (extend (freeze y.2) (Chain.flipAt a y.1)) i.val = _
    simp only [totalAt, nbrSum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : z = a.val
    · subst z
      simp only [extend_val, Chain.flipAt, at_same, hs, sub_self]
    · unfold Chain.flipAt
      rw [extend_other _ _ a h, extend_other _ _ a h]
  · rfl
  · rfl

theorem aligned_step (k : BallMark o r) (s : Finset (BallMark o r)) (x y : BallConfig o r)
    (h : aligned s x y)
    (he : (jumps (bath m hL o r) k).label x = (jumps (bath m hL o r) k).label y) :
    aligned (addMark k s) ((jumps (bath m hL o r) k).move x)
      ((jumps (bath m hL o r) k).move y) := by
  intro i hi
  have old : x.1 i = y.1 i ∧ totalAt i x = totalAt i y := by
    rcases mem_addMark.mp hi with e | hu
    · subst k; exact (label_iff m hL o r i x y).mp he
    · exact h i hu
  refine ⟨(moves_spin _ _ _ _ _).mpr old.1, ?_⟩
  rw [← sub_eq_zero, total_difference_preserved m hL o r k x y he, old.2, sub_self]

/-- The instantiated support invariant required by B16. -/
theorem ball_reach : Reach (jumps (bath m hL o r)) aligned where
  start := by simp [aligned]
  step := fun k s x y h he _ => aligned_step m hL o r k s x y h he

theorem sector_fields (x y : BallConfig o r) :
    sector (bath m hL o r) x = sector (bath m hL o r) y ↔
    x.1 = y.1 ∧ ∀ i : Site o r, fieldOnRim i x.2 = fieldOnRim i y.2 := by
  rw [sector_iff, bath, memory_v4]
  simp

end Transport

/-! ## Single omission

The argument uses the total sum at a used neighbor. Inferring equality of
frozen fields before establishing spin agreement would lose cancellations.
-/

section Single
variable {L : ℕ} [NeZero L] {o : Torus L} {r : ℕ}
variable {s : Finset (BallMark o r)} {x y : BallConfig o r}

theorem used_of_not_unseen {A B : Type} [Fintype A] [DecidableEq A]
    {s : Finset (Mark A B)} {i : A} (hi : i ∉ unseen s) : Sum.inl i ∈ s := by
  by_contra hn
  exact hi (mem_filter.mpr ⟨mem_univ i, hn⟩)

theorem used_elsewhere {i : Site o r} (hs : unseen s = {i})
    (j : Site o r) (hj : j ≠ i) : Sum.inl j ∈ s :=
  used_of_not_unseen (by rw [hs]; simpa only [mem_singleton] using hj)

theorem equal_elsewhere {i : Site o r} (hs : unseen s = {i}) (h : aligned s x y)
    (j : Site o r) (hj : j ≠ i) : x.1 j = y.1 j :=
  (h j (used_elsewhere hs j hj)).1

theorem equal_active_of_spin {i : Site o r} (hs : unseen s = {i}) (h : aligned s x y)
    (he : x.1 i = y.1 i) : x.1 = y.1 := by
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ he
  · exact equal_elsewhere hs h j hj

/-- At j all neighbors are active. Apart from i, every one of their
contributions cancels in the difference, including across the periodic seam. -/
theorem isolated_difference {i j : Site o r} (hs : unseen s = {i}) (h : aligned s x y)
    (hij : i.val ∈ near j.val) (hj : q j = 0) :
    totalAt j x - totalAt j y = physical (x.1 i) - physical (y.1 i) := by
  unfold totalAt nbrSum
  rw [← sum_sub_distrib, sum_eq_single_of_mem i.val hij]
  · rw [extend_val, extend_val]
  · intro a ha hai
    let k : Site o r := ⟨a, (q_zero j).mp hj a ha⟩
    have hk : k ≠ i := fun he => hai (congrArg Subtype.val he)
    change physical (extend (freeze x.2) x.1 k.val) -
      physical (extend (freeze y.2) y.1 k.val) = 0
    rw [extend_val, extend_val, equal_elsewhere hs h k hk, sub_self]

theorem forced_spin {i j : Site o r} (hs : unseen s = {i}) (h : aligned s x y)
    (hne : j ≠ i) (hij : i.val ∈ near j.val) (hj : q j = 0) : x.1 i = y.1 i := by
  have he := isolated_difference hs h hij hj
  rw [(h j (used_elsewhere hs j hne)).2, sub_self] at he
  have inj : Function.Injective physical := by
    intro a b
    cases a <;> cases b <;> norm_num [physical]
  exact inj (sub_eq_zero.mp he.symm)

/-- The inward-neighbor argument actually applies to any noncentral omission. -/
theorem noncentral_spin {i : Site o r} (hi : i.val ≠ o) (hs : unseen s = {i})
    (h : aligned s x y) : x.1 i = y.1 i := by
  obtain ⟨j, hne, hij, _, hj⟩ := inner_neighbor i hi
  exact forced_spin hs h hne hij hj

/-- The single missing outer spin in the proof of v6 (6). -/
theorem single_outer_spin (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (h : aligned s x y) : x.1 i = y.1 i := by
  obtain ⟨j, hne, hij, _, hj⟩ := outer_neighbor hr i hi
  exact forced_spin hs h hne hij hj

theorem single_outer_support (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (h : aligned s x y) :
    x.1 = y.1 ∧ ∀ k : Site o r, k ≠ i → fieldOnRim k x.2 = fieldOnRim k y.2 := by
  have hx := equal_active_of_spin hs h (single_outer_spin hr hi hs h)
  exact ⟨hx, fun k hk => h.field hx k (used_elsewhere hs k hk)⟩

theorem single_sphere_spin (hr : 2 ≤ r) (hp : r < diam L)
    {i : Site o r} (hi : radius o i.val = r-1)
    (hs : unseen s = {i}) (h : aligned s x y) : x.1 i = y.1 i :=
  single_outer_spin hr ((q_pos_iff i).mpr ⟨hp, by omega⟩) hs h

end Single

/-! ## What remains of the sector pinching on the support -/

section Labels
variable {L : ℕ} {o : Torus L} {r : ℕ}

def spinLabel (i : Site o r) (x : BallConfig o r) := x.1 i

def fieldLabel (i : Site o r) (x : BallConfig o r) : Fin (q i + 1) := code i x.2

def pairLabel (i : Site o r) (x : BallConfig o r) := (spinLabel i x, fieldLabel i x)

/-- Fixing this label fixes the active configuration and every frozen
field except that at i. It does not fix the frozen configuration. -/
def otherFields (i : Site o r) (x : BallConfig o r) :=
  (x.1, fun k : {j : Site o r // j ≠ i} => fieldOnRim k.val x.2)

variable [NeZero L] (m : Model) (hL : 3 ≤ L)
variable {s : Finset (BallMark o r)} {x y : BallConfig o r}

theorem complete_sector (hs : unseen s = ∅) (h : aligned s x y) :
    sector (bath m hL o r) x = sector (bath m hL o r) y := by
  have hu (i : Site o r) : Sum.inl i ∈ s := used_of_not_unseen (by simp [hs])
  have hx := funext (fun i => (h i (hu i)).1)
  exact (sector_fields m hL o r x y).mpr ⟨hx, fun i => h.field hx i (hu i)⟩

theorem single_pair {i : Site o r} (hs : unseen s = {i}) (h : aligned s x y) :
    sector (bath m hL o r) x = sector (bath m hL o r) y ↔ pairLabel i x = pairLabel i y := by
  rw [sector_fields, pairLabel, pairLabel, Prod.mk.injEq, spinLabel, spinLabel,
    fieldLabel, fieldLabel, code_eq]
  constructor
  · exact fun he => ⟨congrFun he.1 i, he.2 i⟩
  · rintro ⟨hi, hb⟩
    have hx := equal_active_of_spin hs h hi
    refine ⟨hx, fun k => ?_⟩
    by_cases hk : k = i
    · subst k; exact hb
    · exact h.field hx k (used_elsewhere hs k hk)

theorem single_inner {i : Site o r} (hi : q i = 0) (hs : unseen s = {i})
    (h : aligned s x y) :
    sector (bath m hL o r) x = sector (bath m hL o r) y ↔ spinLabel i x = spinLabel i y := by
  rw [single_pair m hL hs h, pairLabel, pairLabel, Prod.mk.injEq, fieldLabel, fieldLabel,
    code_eq, field_zero i hi, field_zero i hi, and_iff_left rfl]

theorem single_outer (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (h : aligned s x y) :
    sector (bath m hL o r) x = sector (bath m hL o r) y ↔ fieldLabel i x = fieldLabel i y := by
  have he : spinLabel i x = spinLabel i y := single_outer_spin hr hi hs h
  rw [single_pair m hL hs h, pairLabel, pairLabel, Prod.mk.injEq, he, and_iff_right rfl]

theorem single_block (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (h : aligned s x y) : otherFields i x = otherFields i y := by
  obtain ⟨hx, hb⟩ := single_outer_support hr hi hs h
  exact Prod.ext hx (funext fun k => hb k.val k.property)

theorem local_entry {U : Type} (l : BallConfig o r → U)
    (he : sector (bath m hL o r) x = sector (bath m hL o r) y ↔ l x = l y)
    (O : Mat (BallConfig o r)) :
    (O - pinch l O) x y = (O - survive (bath m hL o r) O) x y := by
  by_cases h : l x = l y
  · simp [survive, pinch, blocks, h, he.mpr h]
  · simp [survive, pinch, blocks, h, mt he.mp h]

theorem inner_entry {i : Site o r} (hi : q i = 0) (hs : unseen s = {i})
    (h : aligned s x y) (O : Mat (BallConfig o r)) :
    (O - pinch (spinLabel i) O) x y = (O - survive (bath m hL o r) O) x y :=
  local_entry m hL _ (single_inner m hL hi hs h) O

theorem outer_entry (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (h : aligned s x y) (O : Mat (BallConfig o r)) :
    (O - pinch (fieldLabel i) O) x y = (O - survive (bath m hL o r) O) x y :=
  local_entry m hL _ (single_outer m hL hr hi hs h) O

end Labels

/-! ## Support of an actual unnormalized history output -/

/-- Use the same instance for frozen states as in the generic B16 bath. -/
local instance boundaryDec {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

section Outputs
variable {W I : Type} [Fintype W] [Fintype I]

/-- Pairing against the matrix unit at (y,x) reads the entry at (x,y).
Both real and imaginary parts are tested. -/
theorem matrix_support {j : I → Jump W} {R : Finset I → W → W → Prop} (hr : Reach j R)
    {ρ : Density W} {t : ℝ} {s : Finset I} {η : Output W} (hw : Word j ρ t s η)
    {S : Matrix W W ℂ} (he : ∀ O, pairing S O = η O)
    {x y : W} (hne : S x y ≠ 0) : R s y x := by
  by_contra hn
  have hz (z : ℂ) : (S x y * z).re = 0 := by
    have hp : pairing S (unitEntry y x z) = (S x y * z).re := by
      rw [pairing_entries]
      simp only [unitEntry, mul_ite, mul_zero, apply_ite Complex.re, Complex.zero_re]
      simp
    rw [← hp, he]
    apply hw.vanish hr
    intro a b hab
    by_cases ha : y = a
    · subst a
      have hb : x ≠ b := fun e => hn (e.symm ▸ hab)
      simp [unitEntry, hb]
    · simp [unitEntry, ha]
  apply hne
  apply Complex.ext
  · simpa using hz 1
  · simpa [Complex.mul_I_re] using hz Complex.I

variable {L : ℕ} [NeZero L] {o : Torus L} {r : ℕ} {m : Model} {hL : 3 ≤ L}
variable {s : Finset (BallMark o r)} {ρ : Density (BallConfig o r)} {t : ℝ}
variable {η : Output (BallConfig o r)} {S : Matrix (BallConfig o r) (BallConfig o r) ℂ}

theorem word_aligned (hw : Word (jumps (bath m hL o r)) ρ t s η)
    (he : ∀ O, pairing S O = η O) {x y : BallConfig o r} (hne : S x y ≠ 0) :
    aligned s x y := by
  have h := matrix_support (ball_reach m hL o r) hw he hne
  exact fun k hk => ⟨(h k hk).1.symm, (h k hk).2.symm⟩

/-- Any output matrix representing this word is supported on pairs with
fixed active spins and all frozen fields fixed except possibly b_i. -/
theorem word_outer_support (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (hw : Word (jumps (bath m hL o r)) ρ t s η)
    (he : ∀ O, pairing S O = η O) {x y : BallConfig o r} (hne : S x y ≠ 0) :
    x.1 = y.1 ∧ ∀ k : Site o r, k ≠ i → fieldOnRim k x.2 = fieldOnRim k y.2 :=
  single_outer_support hr hi hs (word_aligned hw he hne)

/-- B16 supplies the output matrix, including for the zero functional. -/
theorem word_outer_matrix (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (hw : Word (jumps (bath m hL o r)) ρ t s η) :
    ∃ M : Matrix (BallConfig o r) (BallConfig o r) ℂ,
      M.PosSemidef ∧ (∀ O, pairing M O = η O) ∧
      (∀ x y, M x y ≠ 0 → otherFields i x = otherFields i y) ∧
      WeightedPinching.discard (sector (bath m hL o r)) M =
        WeightedPinching.discard (fieldLabel i) M := by
  obtain ⟨M, hp, he⟩ := hw.matrix
  refine ⟨M, hp, he, fun x y hn => single_block hr hi hs (word_aligned hw he hn), ?_⟩
  apply Matrix.ext
  intro x y
  by_cases hn : M x y = 0
  · simp [WeightedPinching.discard, hn]
  · have e := single_outer m hL hr hi hs (word_aligned hw he hn)
    by_cases hu : fieldLabel i x = fieldLabel i y <;> simp [WeightedPinching.discard, e, hu]

theorem word_outer_test (hr : 2 ≤ r) {i : Site o r} (hi : 0 < q i)
    (hs : unseen s = {i}) (hw : Word (jumps (bath m hL o r)) ρ t s η)
    (O : Mat (BallConfig o r)) :
    η (O - survive (bath m hL o r) O) = η (O - pinch (fieldLabel i) O) := by
  symm
  exact hw.replace (ball_reach m hL o r) (fun _ _ h => outer_entry m hL hr hi hs h O)

theorem word_inner_test {i : Site o r} (hi : q i = 0)
    (hs : unseen s = {i}) (hw : Word (jumps (bath m hL o r)) ρ t s η)
    (O : Mat (BallConfig o r)) :
    η (O - survive (bath m hL o r) O) = η (O - pinch (spinLabel i) O) := by
  symm
  exact hw.replace (ball_reach m hL o r) (fun _ _ h => inner_entry m hL hi hs h O)

end Outputs

/-! ## Reduction of the B16 certificate to two one-site tests

The order estimates themselves are left as explicit hypotheses.
The outer test may be chosen separately on each fixed block of otherFields.
-/

section Reduction
variable {L : ℕ} [NeZero L] {o : Torus L} {r : ℕ}

theorem many_cost (d : Site o r → State (Boundary o r) → ℝ)
    (hd : ∀ i τ, 1 ≤ d i τ) (s : Finset (BallMark o r)) (hs : 2 ≤ (unseen s).card)
    (τ : State (Boundary o r)) : 2 ≤ ∑ i ∈ unseen s, d i τ := by
  calc
    (2:ℝ) ≤ ((unseen s).card : ℝ) := by exact_mod_cast hs
    _ = ∑ _i ∈ unseen s, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum (fun i _ => hd i τ)

def InnerTest (d : Site o r → State (Boundary o r) → ℝ) : Prop :=
  ∀ i : Site o r, q i = 0 → ∀ O : Mat (BallConfig o r), Bound O 1 →
    Pos (diagonal d i + (O - pinch (spinLabel i) O)) ∧
    Pos (diagonal d i - (O - pinch (spinLabel i) O))

def OuterTest (d : Site o r → State (Boundary o r) → ℝ) : Prop :=
  ∀ i : Site o r, 0 < q i → ∀ O : Mat (BallConfig o r), Bound O 1 →
    ∃ H : Mat (BallConfig o r),
      (∀ x y, otherFields i x = otherFields i y → H x y = (O - pinch (fieldLabel i) O) x y) ∧
      Pos (diagonal d i + H) ∧ Pos (diagonal d i - H)

theorem reduce_local (m : Model) (hL : 3 ≤ L) (hr : 2 ≤ r)
    {d : Site o r → State (Boundary o r) → ℝ} (hd : ∀ i τ, 1 ≤ d i τ)
    (hin : InnerTest d) (hout : OuterTest d) :
    LocalBound (bath m hL o r) d aligned := by
  intro O ho s
  by_cases h0 : unseen s = ∅
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro x y hxy
      simp [survive, pinch, blocks, complete_sector m hL h0 hxy]
    · rw [add_zero]; exact missing_pos _ _
    · rw [sub_zero]; exact missing_pos _ _
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp h0
  by_cases hs : unseen s = {i}
  · rw [missing_eq, hs, sum_singleton]
    by_cases hq : q i = 0
    · exact ⟨O - pinch (spinLabel i) O,
        fun _ _ h => inner_entry m hL hq hs h O, hin i hq O ho⟩
    · have hp := Nat.pos_of_ne_zero hq
      obtain ⟨H, he, hord⟩ := hout i hp O ho
      exact ⟨H, fun x y h => (he x y (single_block hr hp hs h)).trans
        (outer_entry m hL hr hp hs h O), hord⟩
  · have hlt : {i} ⊂ unseen s :=
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi, Ne.symm hs⟩
    have hcard : 2 ≤ (unseen s).card := by
      have hc := card_lt_card hlt
      rw [card_singleton] at hc
      exact hc
    exact ⟨O - survive (bath m hL o r) O, fun _ _ _ => rfl,
      enough_weight _ d (fun j τ => zero_le_one.trans (hd j τ)) s (many_cost d hd s hcard) ho⟩

theorem eq8_of_tests (m : Model) (hL : 3 ≤ L) (hr : 2 ≤ r)
    {d : Site o r → State (Boundary o r) → ℝ} (hd : ∀ i τ, 1 ≤ d i τ)
    (hin : InnerTest d) (hout : OuterTest d) (ρ : Density (BallConfig o r)) (t : ℝ) :
    WordBound (bath m hL o r) d ρ t :=
  local_to_eq8 _ (ball_reach m hL o r) (reduce_local m hL hr hd hin hout) ρ t

end Reduction

end
end IsingGraphBalls.BallLayers
