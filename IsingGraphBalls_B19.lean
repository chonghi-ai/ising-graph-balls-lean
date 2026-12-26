import IsingGraphBalls_B18

/-!
# Batch 19. Large graph balls on the two-dimensional Ising torus

Rapid mixing on graph balls of the two-dimensional Ising torus, v6.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* The paper uses radius r = s+1. Proper means s+1 < diam L.
* inner_card and outer_card identify the two finsets in B18. p_eq,
  p_wrapped_exact and k_exact count them, even across the cyclic seam.
* inward_card counts actual inward neighbours. q_three_card_le controls
  the four possible exceptions in the cost sum.
* equation_ten gives the complete chain of (10). coefficient_radius_three
  realizes its endpoint for the coefficient of (6) when L ≥ 6.
* coefficient_uniform gives the finite bound 1 ≤ coefficient ≤ 1+1/r.
  uniform_bigO and coefficient_tendsto allow varying sizes and centres.
* F_large and comparison_large apply (10) to B18's spectral estimate.
  The assertion of convergence to one concerns the coefficient of (6).
-/

set_option autoImplicit false
namespace IsingGraphBalls.LargeBalls
open Finset Real Gibbs Dynamics Davies Audit WeightedHistory BallLayers LayerBound Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## The four half-open sides of a planar diamond -/

section Plane

/-- Each side includes its initial vertex and omits its final vertex. -/
def sidePoint (s : ℕ) : Bool × Bool × Fin s → Point
  | (true,  true,  i) => ((s : ℤ) - i.val, i.val)
  | (true,  false, i) => (-(i.val : ℤ), (s : ℤ) - i.val)
  | (false, true,  i) => ((i.val : ℤ) - s, -(i.val : ℤ))
  | (false, false, i) => (i.val, (i.val : ℤ) - s)

theorem sidePoint_length {s : ℕ} (z : Bool × Bool × Fin s) :
    l1 (sidePoint s z) = s := by
  rcases z with ⟨a,b,i⟩
  cases a <;> cases b <;> simp only [sidePoint, l1, abs_eq_max_neg] <;> omega

theorem sidePoint_injective (s : ℕ) : Function.Injective (sidePoint s) := by
  rintro ⟨a,b,⟨i,hi⟩⟩ ⟨c,d,⟨j,hj⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [sidePoint, Prod.mk.injEq, Fin.mk.injEq, true_and] <;> intro h <;>
    omega

theorem sidePoint_onto {s : ℕ} (hs : 0 < s) {u : Point} (hu : l1 u = s) :
    ∃ z, sidePoint s z = u := by
  rcases u with ⟨a,b⟩
  simp only [l1, abs_eq_max_neg] at hu
  by_cases h₁ : 0 < a ∧ 0 ≤ b
  · exact ⟨(true,true,⟨b.toNat, by omega⟩), by simp only [sidePoint, Prod.mk.injEq]; omega⟩
  by_cases h₂ : a ≤ 0 ∧ 0 < b
  · exact ⟨(true,false,⟨(-a).toNat, by omega⟩), by simp only [sidePoint, Prod.mk.injEq]; omega⟩
  by_cases h₃ : a < 0 ∧ b ≤ 0
  · exact ⟨(false,true,⟨(-b).toNat, by omega⟩), by simp only [sidePoint, Prod.mk.injEq]; omega⟩
  · exact ⟨(false,false,⟨a.toNat, by omega⟩), by simp only [sidePoint, Prod.mk.injEq]; omega⟩

end Plane

/-! ## Counting on the torus, including wrapped levels -/

section Levels
variable {L : ℕ} [NeZero L]

def level (o : Torus L) (s : ℕ) : Finset (Torus L) :=
  univ.filter fun x => radius o x = s

def disk (o : Torus L) (d : ℕ) : Finset (Torus L) :=
  univ.filter fun x => radius o x ≤ d

@[simp] theorem mem_level {o x : Torus L} {s : ℕ} :
    x ∈ level o s ↔ radius o x = s := by simp [level]

@[simp] theorem mem_disk {o x : Torus L} {d : ℕ} :
    x ∈ disk o d ↔ radius o x ≤ d := by simp [disk]

theorem level_subset (o : Torus L) {s : ℕ} (hs : 0 < s) :
    level o s ⊆ univ.image (fun z => project o (sidePoint s z)) := by
  intro x hx
  have h : l1 (shortLift o x) = s := by rw [length_lift, mem_level.mp hx]
  obtain ⟨z,hz⟩ := sidePoint_onto hs h
  exact mem_image.mpr ⟨z, mem_univ _, by rw [hz, lift_back]⟩

theorem level_card_le (o : Torus L) {s : ℕ} (hs : 0 < s) :
    (level o s).card ≤ 4*s := by
  refine (card_le_card (level_subset o hs)).trans (card_image_le.trans ?_)
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

theorem level_card_eq (o : Torus L) {s : ℕ} (hs : 0 < s) (hL : 2*s < L) :
    (level o s).card = 4*s := by
  have small (z : Bool × Bool × Fin s) : supNorm (sidePoint s z) ≤ s := by
    have h := sidePoint_length z
    simp only [supNorm, l1, Int.abs_eq_natAbs] at h ⊢
    omega
  have inj : Function.Injective (fun z => project o (sidePoint s z)) :=
    fun z w h => sidePoint_injective s
      (project_inj (by omega : (2:ℤ)*s < L) (small z) (small w) h)
  have eq : level o s = univ.image (fun z => project o (sidePoint s z)) := by
    apply Subset.antisymm (level_subset o hs)
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    have h := sidePoint_length z
    simp only [l1, Int.abs_eq_natAbs] at h
    rw [mem_level, radius_project _ _ (by omega) (by omega)]
    omega
  rw [eq, card_image_of_injective _ inj, card_univ]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

theorem disk_succ (o : Torus L) (d : ℕ) :
    (disk o (d+1)).card = (disk o d).card + (level o (d+1)).card := by
  have eq : disk o (d+1) = disk o d ∪ level o (d+1) := by
    ext x
    rw [mem_disk, mem_union, mem_disk, mem_level]
    omega
  rw [eq, card_union_of_disjoint]
  exact disjoint_left.mpr fun x h₁ h₂ => by
    have := mem_disk.mp h₁
    have := mem_level.mp h₂
    omega

theorem disk_card (o : Torus L) {d : ℕ} (hL : 2*d < L) :
    (disk o d).card = 1 + 2*d*(d+1) := by
  induction d with
  | zero =>
    have h : disk o 0 = {o} := by ext x; simp [radius_zero]
    simp [h]
  | succ d ih =>
    rw [disk_succ, ih (by omega), level_card_eq o (by omega) hL]
    ring

end Levels

section Counts
variable {L : ℕ} [NeZero L] (o : Torus L) {s : ℕ}

/-- The inner sites of (6) are exactly the graph ball of radius s-1. -/
theorem inner_image (hp : s+1 < diam L) (hs : 1 ≤ s) :
    (innerSites o (s+1)).image Subtype.val = disk o (s-1) := by
  ext x
  rw [mem_image, mem_disk]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (ball_radius _ _ _).mp ((inner_ball hp hs i).mp (mem_filter.mp hi).2)
  · intro hx
    let i : Site o (s+1) := ⟨x, (active_radius o x _).mpr (Or.inr (by omega))⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (inner_ball hp hs i).mpr
      ((ball_radius o x _).mpr hx)⟩, rfl⟩

theorem outer_image (hp : s+1 < diam L) :
    (outerSites o (s+1)).image Subtype.val = level o s := by
  ext x
  rw [mem_image, mem_level]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact Nat.succ.inj ((q_pos_iff i).mp (mem_filter.mp hi).2).2
  · intro hx
    let i : Site o (s+1) := ⟨x, (active_radius o x _).mpr (Or.inr (by omega))⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (q_pos_iff i).mpr ⟨hp, congrArg Nat.succ hx⟩⟩, rfl⟩

theorem inner_card (hp : s+1 < diam L) (hs : 1 ≤ s) :
    (innerSites o (s+1)).card = (disk o (s-1)).card := by
  rw [← inner_image o hp hs, card_image_of_injective _ Subtype.val_injective]

theorem outer_card (hp : s+1 < diam L) :
    (outerSites o (s+1)).card = (level o s).card := by
  rw [← outer_image o hp, card_image_of_injective _ Subtype.val_injective]

theorem k_le (hp : s+1 < diam L) (hs : 1 ≤ s) :
    (outerSites o (s+1)).card ≤ 4*s := by
  rw [outer_card o hp]
  exact level_card_le o hs

theorem p_eq (hp : s+1 < diam L) (hs : 1 ≤ s) (h : s ≤ L/2) :
    (innerSites o (s+1)).card = 1 + 2*s*(s-1) := by
  rw [inner_card o hp hs, disk_card o (by omega), Nat.sub_add_cancel hs]
  ring

theorem p_wrapped (hp : s+1 < diam L) (h : L/2 < s) :
    1 + 2*(L/2)*(L/2-1) ≤ (innerSites o (s+1)).card := by
  unfold diam at hp
  have sub : disk o (L/2-1) ⊆ disk o (s-1) := fun _ hx =>
    mem_disk.mpr ((mem_disk.mp hx).trans (by omega))
  have hc := card_le_card sub
  rw [disk_card o (by omega), Nat.sub_add_cancel (by omega : 1 ≤ L/2)] at hc
  rw [inner_card o hp (by omega)]
  exact le_trans (le_of_eq (by ring)) hc

end Counts

/-! ## Two lower bounds on the inner population -/

section Growth
variable {L : ℕ} [NeZero L] (o : Torus L) {s : ℕ}

theorem inner_growth (hp : s+1 < diam L) (hs : 2 ≤ s) :
    5*(s:ℝ)/2 ≤ (innerSites o (s+1)).card ∧
    (s:ℝ)^2/2 ≤ (innerSites o (s+1)).card := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  by_cases h : s ≤ L/2
  · rw [p_eq o hp (by omega) h, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    constructor <;> nlinarith only [hs', sq_nonneg ((s:ℝ) - 2)]
  · have hc := p_wrapped o hp (by omega)
    unfold diam at hp
    have hm : (3:ℝ) ≤ ↑(L/2) := by exact_mod_cast (by omega : 3 ≤ L/2)
    have hsm : (s:ℝ) + 2 ≤ 2*↑(L/2) := by exact_mod_cast (by omega : s+2 ≤ 2*(L/2))
    have hsq := mul_self_le_mul_self (by linarith only [hs'] : (0:ℝ) ≤ s)
      (show (s:ℝ) ≤ 2*↑(L/2)-2 by linarith only [hsm])
    have hl : (1:ℝ) + 2*↑(L/2)*(↑(L/2)-1) ≤ (innerSites o (s+1)).card := by
      have hcast := Nat.cast_le (α := ℝ) |>.mpr hc
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L/2), Nat.cast_one] at hcast
      exact hcast
    constructor
    · nlinarith only [hl, hsm, hm, sq_nonneg ((↑(L/2):ℝ)-3)]
    · nlinarith only [hl, hsq, hm]

end Growth

/-! ## Exact counts after wrapping

Use the same half-open sides, keeping just the unique lifts in the
fundamental rectangle. Its negative and positive extents differ by one
when L is even. -/

section Rectangle
variable {L : ℕ} [NeZero L] {s : ℕ}

def Fits (L : ℕ) (u : Point) : Prop :=
  (-(↑((L-1)/2) : ℤ) ≤ u.1 ∧ u.1 ≤ ↑(L/2)) ∧
  (-(↑((L-1)/2) : ℤ) ≤ u.2 ∧ u.2 ≤ ↑(L/2))

theorem fits_lift (o x : Torus L) : Fits L (shortLift o x) := by
  have := ZMod.val_lt (x.1-o.1)
  have := ZMod.val_lt (x.2-o.2)
  simp only [Fits, shortLift, centered]
  split_ifs <;> omega

theorem project_fits {o : Torus L} {u v : Point} (hu : Fits L u) (hv : Fits L v)
    (he : project o u = project o v) : u = v := by
  have unique {a b : ℤ} (hab : (a : ZMod L) = (b : ZMod L)) (h : |b-a| < L) :
      a = b := by
    have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b L).mp hab)
    rw [Int.abs_eq_natAbs] at h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  simp only [project, Prod.mk.injEq, add_right_inj] at he
  unfold Fits at hu hv
  have := NeZero.ne L
  exact Prod.ext (unique he.1 (by rw [abs_eq_max_neg]; omega))
    (unique he.2 (by rw [abs_eq_max_neg]; omega))

theorem level_card_filter (o : Torus L) (hs : 0 < s) :
    (level o s).card =
      (univ.filter fun z => Fits L (sidePoint s z)).card := by
  symm
  apply card_bij (fun z _ => project o (sidePoint s z))
  · intro z hz
    have h := (mem_filter.mp hz).2
    unfold Fits at h
    have ht := sidePoint_length z
    simp only [l1, Int.abs_eq_natAbs] at ht
    rw [mem_level, radius_project _ _ (by omega) (by omega)]
    omega
  · intro z hz w hw he
    exact sidePoint_injective s (project_fits (mem_filter.mp hz).2 (mem_filter.mp hw).2 he)
  · intro x hx
    obtain ⟨z,hz⟩ := sidePoint_onto hs
      (show l1 (shortLift o x) = s by rw [length_lift, mem_level.mp hx])
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, by rw [hz]; exact fits_lift o x⟩,
      by rw [hz, lift_back]⟩

end Rectangle

section Exact
variable {L : ℕ} [NeZero L] {s : ℕ}

/-- Number of indices on a half-open side with s-i ≤ a and i ≤ b. -/
def sideCount (s a b : ℕ) : ℕ := min s (b+1) - (s-a)

theorem side_interval (a b : ℕ) (P : Fin s → Prop) [DecidablePred P]
    (hs : 0 < s) (h : ∀ i, P i ↔ s-i.val ≤ a ∧ i.val ≤ b) :
    (∑ i : Fin s, if P i then 1 else 0) = sideCount s a b := by
  have eq : (univ.filter P).image Fin.val = Icc (s-a) (min (s-1) b) := by
    ext j
    rw [mem_image, mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := (h i).mp (mem_filter.mp hi).2
      omega
    · intro hj
      exact ⟨⟨j,by omega⟩, mem_filter.mpr ⟨mem_univ _, (h _).mpr (by dsimp; omega)⟩, rfl⟩
  rw [← card_filter, ← card_image_of_injective _ Fin.val_injective, eq, Nat.card_Icc,
    sideCount]
  omega

theorem clipped_sides (o : Torus L) (hs : 0 < s) :
    let m := L/2
    let n := (L-1)/2
    (level o s).card = sideCount s m m + sideCount s m n +
      (sideCount s n n + sideCount s n m) := by
  dsimp only
  rw [level_card_filter o hs, card_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) (congrArg₂ Nat.add ?_ ?_) <;>
    apply side_interval _ _ _ hs <;> intro i <;>
    simp only [Fits, sidePoint] <;> omega

/-- At half the even period, the four axial tips project to just two. -/
theorem level_mid (o : Torus L) (hL : 3 ≤ L) :
    (level o (L/2)).card = 4*(L/2) - (if L % 2 = 0 then 2 else 0) := by
  rw [clipped_sides o (by omega)]
  simp only [sideCount]
  split <;> omega

theorem level_wrapped (o : Torus L) (hm : L/2 < s) (hs : s < diam L) :
    (level o s).card = 4*(L-s) := by
  unfold diam at hs
  rw [clipped_sides o (by omega)]
  simp only [sideCount]
  omega

/-- Complete outer cardinality for the proper balls in (10). -/
theorem k_exact (o : Torus L) (hp : s+1 < diam L) (hs : 2 ≤ s) :
    (outerSites o (s+1)).card =
      if s < L/2 then 4*s else if s = L/2 then
        4*s - (if L % 2 = 0 then 2 else 0) else 4*(L-s) := by
  rw [outer_card o hp]
  unfold diam at hp
  split
  · exact level_card_eq o (by omega) (by omega)
  split
  · subst s
    exact level_mid o (by omega)
  · exact level_wrapped o (by omega) (by unfold diam; omega)

end Exact

section Complement
variable {L : ℕ} [NeZero L]

/-- The missing cap has paired levels and, in even period, a single last vertex. -/
theorem disk_complement (o : Torus L) (hL : 3 ≤ L) {d : ℕ} (hm : L/2 ≤ d)
    (hd : d < diam L) :
    (disk o d).card + 2*(L-d)*(L-d-1) + (if L % 2 = 0 then 1 else 0) = L^2 := by
  induction d, hm using Nat.le_induction with
  | base =>
    have h := disk_succ o (L/2-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L/2), disk_card o (d := L/2-1) (by omega),
      Nat.sub_add_cancel (by omega : 1 ≤ L/2), level_mid o hL] at h
    rw [h]
    have hm : 1 ≤ L/2 := by omega
    have he : 2 ≤ 4*(L/2) := by omega
    have ht : L/2 ≤ L := by omega
    have hs : 1 ≤ L-L/2 := by omega
    generalize hmid : L/2 = m at hm he ht hs ⊢
    split
    · have hl : (L:ℤ) = 2*↑m := by omega
      zify [hm, he, ht, hs]
      rw [hl]
      ring
    · have hl : (L:ℤ) = 2*↑m+1 := by omega
      rw [Nat.sub_zero]
      zify [hm, ht, hs]
      rw [hl]
      ring
  | succ d hm ih =>
    rw [disk_succ, level_wrapped o (by omega) hd]
    have ht := ih (by omega)
    unfold diam at hd
    have hu : L-d = L-(d+1)+1 := by omega
    have hv : L-(d+1) = L-(d+1)-1+1 := by omega
    rw [hu, Nat.add_sub_cancel] at ht
    rw [← ht]
    generalize L-(d+1) = z at hv ⊢
    nlinarith [congrArg (fun n => n*z) hv]

theorem p_wrapped_exact (o : Torus L) {s : ℕ} (hp : s+1 < diam L) (h : L/2 < s) :
    (innerSites o (s+1)).card + 2*(L-s)*(L-s+1) + (if L % 2 = 0 then 1 else 0) = L^2 := by
  unfold diam at hp
  have hd := disk_complement o (by omega) (d := s-1) (by omega) (by unfold diam; omega)
  rw [show L-(s-1) = L-s+1 by omega, Nat.add_sub_cancel] at hd
  rw [inner_card o (by unfold diam; omega) (by omega)]
  convert hd using 2
  ring

end Complement

/-! ## Inward neighbours, with the cyclic antipode counted twice -/

section Inward
variable {L : ℕ} [NeZero L]

/-- One cyclic coordinate contributes zero, one, or two inward steps. -/
def backSteps (a : ZMod L) : ℕ :=
  if a = 0 then 0 else if 2*a.val = L then 2 else 1

theorem plus_inward (hL : 3 ≤ L) (a : ZMod L) :
    (centered (a+1)).natAbs + 1 = (centered a).natAbs ↔ L ≤ 2*a.val := by
  have ha := ZMod.val_lt a
  have hv : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h : (a+1).val = if a.val + 1 < L then a.val + 1 else 0 := by
    rw [ZMod.val_add, hv]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show a.val + 1 = L by omega, Nat.mod_self]
  unfold centered
  rw [h]
  split_ifs <;> omega

theorem minus_inward (hL : 3 ≤ L) (a : ZMod L) :
    (centered (a-1)).natAbs + 1 = (centered a).natAbs ↔ a ≠ 0 ∧ 2*a.val ≤ L := by
  by_cases ha : a = 0
  · simp [ha, centered]
  have hv : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hn := mt (ZMod.val_eq_zero a).mp ha
  have ht := ZMod.val_lt a
  unfold centered
  rw [ZMod.val_sub (by omega : (1 : ZMod L).val ≤ a.val), hv, and_iff_right ha]
  split_ifs <;> (try simp only [Int.natAbs_natCast]) <;> omega

theorem backSteps_eq (hL : 3 ≤ L) (a : ZMod L) :
    (if (centered (a+1)).natAbs + 1 = (centered a).natAbs then 1 else 0) +
    (if (centered (a-1)).natAbs + 1 = (centered a).natAbs then 1 else 0) =
      backSteps a := by
  simp only [plus_inward hL, minus_inward hL, backSteps]
  by_cases h : a = 0
  · simp [h, show ¬ L ≤ 0 by omega]
  · simp only [h, ne_eq, not_false_eq_true, true_and, ite_false]
    split_ifs <;> omega

def inwardSet (o x : Torus L) : Finset (Torus L) :=
  (near x).filter fun y => radius o y + 1 = radius o x

theorem inward_card (hL : 3 ≤ L) (o x : Torus L) :
    (inwardSet o x).card = backSteps (x.1-o.1) + backSteps (x.2-o.2) := by
  have small (u : Point) (hu : u ∈ nbrs 0) : supNorm u ≤ 1 := by
    have h := mem_nbrs.mp hu
    rw [Neighbors, sub_zero] at h
    simp only [l1, supNorm, abs_eq_max_neg] at h ⊢
    omega
  have inj : Set.InjOn (project x) (↑(nbrs 0) : Set Point) :=
    fun u hu v hv h => project_inj (by omega : (2:ℤ)*1 < L) (small u hu) (small v hv) h
  have steps : nbrs 0 = {(1,0),(-1,0),(0,1),(0,-1)} := by decide
  rw [inwardSet, card_filter, near, sum_image inj, steps, sum_insert (by decide),
    sum_insert (by decide), sum_pair (by decide), ← backSteps_eq hL, ← backSteps_eq hL]
  have fst (a b c : ℕ) : a + b + 1 = c + b ↔ a + 1 = c := by omega
  have snd (a b c : ℕ) : a + b + 1 = a + c ↔ b + 1 = c := by omega
  simp only [radius, shortLift, project, Int.cast_zero, Int.cast_one, Int.cast_neg, add_zero,
    add_sub_right_comm, fst, snd]
  simp only [← sub_eq_add_neg, Nat.add_assoc]

end Inward

section Axes
variable {L : ℕ} [NeZero L] {o x : Torus L} {r s : ℕ}

def OnAxis (o x : Torus L) : Prop := x.1 = o.1 ∨ x.2 = o.2

theorem inward_axis (hL : 3 ≤ L) (h : OnAxis o x) (hx : x ≠ o) :
    (inwardSet o x).card = 1 ∨ (inwardSet o x).card = 2 := by
  rw [inward_card hL, backSteps, backSteps]
  simp only [sub_eq_zero]
  have : ¬(x.1 = o.1 ∧ x.2 = o.2) := fun he => hx (Prod.ext he.1 he.2)
  unfold OnAxis at h
  split_ifs <;> first | omega | tauto

theorem inward_off_axis (hL : 3 ≤ L) (h : ¬OnAxis o x) :
    2 ≤ (inwardSet o x).card := by
  rw [inward_card hL, backSteps, backSteps]
  simp only [OnAxis, not_or] at h
  simp only [sub_eq_zero, h.1, h.2, ite_false]
  split_ifs <;> omega

/-- Same-level neighbours are allowed and are not charged to either set. -/
theorem inward_add_q_le (i : Site o r) :
    (inwardSet o i.val).card + BallLayers.q i ≤ 4 := by
  have hd : Disjoint (inwardSet o i.val) (frozenNear i) := by
    refine disjoint_left.mpr ?_
    intro a ha hf
    apply ((frozen_iff i a).mp hf).2
    rw [active_radius]
    have hi := (active_radius o i.val r).mp i.property
    have he := (mem_filter.mp ha).2
    omega
  rw [BallLayers.q, ← card_union_of_disjoint hd]
  refine le_trans ?_ (near_size i.val)
  apply card_le_card
  apply union_subset
  · exact fun _ h => (mem_filter.mp h).1
  · exact fun a h => ((frozen_iff i a).mp h).1

theorem q_off_axis (hL : 3 ≤ L) (i : Site o r) (h : ¬OnAxis o i.val) :
    BallLayers.q i ≤ 2 := by
  have := inward_add_q_le i
  have := inward_off_axis hL h
  omega

def axialSites (o : Torus L) (r : ℕ) : Finset (Site o r) :=
  (outerSites o r).filter fun i => OnAxis o i.val

def vertices (o : Torus L) (s : ℕ) : Finset (Torus L) :=
  {project o (s,0), project o (-(s:ℤ),0), project o (0,s), project o (0,-(s:ℤ))}

theorem axial_vertex (h : OnAxis o x) (hx : radius o x = s) : x ∈ vertices o s := by
  have hl : l1 (shortLift o x) = s := by rw [length_lift, hx]
  have hz : (shortLift o x).1 = 0 ∨ (shortLift o x).2 = 0 := by
    rcases h with h|h
    · left; simp [shortLift, h, centered]
    · right; simp [shortLift, h, centered]
  have he : shortLift o x = ((s:ℤ),0) ∨ shortLift o x = (-(s:ℤ),0) ∨
      shortLift o x = (0,(s:ℤ)) ∨ shortLift o x = (0,-(s:ℤ)) := by
    simp only [l1, abs_eq_max_neg] at hl
    rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
    dsimp
    omega
  rw [vertices, mem_insert, mem_insert, mem_insert, mem_singleton, ← lift_back o x]
  rcases he with h|h|h|h <;> rw [h] <;> tauto

theorem axial_card_le (o : Torus L) (r : ℕ) : (axialSites o r).card ≤ 4 := by
  have sub : (axialSites o r).image Subtype.val ⊆ vertices o (r-1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    have h := ((q_pos_iff i).mp (mem_filter.mp hi).2).2
    exact axial_vertex ha (by omega)
  have hc := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  apply hc.trans
  unfold vertices
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_insert_le _ _).trans (by simp)

theorem q_three_card_le (hL : 3 ≤ L) (o : Torus L) (r : ℕ) :
    (univ.filter fun i : Site o r => BallLayers.q i = 3).card ≤ 4 := by
  apply le_trans _ (axial_card_le o r)
  apply card_le_card
  intro i hi
  have h := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, ?_⟩
  by_contra hn
  have := q_off_axis hL i hn
  omega

end Axes

/-! ## From (6) to (10) -/

section Estimate
variable {L : ℕ} [NeZero L] (o : Torus L) {r s : ℕ}

/-- The exact coefficient per active site on the right of equation (6). -/
def coefficient (o : Torus L) (r : ℕ) : ℝ :=
  layerSum o r / Fintype.card (Site o r)

theorem coefficient_formula (r : ℕ) :
    coefficient o r = ((innerSites o r).card +
      ∑ i ∈ outerSites o r, 2 * (BallLayers.q i : ℝ) / ((BallLayers.q i : ℝ) + 1)) /
        Fintype.card (Site o r) := by rw [coefficient, layer_formula]

theorem coefficient_lower (hr : 1 ≤ r) : 1 ≤ coefficient o r := by
  rw [coefficient, le_div_iff₀ (active_card_pos o hr), one_mul]
  exact layer_lower o r

theorem coefficient_full (hr : 1 ≤ r) (hf : diam L ≤ r) : coefficient o r = 1 := by
  rw [coefficient, full_sum o hf, div_self (active_card_pos o hr).ne']

theorem outer_cost {n : ℕ} (hn : n ≤ 3) :
    2 * (n:ℝ) / ((n:ℝ) + 1) ≤ 4/3 + (if n = 3 then (1:ℝ)/6 else 0) := by
  interval_cases n <;> norm_num

theorem layer_estimate (hL : 3 ≤ L) (hr : 2 ≤ r) :
    layerSum o r ≤ (innerSites o r).card + 4*(outerSites o r).card/3 + 2/3 := by
  let exc := fun i : Site o r => BallLayers.q i = 3
  have hc : ((outerSites o r).filter exc).card ≤ 4 := by
    exact (card_le_card (filter_subset_filter exc (subset_univ _))).trans
      (q_three_card_le hL o r)
  have hc' : (↑((outerSites o r).filter exc).card : ℝ) ≤ 4 := by exact_mod_cast hc
  rw [layer_formula, add_assoc]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ i ∈ outerSites o r, (4/3 + (if exc i then (1:ℝ)/6 else 0)) := by
      exact sum_le_sum fun i _ => outer_cost (q_le_three hr i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      linarith only [hc']

theorem card_cast (r : ℕ) :
    (↑(innerSites o r).card : ℝ) + (outerSites o r).card = Fintype.card (Site o r) := by
  exact_mod_cast card_layers o r

theorem coefficient_le (hL : 3 ≤ L) (hr : 2 ≤ r) :
    coefficient o r ≤
      ((innerSites o r).card + 4*(outerSites o r).card/3 + 2/3) /
        ((innerSites o r).card + (outerSites o r).card : ℝ) := by
  rw [coefficient, card_cast o r]
  exact div_le_div_of_nonneg_right (layer_estimate o hL hr) (Nat.cast_nonneg _)

theorem fraction_eq {p k : ℝ} (h : 0 < p+k) :
    (p+4*k/3+2/3)/(p+k) = 1 + (k+2)/(3*(p+k)) := by
  field_simp
  ring

theorem fraction_bound {s p k : ℝ} (hs : 2 ≤ s) (hp : 5*s/2 ≤ p) (hk : k ≤ 4*s)
    (h : 0 < p+k) :
    1 + (k+2)/(3*(p+k)) ≤ 49/39 := by
  rw [← fraction_eq h, div_le_iff₀ h]
  linarith only [WeightedPinching.outer_count s p k hs hp hk]

/-- Equation (10) on every proper graph ball of radius s+1 at least three.
The two let bindings count the actual q=0 and q>0 sites in (6). -/
theorem equation_ten (hL : 3 ≤ L) (hs : 2 ≤ s) (hp : s+1 < diam L) :
    let p : ℝ := (innerSites o (s+1)).card
    let k : ℝ := (outerSites o (s+1)).card
    coefficient o (s+1) ≤ (p+4*k/3+2/3)/(p+k) ∧
    (p+4*k/3+2/3)/(p+k) = 1 + (k+2)/(3*(p+k)) ∧
    1 + (k+2)/(3*(p+k)) ≤ 49/39 ∧ (49:ℝ)/39 < 13/10 := by
  have hv : 0 < (↑(innerSites o (s+1)).card : ℝ) + (outerSites o (s+1)).card := by
    rw [card_cast]; exact active_card_pos o (by omega)
  exact ⟨coefficient_le o hL (by omega), fraction_eq hv,
    fraction_bound (s := (s:ℝ)) (by exact_mod_cast hs) (inner_growth o hp hs).1
      (by exact_mod_cast k_le o hp (by omega)) hv, by norm_num⟩

theorem coefficient_large (hL : 3 ≤ L) (hr : 3 ≤ r) : coefficient o r ≤ 49/39 := by
  rcases le_or_gt (diam L) r with hf | hp
  · rw [coefficient_full o (by omega) hf]
    norm_num
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨h₁,h₂,h₃,_⟩ := equation_ten o hL (by omega) hp
  exact h₁.trans (h₂.le.trans h₃)

end Estimate

/-! ## Equality for the coefficient in (6), without asserting equality for F -/

section Attainment
variable {L : ℕ} [NeZero L] {o x y : Torus L} {s : ℕ}

/-- Before the midpoint, a nearest-neighbour step always changes level. -/
theorem no_flat_step (hm : radius o x < L/2) (hy : y ∈ near x) :
    radius o y + 1 = radius o x ∨ radius o y = radius o x + 1 := by
  obtain ⟨e,he,rfl⟩ := mem_near.mp hy
  let u := shortLift o x
  have hu : u.1.natAbs + u.2.natAbs = radius o x := rfl
  have he' : e.1.natAbs + e.2.natAbs = 1 := by
    simp only [l1, Int.abs_eq_natAbs] at he
    omega
  have ha : (u+e).1.natAbs ≤ L/2 := by rw [Prod.fst_add]; omega
  have hb : (u+e).2.natAbs ≤ L/2 := by rw [Prod.snd_add]; omega
  have hc := radius_project o (u+e) ha hb
  rw [project_add, show project o u = x from lift_back o x, Prod.fst_add, Prod.snd_add] at hc
  omega

omit [NeZero L] in
theorem backSteps_short (a : ZMod L) (ha : (centered a).natAbs < L/2) :
    backSteps a = if a = 0 then 0 else 1 := by
  have hn : 2*a.val ≠ L := by
    unfold centered at ha
    split at ha <;> omega
  simp only [backSteps, hn, ite_false]

theorem q_short (hL : 3 ≤ L) (hm : s < L/2) (hs : 1 ≤ s)
    (i : Site o (s+1)) (hi : i ∈ outerSites o (s+1)) :
    BallLayers.q i = if OnAxis o i.val then 3 else 2 := by
  obtain ⟨hp, he⟩ := (q_pos_iff i).mp (mem_filter.mp hi).2
  have hr : radius o i.val = s := Nat.succ.inj he
  have hm' : radius o i.val < L/2 := by omega
  have union_eq : inwardSet o i.val ∪ frozenNear i = near i.val := by
    ext y
    rw [mem_union, inwardSet, mem_filter, frozen_iff, active_radius]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hy
      rcases no_flat_step hm' hy with hin|hout
      · exact Or.inl ⟨hy,hin⟩
      · exact Or.inr ⟨hy, by omega⟩
  have hu := congrArg Finset.card union_eq
  rw [four_neighbors hL] at hu
  have hc := inward_add_q_le i
  have hb := card_union_le (inwardSet o i.val) (frozenNear i)
  rw [hu] at hb
  have hv : (inwardSet o i.val).card + BallLayers.q i = 4 := le_antisymm hc hb
  have hz : ¬(i.val.1 = o.1 ∧ i.val.2 = o.2) := by
    intro h
    have := (radius_zero o i.val).mpr (Prod.ext h.1 h.2)
    omega
  simp only [radius, shortLift] at hm'
  rw [inward_card hL, backSteps_short _ (by omega), backSteps_short _ (by omega)] at hv
  simp only [sub_eq_zero] at hv
  unfold OnAxis
  by_cases hx : i.val.1 = o.1
  · have hy : i.val.2 ≠ o.2 := fun h => hz ⟨hx,h⟩
    simp only [hx, hy, true_or, ite_true, ite_false] at hv ⊢
    omega
  by_cases hy : i.val.2 = o.2
  · simp only [hx, hy, or_true, ite_true, ite_false] at hv ⊢
    omega
  · simp only [hx, hy, or_self, ite_false] at hv ⊢
    omega

end Attainment

section Short
variable {L : ℕ} [NeZero L] (o : Torus L) {s : ℕ}

theorem axial_short (hp : s+1 < diam L) (hm : s < L/2) (hs : 1 ≤ s) :
    (axialSites o (s+1)).card = 4 := by
  let f (z : Bool × Bool) := sidePoint s (z.1,z.2,⟨0,hs⟩)
  have hf (z : Bool × Bool) : l1 (f z) = s := sidePoint_length _
  have small (z : Bool × Bool) : supNorm (f z) ≤ s := by
    have ht := hf z
    simp only [l1, Int.abs_eq_natAbs, supNorm] at ht ⊢
    omega
  have inj : Function.Injective (fun z => project o (f z)) := by
    intro z w he
    have hn := project_inj (by omega : (2:ℤ)*s < L) (small z) (small w) he
    have hh := sidePoint_injective s hn
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.1 hh.2.1
  have sub : univ.image (fun z => project o (f z)) ⊆
      (axialSites o (s+1)).image Subtype.val := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    have hr : radius o (project o (f z)) = s := by
      have ht := hf z
      simp only [l1, Int.abs_eq_natAbs] at ht
      rw [radius_project _ _ (by omega) (by omega)]
      omega
    let i : Site o (s+1) := ⟨project o (f z), (active_radius _ _ _).mpr (Or.inr (by omega))⟩
    have hi : i ∈ outerSites o (s+1) :=
      mem_filter.mpr ⟨mem_univ _, (q_pos_iff i).mpr ⟨hp,congrArg Nat.succ hr⟩⟩
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,?_⟩, rfl⟩
    change OnAxis o (project o (f z))
    rcases z with ⟨a,b⟩
    cases a <;> cases b <;> simp [OnAxis, f, sidePoint, project]
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj, card_image_of_injective _ Subtype.val_injective,
    card_univ, Fintype.card_prod, Fintype.card_bool] at hc
  exact le_antisymm (axial_card_le o _) hc

theorem layer_short (hL : 3 ≤ L) (hp : s+1 < diam L) (hm : s < L/2) (hs : 1 ≤ s) :
    layerSum o (s+1) = (innerSites o (s+1)).card + 4*(outerSites o (s+1)).card/3 + 2/3 := by
  have he : ∀ i ∈ outerSites o (s+1),
      2*(BallLayers.q i : ℝ)/((BallLayers.q i : ℝ)+1) =
        4/3 + if OnAxis o i.val then (1:ℝ)/6 else 0 := by
    intro i hi
    rw [q_short hL hm hs i hi]
    split <;> norm_num
  have ha := axial_short o hp hm hs
  unfold axialSites at ha
  rw [layer_formula, sum_congr rfl he, sum_add_distrib, ← sum_filter, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, ha]
  push_cast
  ring

/-- Sharpness for the geometric coefficient. It does not imply sharpness
for the normalized quantum excess, which was bounded by this coefficient. -/
theorem coefficient_radius_three (hL : 6 ≤ L) : coefficient o 3 = 49/39 := by
  have hp : 2+1 < diam L := by unfold diam; omega
  have hk : (outerSites o (2+1)).card = 8 := by
    rw [outer_card o hp, level_card_eq o (by omega) (by omega)]
  have hc := p_eq o hp (by omega) (by omega)
  change coefficient o (2+1) = _
  rw [coefficient, layer_short o (by omega) hp (by omega) (by omega),
    ← card_layers o (2+1), hc, hk]
  norm_num

end Short

/-! ## A finite uniform estimate, then the uniform Big-O statement -/

section Uniform
variable {L : ℕ} [NeZero L] (o : Torus L) {s r : ℕ}

/-- The decrease of k after the midpoint gives a unit constant for 1/r. -/
theorem rate_product (hp : s+1 < diam L) (hs : 2 ≤ s) :
    let p : ℝ := (innerSites o (s+1)).card
    let k : ℝ := (outerSites o (s+1)).card
    (s+1)*(k+2) ≤ 3*(p+k) := by
  let p : ℝ := (innerSites o (s+1)).card
  let k : ℝ := (outerSites o (s+1)).card
  change ((s:ℝ)+1)*(k+2) ≤ 3*(p+k)
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : 0 ≤ (s:ℝ)-2 := sub_nonneg.mpr hs'
  by_cases h : s ≤ L/2
  · have he : p = 1 + 2*(s:ℝ)*(s-1) := by
      dsimp [p]
      rw [p_eq o hp (by omega) h]
      push_cast [show 1 ≤ s by omega]
      rfl
    have hk : k ≤ 4*(s:ℝ) := by
      dsimp [k]; exact_mod_cast k_le o hp (by omega)
    nlinarith only [he, mul_le_mul_of_nonneg_left hk hpos, sq_nonneg (s:ℝ)]
  · let m : ℝ := ↑(L/2)
    have hk : k + 4*(s:ℝ) ≤ 4*(2*m+1) := by
      dsimp [k, m]
      have hc := k_exact o hp hs
      unfold diam at hp
      exact_mod_cast (show (outerSites o (s+1)).card + 4*s ≤ 4*(2*(L/2)+1) by
        rw [hc]; split_ifs <;> omega)
    have hl : 1 + 2*m*(m-1) ≤ p := by
      have hc := p_wrapped o hp (by omega)
      unfold diam at hp
      have hw := Nat.cast_le (α := ℝ) |>.mpr hc
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L/2), Nat.cast_one] at hw
      exact hw
    unfold diam at hp
    have hm : 3 ≤ m := by dsimp [m]; exact_mod_cast (show 3 ≤ L/2 by omega)
    have ht : (s:ℝ)+2 ≤ 2*m := by dsimp [m]; exact_mod_cast (show s+2 ≤ 2*(L/2) by omega)
    have hb : ((s:ℝ)-2)*k + 2*((s:ℝ)+1) ≤ 4*m^2-1 := by
      nlinarith only [mul_le_mul_of_nonneg_left hk hpos, ht, sq_nonneg ((s:ℝ)-m-3/2)]
    nlinarith only [hb, hl, hm, sq_nonneg (m-3)]

theorem rate_proper (hL : 3 ≤ L) (hs : 2 ≤ s) (hp : s+1 < diam L) :
    coefficient o (s+1) ≤ 1 + 1/((s:ℝ)+1) := by
  obtain ⟨h₁,h₂,_⟩ := equation_ten o hL hs hp
  apply (h₁.trans h₂.le).trans
  apply add_le_add le_rfl
  have hv : 0 < (↑(innerSites o (s+1)).card : ℝ) + (outerSites o (s+1)).card := by
    rw [card_cast]; exact active_card_pos o (by omega)
  rw [div_le_div_iff₀ (mul_pos (by norm_num) hv) (by positivity), one_mul, mul_comm]
  exact rate_product o hp hs

/-- This also covers radius two and arbitrarily large radii on the full torus. -/
theorem coefficient_uniform (hL : 3 ≤ L) (hr : 2 ≤ r) :
    1 ≤ coefficient o r ∧ coefficient o r ≤ 1 + 1/(r:ℝ) := by
  refine ⟨coefficient_lower o (by omega), ?_⟩
  by_cases he : r = 2
  · subst r
    have ht := layer_strict o hr
    rw [coefficient, div_le_iff₀ (active_card_pos o (by omega))]
    push_cast
    linarith only [ht]
  rcases le_or_gt (diam L) r with hf | hp
  · rw [coefficient_full o (by omega) hf]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.cast_succ]
  exact rate_proper o hL (by omega) hp

theorem coefficient_error (hL : 3 ≤ L) (hr : 2 ≤ r) :
    |coefficient o r - 1| ≤ 1/(r:ℝ) := by
  obtain ⟨hl,hu⟩ := coefficient_uniform o hL hr
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]

end Uniform

section Families
variable {ι : Type*} {l : Filter ι} (L : ι → ℕ) [∀ i, NeZero (L i)]
variable (o : (i : ι) → Torus (L i)) (r : ι → ℕ)

/-- The size and centre may vary arbitrarily along the filter. The threshold
r ≥ 2 and constant 1 in coefficient_error are independent of both. -/
theorem uniform_bigO_with (hL : ∀ i, 3 ≤ L i) (hr : Tendsto r l atTop) :
    Asymptotics.IsBigOWith 1 l (fun i => coefficient (o i) (r i) - 1)
      (fun i => 1/(r i : ℝ)) := by
  apply Asymptotics.IsBigOWith.of_bound
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
  rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(r i : ℝ))]
  exact coefficient_error (o i) (hL i) hi

theorem uniform_bigO (hL : ∀ i, 3 ≤ L i) (hr : Tendsto r l atTop) :
    Asymptotics.IsBigO l (fun i => coefficient (o i) (r i) - 1)
      (fun i => 1/(r i : ℝ)) :=
  (uniform_bigO_with L o r hL hr).isBigO

theorem coefficient_tendsto (hL : ∀ i, 3 ≤ L i) (hr : Tendsto r l atTop) :
    Tendsto (fun i => coefficient (o i) (r i)) l (𝓝 1) := by
  have h := (uniform_bigO L o r hL hr).trans_tendsto
    (tendsto_one_div_atTop_nhds_zero_nat.comp hr)
  simpa using h.add (tendsto_const_nhds (x := (1:ℝ)))

end Families

/-! ## The normalized excess F and the spectral distance -/

section Comparison
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
variable {t : ℝ}

/-- In particular the geometry in (10) bounds the actual excess over the
classical term for the balanced bath, uniformly in all model parameters. -/
theorem F_large (hr : 3 ≤ r) (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o (by omega)) ≤ 49/39 :=
  (F_le_layers m hL o r (by omega) ht).trans (coefficient_large o hL hr)

theorem F_uniform (hr : 2 ≤ r) (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) ≤ 1 + 1/(r:ℝ) :=
  (F_le_layers m hL o r hr ht).trans (coefficient_uniform o hL hr).2

theorem comparison_large (hr : 3 ≤ r) (ht : 0 ≤ t) :
    Audit.spectralSup (bath m hL o r) t ht ≤
      2 * classicalMax m hL o r t +
      Real.exp (-cStar m * t) * (49/39 * Fintype.card (Site o r)) :=
  (F_le_iff m hL o r ht _).mp (F_large m hL o r hr ht)

theorem comparison_uniform (hr : 2 ≤ r) (ht : 0 ≤ t) :
    Audit.spectralSup (bath m hL o r) t ht ≤
      2 * classicalMax m hL o r t +
      Real.exp (-cStar m * t) * ((1 + 1/(r:ℝ)) * Fintype.card (Site o r)) :=
  (F_le_iff m hL o r ht _).mp (F_uniform m hL o r hr ht)

end Comparison

end
end IsingGraphBalls.LargeBalls
