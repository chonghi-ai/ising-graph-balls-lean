import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph balls on the Ising torus, Batch 01

Geometry and finite response contraction in §2 of *Rapid mixing on graph balls of the
two-dimensional Ising torus*, revision 4. The origin of lattice coordinates is
the block center z. All points of the torus itself have type (ZMod L)².
The ball is defined by graph reachability. The main results are `graph_ball_geometry` and
`graph_ball_shells`. The latter controls the unscaled sum in (3), independent
of the Ising model. In the final section, `FiniteShell.conditional_graph_ball_decay`
uses a finite-sum recursion in place of a sequential coupling. Its explicit
`Response` hypothesis remains to be proved for the Ising Gibbs laws.

Tested with Lean 4.37.1 and mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false

namespace IsingGraphBalls

abbrev Point := ℤ × ℤ
abbrev Torus (L : ℕ) := ZMod L × ZMod L

def l1 (u : Point) : ℤ := |u.1| + |u.2|
def supNorm (u : Point) : ℤ := max |u.1| |u.2|
def Neighbors (u v : Point) : Prop := l1 (v - u) = 1

/-- Exterior vertex boundary with respect to the specified adjacency. -/
def Exterior {α : Type} (adj : α → α → Prop) (U : α → Prop) (y : α) : Prop :=
  ¬ U y ∧ ∃ x, U x ∧ adj x y

variable {L : ℕ}

def project (z : Torus L) (u : Point) : Torus L :=
  (z.1 + (u.1 : ZMod L), z.2 + (u.2 : ZMod L))

def Adj (x y : Torus L) : Prop :=
  ∃ e : Point, l1 e = 1 ∧ project x e = y

/-- Reachable by at most r nearest-neighbor steps. -/
def Ball (o : Torus L) : ℕ → Torus L → Prop
  | 0, x => x = o
  | r + 1, x => Ball o r x ∨ ∃ v, Ball o r v ∧ Adj v x

def Active (o : Torus L) (r : ℕ) (x : Torus L) : Prop :=
  Ball o r x ∧ ∀ y, Adj x y → Ball o r y

def Block (o z : Torus L) (r ℓ : ℕ) (x : Torus L) : Prop :=
  Active o r x ∧ ∃ u : Point, supNorm u ≤ ℓ ∧ project z u = x

def Lift (o z : Torus L) (r ℓ : ℕ) (u : Point) : Prop :=
  Active o r (project z u) ∧ supNorm u ≤ ℓ

@[simp] theorem project_zero (z : Torus L) : project z 0 = z := by
  simp [project]

theorem project_add (z : Torus L) (u v : Point) :
    project z (u + v) = project (project z u) v := by
  simp [project, add_assoc]

private theorem l1_add_le (u v : Point) : l1 (u + v) ≤ l1 u + l1 v := by
  simp only [l1, Prod.fst_add, Prod.snd_add, abs_eq_max_neg]
  omega

private theorem step_down (u : Point) (h : 0 < l1 u) :
    ∃ e : Point, l1 e = 1 ∧ l1 (u - e) = l1 u - 1 := by
  obtain ⟨a,b⟩ := u
  simp only [l1, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg] at h ⊢
  by_cases ha : a > 0
  · exact ⟨(1, 0), by dsimp; omega, by dsimp; omega⟩
  by_cases ha' : a < 0
  · exact ⟨(-1, 0), by dsimp; omega, by dsimp; omega⟩
  by_cases hb : b > 0
  · exact ⟨(0, 1), by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0, -1), by dsimp; omega, by dsimp; omega⟩

/-- Graph balls are exactly the images of planar diamonds, even when wrapped. -/
theorem ball_iff (o x : Torus L) (r : ℕ) :
    Ball o r x ↔ ∃ u : Point, l1 u ≤ r ∧ project o u = x := by
  induction r generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨0, by simp [l1], by rw [project_zero]; exact h.symm⟩
    · rintro ⟨⟨a,b⟩, hu, rfl⟩
      simp only [l1, abs_eq_max_neg] at hu
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [Ball, ha, hb, project]
  | succ r ih =>
    rw [Ball]
    constructor
    · rintro (h | ⟨v, hv, e, he, rfl⟩)
      · obtain ⟨u, hu, hx⟩ := (ih x).mp h
        exact ⟨u, by omega, hx⟩
      · obtain ⟨u, hu, rfl⟩ := (ih v).mp hv
        exact ⟨u+e, by have := l1_add_le u e; omega, project_add o u e⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases h : l1 u ≤ r
      · exact Or.inl ((ih _).mpr ⟨u, h, rfl⟩)
      · obtain ⟨e, he, hd⟩ := step_down u (by omega)
        exact Or.inr ⟨project o (u-e), (ih _).mpr ⟨u-e, by omega, rfl⟩,
          e, he, by rw [← project_add, sub_add_cancel]⟩

private theorem eq_of_short {a b : ℤ} (he : (a : ZMod L) = (b : ZMod L))
    (hs : |b-a| < L) : a = b := by
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b L).mp he)
  rw [Int.abs_eq_natAbs] at hs
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem project_inj {z : Torus L} {u v : Point} {w : ℤ} (hw : 2*w < L)
    (hu : supNorm u ≤ w) (hv : supNorm v ≤ w) (h : project z u = project z v) :
    u = v := by
  simp only [project, Prod.mk.injEq, add_right_inj] at h
  simp only [supNorm, abs_eq_max_neg] at hu hv
  exact Prod.ext (eq_of_short h.1 (by rw [abs_eq_max_neg]; omega))
    (eq_of_short h.2 (by rw [abs_eq_max_neg]; omega))

theorem step_window {u e : Point} {w : ℤ} (hu : supNorm u ≤ w) (he : l1 e = 1) :
    supNorm (u+e) ≤ w+1 := by
  simp only [supNorm, l1, Prod.fst_add, Prod.snd_add, abs_eq_max_neg] at *
  omega

theorem neighbor_window {u v : Point} {w : ℤ} (hu : supNorm u ≤ w) (h : Neighbors u v) :
    supNorm v ≤ w+1 := by
  simpa only [add_sub_cancel] using step_window (e := v-u) hu h

theorem adj_project (z : Torus L) {u v : Point} (h : Neighbors u v) :
    Adj (project z u) (project z v) :=
  ⟨v-u, h, by rw [← project_add, add_sub_cancel]⟩

/-- No spurious adjacency inside the window. -/
theorem adj_iff (z : Torus L) {u v : Point} {w : ℤ} (hw : 2*(w+1) < L)
    (hu : supNorm u ≤ w) (hv : supNorm v ≤ w) :
    Adj (project z u) (project z v) ↔ Neighbors u v := by
  refine ⟨?_, adj_project z⟩
  rintro ⟨e, he, heq⟩
  have hm := project_inj hw (step_window hu he) (show supNorm v ≤ w+1 by omega)
    ((project_add z u e).trans heq)
  rw [Neighbors, ← hm, add_sub_cancel_left]
  exact he

variable {o z : Torus L} {r ℓ : ℕ}

theorem block_image (x : Torus L) :
    Block o z r ℓ x ↔ ∃ u, Lift o z r ℓ u ∧ project z u = x := by
  constructor
  · rintro ⟨ha, u, hu, rfl⟩
    exact ⟨u, ⟨ha, hu⟩, rfl⟩
  · rintro ⟨u, ⟨ha, hu⟩, rfl⟩
    exact ⟨ha, u, hu, rfl⟩

theorem exterior_window {y : Point} (h : Exterior Neighbors (Lift o z r ℓ) y) :
    supNorm y ≤ (ℓ : ℤ)+1 := by
  obtain ⟨u, hu, hstep⟩ := h.2
  exact neighbor_window hu.2 hstep

/-- The actual exterior of the torus block is the projection of its lifted exterior. -/
theorem exterior_image (hw : 2*((ℓ : ℤ)+1) < L) (x : Torus L) :
    Exterior Adj (Block o z r ℓ) x ↔
      ∃ y, Exterior Neighbors (Lift o z r ℓ) y ∧ project z y = x := by
  constructor
  · rintro ⟨hx, v, hv, e, he, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (block_image v).mp hv
    refine ⟨u+e, ⟨fun h => hx ((block_image _).mpr ⟨u+e, h, project_add _ _ _⟩),
      u, hu, ?_⟩, project_add _ _ _⟩
    rwa [Neighbors, add_sub_cancel_left]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, hstep⟩ := hy.2
    refine ⟨?_, project z u, (block_image _).mpr ⟨u, hu, rfl⟩, adj_project z hstep⟩
    intro hb
    obtain ⟨v, hv, hev⟩ := (block_image _).mp hb
    have hv' : supNorm v ≤ (ℓ : ℤ)+1 := by have := hv.2; omega
    have eq := project_inj hw hv' (exterior_window hy) hev
    exact hy.1 (eq ▸ hv)

end IsingGraphBalls

namespace IsingGraphBalls

variable {L : ℕ}

/-! ## Local charts and the eight-line lemma -/

/-- A representative in the centered interval minimizes absolute value.
Either representative at a tie is allowed. -/
private theorem centered_min {c d : ℤ} (hc : 2*|c| ≤ (L : ℤ))
    (he : (c : ZMod L) = (d : ZMod L)) : |c| ≤ |d| := by
  by_contra h
  have : |d-c| < L := by
    simp only [abs_eq_max_neg] at *
    omega
  exact h (le_of_eq (congrArg (fun a : ℤ => |a|) (eq_of_short he this)))

/-- The same two intercepts work throughout the window. Only integer
inequalities are used, so no convention about half-integer seams is needed. -/
theorem two_branches (a : ZMod L) {w : ℤ} (hw : 0 ≤ w) (hL : 4*w < L) :
    ∃ P N : ℤ, ∀ t : ℤ, |t| ≤ w →
      ∃ c : ℤ, (c : ZMod L) = a + (t : ZMod L) ∧ 2*|c| ≤ (L : ℤ) ∧
        (|c| = t + P ∨ |c| = -t + N) := by
  have : NeZero L := ⟨by omega⟩
  let b : ℤ := a.val
  have hb : 0 ≤ b := Int.natCast_nonneg _
  have hb' : b < L := by unfold b; exact_mod_cast ZMod.val_lt a
  have hc : (b : ZMod L) = a := by simp [b]
  by_cases h₀ : b < w
  · refine ⟨b, -b, fun t ht => ⟨b+t, by simp [hc], ?_⟩⟩
    simp only [abs_eq_max_neg] at ht ⊢
    omega
  by_cases h₁ : (L : ℤ) < b+w
  · refine ⟨b-L, L-b, fun t ht => ⟨b+t-L, by simp [hc], ?_⟩⟩
    simp only [abs_eq_max_neg] at ht ⊢
    omega
  refine ⟨b, L-b, fun t ht => ?_⟩
  by_cases hmid : 2*(b+t) ≤ (L : ℤ)
  · refine ⟨b+t, by simp [hc], ?_⟩
    simp only [abs_eq_max_neg] at ht ⊢
    omega
  · refine ⟨b+t-L, by simp [hc], ?_⟩
    simp only [abs_eq_max_neg] at ht ⊢
    omega

/-- Any centered lift of a nonactive vertex of the ball has norm exactly r. -/
theorem boundary_level {o x : Torus L} {r : ℕ} (hx : Ball o r x)
    (hna : ¬ Active o r x) {u : Point} (hu : project o u = x)
    (h₁ : 2*|u.1| ≤ (L : ℤ)) (h₂ : 2*|u.2| ≤ (L : ℤ)) : l1 u = r := by
  obtain ⟨d, hd, hdx⟩ := (ball_iff o x r).mp hx
  have h := hu.trans hdx.symm
  simp only [project, Prod.mk.injEq, add_right_inj] at h
  have hle : l1 u ≤ r := (add_le_add (centered_min h₁ h.1) (centered_min h₂ h.2)).trans hd
  by_contra hne
  apply hna
  refine ⟨hx, ?_⟩
  rintro y ⟨e, he, rfl⟩
  exact (ball_iff o _ r).mpr ⟨u+e, by have := l1_add_le u e; omega,
    by rw [project_add, hu]⟩

/-- The four possible normal directions of a physical boundary line. -/
inductive Normal where
  | x | y | plus | minus
  deriving DecidableEq

def Normal.eval (n : Normal) (p : Point) : ℤ :=
  match n with
  | .x => p.1
  | .y => p.2
  | .plus => p.1 + p.2
  | .minus => p.1 - p.2

structure Line where
  normal : Normal
  offset : ℤ

def Line.On (l : Line) (p : Point) : Prop := l.normal.eval p = l.offset

/-- Eight slots. Repeated lines do not affect coverage. -/
abbrev Slot := Bool × Bool × Bool
abbrev Family := Slot → Line

def Covers (H : Family) (U : Point → Prop) : Prop :=
  ∀ y, Exterior Neighbors U y → ∃ i, (H i).On y

private def chart (w r p₁ n₁ p₂ n₂ : ℤ) : Family
  | (false, false, false) => ⟨.x, w⟩
  | (false, false, true)  => ⟨.x, -w⟩
  | (false, true, false)  => ⟨.y, w⟩
  | (false, true, true)   => ⟨.y, -w⟩
  | (true, false, false)  => ⟨.plus, r-p₁-p₂⟩
  | (true, false, true)   => ⟨.minus, r-p₁-n₂⟩
  | (true, true, false)   => ⟨.minus, n₁+p₂-r⟩
  | (true, true, true)    => ⟨.plus, n₁+n₂-r⟩

private theorem face_cover {u : Point} {w : ℤ} (h : supNorm u = w)
    (r p₁ n₁ p₂ n₂ : ℤ) : ∃ i, (chart w r p₁ n₁ p₂ n₂ i).On u := by
  simp only [supNorm, abs_eq_max_neg] at h
  have hh : u.1 = w ∨ u.1 = -w ∨ u.2 = w ∨ u.2 = -w := by omega
  rcases hh with h' | h' | h' | h'
  · exact ⟨(false, false, false), h'⟩
  · exact ⟨(false, false, true), h'⟩
  · exact ⟨(false, true, false), h'⟩
  · exact ⟨(false, true, true), h'⟩

/-- Lemma 2. This proof needs only 4(ℓ+1) < L, and also works for ℓ = 0. -/
theorem eight_lines (o z : Torus L) (r ℓ : ℕ) (hL : 4*(ℓ+1) < L) :
    ∃ H : Family, Covers H (Lift o z r ℓ) := by
  let w : ℤ := (ℓ : ℤ)+1
  have hw : 0 ≤ w := by dsimp [w]; omega
  have hwL : 4*w < (L : ℤ) := by dsimp [w]; omega
  obtain ⟨p₁,n₁,h₁⟩ := two_branches (z.1-o.1) hw hwL
  obtain ⟨p₂,n₂,h₂⟩ := two_branches (z.2-o.2) hw hwL
  refine ⟨chart w r p₁ n₁ p₂ n₂, ?_⟩
  intro y hy
  have hwin : supNorm y ≤ w := exterior_window hy
  by_cases hface : supNorm y = w
  · exact face_cover hface _ _ _ _ _
  have hin : supNorm y ≤ ℓ := by dsimp [w] at *; omega
  obtain ⟨v, hv, hvy⟩ := hy.2
  have ha : Ball o r (project z y) := hv.1.2 _ (adj_project z hvy)
  have hna : ¬ Active o r (project z y) := fun h => hy.1 ⟨h, hin⟩
  obtain ⟨c₁,hc₁,hmin₁,b₁⟩ := h₁ y.1 ((le_max_left _ _).trans hwin)
  obtain ⟨c₂,hc₂,hmin₂,b₂⟩ := h₂ y.2 ((le_max_right _ _).trans hwin)
  have hyc : project o (c₁,c₂) = project z y := by
    simp only [project, hc₁, hc₂, ← add_assoc, add_sub_cancel]
  have hsum : |c₁| + |c₂| = r := boundary_level ha hna hyc hmin₁ hmin₂
  rcases b₁ with b₁ | b₁ <;> rcases b₂ with b₂ | b₂
  · exact ⟨(true, false, false), show y.1 + y.2 = (r : ℤ)-p₁-p₂ by omega⟩
  · exact ⟨(true, false, true), show y.1 - y.2 = (r : ℤ)-p₁-n₂ by omega⟩
  · exact ⟨(true, true, false), show y.1 - y.2 = n₁+p₂-r by omega⟩
  · exact ⟨(true, true, true), show y.1 + y.2 = n₁+n₂-r by omega⟩

end IsingGraphBalls

namespace IsingGraphBalls

/-- Lemma 2 with the full dictionary between the torus boundary and its lift.
In particular, the eight lines cover representatives of *all* exterior torus sites. -/
theorem graph_ball_geometry {L : ℕ} (o z : Torus L) (r ℓ : ℕ)
    (hL : 4*(ℓ+1) < L) :
    let W := fun u : Point => supNorm u ≤ (ℓ : ℤ)+1
    Set.InjOn (project z) {u | W u} ∧
    (∀ u v, W u → W v → (Adj (project z u) (project z v) ↔ Neighbors u v)) ∧
    (∀ x, Block o z r ℓ x ↔ ∃ u, Lift o z r ℓ u ∧ project z u = x) ∧
    (∀ x, Exterior Adj (Block o z r ℓ) x ↔
      ∃ y, Exterior Neighbors (Lift o z r ℓ) y ∧ project z y = x) ∧
    ∃ H : Family, Covers H (Lift o z r ℓ) := by
  have hw : 2*((ℓ : ℤ)+1) < L := by omega
  have hw' : 2*(((ℓ : ℤ)+1)+1) < L := by omega
  exact ⟨fun _ hu _ hv h => project_inj hw hu hv h,
    fun _ _ hu hv => adj_iff z hw' hu hv, fun x => block_image x,
    fun x => exterior_image hw x, eight_lines o z r ℓ hL⟩

end IsingGraphBalls

namespace IsingGraphBalls

/-! ## Tilted shells and separation in arbitrary domains -/

def form (a : Bool) (v : Point) : ℤ :=
  if a then 2*v.1 - v.2 else v.1 + 2*v.2

def q (v : Point) : ℤ := max |form false v| |form true v|

def Shell (U : Point → Prop) (y : Point) (t : ℤ) (u : Point) : Prop :=
  U u ∧ t ≤ q (u-y) ∧ q (u-y) ≤ t+1

def Outer (U : Point → Prop) (y : Point) (t : ℤ) (u : Point) : Prop :=
  U u ∧ t+1 < q (u-y)

theorem q_bounds (v : Point) :
    5*supNorm v ≤ 3*q v ∧ q v ≤ 3*supNorm v := by
  simp only [q, form, supNorm, Bool.false_eq_true, ite_false, ite_true, abs_eq_max_neg]
  omega

theorem q_unit (v : Point) (h : l1 v = 1) : q v = 2 := by
  simp only [l1, abs_eq_max_neg] at h
  have hcases : (v.1 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)) ∨
      ((v.1 = 1 ∨ v.1 = -1) ∧ v.2 = 0) := by omega
  rcases hcases with ⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩ <;>
    simp only [q, form, hx, hy] <;> decide

private theorem form_add (a : Bool) (u v : Point) :
    form a (u+v) = form a u + form a v := by
  cases a <;> simp [form] <;> omega

theorem q_add_le (u v : Point) : q (u+v) ≤ q u + q v := by
  unfold q
  rw [form_add, form_add]
  have h₁ := abs_add_le (form false u) (form false v)
  have h₂ := abs_add_le (form true u) (form true v)
  omega

theorem q_gap (y u v : Point) : q (u-y) - q (v-y) ≤ q (u-v) := by
  have h := q_add_le (u-v) (v-y)
  rw [sub_add_sub_cancel] at h
  omega

theorem neighbor_q (y : Point) {u v : Point} (h : Neighbors u v) :
    |q (v-y) - q (u-y)| ≤ 2 := by
  have hr : Neighbors v u := by
    simp only [Neighbors, l1, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg] at h ⊢
    omega
  have ha := q_gap y v u
  have hb := q_gap y u v
  rw [q_unit _ h] at ha
  rw [q_unit _ hr] at hb
  rw [abs_eq_max_neg]
  omega

variable {U : Point → Prop} {y u v : Point} {t k : ℤ}

/-- A path through U cannot skip the two consecutive integer levels. -/
theorem shell_crossing (f : ℕ → Point) (n : ℕ)
    (hU : ∀ i ≤ n, U (f i)) (hedge : ∀ i < n, Neighbors (f i) (f (i+1)))
    (hstart : q (f 0-y) < t) (hend : t+1 < q (f n-y)) :
    ∃ i ≤ n, Shell U y t (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := neighbor_q y (hedge n (by omega))
    rw [abs_eq_max_neg] at hstep
    by_cases h : t+1 < q (f n-y)
    · obtain ⟨i, hi, hh⟩ := ih (fun i hi => hU i (by omega))
        (fun i hi => hedge i (by omega)) h
      exact ⟨i, by omega, hh⟩
    · exact ⟨n, by omega, hU n (by omega), by omega, by omega⟩

/-- Exterior of the new outer domain after the shell at level t. -/
theorem outer_exterior (h : Exterior Neighbors (Outer U y t) u) :
    Exterior Neighbors U u ∨ Shell U y t u := by
  obtain ⟨v, hv, hstep⟩ := h.2
  by_cases hu : U u
  · have hn : ¬ t+1 < q (u-y) := fun hq => h.1 ⟨hu,hq⟩
    have hvq := hv.2
    have hs := neighbor_q y hstep
    rw [abs_eq_max_neg] at hs
    exact Or.inr ⟨hu, by omega, by omega⟩
  · exact Or.inl ⟨hu, v, hv.1, hstep⟩

theorem center_not_exterior (U : Point → Prop) (y : Point) (ht : 1 ≤ t) :
    ¬ Exterior Neighbors (Outer U y t) y := by
  rintro ⟨_, v, hv, hstep⟩
  have hvq := hv.2
  have hr : l1 (v-y) = 1 := by
    simp only [Neighbors, l1, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg] at hstep ⊢
    omega
  rw [q_unit _ hr] at hvq
  omega

theorem shell_separation (hu : Shell U y (t+k) u) (hv : Shell U y t v) :
    k-1 ≤ 3*supNorm (u-v) := by
  have ha := hu.2.1
  have hb := hv.2.2
  have hc := q_gap y u v
  have hd := (q_bounds (u-v)).2
  omega

theorem target_outside (hu : U u) (hd : 1 ≤ supNorm (u-y))
    (ht : 2*t ≤ supNorm (u-y)) : Outer U y t u := by
  have := (q_bounds (u-y)).1
  exact ⟨hu, by omega⟩

end IsingGraphBalls

namespace IsingGraphBalls

/-! ## Uniform counting by integer coordinates -/

/-- Twice the sup distance to the real line. This is integral on lattice points. -/
def Line.gap₂ (l : Line) (u : Point) : ℤ :=
  let d := |l.normal.eval u - l.offset|
  match l.normal with
  | .x | .y => 2*d
  | .plus | .minus => d

def Normal.width : Normal → ℤ
  | .x | .y => 1
  | .plus | .minus => 2

def Bin (H : Family) (j : ℕ) (u : Point) : Prop :=
  (∀ i, 2*(j : ℤ) ≤ (H i).gap₂ u) ∧ ∃ i, (H i).gap₂ u < 2*((j : ℤ)+1)

def Near (H : Family) (j₀ : ℕ) (u : Point) : Prop :=
  ∃ i, (H i).gap₂ u ≤ 2*(j₀ : ℤ)

theorem gap_nonneg (l : Line) (u : Point) : 0 ≤ l.gap₂ u := by
  rcases l with ⟨n,b⟩
  cases n <;> simp only [Line.gap₂, abs_eq_max_neg] <;> omega

/-- The physical lines can replace the actual exterior when lower bounding distance. -/
theorem gap_le_of_on {l : Line} {v : Point} (hv : l.On v) (u : Point) :
    l.gap₂ u ≤ 2*supNorm (u-v) := by
  obtain ⟨n,b⟩ := l
  cases n <;> simp only [Line.On, Line.gap₂, Normal.eval, supNorm, Prod.fst_sub,
    Prod.snd_sub, abs_eq_max_neg] at hv ⊢ <;> omega

theorem bin_le_exterior {H : Family} {U : Point → Prop} (hH : Covers H U)
    {j : ℕ} {u v : Point} (hu : Bin H j u) (hv : Exterior Neighbors U v) :
    (j : ℤ) ≤ supNorm (u-v) := by
  obtain ⟨i, hi⟩ := hH v hv
  have := (hu.1 i).trans (gap_le_of_on hi u)
  omega

/-- The two coordinates determine a lattice site for each of the eight pairs of normals. -/
theorem transverse (a : Bool) (n : Normal) (y : Point) {u v : Point}
    (hf : form a (u-y) = form a (v-y)) (hn : n.eval u = n.eval v) : u = v := by
  cases a <;> cases n <;> apply Prod.ext <;>
    simp [form, Normal.eval] at hf hn <;> omega

private def signedLevel (t : ℤ) (b : Bool × Bool) : ℤ :=
  let k := if b.2 then t+1 else t
  if b.1 then k else -k

private theorem signed_level {m t : ℤ} (hl : t ≤ |m|) (hr : |m| ≤ t+1) :
    ∃ b, m = signedLevel t b := by
  simp only [abs_eq_max_neg] at hl hr
  have : m = t ∨ m = t+1 ∨ m = -t ∨ m = -(t+1) := by omega
  rcases this with h|h|h|h
  · exact ⟨(true,false),h⟩
  · exact ⟨(true,true),h⟩
  · exact ⟨(false,false),h⟩
  · exact ⟨(false,true),h⟩

private def Side (y : Point) (t : ℤ) (u : Point) (a : Slot) : Prop :=
  form a.1 (u-y) = signedLevel t a.2

private theorem side_exists {U : Point → Prop} {y u : Point} {t : ℤ}
    (h : Shell U y t u) : ∃ a, Side y t u a := by
  obtain ⟨_,hl,hr⟩ := h
  unfold q at hl hr
  by_cases h : t ≤ |form false (u-y)|
  · obtain ⟨b,hb⟩ := signed_level h (by omega)
    exact ⟨(false,b),hb⟩
  · have ht : t ≤ |form true (u-y)| := by omega
    obtain ⟨b,hb⟩ := signed_level ht (by omega)
    exact ⟨(true,b),hb⟩

/-- A half-open distance interval of width one gives at most four signed values. -/
private theorem line_values (l : Line) (j : ℕ) (u : Point)
    (hl : 2*(j : ℤ) ≤ l.gap₂ u) (hr : l.gap₂ u < 2*((j : ℤ)+1)) :
    ∃ b, l.normal.eval u - l.offset = signedLevel (l.normal.width * (j : ℤ)) b := by
  apply signed_level <;> obtain ⟨n,c⟩ := l <;> cases n <;>
    simp only [Line.gap₂, Normal.width, one_mul] at hl hr ⊢ <;> omega

private theorem card_of_codes {α : Type} [Fintype α] (s : Finset Point)
    (R : Point → α → Prop) (total : ∀ u ∈ s, ∃ a, R u a)
    (unique : ∀ u v a, R u a → R v a → u = v) : s.card ≤ Fintype.card α := by
  have ht : ∀ u : ↥s, ∃ a, R u a := fun u => total u u.property
  choose f hf using ht
  have hi : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    exact unique u v (f v) (h ▸ hf u) (hf v)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- A union of J specified distance bins, allowing any witnessing line per site. -/
theorem shell_bands_card {U : Point → Prop} {y : Point} {t : ℤ}
    (H : Family) {J : ℕ} (j : Fin J → ℕ) (s : Finset Point)
    (hs : ∀ u ∈ s, Shell U y t u)
    (hb : ∀ u ∈ s, ∃ i : Fin J, ∃ k : Slot,
      2*(j i : ℤ) ≤ (H k).gap₂ u ∧ (H k).gap₂ u < 2*((j i : ℤ)+1)) :
    s.card ≤ 256*J := by
  let R : Point → (Fin J × Slot × Slot × (Bool × Bool)) → Prop :=
    fun u ⟨i,a,k,b⟩ => Side y t u a ∧
      (H k).normal.eval u - (H k).offset =
        signedLevel ((H k).normal.width * (j i : ℤ)) b
  have total : ∀ u ∈ s, ∃ c, R u c := by
    intro u hu
    obtain ⟨i,k,hl,hr⟩ := hb u hu
    obtain ⟨a,ha⟩ := side_exists (hs u hu)
    obtain ⟨b,hb'⟩ := line_values (H k) (j i) u hl hr
    exact ⟨(i,a,k,b), ha, hb'⟩
  have unique : ∀ u v c, R u c → R v c → u = v := by
    rintro u v ⟨i,a,k,b⟩ ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact transverse a.1 (H k).normal y (hu.trans hv.symm)
      (sub_left_inj.mp (hu'.trans hv'.symm))
  have h := card_of_codes s R total unique
  simp only [Slot, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- Lemma 3, counting a single [j,j+1) bin. The paper uses 384. -/
theorem shell_bin_card {U : Point → Prop} {y : Point} {t : ℤ}
    {H : Family} {j : ℕ} (s : Finset Point) (hs : ∀ u ∈ s, Shell U y t u)
    (hb : ∀ u ∈ s, Bin H j u) : s.card ≤ 256 := by
  refine shell_bands_card H (J := 1) (fun _ => j) s hs ?_
  intro u hu
  obtain ⟨hl,k,hr⟩ := hb u hu
  exact ⟨0,k,hl k,hr⟩

/-- The exceptional part E of a shell is uniformly small. -/
theorem shell_near_card {U : Point → Prop} {y : Point} {t : ℤ}
    {H : Family} {j₀ : ℕ} (s : Finset Point) (hs : ∀ u ∈ s, Shell U y t u)
    (hb : ∀ u ∈ s, Near H j₀ u) : s.card ≤ 256*(j₀+1) := by
  refine shell_bands_card H (J := j₀+1) (fun i => i.val) s hs ?_
  intro u hu
  obtain ⟨k,hk⟩ := hb u hu
  have hp := gap_nonneg (H k) u
  refine ⟨⟨((H k).gap₂ u / 2).toNat, by omega⟩,k,?_⟩
  dsimp only
  omega

/-- A linear perimeter bound for the whole shell, without regularity of U. -/
theorem shell_perimeter {U : Point → Prop} {y : Point} {t : ℤ} (s : Finset Point)
    (hs : ∀ u ∈ s, Shell U y t u) : s.card ≤ 8*(2*t+3).toNat := by
  let R : Point → (Slot × Fin (2*t+3).toNat) → Prop :=
    fun u ⟨a,i⟩ => Side y t u a ∧ u.1-y.1+t+1 = (i.val : ℤ)
  have total : ∀ u ∈ s, ∃ c, R u c := by
    intro u hu
    obtain ⟨a,ha⟩ := side_exists (hs u hu)
    have hq := (hs u hu).2.2
    have hmin := (q_bounds (u-y)).1
    have hle : |u.1-y.1| ≤ supNorm (u-y) := le_max_left _ _
    rw [abs_eq_max_neg] at hle
    exact ⟨(a,⟨(u.1-y.1+t+1).toNat, by omega⟩),ha,by dsimp; omega⟩
  have unique : ∀ u v c, R u c → R v c → u = v := by
    rintro u v ⟨a,i⟩ ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact transverse a.1 .x y (hu.trans hv.symm) (show u.1 = v.1 by omega)
  have h := card_of_codes s R total unique
  simp only [Slot, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

end IsingGraphBalls

namespace IsingGraphBalls

/-! ## Interpretation of the integer predicates in the real sup metric -/

/-- The real affine line determined by the same data as the lattice line. -/
def Line.containsReal (l : Line) (p : ℝ × ℝ) : Prop :=
  (match l.normal with
   | .x => p.1
   | .y => p.2
   | .plus => p.1 + p.2
   | .minus => p.1 - p.2) = (l.offset : ℝ)

noncomputable def supDistance (u : Point) (p : ℝ × ℝ) : ℝ :=
  max |(u.1 : ℝ)-p.1| |(u.2 : ℝ)-p.2|

/-- Exact equivalence at every real threshold, including equality and half-integers. -/
theorem gap_real (l : Line) (u : Point) (d : ℝ) :
    (l.gap₂ u : ℝ) ≤ 2*d ↔ ∃ p, l.containsReal p ∧ supDistance u p ≤ d := by
  obtain ⟨n,b⟩ := l
  cases n <;>
    simp only [Line.gap₂, Normal.eval, Int.cast_mul, Int.cast_ofNat, Int.cast_abs,
      Int.cast_sub, Int.cast_add, Line.containsReal, supDistance, max_le_iff, abs_le]
  · constructor
    · intro h
      have hh := abs_le.mp (le_of_mul_le_mul_left h (by norm_num))
      refine ⟨((b : ℝ),(u.2 : ℝ)),rfl,?_⟩
      dsimp
      constructor <;> constructor <;> linarith
    · rintro ⟨p,hp,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      rw [← hp]
      have h := abs_le.mpr (show -d ≤ (u.1 : ℝ)-p.1 ∧ (u.1 : ℝ)-p.1 ≤ d from ⟨h₁,h₂⟩)
      linarith
  · constructor
    · intro h
      have hh := abs_le.mp (le_of_mul_le_mul_left h (by norm_num))
      refine ⟨((u.1 : ℝ),(b : ℝ)),rfl,?_⟩
      dsimp
      constructor <;> constructor <;> linarith
    · rintro ⟨p,hp,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      rw [← hp]
      have h := abs_le.mpr (show -d ≤ (u.2 : ℝ)-p.2 ∧ (u.2 : ℝ)-p.2 ≤ d from ⟨h₃,h₄⟩)
      linarith
  · constructor
    · rintro ⟨hl,hr⟩
      let c : ℝ := ((u.1 : ℝ)+u.2-b)/2
      refine ⟨((u.1 : ℝ)-c,(u.2 : ℝ)-c),?_⟩
      dsimp [c]
      refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · rintro ⟨p,hp,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      constructor <;> linarith
  · constructor
    · rintro ⟨hl,hr⟩
      let c : ℝ := ((u.1 : ℝ)-u.2-b)/2
      refine ⟨((u.1 : ℝ)-c,(u.2 : ℝ)+c),?_⟩
      dsimp [c]
      refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · rintro ⟨p,hp,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      constructor <;> linarith

theorem near_iff_real (H : Family) (j₀ : ℕ) (u : Point) :
    Near H j₀ u ↔ ∃ i p, (H i).containsReal p ∧ supDistance u p ≤ (j₀ : ℝ) := by
  unfold Near
  apply exists_congr
  intro i
  rw [← gap_real]
  exact_mod_cast Iff.rfl

theorem gap_real_lt (l : Line) (u : Point) (d : ℝ) :
    (l.gap₂ u : ℝ) < 2*d ↔ ∃ p, l.containsReal p ∧ supDistance u p < d := by
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := (gap_real l u ((l.gap₂ u : ℝ)/2)).mp (by linarith)
    exact ⟨p,hp,by linarith⟩
  · rintro ⟨p,hp,hd⟩
    have := (gap_real l u (supDistance u p)).mpr ⟨p,hp,le_rfl⟩
    linarith

theorem bin_iff_real (H : Family) (j : ℕ) (u : Point) :
    Bin H j u ↔
    (∀ i p, (H i).containsReal p → (j : ℝ) ≤ supDistance u p) ∧
    ∃ i p, (H i).containsReal p ∧ supDistance u p < (j : ℝ)+1 := by
  unfold Bin
  apply and_congr
  · apply forall_congr'
    intro i
    have h := not_congr (gap_real_lt (H i) u (j : ℝ))
    simp only [not_lt, not_exists, not_and] at h
    exact_mod_cast h
  · apply exists_congr
    intro i
    rw [← gap_real_lt]
    exact_mod_cast Iff.rfl

end IsingGraphBalls

namespace IsingGraphBalls

open Finset
open Real (exp)

/-! ## From the bin counts to the exponential sum in equation (3) -/

/-- The unique bin containing a given site. Ties between lines are harmless. -/
theorem exists_bin (H : Family) (u : Point) : ∃ j, Bin H j u := by
  obtain ⟨k, _, hk⟩ := univ.exists_min_image (fun i => (H i).gap₂ u) univ_nonempty
  have hp := gap_nonneg (H k) u
  refine ⟨((H k).gap₂ u / 2).toNat, ?_, k, by omega⟩
  intro i
  have hi : (H k).gap₂ u ≤ (H i).gap₂ u := hk i (mem_univ i)
  omega

noncomputable def index (H : Family) (u : Point) : ℕ := (exists_bin H u).choose

theorem index_spec (H : Family) (u : Point) : Bin H (index H u) u :=
  (exists_bin H u).choose_spec

theorem index_far {H : Family} {u : Point} {j₀ : ℕ} (h : ¬ Near H j₀ u) :
    j₀ ≤ index H u := by
  obtain ⟨k,hk⟩ := (index_spec H u).2
  have hh : ¬ (H k).gap₂ u ≤ 2*(j₀ : ℤ) := fun h' => h ⟨k,h'⟩
  omega

/-- Exact finite enumeration of a predicate restricted to the local square. -/
noncomputable def inBox (ℓ : ℕ) (P : Point → Prop) : Finset Point := by
  classical
  let I := Icc (-(ℓ : ℤ)) (ℓ : ℤ)
  exact (I ×ˢ I).filter P

theorem mem_inBox {ℓ : ℕ} {P : Point → Prop} {u : Point} :
    u ∈ inBox ℓ P ↔ supNorm u ≤ ℓ ∧ P u := by
  classical
  simp only [inBox, mem_filter, mem_product, mem_Icc, supNorm, abs_eq_max_neg]
  exact and_congr_left' (by omega)

def edgeDistances (Γ : Point → Prop) (u : Point) : Set ℕ :=
  {n | ∃ v, Exterior Neighbors Γ v ∧ supNorm (u-v) = (n : ℤ)}

/-- Sup distance to the exterior in the lattice. Only used for u in a bounded Γ. -/
noncomputable def edgeDist (Γ : Point → Prop) (u : Point) : ℕ := sInf (edgeDistances Γ u)

theorem nearest_exterior {Γ : Point → Prop} {u : Point} {ℓ : ℕ} (hu : Γ u)
    (bounded : ∀ v, Γ v → supNorm v ≤ ℓ) :
    ∃ v, Exterior Neighbors Γ v ∧ supNorm (u-v) = (edgeDist Γ u : ℤ) := by
  have hn : (inBox ℓ Γ).Nonempty := ⟨u, mem_inBox.mpr ⟨bounded u hu,hu⟩⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image (inBox ℓ Γ) Prod.fst hn
  let v : Point := (p.1+1,p.2)
  have hv : Exterior Neighbors Γ v := by
    refine ⟨?_,p,(mem_inBox.mp hp).2,?_⟩
    · intro h
      have hh : p.1+1 ≤ p.1 := hmax v (mem_inBox.mpr ⟨bounded v h,h⟩)
      omega
    · simp [Neighbors, l1, v]
  have h0 : 0 ≤ supNorm (u-v) := (abs_nonneg _).trans (le_max_left _ _)
  have hne : (edgeDistances Γ u).Nonempty :=
    ⟨(supNorm (u-v)).toNat, v, hv, (Int.toNat_of_nonneg h0).symm⟩
  exact Nat.sInf_mem hne

private theorem geom_tail {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    ∑ j ∈ Ico m n, exp (-a*(j : ℝ)) ≤ exp (-a*(m : ℝ)) / (1-exp (-a)) := by
  have hq : exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 : 0 < exp (-a) := Real.exp_pos _
  rw [sum_Ico_eq_sum_range]
  have hsplit (k : ℕ) : exp (-a*((m+k : ℕ) : ℝ)) = exp (-a*(m : ℝ)) * exp (-a)^k := by
    rw [Nat.cast_add, mul_add, Real.exp_add, mul_comm (-a) (k : ℝ), Real.exp_natCast_mul]
  simp_rw [hsplit]
  rw [← mul_sum, ← mul_one_div (exp (-a*(m : ℝ))) (1-exp (-a))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  have h := geom_sum_mul (exp (-a)) (n-m)
  have hn : 0 ≤ exp (-a)^(n-m) := pow_nonneg h0.le _
  linarith

/-- Uniform summability along the physical boundary for any finite far set. -/
theorem line_tail {U : Point → Prop} {y : Point} {t : ℤ}
    {H : Family} {j₀ : ℕ} (s : Finset Point) (hs : ∀ u ∈ s, Shell U y t u)
    (hf : ∀ u ∈ s, ¬ Near H j₀ u) {a : ℝ} (ha : 0 < a) :
    ∑ u ∈ s, exp (-a*(index H u : ℝ)) ≤
      256 * (exp (-a*(j₀ : ℝ)) / (1-exp (-a))) := by
  let n := s.sup (index H) + 1
  have hmap : ∀ u ∈ s, index H u ∈ Ico j₀ n := by
    intro u hu
    exact mem_Ico.mpr ⟨index_far (hf u hu), Nat.lt_succ_of_le (le_sup hu)⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_tail ha j₀ n) (by norm_num : (0:ℝ) ≤ 256))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j _
  let b := s.filter (fun u => index H u = j)
  have hc : b.card ≤ 256 := by
    apply shell_bin_card (U := U) (y := y) (t := t) (H := H) (j := j)
    · exact fun u hu => hs u (mem_filter.mp hu).1
    · intro u hu
      rw [← (mem_filter.mp hu).2]
      exact index_spec _ _
  calc
    _ = ∑ _u ∈ b, exp (-a*(j : ℝ)) := by
      refine sum_congr rfl ?_
      intro u hu
      rw [(mem_filter.mp hu).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le

end IsingGraphBalls

namespace IsingGraphBalls

open Finset
open Real (exp)

/-! ## A single shell trial -/

/-- At level t = i*k, this is Γᵢ. No cut is made for the first trial. -/
def Trial (U : Point → Prop) (y : Point) (t k : ℤ) : Point → Prop :=
  if t = k then U else Outer U y (t-k)

variable {U : Point → Prop} {y u v : Point} {t k : ℤ} {ℓ : ℕ}
  {H : Family} {j₀ : ℕ} {a : ℝ}

theorem trial_subset (hu : Trial U y t k u) : U u := by
  unfold Trial at hu
  split at hu
  · exact hu
  · exact hu.1

theorem shell_in_trial (hu : Shell U y t u) (hk : 2 ≤ k) : Trial U y t k u := by
  unfold Trial
  split
  · exact hu.1
  · exact ⟨hu.1, by have := hu.2.1; omega⟩

theorem trial_exterior (hv : Exterior Neighbors (Trial U y t k) v) :
    Exterior Neighbors U v ∨ Shell U y (t-k) v := by
  unfold Trial at hv
  split at hv
  · exact Or.inl hv
  · exact outer_exterior hv

/-- Split the contribution of a nearest exterior vertex according to the two
possible sources of boundary data. -/
theorem trial_term_le (hH : Covers H U) (bounded : ∀ v, U v → supNorm v ≤ ℓ)
    (hu : Shell U y t u) (hk : 2 ≤ k) (ha : 0 < a) :
    exp (-a*(edgeDist (Trial U y t k) u : ℝ)) ≤
      exp (-a*(index H u : ℝ)) + exp (-a*((k : ℝ)-1)/3) := by
  obtain ⟨v,hv,he⟩ := nearest_exterior (shell_in_trial hu hk)
    (fun v hv => bounded v (trial_subset hv))
  rcases trial_exterior hv with h | h
  · have hb := bin_le_exterior hH (index_spec H u) h
    rw [he] at hb
    have hcast : (index H u : ℝ) ≤ (edgeDist (Trial U y t k) u : ℝ) := by exact_mod_cast hb
    apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcast (by linarith))
  · have hs := shell_separation (t := t-k) (k := k) (u := u)
      (by simpa only [sub_add_cancel] using hu) h
    rw [he] at hs
    have hcast : (k : ℝ)-1 ≤ 3*(edgeDist (Trial U y t k) u : ℝ) := by exact_mod_cast hs
    apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hcast (neg_nonpos.mpr ha.le)
    linarith

/-- An explicit bound for the geometric sum in (3), before multiplying by C₁.
The second summand is harmless overestimation at the first trial. -/
theorem far_sum_le (hH : Covers H U) (bounded : ∀ v, U v → supNorm v ≤ ℓ)
    (s : Finset Point) (hs : ∀ u ∈ s, Shell U y t u)
    (hf : ∀ u ∈ s, ¬ Near H j₀ u) (hk : 2 ≤ k) (ha : 0 < a) :
    ∑ u ∈ s, exp (-a*(edgeDist (Trial U y t k) u : ℝ)) ≤
      256 * (exp (-a*(j₀ : ℝ)) / (1-exp (-a))) +
      8*((2*t+3).toNat : ℝ) * exp (-a*((k : ℝ)-1)/3) := by
  refine (sum_le_sum (fun u hu => trial_term_le hH bounded (hs u hu) hk ha)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add (line_tail s hs hf ha)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_perimeter s hs) (Real.exp_pos _).le

end IsingGraphBalls

namespace IsingGraphBalls

open Real (exp log)

/-! ## The uniform choices of j₀ and K -/

private theorem choose_cutoff {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ j₀ : ℕ, 256 * (exp (-a*(j₀ : ℝ)) / (1-exp (-a))) ≤ ε/2 := by
  have hd : 0 < 1-exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let b := ε * (1-exp (-a)) / 512
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨j,hj⟩ := exists_nat_ge (-log b / a)
  have hlog := (div_le_iff₀ ha).mp hj
  have hsmall : exp (-a*(j : ℝ)) ≤ b := by
    calc
      _ ≤ exp (log b) := Real.exp_le_exp.mpr (by linarith)
      _ = b := Real.exp_log hb
  refine ⟨j, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).mpr
  unfold b at hsmall
  linarith

private theorem choose_spacing {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → ∀ k : ℤ, K * log x ≤ (k : ℝ) →
      2 ≤ k ∧ 16*x*exp (-a*((k : ℝ)-1)/3) ≤ ε/2 := by
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  let b := ε/32
  have hb : 0 < b := by unfold b; positivity
  let B := 2 + 3*|log b|/a
  have hB : 2 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' : 0 < B := by linarith
  refine ⟨3/a+B/log 2, by positivity, ?_⟩
  intro x hx k hk
  have hx0 : 0 < x := by linarith
  have hlog : log 2 ≤ log x := Real.log_le_log (by norm_num) hx
  have hl0 : 0 < log x := h₂.trans_le hlog
  have hh : B ≤ B/log 2 * log x := by
    calc
      B = B/log 2 * log 2 := (div_mul_cancel₀ B h₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [add_mul] at hk
  have hl : 3/a*log x + B ≤ (k : ℝ) := by linarith
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by
    have : 0 ≤ 3/a*log x := by positivity
    linarith
  refine ⟨by exact_mod_cast hk', ?_⟩
  have hm := mul_le_mul_of_nonneg_left hl ha.le
  have heq : a*(3/a*log x + B) = 3*log x + (2*a + 3*|log b|) := by
    unfold B
    field_simp
  rw [heq] at hm
  have he' : -a*((k : ℝ)-1)/3 ≤ log b - log x := by
    linarith [neg_le_abs (log b)]
  calc
    _ ≤ 16*x*exp (log b - log x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (by positivity)
    _ = ε/2 := by
      rw [Real.exp_sub, Real.exp_log hb, Real.exp_log hx0]
      unfold b
      field_simp
      ring

/-- The two estimates can be made small in the required order, uniformly
over the torus, the block, the shell level and the scale D. -/
theorem uniform_constants {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ j₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ D : ℕ, ∀ t k : ℤ,
      2*t ≤ (D : ℤ) → K * log ((D : ℝ)+2) ≤ (k : ℝ) →
      2 ≤ k ∧ 256 * (exp (-a*(j₀ : ℝ)) / (1-exp (-a))) +
        8*((2*t+3).toNat : ℝ) * exp (-a*((k : ℝ)-1)/3) ≤ ε := by
  obtain ⟨j₀,hj⟩ := choose_cutoff ha he
  obtain ⟨K,hK,hk⟩ := choose_spacing ha he
  refine ⟨j₀,K,hK,?_⟩
  intro D t k ht h
  obtain ⟨hk',hb⟩ := hk ((D : ℝ)+2) (by simp) k h
  have hsize : 8*((2*t+3).toNat : ℝ) ≤ 16*((D : ℝ)+2) := by
    exact_mod_cast (show 8*(2*t+3).toNat ≤ 16*(D+2) by omega)
  have hw := mul_le_mul_of_nonneg_right hsize (Real.exp_pos (-a*((k : ℝ)-1)/3)).le
  exact ⟨hk', by linarith⟩

end IsingGraphBalls

namespace IsingGraphBalls

open Real (exp log)

/-! ## The actual sets Eᵢ and Fᵢ in a graph-ball block -/

variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}
  {H : Family} {y u : Point} {t k : ℤ} {j₀ : ℕ}

/-- Eᵢ on the shell of level t = i*k. -/
noncomputable def nearSites (o z : Torus L) (r ℓ : ℕ) (H : Family)
    (y : Point) (t : ℤ) (j₀ : ℕ) : Finset Point :=
  inBox ℓ (fun u => Shell (Lift o z r ℓ) y t u ∧ Near H j₀ u)

/-- Fᵢ on the same shell. -/
noncomputable def farSites (o z : Torus L) (r ℓ : ℕ) (H : Family)
    (y : Point) (t : ℤ) (j₀ : ℕ) : Finset Point :=
  inBox ℓ (fun u => Shell (Lift o z r ℓ) y t u ∧ ¬ Near H j₀ u)

theorem mem_nearSites : u ∈ nearSites o z r ℓ H y t j₀ ↔
    Shell (Lift o z r ℓ) y t u ∧ Near H j₀ u := by
  rw [nearSites, mem_inBox]
  exact ⟨And.right,fun h => ⟨h.1.1.2,h⟩⟩

theorem mem_farSites : u ∈ farSites o z r ℓ H y t j₀ ↔
    Shell (Lift o z r ℓ) y t u ∧ ¬ Near H j₀ u := by
  rw [farSites, mem_inBox]
  exact ⟨And.right,fun h => ⟨h.1.1.2,h⟩⟩

theorem nearSites_card :
    (nearSites o z r ℓ H y t j₀).card ≤ 256*(j₀+1) :=
  shell_near_card (U := Lift o z r ℓ) (y := y) (t := t) (H := H) _
    (fun _ hu => (mem_nearSites.mp hu).1) (fun _ hu => (mem_nearSites.mp hu).2)

theorem farSites_sum {a : ℝ} (ha : 0 < a) (hH : Covers H (Lift o z r ℓ)) (hk : 2 ≤ k) :
    ∑ u ∈ farSites o z r ℓ H y t j₀,
      exp (-a*(edgeDist (Trial (Lift o z r ℓ) y t k) u : ℝ)) ≤
      256 * (exp (-a*(j₀ : ℝ)) / (1-exp (-a))) +
        8*((2*t+3).toNat : ℝ) * exp (-a*((k : ℝ)-1)/3) :=
  far_sum_le (ℓ := ℓ) (j₀ := j₀) hH (fun _ hu => hu.2) _
    (fun _ hu => (mem_farSites.mp hu).1) (fun _ hu => (mem_farSites.mp hu).2) hk ha

/-- The deterministic input to the shell coupling in Lemma 3.
Choose j₀ and K before any geometric data. For every block the family H is
independent of x,y,i. The first trial uses Γ₁ = U. No nonemptiness of a shell
is assumed. For the paper's TV application one takes ε = 1/(2*C₁). -/
theorem graph_ball_shells {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ j₀ : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 4*(ℓ+1) < L →
    ∃ H : Family, Covers H (Lift o z r ℓ) ∧
    ∀ x y : Point, Lift o z r ℓ x → Exterior Neighbors (Lift o z r ℓ) y →
      let U := Lift o z r ℓ
      let D := supNorm (x-y)
      let k := ⌈K * log ((D : ℝ)+2)⌉
      2 ≤ k ∧ ∀ i : ℤ, 1 ≤ i → i ≤ D/(2*k) →
        let t := i*k
        Outer U y t x ∧ ¬ Exterior Neighbors (Outer U y t) y ∧
        (∀ u, Shell U y t u → Trial U y t k u) ∧
        (nearSites o z r ℓ H y t j₀).card ≤ 256*(j₀+1) ∧
        (∑ u ∈ farSites o z r ℓ H y t j₀,
          exp (-a*(edgeDist (Trial U y t k) u : ℝ))) ≤ ε := by
  obtain ⟨j₀,K,hK,hw⟩ := uniform_constants ha he
  refine ⟨j₀,K,hK,?_⟩
  intro L o z r ℓ hL
  obtain ⟨H,hH⟩ := eight_lines o z r ℓ hL
  refine ⟨H,hH,?_⟩
  intro x y hx hy U D k
  have hxy : x ≠ y := fun h => hy.1 (h ▸ hx)
  have hd : 1 ≤ D := by
    by_contra h
    apply hxy
    simp only [D, supNorm, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg] at h
    exact Prod.ext (by omega) (by omega)
  have hd' : (D.toNat : ℤ) = D := by omega
  have hceil : K*log ((D.toNat : ℝ)+2) ≤ (k : ℝ) := by
    have hcast : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast hd'
    rw [hcast]
    exact Int.le_ceil _
  have hk : 2 ≤ k := (hw D.toNat 0 k (by omega) hceil).1
  refine ⟨hk, ?_⟩
  intro i hi him t
  have ht : 2*t ≤ D := by
    rw [show 2*t = i*(2*k) by unfold t; ring]
    exact Int.mul_le_of_le_ediv (by omega) him
  have ht' : 1 ≤ t := by
    have hmul := mul_le_mul_of_nonneg_right hi (show 0 ≤ k by omega)
    unfold t
    omega
  refine ⟨target_outside hx hd ht, center_not_exterior U y ht',
    fun _ h => shell_in_trial h hk, nearSites_card, ?_⟩
  exact (farSites_sum ha hH hk).trans (hw D.toNat t k (by omega) hceil).2

end IsingGraphBalls

namespace IsingGraphBalls.FiniteShell

/-! ## One probabilistic step by extracting a common submeasure

Here F and E are finite types of configurations on the far and near parts,
respectively. Both types may be singletons. The input inequalities are
explicit hypotheses. The actual Gibbs measure will have to supply these inputs. -/

open Finset

variable {F E : Type} [Fintype F] [Fintype E]

noncomputable def marginal (p : F → E → ℝ) (f : F) : ℝ := ∑ e, p f e
noncomputable def mass (p : F → E → ℝ) : ℝ := ∑ f, marginal p f
noncomputable def avg (p g : F → E → ℝ) : ℝ := ∑ f, ∑ e, p f e * g f e
noncomputable def farTV (p q : F → E → ℝ) : ℝ :=
  (∑ f, |marginal p f - marginal q f|) / 2

structure IsLaw (p : F → E → ℝ) : Prop where
  nonneg : ∀ f e, 0 ≤ p f e
  total : mass p = 1

theorem overlap_eq {p q : F → E → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    ∑ f, min (marginal p f) (marginal q f) = 1 - farTV p q := by
  have hsum : 2 * (∑ f, min (marginal p f) (marginal q f)) =
      mass p + mass q - ∑ f, |marginal p f - marginal q f| := by
    unfold mass
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro f _
    rcases le_total (marginal p f) (marginal q f) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  rw [hp.total,hq.total] at hsum
  unfold farTV
  linarith

/-- A good far marginal and an atom in every near fiber give a common
submeasure without choosing conditional distributions at zero-probability sites. -/
theorem common_mass {p q : F → E → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (htv : farTV p q ≤ 1/2) (e₀ : E) {b : ℝ} (hb : 0 ≤ b)
    (hp₀ : ∀ f, b * marginal p f ≤ p f e₀)
    (hq₀ : ∀ f, b * marginal q f ≤ q f e₀) :
    ∃ w : F → E → ℝ, (∀ f e, 0 ≤ w f e) ∧
      (∀ f e, w f e ≤ p f e) ∧ (∀ f e, w f e ≤ q f e) ∧ b/2 ≤ mass w := by
  classical
  let w : F → E → ℝ := fun f e =>
    if e = e₀ then b * min (marginal p f) (marginal q f) else 0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro f e
    unfold w
    split
    · exact mul_nonneg hb (le_min (sum_nonneg (fun x _ => hp.nonneg f x))
        (sum_nonneg (fun x _ => hq.nonneg f x)))
    · exact le_rfl
  · intro f e
    by_cases h : e = e₀
    · subst e
      simp only [w, ite_eq_left rfl]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hb).trans (hp₀ f)
    · simpa only [w, ite_eq_right h] using hp.nonneg f e
  · intro f e
    by_cases h : e = e₀
    · subst e
      simp only [w, ite_eq_left rfl]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hb).trans (hq₀ f)
    · simpa only [w, ite_eq_right h] using hq.nonneg f e
  · have hmass : mass w = b * (∑ f, min (marginal p f) (marginal q f)) := by
      simp [mass, marginal, w, mul_sum]
    rw [hmass, overlap_eq hp hq]
    have hh := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-farTV p q by linarith) hb
    linarith

private theorem residual_bounds {p w g : F → E → ℝ} {m R : ℝ} (hp : IsLaw p)
    (hw : ∀ f e, w f e ≤ p f e) (hg : ∀ f e, 0 ≤ g f e - m ∧ g f e - m ≤ R) :
    0 ≤ avg p g - avg w g - (1-mass w)*m ∧
    avg p g - avg w g - (1-mass w)*m ≤ (1-mass w)*R := by
  have hmass : (∑ f, ∑ e, (p f e - w f e)) = 1-mass w := by
    rw [← hp.total]
    simp only [mass, marginal, sum_sub_distrib]
  have heq : (∑ f, ∑ e, (p f e - w f e)*(g f e - m)) =
      avg p g - avg w g - (1-mass w)*m := by
    rw [← hmass]
    simp only [avg, mul_sub, sub_mul, sum_sub_distrib, sum_mul]
  rw [← heq, ← hmass]
  constructor
  · exact sum_nonneg fun f _ => sum_nonneg fun e _ =>
      mul_nonneg (sub_nonneg.mpr (hw f e)) (hg f e).1
  · simp only [sum_mul]
    exact sum_le_sum fun f _ => sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (hg f e).2 (sub_nonneg.mpr (hw f e))

/-- The same response g on both sides is the spatial Markov input. Its oscillation
contracts by 1-b/2 after averaging over the two shell laws. -/
theorem shell_contraction [Nonempty F] {p q : F → E → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (htv : farTV p q ≤ 1/2) (e₀ : E) {b : ℝ} (hb : 0 ≤ b)
    (hp₀ : ∀ f, b * marginal p f ≤ p f e₀)
    (hq₀ : ∀ f, b * marginal q f ≤ q f e₀)
    (g : F → E → ℝ) {R : ℝ} (hg : ∀ f e f' e', g f e - g f' e' ≤ R) :
    |avg p g - avg q g| ≤ (1-b/2)*R := by
  have : Nonempty E := ⟨e₀⟩
  obtain ⟨⟨f₀,a⟩,_,hmin⟩ :=
    univ.exists_min_image (fun x : F × E => g x.1 x.2) univ_nonempty
  have hr : 0 ≤ R := by have := hg f₀ a f₀ a; linarith
  have hosc : ∀ f e, 0 ≤ g f e - g f₀ a ∧ g f e - g f₀ a ≤ R :=
    fun f e => ⟨sub_nonneg.mpr (hmin (f,e) (mem_univ _)), hg f e f₀ a⟩
  obtain ⟨w,_,hwp,hwq,hw⟩ := common_mass hp hq htv e₀ hb hp₀ hq₀
  obtain ⟨hp₁,hp₂⟩ := residual_bounds hp hwp hosc
  obtain ⟨hq₁,hq₂⟩ := residual_bounds hq hwq hosc
  have h := mul_le_mul_of_nonneg_right hw hr
  rw [abs_le]
  constructor <;> linarith

end IsingGraphBalls.FiniteShell

namespace IsingGraphBalls.FiniteShell

open Real (exp log)

/-! ## Iteration with changing configuration spaces -/

abbrev Spins (s : Finset Point) := ↥s → Bool

def allPlus (s : Finset Point) : Spins s := fun _ => true

noncomputable def cost (a : ℝ) (Γ : Point → Prop) (F : Finset Point) : ℝ :=
  ∑ u ∈ F, exp (-a*(edgeDist Γ u : ℝ))

/-- A finite response obtained by successively averaging over shells i,...,i+n-1.
The initial type X may consist of just the two boundary conditions in question.
The step requires the spatial estimate on F, the all-plus mass on E, and a
common continuation depending only on the current shell. Establishing these
conditions for Ising Gibbs laws is a separate obligation. -/
inductive Response (a C c : ℝ) (Γ : ℕ → Point → Prop) (E F : ℕ → Finset Point) :
    ℕ → ℕ → (X : Type) → (X → ℝ) → Prop where
  | stop {i : ℕ} {X : Type} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
      Response a C c Γ E F i 0 X f
  | step {i n : ℕ} {X : Type} (p : X → Spins (F i) → Spins (E i) → ℝ)
      (g : Spins (F i) → Spins (E i) → ℝ)
      (law : ∀ x, IsLaw (p x))
      (spatial : ∀ x x', farTV (p x) (p x') ≤ C * cost a (Γ i) (F i))
      (atom : ∀ x f, c ^ (E i).card * marginal (p x) f ≤ p x f (allPlus (E i)))
      (tail : Response a C c Γ E F (i+1) n (Spins (F i) × Spins (E i))
        (fun s => g s.1 s.2)) :
      Response a C c Γ E F i (n+1) X (fun x => avg (p x) g)

/-- Iterate the one-shell contraction using only finite sums. -/
theorem response_bound {a C c : ℝ} {Γ : ℕ → Point → Prop} {E F : ℕ → Finset Point}
    {i n N : ℕ} {X : Type} {f : X → ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (h : Response a C c Γ E F i n X f)
    (budget : ∀ j, i ≤ j → j < i+n →
      (E j).card ≤ N ∧ C * cost a (Γ j) (F j) ≤ 1/2) :
    ∀ x x', |f x - f x'| ≤ (1-c^N/2)^n := by
  induction h with
  | stop hf =>
    intro x x'
    rw [pow_zero, abs_le]
    constructor <;> linarith [hf x,hf x']
  | @step i n X p g law spatial atom _ ih =>
    intro x x'
    obtain ⟨hsize,hsum⟩ := budget i le_rfl (by omega)
    have htail := ih (fun j hj hj' => budget j (by omega) (by omega))
    have hsmall := pow_le_pow_of_le_one hc.le hc' hsize
    have hatom (v : X) (s : Spins (F i)) :
        c^N * marginal (p v) s ≤ p v s (allPlus (E i)) := by
      have hnonneg : 0 ≤ marginal (p v) s :=
        Finset.sum_nonneg (fun e _ => (law v).nonneg s e)
      exact (mul_le_mul_of_nonneg_right hsmall hnonneg).trans (atom v s)
    rw [pow_succ']
    refine shell_contraction (law x) (law x') ((spatial x x').trans hsum)
      (allPlus (E i)) (pow_nonneg hc.le N) (hatom x) (hatom x') g ?_
    intro s e s' e'
    exact (le_abs_self _).trans (htail (s,e) (s',e'))

private theorem strict_factor {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (N : ℕ) :
    0 < 1-c^N/2 ∧ 1-c^N/2 < 1 := by
  have hp := pow_pos hc N
  have hl := pow_le_one₀ (n := N) hc.le hc'
  constructor <;> linarith

set_option maxRecDepth 4096 in
/-- Conditional influence estimate for the exact schedule of the manuscript.
The hypothesis Response exposes all still-required probabilistic inputs. -/
theorem conditional_graph_ball_decay {a C c : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ j₀ : ℕ, ∃ K : ℝ, 0 < K ∧
    let ρ : ℝ := 1-c^(256*(j₀+1) : ℕ)/2
    0 < ρ ∧ ρ < 1 ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 4*(ℓ+1) < L →
    ∃ H : Family, Covers H (Lift o z r ℓ) ∧
    ∀ x y : Point, Lift o z r ℓ x → Exterior Neighbors (Lift o z r ℓ) y →
      let D := supNorm (x-y)
      let k := ⌈K * log ((D : ℝ)+2)⌉
      let n := (D/(2*k)).toNat
      let Γ := fun i : ℕ => Trial (Lift o z r ℓ) y (i*k) k
      let E := fun i : ℕ => nearSites o z r ℓ H y (i*k) j₀
      let F := fun i : ℕ => farSites o z r ℓ H y (i*k) j₀
      2 ≤ k ∧ ∀ (X : Type) (f : X → ℝ), Response a C c Γ E F 1 n X f →
        ∀ b b', |f b - f b'| ≤ ρ^n := by
  obtain ⟨j₀,K,hK,hgeom⟩ := graph_ball_shells ha (show 0 < (1/2 : ℝ)/C by positivity)
  refine ⟨j₀,K,hK,?_⟩
  intro ρ
  have hρ := strict_factor hc hc' (256*(j₀+1))
  refine ⟨hρ.1,hρ.2,?_⟩
  intro L o z r ℓ hL
  obtain ⟨H,hH,hlocal⟩ := hgeom L o z r ℓ hL
  refine ⟨H,hH,?_⟩
  intro x y hx hy D k n Γ E F
  obtain ⟨hk,hj⟩ := hlocal x y hx hy
  refine ⟨hk, ?_⟩
  intro X f hresp
  apply response_bound (N := 256*(j₀+1)) hc hc' hresp
  intro j hj₁ hj₂
  have hdiv : (j : ℤ) ≤ D/(2*k) := by unfold n at hj₂; omega
  obtain ⟨_,_,_,hcard,hsum⟩ := hj j (by omega) hdiv
  refine ⟨hcard,?_⟩
  exact (mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (mul_div_cancel₀ _ hC.ne')

end IsingGraphBalls.FiniteShell

-- Dependency reports for the main entry points.
#print axioms IsingGraphBalls.graph_ball_geometry
#print axioms IsingGraphBalls.shell_crossing
#print axioms IsingGraphBalls.bin_iff_real
#print axioms IsingGraphBalls.shell_bin_card
#print axioms IsingGraphBalls.graph_ball_shells
#print axioms IsingGraphBalls.FiniteShell.conditional_graph_ball_decay
