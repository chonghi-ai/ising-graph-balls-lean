import IsingGraphBalls_B29

/-! Boundary cases, constants and client-side applications of the Batch 29 API. -/
set_option autoImplicit false
namespace IsingGraphBalls.HighDim.Tests
open Gibbs Dynamics Real
noncomputable section

example : rate 2 = log 2 / 448 := rate_two

example : rate 3 = log 2 / 960 := by norm_num [rate]
example : magRate 3 = 1/48 := by norm_num [magRate,edgeFactor]

example (n : ℕ) : Nat.card (Walk (0 : Pt 3) n) = 6^n := path_count _ _
example (x : Pt 5) : Nat.card (Walk x 0) = 1 := path_count _ _

example (o : Tor 3 7) (z : Tor 3 7) : active o 2 z ↔ graphBall o 1 z :=
  active_iff (R:=1) o (by decide) (by decide) z

example (o : Tor 3 9) :
    Nat.card (TorEdge o 2) = (outgoing (diamond 3 2)).card :=
  torEdge_card o (by decide) (by decide)

example (o : Tor 4 11) (z : Tor 4 11) :
    frozen o 4 z ↔ ∃ e ∈ outgoing (diamond 4 3), proj o e.2 = z :=
  rim_iff_edge o (by decide) (by decide) z

example (m : Model) (o : Tor 3 7) :
    (torChain m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o (fun _ => true)).flow
      (1/48) (bit (origin o 1)) ⊤ -
    (minusBall m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o).flow
      (1/48) (bit (origin o 1)) ⊤ ≤ 1/16 := by
  have hh := torus_propagation m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o
  norm_num [testTime] at hh
  exact sub_le_iff_le_add.mpr hh

example (m : Model) (h : m.h = 0) (fc : FiniteSetCriterion 3 m.J m.β)
    (o : Tor 3 7) :
    max (log (4/3)) ((log 2 / 960) * 1 / log 3) ≤
      Slow.mixTime (frozenChain m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o ⊥) (1/4) := by
  have hh := explicit_lower (by decide : 2 ≤ 3) m h fc le_rfl
    (by decide : 2*1+5 ≤ 7) o
  norm_num [rate] at hh ⊢
  exact hh

example (m : Model) (h : m.h = 0) (fc : FiniteSetCriterion 2 m.J m.β)
    (o : Tor 2 5) :
    log (4/3) ≤ Slow.mixTime
      (frozenChain m (by decide : 1 ≤ 2) (by decide : 2*0+5 ≤ 5) o ⊥) (1/4) :=
  (le_max_left _ _).trans
    (explicit_lower (by decide : 2 ≤ 2) m h fc le_rfl (by decide : 2*0+5 ≤ 5) o)

example (d : ℕ) (hd : 2 ≤ d) (R : ℕ) (m : Model) (h : m.h = 0)
    (βc : ℝ) (fc : FiniteSetCriterion d m.J βc) (hb : βc < m.β) :
    magRate d / ((R:ℝ)+1)^(d-1) ≤ mag d m R := by
  have hs := static_bounds hd m h fc hb.le R
  exact hs.1.trans hs.2

example (d R : ℕ) (hd : 2 ≤ d) (m : Model) (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J m.β) (o : Tor d (2*R+5)) :
    letI : NeZero (2*R+5) := ⟨by omega⟩
    rate d * R / log ((R:ℝ)+2) ≤
      Slow.mixTime (frozenChain m (by omega) (R:=R) le_rfl o ⊥) (1/4) := by
  let : NeZero (2*R+5) := ⟨by omega⟩
  exact (le_max_right _ _).trans (explicit_lower hd m h fc le_rfl le_rfl o)

end
end IsingGraphBalls.HighDim.Tests
