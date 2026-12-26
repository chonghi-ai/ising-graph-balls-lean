import IsingGraphBalls_B31

/-! Boundary cases in the common import environment. -/
set_option autoImplicit false
namespace IsingGraphBalls.Tests31
open Real Gibbs Dynamics Slow Davies V6
open scoped Classical
noncomputable section
variable (m : Model) (κ : ℝ) (hk : 0 ≤ κ)

example (hz : m.β = 0) : equationOne m ∧ linearRate m κ hk := beta_zero m κ hk hz

example (hh : m.h ≠ 0) (hs : fastRegion m m.β → squareInput m) :
    equationOne m ∧ QuantumRapid m κ hk :=
  ⟨(Final.fast m κ hk (hs (.inr hh))).1, (Final.fast m κ hk (hs (.inr hh))).2.2.2⟩

example (fc : Slow.FiniteSetCriterion m.J m.β) (hh : m.h = 0) :
    ¬ UniformPolylog m ∧ ¬ QuantumPolylog m κ hk ∧ ¬ QuantumRapid m κ hk :=
  (Final.slow m κ hk fc hh le_rfl).2.2

example (fc : Slow.FiniteSetCriterion m.J m.β) (hh : m.h = 0) (o : Torus 7) :
    delay 1 ≤ ballTime m (by decide) o 2 0 le_rfl := by
  obtain ⟨a,b⟩ := (Final.slow m 0 le_rfl fc hh le_rfl).2.1 1 le_rfl 7 le_rfl o
  exact a.trans b

example {βc : ℝ} (hs : fastRegion m βc → squareInput m)
    (fc : Slow.FiniteSetCriterion m.J βc) :
    UniformPolylog m ↔ QuantumRapid m κ hk :=
  (Final.phase m hs fc).1.trans ((Final.phase m hs fc).2.2 κ hk).2.1.symm

example (o : Torus 3) (τ : State (Boundary o 0)) :
    sInf {t : ℝ | 0 ≤ t ∧ Audit.dTV m (by decide) o 0 τ t ≤ 1/4} ≤
      ballTime m (by decide) o 0 κ hk :=
  Final.transfer m κ hk (by decide) o 0 τ

example (o : Torus 3) : IsLeast {C : ℝ | Sharpness.Admissible Set.univ C} (9/5) :=
  (proposition_five m (by decide) o 2).1

example {S : Set Model} (hs : S.Nonempty) (hz : sInf (Sharpness.a '' S) = 0) :
    {C : ℝ | Sharpness.Admissible S C} = Set.Ici (9/5) ∧ 9/5 ∉ Sharpness.values S := by
  obtain ⟨he,ho,hn,_⟩ := Final.coefficients hs
  rw [he,ho.mpr hz]
  exact ⟨rfl,(ho.mpr hz) ▸ hn (ho.mpr hz)⟩

example (o : Torus 3) (h : m.β = 0) :
    ballDistance m (by decide) o 1 0 le_rfl 0 = 15/8 := by
  have hq := ((proposition_seven m (by decide) o (le_refl (0:ℝ))).1 h).1
  norm_num at hq
  exact hq

open HighDim

example (fc : HighDim.FiniteSetCriterion 2 m.J m.β) (hh : m.h = 0) (o : Tor 2 7) :
    delay 1 ≤ Quantum.ballTime m (by decide) (by decide : 2*1+5 ≤ 7) o κ hk := by
  obtain ⟨a,b⟩ := ((Final.sections_four_five (by decide : 2 ≤ 2)).2.2
    m m.β hh fc le_rfl 1).2 7 le_rfl o κ hk
  rw [← Final.delay_two]
  exact a.trans b

example (fc : HighDim.FiniteSetCriterion 3 m.J m.β) (hh : m.h = 0) (o : Tor 3 5) :
    log (4/3) ≤ Quantum.ballTime m (by decide) (by decide : 2*0+5 ≤ 5) o 0 le_rfl := by
  obtain ⟨a,b⟩ := ((Final.sections_four_five (by decide : 2 ≤ 3)).2.2
    m m.β hh fc le_rfl 0).2 5 le_rfl o 0 le_rfl
  exact (le_max_left _ _).trans (a.trans b)

example {d r : ℕ} (hd : 2 ≤ d) (o : Tor d (2*r+5)) (τ : State (Rim o r)) :
    letI : NeZero (2*r+5) := ⟨by omega⟩
    Slow.mixTime (frozenChain m (by omega) (R:=r) le_rfl o τ) (1/4) ≤
      Quantum.ballTime m (by omega) (R:=r) le_rfl o κ hk := by
  let : NeZero (2*r+5) := ⟨by omega⟩
  exact (Final.diagonal hd m (R:=r) le_rfl o κ hk).2 τ

example {d : ℕ} (hd : 2 ≤ d) (fc : HighDim.FiniteSetCriterion d m.J m.β)
    (hh : m.h = 0) :
    ¬ Final.minusPolylog d hd m ∧ ¬ Quantum.PolynomialBound d hd m κ hk :=
  ⟨(Final.obstructions hd m hh fc le_rfl).1,
    ((Final.obstructions hd m hh fc le_rfl).2 κ hk).2⟩

end
end IsingGraphBalls.Tests31
