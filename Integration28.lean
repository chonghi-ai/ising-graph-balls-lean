import IsingGraphBalls_B28
set_option autoImplicit false

namespace IsingGraphBalls.Checks28
open Gibbs Dynamics Slow Davies V6 BallLayers LayerBound LargeBalls Real Filter Topology
open scoped Classical ComplexOrder Matrix
noncomputable section
local instance bd {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
  {t : ℝ} (κ : ℝ) (hk : 0 ≤ κ)

-- The two phases at equality. External hypotheses stay separate.
example (hb : m.β = 0) (h : 0 ≤ κ) :
    equationOne m ∧ linearRate m κ h := V6.beta_zero m κ h hb

example (hh : m.h ≠ 0) (hs : fastRegion m m.β → squareInput m) (h : 0 ≤ κ) :
    equationOne m ∧ linearRate m κ h := by
  have hw := hs (Or.inr hh)
  exact ⟨(classical_fast m hw).1,quantum_linear m κ h hw⟩

example (hh : m.h = 0) (fc : FiniteSetCriterion m.J m.β) (h : 0 ≤ κ) :
    ¬ UniformPolylog m ∧ ¬ QuantumPolylog m κ h ∧ ¬ QuantumRapid m κ h :=
  ⟨(classical_slow m fc hh le_rfl).2.2,(quantum_slow m κ h fc hh le_rfl).2⟩

example (hh : m.h = 0) (fc : FiniteSetCriterion m.J m.β) : 1/12 ≤ mag m 1 := by
  have hc := (classical_slow m fc hh le_rfl).1 1
  norm_num at hc ⊢
  exact hc

-- R = 1, L = 2R+5 and the two different tolerances.
example (hh : m.h = 0) (fc : FiniteSetCriterion m.J m.β) (z : Torus 7) (h : 0 ≤ κ) :
    log (4/3) ≤ sInf {t : ℝ | 0 ≤ t ∧
      Audit.dTV m (by decide) z 2 (fun _ => false) t ≤ 1/4} ∧
    log (4/3) ≤ sInf {t : ℝ | 0 ≤ t ∧
      ballDistance m (by decide) z 2 κ h t ≤ 1/2} := by
  have hc := (classical_slow m fc hh le_rfl).2.1 1 le_rfl 7 (by decide) le_rfl z
  have hq := (quantum_slow m κ h fc hh le_rfl).1 1 le_rfl 7 (by decide) le_rfl z
  exact ⟨(le_max_left _ _).trans hc,(le_max_left _ _).trans hq⟩

example : 0 < log 2 / 448 := slowRate_pos

example (h : 0 ≤ κ) (τ : State (Boundary o r)) :
    mixTime (ising m hL o r (freeze τ)) (1/4) ≤ ballTime m hL o r κ h :=
  fixed_boundary m hL o r κ h τ

example (h : 0 ≤ κ) :
    2 * classicalMax m hL o r 0 ≤ ballDistance m hL o r κ h 0 :=
  factor_two m hL o r κ h le_rfl

example (h : 0 < κ) : pref 0 = 19/5 ∧ pref κ = 4 := by simp [pref,h.ne']

-- Empty active set. Positive dephasing still acts on the ball.
example (ht : 0 ≤ t) :
    IsEmpty (Site o 0) ∧ classicalMax m hL o 0 t = 0 ∧
      ballDistance m hL o 0 0 le_rfl t = 0 := by
  rw [matrix_distance m hL o 0 0 le_rfl ht]
  exact ⟨empty_zero hL o,PropositionFive.zero_radius m hL o ht⟩

example (h : 0 < κ) (ht : 0 ≤ t) :
    ballDistance m hL o 0 κ h.le t ≤ 2 * ballSize o 0 * exp (-(2*κ)*t) := by
  have he := (positive_dephasing m hL o 0 κ h ht).2
  simpa only [(PropositionFive.zero_radius m hL o ht).1,mul_zero,zero_add] using he

example (ht : 0 ≤ t) (R : DensityMatrix (BallConfig o 0)) :
    Tmatrix (bath m hL o 0) t ht R = R ∧ Ximatrix (bath m hL o 0) R = R :=
  no_activity m hL o 0 (empty_zero hL o) ht R

include hL in
example (i : Site o r) (u : BallConfig o r) :
    1/(1+exp (2*m.β*(4*m.J+|m.h|))) ≤ gBeta m.β (frequency m i u) ∧
    gBeta m.β (frequency m i u) ≤ 1 - 1/(1+exp (2*m.β*(4*m.J+|m.h|))) := by
  simpa only [cStar_formula] using rate_interval m hL o r i u

-- Short periods, the exact diameter, and radii beyond it.
example (z : Torus 3) (ht : 0 ≤ t) :
    Fintype.card (Site z 2) = 9 ∧ IsEmpty (Boundary z 2) ∧
      F m (by decide) z 2 t ht (active_of_two z le_rfl) ≤ 1 :=
  ⟨full_card z (by decide),full_boundary_empty z (by decide),
    two_small m (by decide) z (by decide) ht⟩

example (z : Torus 4) (ht : 0 ≤ t) :
    coefficient z 2 = 7/5 ∧ F m (by decide) z 2 t ht (active_of_two z le_rfl) ≤ 1 :=
  ⟨FourArms.unweighted_two z le_rfl,two_small m (by decide) z le_rfl ht⟩

example (z : Torus 5) (ht : 0 ≤ t) :
    coefficient z 2 = 7/5 ∧ F m (by decide) z 2 t ht (active_of_two z le_rfl) ≤ 649/500 :=
  ⟨FourArms.unweighted_two z (by decide),(PropositionFive.F_bounds m (by decide) z 2 le_rfl ht).2⟩

example (z : Torus 4) :
    (innerSites z 3).card = 5 ∧ coefficient z 3 ≤ 49/39 :=
  ⟨p_eq z (s:=2) (by decide) (by decide) le_rfl,
    coefficient_large z (by decide) le_rfl⟩

example (z : Torus 6) :
    13 ≤ (innerSites z 5).card ∧ |coefficient z 5 - 1| ≤ 1/5 :=
  ⟨p_wrapped z (s:=4) (by decide) (by decide),by
    simpa using coefficient_error z (r:=5) (by decide) (by decide)⟩

example (hf : 2*(L/2) ≤ r) (ht : 0 ≤ t) :
    IsEmpty (Boundary o r) ∧ Fintype.card (Site o r) = L^2 ∧
    ballDistance m hL o r 0 le_rfl t ≤
      2 * classicalMax m hL o r t + exp (-cStar m*t) * (L:ℝ)^2 := by
  rw [matrix_distance m hL o r 0 le_rfl ht]
  exact ⟨full_boundary_empty o hf,full_card o hf,full_torus_bound m hL o r hf ht⟩

-- Collisions between opposite spins do not restore the gain.
example (i : Site o r) (u v : BallConfig o r) (hn : u.1 i ≠ v.1 i) :
    traceTranspose (spectralGain (bath m hL o r) i) (Matrix.single u v 1) = 0 := by
  rw [equation_seven m hL o r i u v,ite_eq_right (fun h => hn h.1)]

example (hb : m.β = 0) : ballDistance m hL o 1 0 le_rfl 0 = 15/8 ∧
    Rayleigh.sepDistance (bath m hL o 1) 0 le_rfl = 9/5 ∧
    ballDistance m hL o 1 0 le_rfl 0 - Rayleigh.sepDistance (bath m hL o 1) 0 le_rfl = 3/40 :=
  OneExact.initial_values m hL o hb

example (ht : 0 ≤ t) :
    classicalMax m hL o 1 t = (1-cStar m)*exp (-t) := RadiusOne.classical_exact m hL o ht

example (ht : 0 ≤ t) :
    F m hL o 1 t ht ⟨RadiusOne.center o⟩ < 9/5 :=
  finite_strict m hL o 1 ht _

example (s : ℕ → Sharpness.Trial) (h : ∀ᶠ n in atTop, 2 ≤ (s n).r) :
    ¬ Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) := by
  intro he
  obtain ⟨i,hi,hi'⟩ := (h.and (((equation_fifteen s).1.mp he).1)).exists
  omega

example : (1:ℝ) < 49/39 ∧ (49:ℝ)/39 < 649/500 ∧ (649:ℝ)/500 < 13/10 ∧
    (13:ℝ)/10 < 3/2 ∧ (3:ℝ)/2 < 9/5 ∧ (9:ℝ)/5 < 2 := by norm_num

end
end IsingGraphBalls.Checks28
