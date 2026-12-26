import IsingGraphBalls_B25

set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.LayerBound
  IsingGraphBalls.RadiusOne IsingGraphBalls.Rayleigh IsingGraphBalls.OneBounds
  IsingGraphBalls.OneExact Finset Real
open scoped Classical ComplexOrder Matrix
namespace Checks25
noncomputable section
local instance boundaryDec {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t) (hb : m.β = 0)

-- The general bound is available without a hypothesis on beta.
include ht in
example :
    let q := exp (-t/2)
    let s := 1 / (1 + exp (2*m.β*(4*m.J+|m.h|)))
    9/5 * q ≤ ballDistance m hL o 1 0 le_rfl t ∧
    ballDistance m hL o 1 0 le_rfl t ≤
      8/5 * exp (-s*t) + 1/5 * q + (1-s)/5 * exp (-t) :=
  (proposition_seven m hL o ht).2

example (a : Torus 3) :
    Fintype.card (Fibre a 0) = 1 ∧ 1 < Fintype.card (Fibre a 2) :=
  ⟨extreme_dim (by decide) 0 (Or.inl rfl),
    middle_dim (by decide) 2 (by unfold Extreme; decide)⟩

-- Masses, orthogonality, shared directions, and normalization.
example (i : Label) (hi : i.2 = 0 ∨ i.2 = 4) :
    mass (component i (optimizer o hL t ht).val) =
      (2-exp (-t/2))/(20-4*exp (-t/2)) := by
  rw [optimal_mass,share,ite_eq_left (show Extreme i.2 from hi)]
  rfl

example (i : Label) (h0 : i.2 ≠ 0) (h4 : i.2 ≠ 4) :
    mass (component i (optimizer o hL t ht).val) = 1/(10-2*exp (-t/2)) := by
  have he : ¬ Extreme i.2 := fun h => h.elim h0 h4
  rw [optimal_mass,share,ite_eq_right he]

example (a : Torus 4) :
    overlap (component (true,3) (optimizer a (by decide) t ht).val)
      (component (false,3) (optimizer a (by decide) t ht).val) = 0 :=
  middle_orthogonal a (by decide) ht (true,3) (by unfold Extreme; decide)

example :
    component (false,4) (optimizer o hL t ht).val =
    component (true,4) (optimizer o hL t ht).val :=
  extreme_equal o hL ht (true,4) (Or.inr rfl)

example : ∑ i : Label, mass (component i (optimizer o hL t ht).val) = 1 := by
  rw [← mass_blocks hL]
  exact (optimizer o hL t ht).property

example :
    mass (component (true,0) (optimizer o hL 0 le_rfl).val) = 1/16 ∧
    mass (component (false,2) (optimizer o hL 0 le_rfl).val) = 1/8 := by
  rw [optimal_mass,optimal_mass]
  norm_num [share,loss,Extreme]

include ht in
example (a : UnitVec (State (Spin o))) (b : UnitVec (State (Rim o)))
    (w : UnitVec (Cfg o)) (k : Fin 5) :
    1/2 * grouped (z (tensorVec a b) w) k ^ 2 ≤
    ∑ s : Bool, charge (tensorVec a b) w (exp (-t/2)) (s,k) :=
  paired_aligned _ _ (q_range ht) k (aligned_product a b k)

-- Collinearity works even if the first component is zero.
example (v : Fin 4 → ℂ) : SameLine (fun _ => 0) v := by
  exact ⟨0,1,v,by rw [zero_smul]; rfl,by simp⟩

section
include hb

example (a : Torus 3) :
    ballDistance m (by decide) a 1 0 le_rfl 0 = 15/8 ∧
    sepDistance (bath m (by decide) a 1) 0 le_rfl = 9/5 ∧
    ballDistance m (by decide) a 1 0 le_rfl 0 -
      sepDistance (bath m (by decide) a 1) 0 le_rfl = 3/40 :=
  initial_values m (by decide) a hb

example (a : Torus 4) :
    sepDistance (bath m (by decide) a 1) t ht = 9/5 * exp (-t/2) :=
  ((proposition_seven m (by decide) a ht).1 hb).2

include ht in
example :
    let q := exp (-t/2)
    ballDistance m hL o 1 0 le_rfl t = q * ((18-3*q)/(10-2*q)) :=
  ((proposition_seven m hL o ht).1 hb).1

example :
    let q := exp (-t/2)
    Audit.spectralSup (bath m hL o 1) t ht = q * ((18-3*q)/(10-2*q)) :=
  full_exact o hL ht m hb

example : 2 * quad (RadiusOne.Y m hL t ht (projector (optimizer o hL t ht)))
    (optimizer o hL t ht).val = ballDistance m hL o 1 0 le_rfl t :=
  (optimal_rayleigh o hL ht m hb).trans (all_exact m hL o ht hb).symm

example : atState (bath m hL o 1) t (functional (projector (optimizer o hL t ht))) =
    ballDistance m hL o 1 0 le_rfl t := optimal_attains m hL o ht hb

example : Separable (projector (witness o hL)) ∧
    atState (bath m hL o 1) t (functional (projector (witness o hL))) =
      sepDistance (bath m hL o 1) t ht :=
  ⟨witness_separable o hL,product_attains m hL o ht hb⟩

example : ¬ Separable (projector (optimizer o hL t ht)) := optimal_entangled m hL o ht hb

example : ballDistance m hL o 1 0 le_rfl t - sepDistance (bath m hL o 1) t ht =
    3*exp (-t)/(50-10*exp (-t/2)) := by
  rw [q_square]
  exact gap m hL o ht hb

example : sepDistance (bath m hL o 1) t ht < ballDistance m hL o 1 0 le_rfl t :=
  strict_gap m hL o ht hb

include ht in
example (R : DensityMatrix (Cfg o)) (hr : Separable R) :
    atState (bath m hL o 1) t (functional R) < ballDistance m hL o 1 0 le_rfl t :=
  (separable_le m hL o ht hr).trans_lt (strict_gap m hL o ht hb)

-- Attainment and optimality over the entire state space.
example : IsGreatest (Set.range (atState (bath m hL o 1) t))
    (atState (bath m hL o 1) t (functional (projector (optimizer o hL t ht)))) := by
  refine ⟨Set.mem_range_self _,?_⟩
  rintro _ ⟨ρ,rfl⟩
  rw [optimal_attains m hL o ht hb]
  exact state_le_distance _ ht ρ

example : IsGreatest
    (Set.range fun R : SepInput (Spin o) (Rim o) => atState (bath m hL o 1) t (functional R.val))
    (sepDistance (bath m hL o 1) t ht) := by
  refine ⟨⟨⟨_,witness_separable o hL⟩,product_attains m hL o ht hb⟩,?_⟩
  rintro _ ⟨R,rfl⟩
  exact separable_le m hL o ht R.property

end
end
end Checks25
