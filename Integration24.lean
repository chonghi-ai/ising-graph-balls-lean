import IsingGraphBalls_B24

set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.LayerBound
  IsingGraphBalls.RadiusOne IsingGraphBalls.Rayleigh IsingGraphBalls.OneBounds
  Finset Real
open scoped Classical ComplexOrder Matrix
namespace Checks24
noncomputable section
local instance boundaryDec {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

-- The literal bounds, with the full denominator of c_*.
include ht in
example :
    let s := 1 / (1 + exp (2*m.β*(4*m.J+|m.h|)))
    9/5 * exp (-t/2) ≤ ballDistance m hL o 1 0 le_rfl t ∧
    ballDistance m hL o 1 0 le_rfl t ≤
      8/5 * exp (-s*t) + 1/5 * exp (-t/2) + (1-s)/5 * exp (-t) :=
  eq14 m hL o ht

example (a : Torus 3) :
    9/5 ≤ ballDistance m (by decide) a 1 0 le_rfl 0 ∧
    ballDistance m (by decide) a 1 0 le_rfl 0 ≤ 2 - cStar m / 5 :=
  eq14_zero m (by decide) a

example (a : Torus 4) :
    9/5 * exp (-t/2) ≤ Audit.spectralSup (bath m (by decide) a 1) t ht :=
  (eq14_spectral m (by decide) a ht).1

include ht in
example (hb : m.β = 0) :
    ballDistance m hL o 1 0 le_rfl t ≤ 9/5 * exp (-t/2) + 1/10 * exp (-t) :=
  (eq14_beta_zero m hL o ht hb).2

example (hb : m.β = 0) :
    9/5 ≤ ballDistance m hL o 1 0 le_rfl 0 ∧
    ballDistance m hL o 1 0 le_rfl 0 ≤ 19/10 := by
  have h := eq14_beta_zero m hL o (le_refl 0) hb
  norm_num at h
  exact h

-- Three frequency collisions. The last one has a nonzero external field.
example (hh : m.h = 0) : omegaAt m (true,2) = omegaAt m (false,2) := by
  apply (collision_iff m (by decide : ((true,2) : Label) ≠ ((false,2) : Label))).mpr
  norm_num [field,hh]

example (hh : m.h = 0) : omegaAt m (true,4) = omegaAt m (false,0) := by
  apply (collision_iff m (by decide : ((true,4) : Label) ≠ ((false,0) : Label))).mpr
  norm_num [field,hh]

example (hh : m.h = m.J) : omegaAt m (true,1) = omegaAt m (false,2) := by
  apply (collision_iff m (by decide : ((true,1) : Label) ≠ ((false,2) : Label))).mpr
  refine ⟨by decide,?_⟩
  norm_num [field,hh]
  ring

-- This test constructs actual configurations, uses the actual jump and t = 0.
include hL in
example (hh : m.h = 0) (R : DensityMatrix (Cfg o)) :
    ∃ x y : Cfg o,
      frequency m (center o) x = frequency m (center o) y ∧
      (jumpXY (bath m hL o 1) (center o)).label x ≠
        (jumpXY (bath m hL o 1) (center o)).label y ∧
      block (label x) (label y) (RadiusOne.Y m hL 0 le_rfl R) =
        block (label x) (label y) R.val := by
  obtain ⟨x,hx⟩ := label_onto o hL (true,2)
  obtain ⟨y,hy⟩ := label_onto o hL (false,2)
  have hn : label x ≠ label y := by rw [hx,hy]; decide
  have he : frequency m (center o) x = frequency m (center o) y := by
    rw [frequency_label m hL,frequency_label m hL,hx,hy]
    norm_num [omegaAt,physical,field,hh]
  obtain ⟨_,hj,hd⟩ := collision_block m hL x y hn he (le_refl 0) R
  exact ⟨x,y,he,hj,by simpa using hd⟩

example (hb : m.β = 0) : c m (true,0) = c m (true,4) ∧
    omegaAt m (true,0) ≠ omegaAt m (true,4) := by
  refine ⟨by rw [c_zero m hb,c_zero m hb],?_⟩
  intro he
  exact ((collision_iff m (by decide : ((true,0) : Label) ≠ ((true,4) : Label))).mp he).1 rfl

example (k : Fin 5) : decay m t (true,k) (false,k) = exp (-t/2) :=
  decay_same_field m t (by simp) rfl

-- Witness and the 90 ordered pairs.
example : Separable (projector (witness o hL)) := witness_separable o hL

example (i : Label) : mass (component i (witness o hL).val) = 1/10 :=
  witness_weight o hL i

example (k : Fin 5) :
    ∑ s : Bool, contribution m hL (witness o hL) (witness o hL) t ht (s,k) (s,k) = 0 :=
  diag_cancel o hL m ht k

example : (∑ i : Label, ∑ j : Label, if i = j then (0 : ℝ) else 1) = 90 := by
  simpa only [offSum_ite,mul_one] using offSum_const 1

example : (∑ i, ∑ j, if i = j then 0 else meanRate m i j) / 90 = 1/2 := by
  rw [← offSum_ite,mean_rate_total]
  norm_num

example : 2 * quad (RadiusOne.Y m hL 0 le_rfl (projector (witness o hL)))
    (witness o hL).val = 9/5 := by
  rw [witness_eval,show decay m 0 = (fun _ _ => 1) by
    funext i j
    simp [decay],offSum_const]
  norm_num

example : 9/5 * exp (-t/2) ≤ sepDistance (bath m hL o 1) t ht :=
  sep_lower o hL m ht

include ht in
example : 9/5 * exp (-t/2) ≤ atState (bath m hL o 1) t
    (functional (projector (witness o hL))) := product_lower m hL o ht

-- The test vector can be entangled, including in the separable problem.
example (v w : UnitVec (Cfg o)) :
    2 * quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤
      8/5 * exp (-cStar m*t) + 1/5 * exp (-t/2) + (1-cStar m)/5 * exp (-t) :=
  quad_upper m hL ht v w

example : sepDistance (bath m hL o 1) t ht ≤
    8/5 * exp (-cStar m*t) + 1/5 * exp (-t/2) + (1-cStar m)/5 * exp (-t) :=
  (sep_le_all m hL o ht).trans (OneBounds.upper m hL ht o)

end
end Checks24
