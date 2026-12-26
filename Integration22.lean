import IsingGraphBalls_B22
set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.LayerBound
  IsingGraphBalls.RadiusOne Finset Filter Topology
open scoped Classical ComplexOrder Matrix
namespace Checks22
noncomputable section
local instance bd {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _
variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 3 ≤ L) (m : Model)

-- The two smallest periods and exact cardinalities with no embedding hypothesis.
example (a : Torus 3) :
    Fintype.card (Site a 1) = 1 ∧ Fintype.card (Boundary a 1) = 4 :=
  ⟨(geometry a (by decide)).1, rim_card a (by decide)⟩

example (a : Torus 4) (x : Torus 4) :
    Ball a 1 x ∧ ¬ Active a 1 x ↔ x ∈ near a := on_rim a (by decide) x

include hL in
example : Fintype.card (Cfg o) = 32 := by
  obtain ⟨ha,_,hb,_⟩ := geometry o hL
  change Fintype.card (State (Spin o) × State (Rim o)) = 32
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,ha,hb]
  decide

include hL in
example : (fun k : Fin 5 => Fintype.card {τ : State (Rim o) //
    Audit.fieldOnRim (center o) τ = (![-4,-2,0,2,4] : Fin 5 → ℝ) k}) = ![1,4,6,4,1] := by
  funext k
  rw [← fields]
  exact field_count o hL k

example : Fintype.card Label = 10 := ten

include hL in
example (s : Bool) : Fintype.card {x : Cfg o // label x = (s,2)} = 6 :=
  (label_count o hL (s,2)).trans rfl

include hL in
example (i : Label) : ∃ x : Cfg o, label x = i ∧ label (rev x) = opp i := by
  obtain ⟨x,h⟩ := label_onto o hL i
  exact ⟨x,h,by rw [label_rev,h]⟩

include hL in
example (v : Cfg o → ℂ) (hv : mass v = 1) :
    (∑ i, mass (component i v)) = 1 := (mass_blocks hL v).symm.trans hv

include hL in
example (M N : Sq o) (h : ∀ i j, block i j M = block i j N) : M = N :=
  block_ext hL h

-- A coincident zero frequency never identifies the two centre spins.
example (hh : m.h = 0) :
    omegaAt m (true,2) = omegaAt m (false,2) ∧ ((true,2) : Label) ≠ (false,2) := by
  constructor
  · norm_num [omegaAt,field,hh]
  · decide

example (i : Label) : cStar m ≤ c m i ∧ c m i ≤ 1 - cStar m :=
  ⟨c_lower m i,c_upper m i⟩

example : ∃ i : Label, c m i = cStar m ∧ c m (opp i) = 1-cStar m :=
  c_extremes m

variable {t : ℝ} (ht : 0 ≤ t)
include ht in
example : classicalMax m hL o 1 t =
    (1 - 1/(1+Real.exp (2*m.β*(4*m.J+|m.h|)))) * Real.exp (-t) :=
  classical_exact m hL o ht

example : ∃ x : Cfg o, ∀ s : ℝ, 0 ≤ s →
    (ising m hL o 1 (freeze x.2)).tv s x.1 = (1 - cStar m) * Real.exp (-s) :=
  extremal_input m hL o

include ht in
example (hb : m.β = 0) : classicalMax m hL o 1 t = Real.exp (-t)/2 := by
  rw [classical_exact m hL o ht,cStar_formula,hb]
  norm_num
  ring

variable (R : DensityMatrix (Cfg o))

-- Same frequency at the two zero-field labels, same decay as any
-- other pair of opposite-spin labels at a common boundary sum.
include ht in
example (s : Bool) (k : Fin 5) :
    block (s,k) (!s,k) (Y m hL t ht R) =
      Real.exp (-(t/2)) • block (s,k) (!s,k) R.val := by
  have hn : (s,k) ≠ (!s,k) := by cases s <;> simp
  rw [Y_off m hL ht R hn]
  have he : c m (s,k) + c m (!s,k) = 1 := c_pair m (s,k)
  rw [he,show -(1/2 : ℝ)*t = -(t/2) by ring]

include ht in
example (hb : m.β = 0) {i j : Label} (hne : i ≠ j) :
    block i j (Y m hL t ht R) =
      Real.exp (-(t/2)) • block i j R.val := by
  rw [Y_off m hL ht R hne,c_zero m hb,c_zero m hb,
    show -(((1/2:ℝ)+1/2)/2)*t = -(t/2) by ring]

example (hb : m.β = 0) (i : Label) :
    block i i (Ximatrix (bath m hL o 1) R).val =
      (1/2 : ℝ) • (block i i R.val + block (opp i) (opp i) R.val) := by
  rw [limit_same, c_zero m hb]

example (i : Label) :
    block i i (Tmatrix (bath m hL o 1) 0 le_rfl R).val = block i i R.val := by
  rw [block_same]
  simp

example (i : Label) :
    block i i (Ximatrix (bath m hL o 1) R).val +
    block (opp i) (opp i) (Ximatrix (bath m hL o 1) R).val =
      block i i R.val + block (opp i) (opp i) R.val := by
  simp only [limit_same,opp_opp,block_twice]
  rw [add_comm (block (opp i) (opp i) R.val),
    ← add_smul,add_comm (c m (opp i)),c_pair,one_smul]

include ht in
example (i : Label) :
    block i i (Y m hL t ht R) + block (opp i) (opp i) (Y m hL t ht R) = 0 := by
  simp only [Y_same,opp_opp,block_twice]
  rw [← smul_add]
  simp

include ht in
example (i : Label) :
    block i i (Tmatrix (bath m hL o 1) t ht R).val =
      block i i (Ximatrix (bath m hL o 1) R).val +
        Real.exp (-t) • (c m i • block i i R.val - c m (opp i) • block (opp i) (opp i) R.val) :=
  ((RadiusOne.radius_one m hL o ht R).2.2.2.2.2.2 i).2

example :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      spectralDistance (Tmatrix (bath m hL o 1) s.val s.property R)
        (Ximatrix (bath m hL o 1) R)) atTop (𝓝 0) :=
  (RadiusOne.radius_one m hL o (t := 0) le_rfl R).2.2.2.2.1

-- Coordinate versions for arbitrary complex pure inputs.
variable (v : Cfg o → ℂ) (hv : mass v = 1)

include ht in
example {i j : Label} (h : i ≠ j) (a : Fibre o i.2) (b : Fibre o j.2) :
    block i j (Y m hL t ht (pureInput v hv)) a b =
      (Real.exp (-((c m i + c m j)/2)*t) : ℂ) *
        (component i v a * star (component j v b)) := by
  rw [pure_off m hL ht v hv h, Matrix.smul_apply, Complex.real_smul]
  rfl

include ht in
example (i : Label) (a b : Fibre o i.2) :
    block i i (Y m hL t ht (pureInput v hv)) a b =
      (Real.exp (-t) : ℂ) *
        ((c m i : ℂ) * (component i v a * star (component i v b)) -
        (c m (opp i) : ℂ) * (component (opp i) v a * star (component (opp i) v b))) := by
  simp only [pure_same,Matrix.smul_apply,Complex.real_smul,Matrix.sub_apply]
  rfl

end
end Checks22
