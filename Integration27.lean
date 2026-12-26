import IsingGraphBalls_B27

set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.LayerBound
  IsingGraphBalls.RadiusOne IsingGraphBalls.Rayleigh IsingGraphBalls.OneBounds
  IsingGraphBalls.Sharpness IsingGraphBalls.FixedField Filter Topology Real
open scoped Classical ComplexOrder

namespace Checks27
noncomputable section
local instance bd {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (hL : 3 ≤ L) (o : Torus L)
variable (m : Model) (hb : 0 < m.β) {t : ℝ} (ht : 0 ≤ t)

example : 0 < delta m ∧ delta m ≤ 1 - cStar m := ⟨delta_pos m,delta_le_p m⟩

include hb in
example (hh : 0 < m.h) (i : Label) : c m i = cStar m ↔ i = (true,4) := by
  simp [minimum_iff m hb,hh.le,not_le.mpr hh,up]

include hb in
example (hh : m.h < 0) (i : Label) : c m i = cStar m ↔ i = (false,0) := by
  simp [minimum_iff m hb,hh.le,not_le.mpr hh,down]

include hb in
example (hh : m.h = 0) (i : Label) :
    c m i = cStar m ↔ i = (true,4) ∨ i = (false,0) := by
  simp [minimum_iff m hb,hh,up,down]

include hb in
example (hh : m.h ≠ 0) {i j : Label} (hn : i ≠ j) :
    cStar m < meanRate m i j :=
  (mean_ge m i j).lt_of_ne fun e => hh ((surviving_pair m hb hn).mp e.symm).1

include hb in
example : meanRate m (true,4) (false,0) = cStar m ↔ m.h = 0 := by
  simp [surviving_pair m hb (show (true,4) ≠ ((false,0) : Label) by decide),up,down]

-- Equal frequencies do not imply survival after scaling.
include hb in
example (hh : m.h = 0) : omegaAt m (true,2) = omegaAt m (false,2) ∧
    meanRate m (true,2) (false,2) ≠ cStar m := by
  constructor
  · norm_num [omegaAt,hh,field]
  · rw [ne_eq,surviving_pair m hb (by decide)]
    simp [up,down]

example (v : UnitVec (Cfg o)) (i : Label) : retained m v i i = 0 := by
  simp [retained]

include hb in
example (hh : m.h ≠ 0) (v : UnitVec (Cfg o)) (i j : Label) :
    retained m v i j = 0 := by
  simp [retained,slow_iff m hb,hh]

include hb in
example (hh : m.h = 0) (v : UnitVec (Cfg o)) :
    retained m v up down = dyad (component up v.val) (component down v.val) := by
  simp [retained,slow_iff m hb,hh]

example (v : UnitVec (Cfg o)) (i j : Label) (x : Fibre o i.2) (y : Fibre o j.2) :
    ‖exp (cStar m*t) • (block i j (Y m hL t ht (projector v)) x y) -
      retained m v i j x y‖ ≤ exp (-(delta m*t)) :=
  entry_error m hL v ht i j x y

include hb in
example (hh : m.h = 0) :
    TendstoUniformly (fun (s : Set.Ici (0 : ℝ)) (v : UnitVec (Cfg o)) =>
      exp (cStar m*s.val) * traceNorm (pairing (Y m hL s.val s.property (projector v))))
      (fun v => 2 * (√(mass (component (true,4) v.val)) *
                    √(mass (component (false,0) v.val)))) atTop := by
  have hu := trace_uniform m hL hb o
  simp only [FixedField.profile,ite_eq_left hh,sizeAt,up,down] at hu
  exact hu

include hb in
example (hh : m.h ≠ 0) :
    TendstoUniformly (fun (s : Set.Ici (0 : ℝ)) (v : UnitVec (Cfg o)) =>
      exp (cStar m*s.val) * traceNorm (pairing (Y m hL s.val s.property (projector v))))
      (fun _ => 0) atTop := by
  simpa only [FixedField.profile,ite_eq_right hh] using trace_uniform m hL hb o

example (v : UnitVec (Cfg o)) (hz : mass (component up v.val) = 0) :
    FixedField.profile m v = 0 := by simp [FixedField.profile,sizeAt,hz]

example (a : Torus 3) : mass (component up (balanced a (by decide)).val) = 1/2 ∧
    mass (component down (balanced a (by decide)).val) = 1/2 := by
  simp only [balanced,balanced_mass,onPair_at (Or.inl rfl : up = up ∨ up = down),
    onPair_at (Or.inr rfl : down = up ∨ down = down),and_self]

include hL in
example (hh : m.h = 0) :
    IsGreatest (Set.range (fun v : UnitVec (Cfg o) => FixedField.profile m v)) 1 := by
  simpa only [target,ite_eq_left hh] using profile_maximum o hL m

include hb in
example (hh : m.h = 0) :
    |exp (cStar m*t) * traceNorm (pairing (Y m hL t ht (projector (balanced o hL)))) - 1|
      ≤ 4 * exp (-(delta m*t)) := by
  simpa only [balanced_value,target,ite_eq_left hh,remExp] using
    trace_error m hL hb ht (balanced o hL)

include hb in
example (a : Torus 3) (hh : m.h = 0) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      F m (by decide) a 1 s.val s.property ⟨RadiusOne.center a⟩) atTop (𝓝 1) :=
  F_zero m (by decide) hb a hh _

include hb in
example (a : Torus 4) (hh : m.h ≠ 0) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      F m (by decide) a 1 s.val s.property ⟨RadiusOne.center a⟩) atTop (𝓝 0) :=
  F_nonzero m (by decide) hb a hh _

include hb in
example (hV : Nonempty (Site o 1)) :
    |F m hL o 1 0 le_rfl hV - target m| ≤ 6 := by
  simpa [remExp] using F_error m hL hb o le_rfl hV

include hb ht in
example :
    |exp (cStar m*t) * ballDistance m hL o 1 0 le_rfl t - target m| ≤ 4 * exp (-(delta m*t)) :=
  distance_error m hL hb o ht

include hb in
example (hV : Nonempty (Site o 1)) :
    |F m hL o 1 t ht hV - (if m.h = 0 then 1 else 0)| ≤ 6 * exp (-(delta m*t)) :=
  F_error m hL hb o ht hV

-- Actual periods, centres and times may all change.
include hb in
example (D : ℕ → ℕ) (nz : ∀ n, NeZero (D n)) (hd : ∀ n, 3 ≤ D n)
    (z : ∀ n, Torus (D n)) (hv : ∀ n, Nonempty (Site (z n) 1))
    (T : ℕ → ℝ) (hn : ∀ n, 0 ≤ T n) (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => @F (D n) (nz n) m (hd n) (z n) 1 (T n) (hn n) (hv n))
      atTop (𝓝 (if m.h = 0 then 1 else 0)) :=
  varying_balls m hb (fun n => ⟨m,D n,hd n,z n,1,T n,hn n,hv n⟩)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) hT

-- At beta zero Batch 26 forces the incompatible limit 9/5.
example (hz : m.β = 0) :
    ¬ Tendsto (fun n => (unitBall m (step n) (step_pos n).le).excess) atTop (𝓝 (target m)) := by
  intro he
  have hf : Tendsto (fun n => (unitBall m (step n) (step_pos n).le).excess)
      atTop (𝓝 (9/5)) := by
    apply (eq15_a _).mpr
    refine ⟨Eventually.of_forall fun _ => rfl,step_limit,?_⟩
    simp only [unitBall,a,hz,zero_mul]
    exact tendsto_const_nhds
  have e := tendsto_nhds_unique he hf
  unfold target at e
  split at e <;> norm_num at e

end
end Checks27
