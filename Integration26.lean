import IsingGraphBalls_B26

set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.LayerBound
  IsingGraphBalls.RadiusOne IsingGraphBalls.Sharpness Filter Topology Real
open scoped Classical ComplexOrder

namespace Checks26
noncomputable section
local instance bd {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

example : 1-2*cStar m = Real.tanh (m.β*(4*m.J + |m.h|)) := g_tanh m

example (b : Torus 3) :
    F m (by decide) b 1 0 le_rfl ⟨RadiusOne.center b⟩ < 9/5 :=
  F_strict m (by decide) b le_rfl 1 _

example (b : Torus 4) :
    F m (by decide) b 2 t ht (active_of_two b (by decide)) < 9/5 :=
  F_strict m (by decide) b ht 2 _

example (b : Torus 3) :
    IsEmpty (Boundary b 2) ∧ F m (by decide) b 2 t ht (active_of_two b (by decide)) < 9/5 :=
  ⟨full_boundary_empty b (by decide), F_strict m (by decide) b ht 2 _⟩

example (hV : Nonempty (Site o 1)) :
    9/5 * exp (-(g m*t)/2) - 2 * (p m * exp (-(p m*t))) ≤ F m hL o 1 t ht hV ∧
    F m hL o 1 t ht hV ≤ 8/5 + 1/5 * exp (-(g m*t)/2) - 9/5 * (p m * exp (-(p m*t))) :=
  F_one m ht hL o hV

example (r : ℕ) (hV : Nonempty (Site o r)) :
    F m hL o r t ht hV ≤ (17+exp (-2*a m))/10 := F_ceiling m hL o ht r hV

include ht in
example : ballDistance m hL o 0 0 le_rfl t = 2 * classicalMax m hL o 0 t := by
  have e := empty_bound m hL o ht 0 (empty_zero hL o) 0
  apply le_antisymm _ (lower_all m hL o ht 0)
  simpa only [zero_mul,mul_zero,add_zero] using e

example (x : Trial) (hr : 2 ≤ x.r) : x.excess ≤ 3/2 := by
  by_contra! h
  have := x.radius_one_of_large h
  omega

example (s : ℕ → Trial) (hr : ∀ᶠ n in atTop, 2 ≤ (s n).r) :
    ¬ Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) := by
  intro h
  obtain ⟨n,hn,hn'⟩ := (hr.and ((eq15 s).mp h).1).exists
  omega

example (s : ℕ → Trial) (ht' : Tendsto (fun n => (s n).t) atTop atTop) :
    Tendsto (fun n => Real.tanh (a (s n).m) * (s n).t) atTop (𝓝 0) ↔
    Tendsto (fun n => a (s n).m * (s n).t) atTop (𝓝 0) := by
  simp_rw [← g_tanh]
  exact gt_iff_at s ht'

example (b : ℕ → Model) (d : ℕ → ℕ) (hn : ∀ n, NeZero (d n))
    (hd : ∀ n, 3 ≤ d n) (z : ∀ n, Torus (d n)) (v : ℕ → ℕ)
    (hv : ∀ n, Nonempty (Site (z n) (v n))) :
    Tendsto (fun n => @F (d n) (hn n) (b n) (hd n) (z n) (v n)
      (step n) (step_pos n).le (hv n)) atTop (𝓝 (9/5)) ↔
    (∀ᶠ n in atTop, v n = 1) ∧ Tendsto (fun n => Real.tanh (a (b n)) * step n) atTop (𝓝 0) := by
  rw [eq15_explicit b d hn hd z v step (fun n => (step_pos n).le) hv]
  simp only [step_limit,true_and]

example (hb : m.β = 0) :
    Tendsto (fun n => (unitBall m (step n) (step_pos n).le).excess) atTop (𝓝 (9/5)) := by
  apply (eq15_a _).mpr
  refine ⟨Eventually.of_forall fun _ => rfl,step_limit,?_⟩
  simp only [unitBall,a,hb,zero_mul]
  exact tendsto_const_nhds

def modelAt (b : ℝ) (hb : 0 ≤ b) : Model := ⟨b,1,0,hb,by norm_num⟩

-- The scale a = 1/t fails, although beta tends to zero.
def critical (n : ℕ) : Trial :=
  unitBall (modelAt (1/(4*step n)) (by have := step_pos n; positivity)) (step n) (step_pos n).le

theorem critical_scale (n : ℕ) : a (critical n).m * (critical n).t = 1 := by
  have := step_pos n
  norm_num [critical,unitBall,modelAt,a]
  field_simp

example : ¬ Tendsto (fun n => (critical n).excess) atTop (𝓝 (9/5)) := by
  intro h
  have hs := ((eq15_a critical).mp h).2.2
  simp_rw [critical_scale] at hs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs)

def pos : Set Model := {b | 0 < b.β}

theorem pos_ne : pos.Nonempty := ⟨modelAt 1 zero_le_one, show (0 : ℝ) < 1 from zero_lt_one⟩

theorem pos_inf : floorA pos = 0 := by
  refine le_antisymm ?_ (floorA_nonneg pos_ne)
  by_contra! h
  let b := modelAt (floorA pos / 8) (by positivity)
  have hm : b ∈ pos := show 0 < floorA pos/8 by positivity
  have he := floorA_le hm
  norm_num [a,b,modelAt] at he
  linarith

example : IsLeast {C | Admissible pos C} (9/5) :=
  (family_sharp pos_ne).mpr pos_inf

example : optimal pos ∉ values pos := endpoint_not_attained pos_ne pos_inf

example : ∃ s : ℕ → Trial, (∀ n, 0 < (s n).m.β ∧ (s n).L = 3 ∧ (s n).r = 1 ∧
    (s n).t = step n ∧ a (s n).m < 1 / (step n)^2) ∧
    Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) :=
  sharp_sequence pos_ne pos_inf

example (C : ℝ) : Admissible pos C ↔ 9/5 ≤ C := by
  rw [← optimal_le_iff pos_ne,optimal_of_zero pos_ne pos_inf]

example (hb : 0 < m.β) : optimal {m} ≤ (17 + exp (-2*a m))/10 ∧
    (17 + exp (-2*a m))/10 < 9/5 := by
  have he : floorA {m} = a m := by simp [floorA]
  have ha : 0 < a m := by have := m.ferromagnetic; unfold a; positivity
  rw [← he]
  exact family_positive (Set.singleton_nonempty m) (he.symm ▸ ha)

example (C : ℝ) : Admissible Set.univ C ↔ Review.UniformCoefficient C := admissible_univ C

include ht in
example (S : Set Model) (hm : m ∈ S) (r : ℕ) :
    2 * classicalMax m hL o r t ≤ ballDistance m hL o r 0 le_rfl t ∧
    ballDistance m hL o r 0 le_rfl t ≤ 2 * classicalMax m hL o r t +
      optimal S * Fintype.card (Site o r) * exp (-cStar m*t) :=
  family_comparison ⟨m,hm⟩ hm hL o r ht

end
end Checks26
