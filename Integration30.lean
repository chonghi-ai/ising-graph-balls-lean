import IsingGraphBalls_B30

/-! Independent uses of the public definitions and theorems of Batch 30. -/
set_option autoImplicit false

namespace IsingGraphBalls.HighDim.Quantum.Tests
open Finset Real Gibbs Dynamics Davies
open scoped Classical ComplexOrder
noncomputable section
attribute [local instance high] rimDecEq

example (i : Tor 4 9) : (torNbr i).card = 8 := tor_degree (by decide) i
example (i : Tor 3 7) : i ∉ torNbr i := tor_no_loop (by decide) i

example (m : Model) (o : Tor 3 7) (i : Core o 1) (x : Full 3 7) :
    hamiltonian m x - hamiltonian m (Chain.flipAt i.val x) =
      frequency m i (readBall o 1 x) :=
  energy_drop m o 1 (by decide) i x

example (o : Tor 3 7) (i : Rim o 1) :
    supported o 1 (fullZ i.val) :=
  (support_Z o 1 i.val).2 i.property.1

theorem rim_excluded {L : ℕ} [NeZero L] (hl : 3 ≤ L)
    (m : Model) (o : Tor 3 L) (i : Rim o 1) (ω : ℝ) (h : ω ∈ bohr m i.val) :
    ¬ supported o 1 (fullXY m i.val ω (fun _ => 1)) :=
  fun hs => i.property.2 ((supported_modes m hl o 1 i.val (ω:=ω) h).1.mp hs)

example (m : Model) (o : Tor 3 7) (i : Rim o 1) (x : Full 3 7) :
    ¬ supported o 1 (fullXY m i.val (fullFreq m i.val x) (fun _ => 1)) :=
  fun hs => i.property.2
    ((pauli_support m o 1 i.val (fullFreq m i.val x) ⟨x,rfl⟩ 1 one_ne_zero).1.mp hs)

def hot : Model := ⟨0,1,0,le_rfl,zero_lt_one⟩

-- Equal rates must not collapse the two distinct modes.
theorem hot_modes {L : ℕ} [NeZero L] (hl : 3 ≤ L) (i : Tor 3 L) :
    (-12:ℝ) ∈ bohr hot i ∧ (12:ℝ) ∈ bohr hot i ∧
    gBeta hot.β (-12) = gBeta hot.β 12 := by
  rw [bohr_mem hot hl,bohr_mem hot hl]
  refine ⟨⟨fun _ => true,?_⟩,⟨Chain.flipAt i (fun _ => true),?_⟩,by norm_num [gBeta,hot]⟩
  · norm_num [fullFreq,hot,torSum,physical,tor_degree hl]
  · have hh : torSum (Chain.flipAt i (fun _ => true)) i = torSum (fun _ => true) i := by
      unfold torSum
      refine sum_congr rfl fun j hj => congrArg physical ?_
      exact flip_other (fun _ => true) (show j ≠ i from fun e => tor_no_loop hl i (e ▸ hj))
    rw [fullFreq,hh]
    norm_num [hot,torSum,physical,Chain.flipAt,tor_degree hl]

example (i : Tor 3 7) :
    (-12:ℝ) ∈ bohr hot i ∧ (12:ℝ) ∈ bohr hot i ∧
    gBeta hot.β (-12) = gBeta hot.β 12 :=
  hot_modes (by decide) i

-- Even at a coincident frequency, opposite center spins have no balanced gain.
example (m : Model) (o : Tor 3 7) (i : Core o 1) (x y : SpinsOn o 1)
    (h : x.1 i ≠ y.1 i) (O : Mat (SpinsOn o 1)) :
    jumpGain m i (Matrix.of O) x y = 0 := by
  rw [gain_eq m (by decide) (by decide) 0 le_rfl,balanced_gain]
  simp [gain,jumpXY,h]

example (m : Model) (o : Tor 3 7) (κ : ℝ) (hk : 0 ≤ κ) (O : Mat (SpinsOn o 1)) :
    Matrix.of (generator (bath m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o κ hk) O) =
      dissipator m κ (Matrix.of O) :=
  generator_eq m (by decide) (by decide) κ hk O

example (m : Model) (o : Tor 3 7) (ρ : DensityMatrix (SpinsOn o 1))
    (u : State (Core o 1)) (τ υ : State (Rim o 1)) (hne : υ ≠ τ) :
    (Ximatrix (bath m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o 1 zero_le_one) ρ).val
      (u,τ) (u,υ) = 0 := by
  rw [limit_entries]
  simp [hne]

example (m : Model) (o : Tor 3 7) (ρ : DensityMatrix (SpinsOn o 1))
    (u : State (Core o 1)) (τ υ : State (Rim o 1))
    (he : ∀ i : Core o 1, rimField i υ = rimField i τ) :
    (Ximatrix (bath m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o 0 le_rfl) ρ).val
      (u,τ) (u,υ) =
      ((frozenChain m (by decide) (by decide : 2*1+5 ≤ 7) o υ).π u : ℂ) *
        ∑ x, ρ.val (x,τ) (x,υ) := by
  rw [limit_entries]
  exact ite_eq_left ⟨rfl,he,Or.inl rfl⟩

example (m : Model) (o : Tor 3 7) (κ : ℝ) (hk : 0 ≤ κ) :
    2 * classicalMax m (by decide : 1 ≤ 3) (by decide : 2*1+5 ≤ 7) o 0 ≤
      quantumDistance m (by decide) (by decide : 2*1+5 ≤ 7) o κ hk 0 le_rfl :=
  (diagonal_comparison m (by decide) (by decide : 2*1+5 ≤ 7) o κ hk le_rfl).2

example (m : Model) (o : Tor 3 9) (τ : State (Rim o 2)) :
    Slow.mixTime (frozenChain m (by decide) (by decide : 2*2+5 ≤ 9) o τ) (1/4) ≤
      ballTime m (by decide) (by decide : 2*2+5 ≤ 9) o 1 zero_le_one :=
  fixed_boundary m (by decide) (by decide) o 1 zero_le_one τ

example (m : Model) (h : m.h = 0) (fc : FiniteSetCriterion 2 m.J m.β) (o : Tor 2 5) :
    log (4/3) ≤ ballTime m (by decide) (by decide : 2*0+5 ≤ 5) o 0 le_rfl :=
  (le_max_left _ _).trans
    (Quantum.explicit_lower (by decide : 2 ≤ 2) m h fc le_rfl (by decide : 2*0+5 ≤ 5) o 0 le_rfl)

example (m : Model) (h : m.h = 0) (fc : FiniteSetCriterion 3 m.J m.β)
    (o : Tor 3 7) (κ : ℝ) (hk : 0 ≤ κ) :
    max (log (4/3)) (log 2 / 960 / log 3) ≤
      ballTime m (by decide) (by decide : 2*1+5 ≤ 7) o κ hk := by
  have ha := Quantum.explicit_lower (by decide : 2 ≤ 3) m h fc le_rfl
    (by decide : 2*1+5 ≤ 7) o κ hk
  norm_num [HighDim.rate] at ha ⊢
  exact ha

example (m : Model) (h : m.h = 0) {βc : ℝ} (fc : FiniteSetCriterion 4 m.J βc)
    (hb : βc < m.β) (o : Tor 4 11) :
    HighDim.rate 4 * 3 / log 5 ≤
      ballTime m (by decide) (by decide : 2*3+5 ≤ 11) o 1 zero_le_one := by
  have ha := (le_max_right _ _).trans (Quantum.explicit_lower (by decide : 2 ≤ 4) m h fc hb.le
    (by decide : 2*3+5 ≤ 11) o 1 zero_le_one)
  norm_num at ha
  exact ha

example {d R : ℕ} (hd : 2 ≤ d) (m : Model) (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J m.β) (o : Tor d (2*R+5)) (κ : ℝ) (hk : 0 ≤ κ) :
    letI : NeZero (2*R+5) := ⟨by omega⟩
    HighDim.rate d * R / log ((R:ℝ)+2) ≤
      ballTime m (by omega) (R:=R) le_rfl o κ hk := by
  let : NeZero (2*R+5) := ⟨by omega⟩
  exact (le_max_right _ _).trans
    (Quantum.explicit_lower hd m h fc le_rfl le_rfl o κ hk)

example {d : ℕ} (hd : 2 ≤ d) (m : Model) (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J m.β) (κ : ℝ) (hk : 0 ≤ κ) :
    ¬ PolynomialBound d hd m κ hk :=
  Quantum.no_polynomial d hd m κ hk h fc le_rfl

end
end IsingGraphBalls.HighDim.Quantum.Tests
