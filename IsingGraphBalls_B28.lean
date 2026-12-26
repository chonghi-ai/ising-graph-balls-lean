import IsingGraphBalls_B27

/-!
# Batch 28. Joint acceptance of the two-dimensional results of v6

Rapid mixing on graph balls of the two-dimensional Ising torus.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

`joint_phase` combines Theorem 1 and Corollary 4. The centered-square
estimate in the fast phase and identification of the critical point by
the finite-set criterion are explicit inputs. The finite-ball comparisons
and Appendices A and B have no such inputs.

We use the full trace norm, no auxiliary system and nonnegative time.
The two-dimensional statements use L ≥ 3. No higher-dimensional claims
are made in this module.
-/

set_option autoImplicit false
namespace IsingGraphBalls.V6
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
  BallLayers LayerBound Rayleigh
open scoped Classical ComplexOrder Matrix
noncomputable section

local instance bd {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _


section

/-! ## Classical part. S and FC remain visible as mathematical inputs. -/

def fastRegion (m : Model) (βc : ℝ) : Prop := m.β < βc ∨ m.h ≠ 0

def squareInput (m : Model) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ SquareEstimate m a C

def equationOne (m : Model) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (o : Torus L) (r : ℕ) (τ : State (Boundary o r)) (t : ℝ), 0 ≤ t →
    Audit.dTV m hL o r τ t ≤ Fintype.card (Site o r) * exp (-c*t)

def delay (R : ℕ) := max (log (4/3)) ((log 2 / 448)*R / log ((R:ℝ)+2))

def classicalDelay (m : Model) : Prop :=
  ∀ (R : ℕ), 1 ≤ R → ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L), 2*R+5 ≤ L →
    ∀ o : Torus L, delay R ≤
      sInf {t : ℝ | 0 ≤ t ∧ Audit.dTV m hL o (R+1) (fun _ => false) t ≤ 1/4}

variable (m : Model) {βc : ℝ}

theorem square_from_positive_radii {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hs : ∀ n : ℕ, 1 ≤ n → magnetization m (square 0 n) topSpin 0 -
      magnetization m (square 0 n) bottomSpin 0 ≤ C * exp (-a*n)) : squareInput m :=
  ⟨a,max C 2,ha,lt_of_lt_of_le hC (le_max_left _ _),include_radius_zero hs⟩

theorem lemma_two {L : ℕ} (o z : Torus L) (r ℓ : ℕ) (_hℓ : 1 ≤ ℓ)
    (hl : 8*(ℓ+1) < L) :
    ∃ H : Finset Line, H.card ≤ 8 ∧
      ∀ y, Exterior Neighbors (Lift o z r ℓ) y → ∃ l ∈ H, l.On y :=
  Audit.geometry_v4 o r z hl

theorem equation_three (hs : squareInput m) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ SetEstimate m a C :=
  set_estimate_of_eq2 m hs

theorem lemma_three (hs : squareInput m) :
    ∃ C₂ a₂ M : ℝ, 0 < C₂ ∧ 0 < a₂ ∧ 0 < M ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 1 ≤ ℓ → 8*(ℓ+1) < L →
      let U := volume o z r ℓ
      ∀ y : Point, Rim U y → ∀ η ζ : Env, AgreeOff U y η ζ →
        (∀ x ∈ U, let D : ℝ := supNorm (x-y)
                  |plus m U η x - plus m U ζ x| ≤ C₂ * exp (-a₂*D / log (D+2))) ∧
        (∑ x ∈ U, |plus m U η x - plus m U ζ x|) ≤ M := by
  obtain ⟨b,c,M,hb,hc,hM,h⟩ := lemma3_of_eq2 m hs
  exact ⟨b,c,M,hb,hc,hM,fun L o z r ℓ _ hw => h L o z r ℓ (by omega)⟩

theorem equation_four {L : ℕ} [NeZero L] {o : Torus L} {r ℓ : ℕ} {M T ζ : ℝ}
    (hM : 0 < M) (hi : Influence m M) (hz : 0 < ζ) (ht : Relaxed m ℓ T ζ)
    (τ : Outside L) (hw : 8*(ℓ+1) < L) (χ : Torus L → Fin (colors ℓ))
    (a : Site o r) (x : State (Site o r)) :
    let w : 4*(ℓ+1) < L := by omega
    let s := 2*(ℓ:ℝ)+1
    averageCount m τ o r ℓ w T χ (setAt a true x) -
    averageCount m τ o r ℓ w T χ (setAt a false x) ≤
      1 - (s^2*(1-2*s^2*ζ)-4*s*(M+2*s^2*ζ))/(2*s+1)^2 := by
  dsimp only
  have h := Dynamics.equation_four hM hi hz ht τ (show 4*(ℓ+1) < L by omega) χ a x
  unfold Dynamics.delta area colors side at h
  push_cast at h
  exact h

/-- The argument following (4), retaining its multiplicative constant. -/
theorem censored_route (hs : squareInput m) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
      (o : Torus L) (r : ℕ) (τ : State (Boundary o r)) (t : ℝ), 0 ≤ t →
      Audit.dTV m hL o r τ t ≤ C * Fintype.card (Site o r) * exp (-c*t) := by
  obtain ⟨C,c,hC,hc,he⟩ := rapid_by_censoring m hs
  exact ⟨C,c,hC,hc,fun _ _ hL o r τ _ ht => he _ hL o r τ _ ht⟩

theorem classical_fast (hs : squareInput m) : equationOne m ∧ UniformPolylog m :=
  ⟨Audit.fast_v4 m hs,polylog_of_rapid (rapid_of_eq2 m hs)⟩

theorem classical_slow (fc : FiniteSetCriterion m.J βc)
    (hh : m.h = 0) (hb : βc ≤ m.β) :
    (∀ R : ℕ, 1/(8*(R:ℝ)+4) ≤ mag m R) ∧ classicalDelay m ∧ ¬ UniformPolylog m :=
  ⟨mag_lower m hh (phi_ge_one m fc hb),
    fun _ hR _ _ hL hw o => Audit.slow_v4 m hL o hh fc hb hR hw,
    not_uniform_polylog m hh fc hb⟩

theorem theorem_one (hs : fastRegion m βc → squareInput m)
    (fc : FiniteSetCriterion m.J βc) :
    (fastRegion m βc → equationOne m) ∧
    (m.h = 0 → βc ≤ m.β → classicalDelay m) ∧
    (UniformPolylog m ↔ fastRegion m βc) ∧ (Rapid m ↔ fastRegion m βc) := by
  have h := polylog_iff m fc hs
  exact ⟨fun hf => (classical_fast m (hs hf)).1,
    fun hh hb => (classical_slow m fc hh hb).2.1, h,
    fun hr => h.mp (polylog_of_rapid hr),fun hf => rapid_of_eq2 m (hs hf)⟩

end

section

/-! ## Equation (7). Compute the trace transpose on a matrix unit. -/

/-- The (i,j) entry of the trace transpose is tested against E_{ji}. -/
def traceTranspose {W : Type} [Fintype W] [DecidableEq W]
    (G : Mat W → Mat W) (R : Matrix W W ℂ) : Matrix W W ℂ :=
  Matrix.of fun i j => (R * Matrix.of (G (Matrix.single j i 1))).trace

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

theorem equation_seven (i : Site o r) (u v : BallConfig o r) :
    traceTranspose (spectralGain (bath m hL o r) i) (Matrix.single u v 1) =
      if u.1 i = v.1 i ∧ totalAt i u = totalAt i v then
        gBeta m.β (frequency m i u) • Matrix.single (turn i u) (turn i v) (1 : ℂ)
      else 0 := by
  apply Matrix.ext
  intro x y
  rw [traceTranspose,Matrix.of_apply,Matrix.trace_single_mul,one_smul,Matrix.of_apply]
  erw [balanced_gain (bath m hL o r) i (Matrix.single y x 1) v u]
  let j := jumpXY (bath m hL o r) i
  change (if j.label v = j.label u then j.rate v •
    Matrix.single y x (1:ℂ) (turn i v) (turn i u) else 0) = _
  have h : j.label u = j.label v ↔ u.1 i = v.1 i ∧ totalAt i u = totalAt i v :=
    BallLayers.label_iff m hL o r i u v
  by_cases he : j.label u = j.label v
  · rw [ite_eq_left he.symm,ite_eq_left (h.mp he),j.same v u he.symm,Matrix.smul_apply]
    change (j.rate u) • Matrix.single y x (1:ℂ) (turn i v) (turn i u) =
      j.rate u • Matrix.single (turn i u) (turn i v) (1:ℂ) x y
    rw [Matrix.single_apply,Matrix.single_apply]
    simp only [eq_comm, and_comm]
  · rw [ite_eq_right (Ne.symm he),ite_eq_right (mt h.mpr he),Matrix.zero_apply]

theorem gain_and_loss (i : Site o r) (u v : BallConfig o r) :
    traceTranspose (term (jumpXY (bath m hL o r) i)) (Matrix.single u v 1) =
      traceTranspose (spectralGain (bath m hL o r) i) (Matrix.single u v 1) -
        ((gBeta m.β (frequency m i u) + gBeta m.β (frequency m i v))/2) • Matrix.single u v (1:ℂ) := by
  apply Matrix.ext
  intro x y
  simp only [traceTranspose,Matrix.of_apply,Matrix.trace_single_mul,one_smul,
    Matrix.sub_apply,Matrix.smul_apply]
  erw [balanced_gain (bath m hL o r) i (Matrix.single y x 1) v u]
  change _ - ((gBeta m.β (frequency m i v) + gBeta m.β (frequency m i u))/2) •
    Matrix.single y x (1:ℂ) v u = _
  rw [add_comm (gBeta _ _),Matrix.single_apply,Matrix.single_apply]
  simp only [eq_comm, and_comm]

end

section

/-! ## Matrix distances, Proposition 5 and Corollary 4. -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
  (κ : ℝ) (hk : 0 ≤ κ) {t : ℝ}

/-- Both single-spin outcomes obey the same lower bound, including at beta zero. -/
theorem resampling_floor (i : Site o r) (x : State (Site o r)) (τ : State (Boundary o r)) :
    let p := (ising m hL o r (freeze τ)).p i x
    cStar m ≤ p ∧ cStar m ≤ 1-p := by
  have low := rate_floor m hL i (setAt i false x,τ)
  have high := rate_floor m hL i (setAt i true x,τ)
  rw [rate_matches m hL,at_same,Chain.p_at] at low high
  simpa only [Bool.false_eq_true,ite_false,ite_true,cStar] using And.intro low high

include hL in
theorem rate_interval (i : Site o r) (u : BallConfig o r) :
    cStar m ≤ gBeta m.β (frequency m i u) ∧
    gBeta m.β (frequency m i u) ≤ 1 - cStar m := by
  obtain ⟨x,τ⟩ := u
  have h := resampling_floor m hL o r i x τ
  dsimp only at h
  rw [rate_matches m hL]
  split <;> constructor <;> linarith only [h.1,h.2]

-- The zero-distance case also gives identity of both maps, on every input.
theorem distance_separates {W : Type} [Fintype W] [DecidableEq W] (R S : DensityMatrix W)
    (h : spectralDistance R S ≤ 0) : R = S := by
  let a := R.property.1.isHermitian.sub S.property.1.isHermitian
  have he : a.eigenvalues = 0 := by
    funext i
    have hw : |a.eigenvalues i| ≤ ∑ j, |a.eigenvalues j| :=
      Finset.single_le_sum (f := fun j => |a.eigenvalues j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    exact abs_nonpos_iff.mp (hw.trans h)
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact a.spectral_theorem.trans (by simp [he,Function.comp_def])

theorem no_activity (he : IsEmpty (Site o r)) (ht : 0 ≤ t)
    (R : DensityMatrix (BallConfig o r)) :
    Tmatrix (bath m hL o r) t ht R = R ∧ Ximatrix (bath m hL o r) R = R := by
  let p := bath m hL o r
  have match_at (s : ℝ) (hs : 0 ≤ s) : Tmatrix p s hs R = Ximatrix p R := by
    apply distance_separates
    have h := state_le_distance p hs (functional R)
    rw [spectral_error, matrix_supremum _ hs] at h
    exact h.trans_eq (PropositionFive.no_sites m hL o r he hs).2
  have h := (match_at 0 le_rfl).symm.trans (matrix_initial p R)
  exact ⟨(match_at t ht).trans h,h⟩

theorem matrix_distance (ht : 0 ≤ t) :
    ballDistance m hL o r κ hk t = Audit.spectralSup (ballBath m hL o r κ hk) t ht :=
  matrix_supremum _ ht

theorem limit_all (R : DensityMatrix (BallConfig o r)) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      spectralDistance (Tmatrix (ballBath m hL o r κ hk) s.val s.property R)
        (Ximatrix (ballBath m hL o r κ hk) R)) atTop (𝓝 0) := by
  let p := ballBath m hL o r κ hk
  refine ((trace_convergence p (functional R)).comp PropositionFive.time_cofinal).congr' ?_
  exact Eventually.of_forall fun s => spectral_error p s.property R

theorem equation_five (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ ballDistance m hL o r 0 le_rfl t ∧
    ballDistance m hL o r 0 le_rfl t ≤ 2 * classicalMax m hL o r t +
      exp (-cStar m*t) * (9/5 * Fintype.card (Site o r)) := by
  rw [matrix_distance m hL o r 0 le_rfl ht]
  exact PropositionFive.equation_five m hL o r ht

theorem proposition_five :
    IsLeast {C : ℝ | Sharpness.Admissible Set.univ C} (9/5) ∧
    (∀ R : DensityMatrix (BallConfig o r),
      Tendsto (fun s : Set.Ici (0 : ℝ) =>
        spectralDistance (Tmatrix (bath m hL o r) s.val s.property R)
          (Ximatrix (bath m hL o r) R)) atTop (𝓝 0)) ∧
    (∀ (t : ℝ), 0 ≤ t →
      let D := ballDistance m hL o r 0 le_rfl t
      let d := 2 * classicalMax m hL o r t
      let n := (Fintype.card (Site o r) : ℝ)
      let a := Real.exp (-cStar m*t)
      d ≤ D ∧ D ≤ d + a * (9/5 * n) ∧
      (2 ≤ r → D ≤ d + a * (13/10 * n) ∧ D ≤ d + a * (649/500 * n) ∧
        D ≤ d + a * (((univ.filter (fun i : Site o r => BallLayers.q i = 0)).card : ℝ) +
          ∑ i : Site o r with 0 < BallLayers.q i,
            2 * (BallLayers.q i : ℝ) / ((BallLayers.q i : ℝ) + 1)))) ∧
    (2 ≤ r → 1 ≤ LargeBalls.coefficient o r ∧
      LargeBalls.coefficient o r ≤ 1 + 1/(r:ℝ)) := by
  have he : {C : ℝ | Sharpness.Admissible Set.univ C} =
      {C | Review.UniformCoefficient C} := Set.ext fun C => Sharpness.admissible_univ C
  rw [he]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := PropositionFive.proposition_five m hL o r
  refine ⟨h₁,h₂,?_,h₄⟩
  intro t ht
  rw [matrix_distance m hL o r 0 le_rfl ht]
  exact h₃ t ht

/-- With positive dephasing all sites enter the dissipative error. -/
theorem positive_dephasing (hp : 0 < κ) (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ ballDistance m hL o r κ hp.le t ∧
    ballDistance m hL o r κ hp.le t ≤
      2 * classicalMax m hL o r t + 2 * ballSize o r * exp (-(2*κ)*t) := by
  exact ⟨factor_two m hL o r κ hp.le ht,
    (with_dephasing m hL o r κ hp ht).trans_eq (add_comm _ _)⟩

/-- Explicit convenient constants for the full-ball prefactor in Corollary 4. -/
def pref (κ : ℝ) : ℝ := if κ = 0 then 19/5 else 4

def linearRate (m : Model) (κ : ℝ) (hk : 0 ≤ κ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (o : Torus L) (r : ℕ) (t : ℝ), 0 ≤ t →
    ballDistance m hL o r κ hk t ≤ pref κ * ballSize o r * exp (-γ*t)

theorem quantum_linear (hsq : squareInput m) : linearRate m κ hk := by
  obtain ⟨c,hc,h⟩ := rapid_of_eq2 m hsq
  let γ := min (damp m κ) c
  refine ⟨γ,lt_min (damp_pos m κ hk) hc,?_⟩
  intro L _ hL o r t ht
  have hs : (Fintype.card (Site o r):ℝ) ≤ ballSize o r := by
    rw [← count_ball,Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he (a : ℝ) (ha : γ ≤ a) : exp (-a*t) ≤ exp (-γ*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) ht)
  have hd : classicalMax m hL o r t ≤ (ballSize o r:ℝ) * exp (-γ*t) := by
    apply sup'_le
    intro τ _
    exact (h L hL o r (freeze τ) t ht).trans
      (mul_le_mul hs (he c (min_le_right _ _)) (exp_pos _).le (Nat.cast_nonneg _))
  have hi := he _ (min_le_left _ _)
  by_cases hk0 : κ = 0
  · subst κ
    rw [pref,ite_eq_left rfl]
    have h₀ : exp (-cStar m*t) ≤ exp (-γ*t) := by simpa [damp,cStar] using hi
    have hh := mul_le_mul hs h₀ (exp_pos _).le (Nat.cast_nonneg _)
    linarith only [hd,hh,(equation_five m hL o r ht).2]
  · rw [pref,ite_eq_right hk0]
    rw [damp,ite_eq_right hk0] at hi
    have hh := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (ballSize o r))
    have hp := lt_of_le_of_ne hk (Ne.symm hk0)
    linarith only [hd,hh,(positive_dephasing m hL o r κ hp ht).2]

theorem quantum_fast (hs : squareInput m) : QuantumRapid m κ hk := by
  obtain ⟨γ,hγ,h⟩ := quantum_linear m κ hk hs
  refine ⟨pref κ,1,γ,by unfold pref; split <;> norm_num,zero_le_one,hγ,?_⟩
  intro L _ hL o r t ht
  rw [rpow_one]
  exact h L hL o r t ht

def quantumDelay (m : Model) (κ : ℝ) (hk : 0 ≤ κ) : Prop :=
  ∀ (R : ℕ), 1 ≤ R → ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L), 2*R+5 ≤ L →
    ∀ o : Torus L, delay R ≤ ballTime m hL o (R+1) κ hk

variable {βc : ℝ}

theorem quantum_slow (fc : FiniteSetCriterion m.J βc) (hh : m.h = 0) (hb : βc ≤ m.β) :
    quantumDelay m κ hk ∧ ¬ QuantumPolylog m κ hk ∧ ¬ QuantumRapid m κ hk :=
  ⟨fun _ hr _ _ hL hw o => ball_lower m hL o κ hk hh fc hb hr hw,
    no_polylog m κ hk hh fc hb,no_polynomial m κ hk hh fc hb⟩

theorem corollary_four (hs : fastRegion m βc → squareInput m)
    (fc : FiniteSetCriterion m.J βc) :
    (fastRegion m βc → linearRate m κ hk) ∧
    (m.h = 0 → βc ≤ m.β →
      quantumDelay m κ hk ∧ ¬ QuantumPolylog m κ hk ∧ ¬ QuantumRapid m κ hk) ∧
    (QuantumRapid m κ hk ↔ fastRegion m βc) ∧ (QuantumPolylog m κ hk ↔ fastRegion m βc) := by
  have hl : QuantumPolylog m κ hk → fastRegion m βc := by
    intro hu
    by_contra h
    obtain ⟨hb,hh⟩ := not_or.mp h
    exact (quantum_slow m κ hk fc (not_ne_iff.mp hh) (le_of_not_gt hb)).2.1 hu
  have hf : fastRegion m βc → QuantumRapid m κ hk := fun h => quantum_fast m κ hk (hs h)
  exact ⟨fun h => quantum_linear m κ hk (hs h),quantum_slow m κ hk fc,
    ⟨fun hu => hl (polynomial_to_log m κ hk hu),hf⟩,hl,
    fun h => polynomial_to_log m κ hk (hf h)⟩

/-- One set of parameters, one threshold, both dynamics. The inputs are explicit. -/
theorem joint_phase (hs : fastRegion m βc → squareInput m)
    (fc : FiniteSetCriterion m.J βc) :
    (UniformPolylog m ↔ fastRegion m βc) ∧
    (UniformPolylog m ↔ QuantumPolylog m κ hk) ∧
    (Rapid m ↔ QuantumRapid m κ hk) ∧
    (fastRegion m βc → equationOne m ∧ linearRate m κ hk) ∧
    (m.h = 0 → βc ≤ m.β → classicalDelay m ∧ quantumDelay m κ hk) := by
  obtain ⟨hf,hl,hu,hr⟩ := theorem_one m hs fc
  obtain ⟨qf,ql,qr,qu⟩ := corollary_four m κ hk hs fc
  exact ⟨hu,hu.trans qu.symm,hr.trans qr.symm,
    fun h => ⟨hf h,qf h⟩,fun hh hb => ⟨hl hh hb,(ql hh hb).1⟩⟩

/-- At inverse temperature zero the two direct bounds need neither input. -/
theorem beta_zero (hb : m.β = 0) :
    equationOne m ∧ linearRate m κ hk := by
  have h : squareInput m := ⟨1,1,one_pos,one_pos,zero_beta_square m hb⟩
  exact ⟨(classical_fast m h).1,quantum_linear m κ hk h⟩

end

section

/-! ## Equations (8) to (12), with the actual ball and arbitrary projection families. -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
  {t : ℝ}

open WeightedHistory in
theorem word_comparison (d : Site o r → State (Boundary o r) → ℝ)
    (hd : ∀ i τ, 1 ≤ d i τ) (ht : 0 ≤ t) (R : DensityMatrix (BallConfig o r))
    (hw : MatrixWordBound (bath m hL o r) d (functional R) t) :
    spectralDistance (Tmatrix (bath m hL o r) t ht R)
      (Tmatrix (bath m hL o r) t ht (pinchedMatrix (bath m hL o r) R)) ≤
      exp (-(1/(1+exp (2*m.β*(4*m.J+|m.h|))))*t) *
        ∑ i, ∑ x : BallConfig o r, d i x.2 * (R.val x x).re :=
  ball_eq8_to_eq9 m hL o r d hd ht R hw

include hL in
theorem equation_ten {s : ℕ} (hs : 2 ≤ s) (hp : s+1 < diam L) :
    let p : ℝ := (innerSites o (s+1)).card
    let k : ℝ := (outerSites o (s+1)).card
    LargeBalls.coefficient o (s+1) ≤ (p+4*k/3+2/3)/(p+k) ∧
    (p+4*k/3+2/3)/(p+k) = 1 + (k+2)/(3*(p+k)) ∧
    1 + (k+2)/(3*(p+k)) ≤ 49/39 ∧ (49:ℝ)/39 < 13/10 :=
  LargeBalls.equation_ten o hL hs hp

theorem lemma_six {A W : Type} [Fintype A] [Fintype W] [DecidableEq W]
    (P : A → Matrix W W ℂ) (hself : ∀ a, (P a).IsHermitian)
    (horth : ∀ a b, a ≠ b → P a * P b = 0) (hsum : ∑ a, P a = 1)
    (d : A → ℝ) (hd : ∀ a, 0 ≤ d a)
    (hc : ((Fintype.card A : ℝ) - 1) * (2 + ∑ a, d a) ≤ (∑ a, Real.sqrt (d a)) ^ 2)
    {R : Matrix W W ℂ} (hR : R.PosSemidef) :
    traceNorm (pairing (R - ∑ a, P a * R * P a)) ≤ ∑ a, d a * (P a * R).trace.re :=
  ProjectionFamily.lemma_six P hself horth hsum d hd hc hR

theorem two_small (hs : L ≤ 4) (ht : 0 ≤ t) :
    F m hL o 2 t ht (active_of_two o le_rfl) ≤ 1 :=
  PropositionFive.F_two_small m hL o hs ht

end

section

/-! ## Proposition 7, the sharpness criterion, and the two long-time limits. -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) {t : ℝ}

theorem proposition_seven (ht : 0 ≤ t) :
    let q := exp (-t/2)
    let p := 1 - cStar m
    let D := ballDistance m hL o 1 0 le_rfl t
    let S := sepDistance (bath m hL o 1) t ht
    (m.β = 0 → D = q * ((18 - 3*q)/(10 - 2*q)) ∧ S = 9/5 * q) ∧
    (9/5 * q ≤ D ∧ D ≤ 8/5 * exp (-cStar m*t) + 1/5 * q + p/5 * exp (-t)) :=
  OneExact.proposition_seven m hL o ht

theorem finite_strict (r : ℕ) (ht : 0 ≤ t) (hV : Nonempty (Site o r)) :
    F m hL o r t ht hV < 9/5 :=
  Sharpness.F_strict m hL o ht r hV

theorem equation_fifteen (s : ℕ → Sharpness.Trial) :
    (Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) ↔
      (∀ᶠ n in atTop, (s n).r = 1) ∧ Tendsto (fun n => (s n).t) atTop atTop ∧
        Tendsto (fun n => Sharpness.g (s n).m * (s n).t) atTop (𝓝 0)) ∧
    (Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) ↔
      (∀ᶠ n in atTop, (s n).r = 1) ∧ Tendsto (fun n => (s n).t) atTop atTop ∧
        Tendsto (fun n => Sharpness.a (s n).m * (s n).t) atTop (𝓝 0)) :=
  ⟨Sharpness.eq15 s,Sharpness.eq15_a s⟩

theorem family_criterion {S : Set Model} (hS : S.Nonempty) :
    (IsLeast {C | Sharpness.Admissible S C} (9/5) ↔ sInf (Sharpness.a '' S) = 0) ∧
    (0 < Sharpness.floorA S → Sharpness.optimal S ≤
      (17+exp (-2*Sharpness.floorA S))/10 ∧ (17+exp (-2*Sharpness.floorA S))/10 < 9/5) :=
  ⟨Sharpness.family_sharp hS,Sharpness.family_positive hS⟩

theorem fixed_positive (hb : 0 < m.β) :
    (m.h = 0 → Tendsto (fun t : Set.Ici (0 : ℝ) =>
      F m hL o 1 t.val t.property ⟨RadiusOne.center o⟩) atTop (𝓝 1)) ∧
    (m.h ≠ 0 → Tendsto (fun t : Set.Ici (0 : ℝ) =>
      F m hL o 1 t.val t.property ⟨RadiusOne.center o⟩) atTop (𝓝 0)) :=
  FixedField.fixed_positive m hL hb o ⟨RadiusOne.center o⟩

end

end
end IsingGraphBalls.V6
