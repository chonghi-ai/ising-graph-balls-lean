import IsingGraphBalls_B21
set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.LayerBound
  IsingGraphBalls.ProjectionFamily IsingGraphBalls.PropositionFive
  IsingGraphBalls.WeightedPinching IsingGraphBalls.LargeBalls IsingGraphBalls.Audit
  Finset Matrix Filter Topology
open scoped Classical ComplexOrder Matrix
noncomputable section
namespace Test21

-- A complex, non-diagonal resolution with a zero third projection.
def Q : Fin 3 → Square (Fin 2) :=
  ![!![1/2, Complex.I/2; -Complex.I/2, 1/2],
    !![1/2, -Complex.I/2; Complex.I/2, 1/2], 0]

theorem hQ : Resolution Q := by
  constructor
  · intro a
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q,Complex.star_def]
  · intro a b h
    apply Matrix.ext
    intro i j
    fin_cases a <;> fin_cases b <;> try exact (h rfl).elim
    all_goals
      fin_cases i <;> fin_cases j <;>
        norm_num [Q,Matrix.mul_apply,Fin.sum_univ_two] <;>
        ring_nf <;> norm_num [Complex.I_sq]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

def w : Fin 3 → ℝ := ![1,1,4]
theorem hw : Criterion w := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Criterion, w, Fin.sum_univ_succ, h]

example (R : Square (Fin 2)) (hp : R.PosSemidef) :
    traceNorm (pairing (R - ∑ a, Q a * R * Q a)) ≤ ∑ a, w a * (Q a * R).trace.re :=
  lemma_six Q hQ.hermitian hQ.orthogonal hQ.complete w
    (by intro i; fin_cases i <;> norm_num [w]) hw hp

example (R : Square (Fin 2)) (hp : R.PosSemidef) :
    (∑ i, |(residual_hermitian hQ hp).eigenvalues i|) ≤ ∑ a, w a * (Q a * R).trace.re :=
  weighted_projections hQ w (by intro i; fin_cases i <;> norm_num [w]) hw hp

-- No nonzero-fibre or positive-dimension assumptions.
example (P : Empty → Square Empty) : ∃ U : Square Empty, ∃ l : Empty → Empty,
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ a, rotate U (P a) = coord l a :=
  adapted_basis ⟨fun i => i.elim, fun i => i.elim, Subsingleton.elim _ _⟩

example {W : Type} [Fintype W] [DecidableEq W] (R : Square W) (hp : R.PosSemidef) :
    traceNorm (pairing (R - ∑ _ : Unit, (1 : Square W) * R * 1)) ≤
      ∑ _ : Unit, (0 : ℝ) * ((1 : Square W) * R).trace.re :=
  lemma_six (fun _ : Unit => (1 : Square W)) (fun _ => Matrix.isHermitian_one)
    (fun a b h => (h (Subsingleton.elim a b)).elim) (by simp)
    (fun _ => 0) (fun _ => le_rfl) (by simp) hp

-- On this input family the price of the zero block contributes exactly zero.
example (R : Square (Fin 2)) (hp : R.PosSemidef) :
    traceNorm (pairing (R - ∑ a, Q a * R * Q a)) ≤ R.trace.re := by
  have hu := lemma_six Q hQ.hermitian hQ.orthogonal hQ.complete w
    (by intro i; fin_cases i <;> norm_num [w]) hw hp
  refine hu.trans_eq ?_
  rw [← block_mass hQ R]
  refine sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [Q,w]

example (R : Square (Fin 2)) (hp : R.PosSemidef) (a : Fin 3) :
    0 ≤ (Q a * R).trace.re ∧ (Q a * R).trace.im = 0 :=
  (block_trace hQ hp a).2

local instance bd {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ) {t : ℝ}

-- The input is a density matrix on the actual ball, with no diagonality assumption.
example (R : DensityMatrix (BallConfig o r)) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      spectralDistance (Tmatrix (ballBath m hL o r 0 le_rfl) s.val s.property R)
        (Ximatrix (ballBath m hL o r 0 le_rfl) R)) atTop (𝓝 0) :=
  (proposition_five m hL o r).2.1 R

example (ht : 0 ≤ t) : spectralSup (bath m hL o 0) t ht = 0 :=
  (zero_radius m hL o ht).2

example (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ spectralSup (bath m hL o r) t ht ∧
    spectralSup (bath m hL o r) t ht ≤ 2 * classicalMax m hL o r t +
      Real.exp (-(1/(1+Real.exp (2*m.β*(4*m.J+|m.h|))))*t) *
        (9/5 * Fintype.card (Site o r)) := by
  obtain ⟨lo,hi,_⟩ := (proposition_five m hL o r).2.2.1 t ht
  exact ⟨lo,hi⟩

example (hr : 2 ≤ r) (ht : 0 ≤ t) :
    let D := spectralSup (bath m hL o r) t ht
    let d := 2 * classicalMax m hL o r t
    let a := Real.exp (-cStar m*t)
    let n := (Fintype.card (Site o r) : ℝ)
    D ≤ d + a * (13/10 * n) ∧ D ≤ d + a * (649/500 * n) ∧
    D ≤ d + a * (((innerSites o r).card : ℝ) +
      ∑ i ∈ outerSites o r, 2 * (BallLayers.q i : ℝ) / ((BallLayers.q i : ℝ)+1)) :=
  ((proposition_five m hL o r).2.2.1 t ht).2.2 hr

example (hr : 2 ≤ r) : |coefficient o r - 1| ≤ 1/(r:ℝ) := by
  obtain ⟨lo,hi⟩ := (proposition_five m hL o r).2.2.2 hr
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith only [hi]

example {ι : Type*} {l : Filter ι} (p : ι → ℕ) [∀ i, NeZero (p i)]
    (a : (i : ι) → Torus (p i)) (s : ι → ℕ) (hp : ∀ i, 3 ≤ p i)
    (hs : Tendsto s l atTop) :
    Asymptotics.IsBigOWith 1 l (fun i => coefficient (a i) (s i) - 1)
      (fun i => 1/(s i : ℝ)) := uniform_bigO_with p a s hp hs

-- Nonempty active sets, the best all-ball constant and a fixed witness.
example : sSup excessValues = 9/5 := excess_sup
example (C : ℝ) : C ∈ upperBounds excessValues ↔ 9/5 ≤ C :=
  (normalized_iff C).trans (Review.coefficient_iff C)
example : Review.UniformCoefficient (9/5) := least_coefficient.1
example : ¬ Review.UniformCoefficient (649/500) :=
  fun h => (by norm_num : ¬ (9/5 : ℝ) ≤ 649/500) (least_coefficient.2 h)

example (hβ : m.β = 0) (a : Torus 5) {C : ℝ} (hC : C < 9/5) :
    ∃ (s : ℝ) (hs : 0 ≤ s),
      C < F m (by decide) a 1 s hs ⟨⟨a, center_active a le_rfl⟩⟩ := by
  obtain ⟨s,h⟩ := ((F_witness_limit m (by decide) a le_rfl hβ).eventually
    (lt_mem_nhds hC)).exists
  exact ⟨s.val,s.property,h⟩

-- Radius two at each period transition and the large-radius branch.
example (a : Torus 3) (ht : 0 ≤ t) :
    F m (by decide) a 2 t ht (active_of_two a le_rfl) ≤ 1 :=
  F_two_small m (by decide) a (by decide) ht

example (a : Torus 4) (ht : 0 ≤ t) :
    F m (by decide) a 2 t ht (active_of_two a le_rfl) ≤ 1 ∧
    coefficient a 2 = 7/5 :=
  ⟨F_two_small m (by decide) a le_rfl ht, FourArms.unweighted_two a le_rfl⟩

example (h : 5 ≤ L) (ht : 0 ≤ t) :
    F m hL o 2 t ht (active_of_two o le_rfl) ≤ 649/500 ∧
    13/10 < coefficient o 2 := by
  refine ⟨(F_bounds m hL o 2 le_rfl ht).2, ?_⟩
  rw [FourArms.unweighted_two o (by omega)]
  norm_num

example (hr : 3 ≤ r) (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o (by omega)) ≤ 49/39 :=
  (F_min m hL o r (by omega) ht).trans
    (min_le_of_right_le (coefficient_large o hL hr))

example (hf : 2 * (L / 2) ≤ r) (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o (two_of_full hL o ((full_iff o r).mpr hf))) ≤ 1 := by
  have hr := two_of_full hL o ((full_iff o r).mpr hf)
  exact (F_min m hL o r hr ht).trans
    (min_le_of_right_le (coefficient_full o (by omega) hf).le)

example : (49/39 : ℝ) < 649/500 ∧ (649/500 : ℝ) < 13/10 ∧ (13/10 : ℝ) < 9/5 := by
  norm_num

end Test21
end
