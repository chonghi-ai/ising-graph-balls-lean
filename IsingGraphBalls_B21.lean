import IsingGraphBalls_B08
import IsingGraphBalls_B20

/-!
# Batch 21. Proposition 5 and Appendix A

Rapid mixing on graph balls of the two-dimensional Ising torus, v6.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* ProjectionFamily.lemma_six proves (11) ⇒ (12) for any finite resolution
  of the identity by complex orthogonal projections. The family is given
  in its original basis. weighted_projections also gives the spectral form.
* PropositionFive.proposition_five collects the trace-norm limit, (5),
  sharpness over all balls, the two improved constants for r ≥ 2, (6)
  and a uniform estimate of its coefficient. For the filter statement
  with varying period and centre see LargeBalls.uniform_bigO_with in B19.
* PropositionFive.excess_sup identifies the supremum of F on nonempty
  active sets. F_witness_limit uses the radius-one family from B08.
* F_min keeps the layer bound as well as the modified table estimate.
  F_two_small retains the independent period-four improvement of B20.

The distances use the full trace norm and the balanced bath (κ = 0).
No optimality for the restricted family r ≥ 2 is asserted.
-/

set_option autoImplicit false
namespace IsingGraphBalls.ProjectionFamily
open Finset Matrix
open scoped Classical Matrix ComplexOrder
noncomputable section

/-! ## Finite resolutions of the identity, without a preferred basis -/

abbrev Square (W : Type) := Matrix W W ℂ

variable {A W : Type} [Fintype A] [Fintype W] [DecidableEq W]

/-- A finite family of mutually orthogonal self-adjoint projections summing to one.
Idempotence follows from orthogonality and completeness. Zero members are allowed. -/
structure Resolution (P : A → Square W) : Prop where
  hermitian : ∀ a, (P a).IsHermitian
  orthogonal : ∀ a b, a ≠ b → P a * P b = 0
  complete : ∑ a, P a = 1

theorem Resolution.idempotent {P : A → Square W} (h : Resolution P) (a : A) :
    P a * P a = P a := by
  calc
    _ = P a * ∑ b, P b := by
      rw [Matrix.mul_sum, sum_eq_single a]
      · exact fun b _ he => h.orthogonal a b he.symm
      · simp
    _ = _ := by rw [h.complete, Matrix.mul_one]

def rotate (U X : Square W) := Uᴴ * X * U

theorem rotate_mul {U : Square W} (hU : U * Uᴴ = 1) (X Y : Square W) :
    rotate U (X * Y) = rotate U X * rotate U Y := by
  unfold rotate
  rw [Matrix.mul_assoc (Uᴴ * X) U, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
    hU, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq W] in
theorem rotate_sum (U : Square W) (X : A → Square W) :
    rotate U (∑ a, X a) = ∑ a, rotate U (X a) := by
  simp only [rotate, Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq W] in
theorem rotate_sub (U X Y : Square W) :
    rotate U (X-Y) = rotate U X - rotate U Y := by
  simp only [rotate, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq W] in
theorem rotate_smul (U X : Square W) (z : ℂ) :
    rotate U (z • X) = z • rotate U X := by
  simp only [rotate, Matrix.mul_smul, Matrix.smul_mul]

theorem rotate_trace {U : Square W} (hU : U * Uᴴ = 1) (X : Square W) :
    (rotate U X).trace = X.trace := by
  rw [rotate, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

omit [DecidableEq W] in
theorem rotate_hermitian (U : Square W) {X : Square W} (hX : X.IsHermitian) :
    (rotate U X).IsHermitian := by
  rw [IsHermitian, rotate, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

/-- An injective real tag on the projection indices. -/
def tag (a : A) : ℝ := ((Fintype.equivFin A a).val : ℝ)

theorem tag_injective : Function.Injective (tag (A := A)) := by
  intro i j h
  apply (Fintype.equivFin A).injective
  exact Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- Diagonalizing this one observable suffices for the whole family. -/
def tagged (P : A → Square W) : Square W := ∑ a, (tag a : ℂ) • P a

variable {P : A → Square W}

theorem tagged_hermitian (h : Resolution P) : (tagged P).IsHermitian := by
  rw [IsHermitian, tagged, conjTranspose_sum]
  apply sum_congr rfl
  intro a _
  rw [conjTranspose_smul, (h.hermitian a).eq, Complex.star_def, Complex.conj_ofReal]

theorem tagged_action (h : Resolution P) (a : A) :
    P a * tagged P = (tag a : ℂ) • P a := by
  rw [tagged, Matrix.mul_sum, sum_eq_single a]
  · rw [Matrix.mul_smul, h.idempotent]
  · intro b _ hb
    rw [Matrix.mul_smul, h.orthogonal a b hb.symm, smul_zero]
  · simp

/-- Coordinate projection onto the fibre of a. No nonempty-fibre condition. -/
def coord (l : W → A) (a : A) : Square W :=
  Matrix.diagonal (fun i => if l i = a then (1 : ℂ) else 0)

theorem tagged_diagonal (h : Resolution P) :
    ∃ (U : Square W) (e : W → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      rotate U (tagged P) = Matrix.diagonal (fun i => (e i : ℂ)) := by
  let H := tagged_hermitian h
  let U : Square W := H.eigenvectorUnitary
  have hu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := H.eigenvectorUnitary.property
  refine ⟨U,H.eigenvalues,hu.1,hu.2,?_⟩
  have he : tagged P = U * Matrix.diagonal (fun i => (H.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def, U] using H.spectral_theorem
  unfold rotate
  conv_lhs => rw [he]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu.1, Matrix.one_mul,
    Matrix.mul_assoc, hu.1, Matrix.mul_one]

/-- After rotation, a nonzero entry of the projection indexed by a can occur only
in a column whose eigenvalue is the tag of a. -/
theorem column_tag (h : Resolution P) {U : Square W} (hr : U * Uᴴ = 1)
    {e : W → ℝ} (hd : rotate U (tagged P) = Matrix.diagonal (fun i => (e i : ℂ)))
    {a : A} {x y : W} (hne : rotate U (P a) x y ≠ 0) :
    e y = tag a := by
  have hm := congrArg (rotate U) (tagged_action h a)
  rw [rotate_mul hr, hd, rotate_smul] at hm
  have hv := congrArg (fun B : Square W => B x y) hm
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm] at hv
  exact Complex.ofReal_injective (mul_right_cancel₀ hne hv)

/-- Simultaneous change of basis for the arbitrary input family. A repeated
eigenvalue is harmless. Its whole eigenspace receives the same label. -/
theorem adapted_basis (h : Resolution P) :
    ∃ (U : Square W) (l : W → A), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a, rotate U (P a) = coord l a := by
  obtain ⟨U,e,hl,hr,hd⟩ := tagged_diagonal h
  have sumrot : (∑ a, rotate U (P a)) = 1 := by
    rw [← rotate_sum, h.complete, rotate, Matrix.mul_one, hl]
  have entry (x y : W) : (∑ a, rotate U (P a) x y) = (1 : Square W) x y := by
    rw [← Matrix.sum_apply, sumrot]
  have exists_label (i : W) : ∃ a : A, e i = tag a := by
    by_contra! hn
    have hz (a : A) : rotate U (P a) i i = 0 := by
      by_contra hx
      exact hn a (column_tag h hr hd hx)
    have hi := entry i i
    simp [hz] at hi
  choose l he using exists_label
  have away (a : A) (x y : W) (ha : l y ≠ a) : rotate U (P a) x y = 0 := by
    by_contra hn
    exact ha (tag_injective ((he y).symm.trans (column_tag h hr hd hn)))
  refine ⟨U,l,hl,hr,?_⟩
  intro a
  ext x y
  by_cases ha : l y = a
  · have hxy := entry x y
    rw [sum_eq_single a (fun b _ hb => away b x y (ha.trans_ne hb.symm))
      (by simp)] at hxy
    rw [hxy]
    by_cases hxy : x = y <;> simp [coord, Matrix.one_apply, hxy, ha]
  · rw [away a x y ha]
    by_cases hxy : x = y <;> simp [coord, hxy, ha]

open Davies WeightedPinching

/-! ## Transport of both sides of the weighted inequality -/

def pinched (P : A → Square W) (R : Square W) := ∑ a, P a * R * P a

theorem residual_hermitian (h : Resolution P) {R : Square W} (hR : R.PosSemidef) :
    (R - pinched P R).IsHermitian := by
  apply hR.isHermitian.sub
  rw [IsHermitian, pinched, conjTranspose_sum]
  apply sum_congr rfl
  intro a _
  rw [conjTranspose_mul, conjTranspose_mul, (h.hermitian a).eq, hR.isHermitian.eq,
    Matrix.mul_assoc]

theorem coord_residual (l : W → A) (R : Square W) :
    R - pinched (coord l) R = WeightedPinching.discard l R := by
  apply Matrix.ext
  intro x y
  rw [Matrix.sub_apply, pinched, Matrix.sum_apply, sum_eq_single (l x)]
  · by_cases h : l x = l y
    · simp [coord, Matrix.mul_diagonal, Matrix.diagonal_mul, WeightedPinching.discard, h]
    · simp [coord, Matrix.mul_diagonal, Matrix.diagonal_mul, WeightedPinching.discard, h, Ne.symm h]
  · intro a _ ha
    simp [coord, Matrix.mul_diagonal, Matrix.diagonal_mul, ha.symm]
  · simp

theorem rotate_residual {U : Square W} (hr : U * Uᴴ = 1) {l : W → A}
    (ha : ∀ a, rotate U (P a) = coord l a) (R : Square W) :
    rotate U (R - pinched P R) = WeightedPinching.discard l (rotate U R) := by
  rw [← coord_residual]
  simp only [rotate_sub, pinched, rotate_sum, rotate_mul hr, ha]

/-- The real part on the right side of (12) loses no information. Each
block trace is the trace of a positive compression, even if P a and R
do not commute. -/
theorem block_trace (h : Resolution P) {R : Square W} (hR : R.PosSemidef) (a : A) :
    (P a * R).trace = (P a * R * P a).trace ∧
    0 ≤ (P a * R).trace.re ∧ (P a * R).trace.im = 0 := by
  have he : (P a * R * P a).trace = (P a * R).trace := by
    rw [Matrix.trace_mul_cycle, h.idempotent]
  have hp : (P a * R * P a).PosSemidef := by
    simpa only [(h.hermitian a).eq] using hR.conjTranspose_mul_mul_same (P a)
  have hn := hp.trace_nonneg
  rw [he] at hn
  exact ⟨he.symm, (Complex.nonneg_iff.mp hn).1, (Complex.nonneg_iff.mp hn).2.symm⟩

theorem block_mass (h : Resolution P) (R : Square W) :
    (∑ a, (P a * R).trace.re) = R.trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, h.complete, Matrix.one_mul]

theorem rotate_cost {U : Square W} (hr : U * Uᴴ = 1) {l : W → A}
    (ha : ∀ a, rotate U (P a) = coord l a) (d : A → ℝ) (R : Square W) :
    (∑ a, d a * (P a * R).trace.re) = ∑ i, d (l i) * (rotate U R i i).re := by
  calc
    _ = ∑ a, d a * (coord l a * rotate U R).trace.re := by
      refine sum_congr rfl fun a _ => ?_
      rw [← rotate_trace hr (P a * R), rotate_mul hr, ha]
    _ = _ := by
      simp only [coord, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
        Complex.re_sum, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (l i)]
      · simp
      · intro a _ ha'
        simp [ha'.symm]
      · simp

theorem pairing_rotate {U : Square W} (hr : U * Uᴴ = 1) (X : Square W) (O : Mat W) :
    pairing (rotate U X) (changeBasis U O) = pairing X O := by
  rw [pairing, changeBasis, Equiv.apply_symm_apply]
  change (rotate U X * rotate U (Matrix.of O)).trace.re = _
  rw [← rotate_mul hr, rotate_trace hr]
  rfl

/-- Equality of the two sets of attainable dual values gives norm invariance. -/
theorem norm_rotate {U : Square W} (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) (X : Square W) :
    traceNorm (pairing (rotate U X)) = traceNorm (pairing X) := by
  unfold traceNorm
  congr 1
  ext z
  constructor
  · rintro ⟨O,ho,rfl⟩
    refine ⟨changeBasis Uᴴ O, ho.change (by rw [conjTranspose_conjTranspose, hr]), ?_⟩
    rw [← pairing_rotate hr X (changeBasis Uᴴ O), change_back U hl]
  · rintro ⟨O,ho,rfl⟩
    exact ⟨changeBasis U O, ho.change hl, by rw [pairing_rotate hr]⟩

/-- Lemma 6 in v6, equations (11) and (12). The index count includes zero
projections. The positive matrix may have arbitrary trace. -/
theorem lemma_six (P : A → Square W)
    (hself : ∀ a, (P a).IsHermitian)
    (horth : ∀ a b, a ≠ b → P a * P b = 0) (hsum : ∑ a, P a = 1)
    (d : A → ℝ) (hd : ∀ a, 0 ≤ d a)
    (hc : ((Fintype.card A : ℝ) - 1) * (2 + ∑ a, d a) ≤ (∑ a, Real.sqrt (d a)) ^ 2)
    {R : Square W} (hR : R.PosSemidef) :
    traceNorm (pairing (R - ∑ a, P a * R * P a)) ≤ ∑ a, d a * (P a * R).trace.re := by
  obtain ⟨U,l,hl,hr,ha⟩ := adapted_basis (P := P) ⟨hself,horth,hsum⟩
  have hp : (rotate U R).PosSemidef := hR.conjTranspose_mul_mul_same U
  change traceNorm (pairing (R - pinched P R)) ≤ _
  rw [← norm_rotate hl hr, rotate_residual hr ha, rotate_cost hr ha,
    trace_spectrum _ (discard_hermitian l hp)]
  exact weighted_pinching l d hd hc hp

/-- Equivalent spectral form. All eigenvalues here are those of the
original Hermitian residual in the given coordinates. -/
theorem weighted_projections (h : Resolution P) (d : A → ℝ)
    (hd : ∀ a, 0 ≤ d a) (hc : Criterion d) {R : Square W} (hR : R.PosSemidef) :
    (∑ i, |(residual_hermitian h hR).eigenvalues i|) ≤ ∑ a, d a * (P a * R).trace.re := by
  rw [← trace_spectrum]
  exact lemma_six P h.hermitian h.orthogonal h.complete d hd hc hR

end
end IsingGraphBalls.ProjectionFamily

namespace IsingGraphBalls.PropositionFive
open Finset Real Gibbs Dynamics Davies Audit BallLayers LayerBound Filter Topology
open scoped Classical ComplexOrder
noncomputable section

local instance boundaryDec {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
variable {t : ℝ}

/-! ## The actual limiting density and the all-ball estimate -/

theorem time_cofinal : Tendsto (Subtype.val : Set.Ici (0 : ℝ) → ℝ) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (⟨max b 0, le_max_right b 0⟩ : Set.Ici (0 : ℝ))]
    with s hs
  exact le_trans (le_max_left b 0) hs

/-- Trace-norm convergence of each input density matrix. The time parameter
ranges over the closed positive half-line, including zero. -/
theorem limit_matrix (R : DensityMatrix (BallConfig o r)) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      spectralDistance (Tmatrix (bath m hL o r) s.val s.property R)
        (Ximatrix (bath m hL o r) R)) atTop (𝓝 0) := by
  refine ((trace_convergence (bath m hL o r) (functional R)).comp time_cofinal).congr' ?_
  exact Eventually.of_forall fun s => spectral_error (bath m hL o r) s.property R

/-- Boundary coherences survive precisely within equal frozen-field sectors.
The partial trace factor itself can of course vanish. -/
theorem limit_entries (R : DensityMatrix (BallConfig o r)) (u v : State (Site o r))
    (τ υ : State (Boundary o r)) :
    (Ximatrix (bath m hL o r) R).val (u,τ) (v,υ) =
      if v = u ∧ ∀ i : Site o r, fieldOnRim i υ = fieldOnRim i τ then
        (((bath m hL o r).q υ).π v : ℂ) * ∑ x, R.val (x,τ) (x,υ) else 0 := by
  have hs := sector_fields m hL o r (v,υ) (u,τ)
  rw [sector_iff] at hs
  rw [xi_entries]
  simp only [hs]

/-- Equation (5), written in the same order as the manuscript. -/
theorem equation_five (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ spectralSup (bath m hL o r) t ht ∧
    spectralSup (bath m hL o r) t ht ≤ 2 * classicalMax m hL o r t +
      Real.exp (-cStar m * t) * (9/5 * Fintype.card (Site o r)) := by
  obtain ⟨lo,hi⟩ := Review.comparison_nine_fifths m hL o r ht
  refine ⟨lo,?_⟩
  rw [add_comm, mul_comm (Real.exp _)]
  exact hi

/-- A ball with no active site contributes zero to both distances. In
particular, the normalization defining F is never needed at radius zero. -/
theorem no_sites (he : IsEmpty (Site o r)) (ht : 0 ≤ t) :
    classicalMax m hL o r t = 0 ∧ spectralSup (bath m hL o r) t ht = 0 := by
  have hn := Fintype.card_eq_zero_iff.mpr he
  have hz (τ : State (Boundary o r)) : (ising m hL o r (freeze τ)).distance t = 0 :=
    Chain.empty_distance _ hn ht
  have hd : classicalMax m hL o r t = 0 := by
    unfold classicalMax
    simp only [hz, Finset.sup'_const]
  obtain ⟨lo,hi⟩ := equation_five m hL o r ht
  rw [hd, hn] at hi
  rw [hd] at lo
  simp only [mul_zero, Nat.cast_zero, add_zero] at lo hi
  exact ⟨hd, le_antisymm hi lo⟩

theorem zero_radius (ht : 0 ≤ t) :
    classicalMax m hL o 0 t = 0 ∧ spectralSup (bath m hL o 0) t ht = 0 :=
  no_sites m hL o 0 (empty_zero hL o) ht

theorem F_all (ht : 0 ≤ t) (hV : Nonempty (Site o r)) :
    0 ≤ F m hL o r t ht hV ∧ F m hL o r t ht hV ≤ 9/5 :=
  ⟨F_nonneg m hL o r ht hV, (F_le_iff m hL o r ht hV).mpr (equation_five m hL o r ht).2⟩

/-- All admissible constants, including the left endpoint, with the
full parameter quantifiers of the all-ball comparison. -/
theorem admissible :
    {C : ℝ | Review.UniformCoefficient C} = Set.Ici (9/5) :=
  Set.ext fun C => Review.coefficient_iff C

theorem least_coefficient :
    IsLeast {C : ℝ | Review.UniformCoefficient C} (9/5) := by
  rw [admissible]
  exact isLeast_Ici

/-- Quantitative sharpness from the fixed radius-one test in B08.
Only this witness uses the convenient restriction L ≥ 5. -/
theorem F_witness (hw : 5 ≤ L) (hb : m.β = 0) (ht : 0 ≤ t) :
    let hV : Nonempty (Site o 1) := ⟨⟨o, center_active o le_rfl⟩⟩
    9/5 - Real.exp (-(1/2)*t) ≤ F m hL o 1 t ht hV ∧ F m hL o 1 t ht hV ≤ 9/5 := by
  refine ⟨?_, (F_all m hL o 1 ht _).2⟩
  obtain ⟨hc,hd,hq⟩ := Review.one_ball m hL o hw hb ht
  have he : cStar m = 1/2 := by rw [cStar_formula, hb]; norm_num
  rw [F, hc, Nat.cast_one, div_one, hd, he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub hq (le_refl (Real.exp (-t))))
    (Real.exp_pos _).le)
  rw [mul_sub, mul_left_comm _ (9/5 : ℝ), ← Real.exp_add, ← Real.exp_add,
    show 1/2*t + -(t/2) = 0 by ring, show 1/2*t + -t = -(1/2)*t by ring, Real.exp_zero,
    mul_one]

theorem F_witness_limit (hw : 5 ≤ L) (hb : m.β = 0) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      F m hL o 1 s.val s.property ⟨⟨o, center_active o le_rfl⟩⟩) atTop (𝓝 (9/5)) := by
  have h := (exp_decay (a := 1/2) (by norm_num)).comp time_cofinal
  have hl := (tendsto_const_nhds (x := (9/5 : ℝ))).sub h
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun s => (F_witness m hL o hw hb s.property).1)
    (fun s => (F_witness m hL o hw hb s.property).2)

/-- The normalized excess is defined only on nonempty active sets. -/
def excessValues : Set ℝ :=
  {x | ∃ (m : Model) (L : ℕ) (_nz : NeZero L) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
      (t : ℝ) (ht : 0 ≤ t) (hV : Nonempty (Site o r)), x = F m hL o r t ht hV}

/-- The normalized problem and the coefficient problem have exactly the
same feasible set, including when a ball with no active site is tested. -/
theorem normalized_iff (C : ℝ) :
    C ∈ upperBounds excessValues ↔ Review.UniformCoefficient C := by
  constructor
  · intro h m L nz hL o r t ht
    rcases isEmpty_or_nonempty (Site o r) with he | hn
    · obtain ⟨hc,hd⟩ := no_sites m hL o r he ht
      change spectralSup (bath m hL o r) t ht ≤ _
      rw [hd, hc, Fintype.card_eq_zero_iff.mpr he]
      simp
    · have hx : F m hL o r t ht hn ≤ C := h ⟨m,L,nz,hL,o,r,t,ht,hn,rfl⟩
      have hu := (F_le_iff m hL o r ht hn).mp hx
      rw [add_comm, mul_comm (Real.exp _)] at hu
      exact hu
  · rintro h _ ⟨m,L,nz,hL,o,r,t,ht,hn,rfl⟩
    apply (F_le_iff m hL o r ht hn).mpr
    rw [add_comm, mul_comm (Real.exp _)]
    exact h m L hL o r t ht

theorem excess_lub : IsLUB excessValues (9/5) := by
  refine ⟨(normalized_iff _).mpr least_coefficient.1, ?_⟩
  intro C hc
  exact least_coefficient.2 ((normalized_iff C).mp hc)

theorem excess_sup : sSup excessValues = 9/5 := excess_lub.sSup_eq

/-! ## Appendix A and both constants for the entire range r ≥ 2 -/

/-- At radius two the two inequalities use the original and modified price
tables, respectively. At larger radii (10) bounds both, including on a full
torus where the layer coefficient is one. -/
theorem F_bounds (hr : 2 ≤ r) (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) ≤ 13/10 ∧
    F m hL o r t ht (active_of_two o hr) ≤ 649/500 := by
  rcases eq_or_lt_of_le hr with he | hg
  · subst r
    exact FourArms.F_two m hL o ht
  · have h := LargeBalls.F_large m hL o r hg ht
    exact ⟨h.trans (by norm_num), h.trans (by norm_num)⟩

theorem comparison_bounds (hr : 2 ≤ r) (ht : 0 ≤ t) :
    let D := spectralSup (bath m hL o r) t ht
    let d := 2 * classicalMax m hL o r t
    let n := (Fintype.card (Site o r) : ℝ)
    D ≤ d + Real.exp (-cStar m*t) * (13/10 * n) ∧
    D ≤ d + Real.exp (-cStar m*t) * (649/500 * n) := by
  obtain ⟨h₀,h₁⟩ := F_bounds m hL o r hr ht
  exact ⟨(F_le_iff m hL o r ht _).mp h₀, (F_le_iff m hL o r ht _).mp h₁⟩

/-- Keep the sharper of (6) and the modified table estimate. In particular
the layer coefficient itself need not be at most 649/500 at radius two. -/
theorem F_min (hr : 2 ≤ r) (ht : 0 ≤ t) :
    F m hL o r t ht (active_of_two o hr) ≤ min (649/500) (LargeBalls.coefficient o r) :=
  le_min (F_bounds m hL o r hr ht).2 (F_le_layers m hL o r hr ht)

theorem comparison_min (hr : 2 ≤ r) (ht : 0 ≤ t) :
    spectralSup (bath m hL o r) t ht ≤ 2 * classicalMax m hL o r t +
      Real.exp (-cStar m*t) * (min (649/500) (LargeBalls.coefficient o r) *
        Fintype.card (Site o r)) :=
  (F_le_iff m hL o r ht _).mp (F_min m hL o r hr ht)

/-- The small-period improvements are retained independently of both tables. -/
theorem F_two_small (hs : L ≤ 4) (ht : 0 ≤ t) :
    F m hL o 2 t ht (active_of_two o le_rfl) ≤ 1 := by
  rcases (show L = 3 ∨ L = 4 by omega) with e | e
  · subst L
    exact FourArms.F_three m o ht
  · subst L
    exact FourArms.F_four_unit o m ht

/-- Proposition 5 and the explicit improvement at the end of Appendix A.
The universal best constant is a statement about the whole family.
The two smaller constants are upper bounds restricted to r ≥ 2.
The last pair bounds the coefficient of (6) uniformly in the period. -/
theorem proposition_five :
    IsLeast {C : ℝ | Review.UniformCoefficient C} (9/5) ∧
    (∀ R : DensityMatrix (BallConfig o r),
      Tendsto (fun s : Set.Ici (0 : ℝ) =>
        spectralDistance (Tmatrix (bath m hL o r) s.val s.property R)
          (Ximatrix (bath m hL o r) R)) atTop (𝓝 0)) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t),
      let D := spectralSup (bath m hL o r) t ht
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
  refine ⟨least_coefficient, limit_matrix m hL o r, ?_, LargeBalls.coefficient_uniform o hL⟩
  intro t ht
  obtain ⟨lo,hi⟩ := equation_five m hL o r ht
  refine ⟨lo, hi, fun hr => ?_⟩
  obtain ⟨h₀,h₁⟩ := comparison_bounds m hL o r hr ht
  exact ⟨h₀,h₁,equation_six m hL o r hr ht⟩

end
end IsingGraphBalls.PropositionFive
