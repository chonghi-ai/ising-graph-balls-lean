import IsingGraphBalls_B22

/-!
# Batch 23. Pure states, separability and the Rayleigh reduction

Rapid mixing on graph balls of the two-dimensional Ising torus, v6, Appendix B.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* pure_decomposition, states_hull and sep_mixed identify the two convex hulls.
  separable_ensemble supplies finite decompositions into product projectors.
  The product cut in the radius-one application is centre versus entire rim.
* score_convex and ensemble_bound apply to the full trace norm. all_to_pure
  and sep_to_product are equalities of suprema for the original channel.
* positive_correction uses both block equations of Batch 22. Y_inertia,
  Y_norm and pure_rayleigh apply for all L ≥ 3 and t ≥ 0, with κ = 0
  and no further restriction on the inverse temperature.
* all_rayleigh_iff and sep_rayleigh_iff leave the test vector unrestricted.
  ball_rayleigh and sep_rayleigh give exact suprema for both distances.
-/

set_option autoImplicit false
namespace IsingGraphBalls.Rayleigh
open Finset Matrix Real Gibbs Dynamics Davies RadiusOne
open scoped Classical ComplexOrder ComplexConjugate Matrix
noncomputable section


local instance boundaryDec {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

section

/-! ## Unit vectors and finite spectral decompositions -/

abbrev CMatrix (W : Type) := Matrix W W ℂ
abbrev UnitVec (W : Type) [Fintype W] := {v : W → ℂ // mass v = 1}

variable {W : Type} [Fintype W]

def projector (v : UnitVec W) : DensityMatrix W := pureInput v.val v.property

theorem projector_val (v : UnitVec W) : (projector v).val = dyad v.val v.val := rfl

theorem unit_nonempty [Nonempty W] : Nonempty (UnitVec W) :=
  ⟨⟨basisVec (Classical.arbitrary W),mass_basis _⟩⟩

def quad (H : CMatrix W) (v : W → ℂ) : ℝ := (star v ⬝ᵥ (H *ᵥ v)).re

variable [DecidableEq W] {H : CMatrix W} (h : H.IsHermitian)

def frame (h : H.IsHermitian) : CMatrix W := h.eigenvectorUnitary

theorem frame_unitary : (frame h)ᴴ * frame h = 1 ∧ frame h * (frame h)ᴴ = 1 :=
  unitary_sides h.eigenvectorUnitary

theorem factorization :
    H = frame h * weightedDiag h.eigenvalues * (frame h)ᴴ := by
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal,Function.comp_def,weightedDiag,frame] using h.spectral_theorem

theorem trace_real : H.trace.re = ∑ i, h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues,Complex.re_sum]
  simp

def column (i : W) : UnitVec W :=
  ⟨frame h *ᵥ basisVec i, (mass_unitary _ (frame_unitary h).1 _).trans (mass_basis i)⟩

theorem column_val (i j : W) : (column h i).val j = frame h j i := by
  change (frame h *ᵥ basisVec i) j = _
  simp [mulVec,dotProduct,basisVec]

theorem expand :
    H = ∑ i, h.eigenvalues i • (projector (column h i)).val := by
  refine (factorization h).trans ?_
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply,weightedDiag,Matrix.sum_apply,Matrix.smul_apply,projector_val,
    dyad_apply,column_val,Complex.real_smul,Matrix.conjTranspose_apply,Complex.star_def]
  apply sum_congr rfl
  intro j _
  simp [Matrix.diagonal_apply]
  ring

/-- Every positive trace-one input is a finite mixture of unit-vector
projectors, with nonnegative weights summing to one. Zero weights are harmless. -/
theorem pure_decomposition (R : DensityMatrix W) :
    ∃ (p : W → ℝ) (v : W → UnitVec W), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      R.val = ∑ i, p i • (projector (v i)).val := by
  let h := R.property.1.isHermitian
  exact ⟨h.eigenvalues, column h, R.property.1.eigenvalues_nonneg, by
    rw [← trace_real h,R.property.2,Complex.one_re], expand h⟩

end

section

/-! ## Maximum of the Rayleigh quotient -/

variable {W : Type} [Fintype W] [DecidableEq W]
variable {H : CMatrix W} (h : H.IsHermitian)

theorem rotated : (frame h)ᴴ * H * frame h = weightedDiag h.eigenvalues := by
  conv_lhs => lhs; rhs; rw [factorization h]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(frame_unitary h).1,Matrix.one_mul,
    Matrix.mul_assoc,(frame_unitary h).1,Matrix.mul_one]

theorem quad_frame (v : W → ℂ) :
    quad H (frame h *ᵥ v) = ∑ i, h.eigenvalues i * Complex.normSq (v i) := by
  rw [quad,star_mulVec,← Matrix.dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    rotated h]
  unfold dotProduct
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [weightedDiag,mulVec_diagonal,Pi.star_apply, Complex.star_def,
    mul_comm (conj _),mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem quad_column (i : W) : quad H (column h i).val = h.eigenvalues i := by
  change quad H (frame h *ᵥ basisVec i) = _
  rw [quad_frame h, sum_eq_single i]
  · simp [basisVec]
  · intro j _ hn
    simp [basisVec,hn]
  · simp

variable [Nonempty W]

def largest (h : H.IsHermitian) : ℝ := univ.sup' univ_nonempty h.eigenvalues

theorem eigen_le (i : W) : h.eigenvalues i ≤ largest h :=
  le_sup' _ (mem_univ i)

theorem largest_mem : ∃ i, largest h = h.eigenvalues i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty h.eigenvalues
  exact ⟨i,hi⟩

theorem quad_le (v : UnitVec W) : quad H v.val ≤ largest h := by
  let z := (frame h)ᴴ *ᵥ v.val
  have hm : mass z = 1 :=
    (mass_unitary (frame h)ᴴ (by rw [conjTranspose_conjTranspose,(frame_unitary h).2])
      v.val).trans v.property
  have he : frame h *ᵥ z = v.val := by
    rw [show z = (frame h)ᴴ *ᵥ v.val from rfl,mulVec_mulVec,(frame_unitary h).2,one_mulVec]
  rw [← he,quad_frame]
  calc
    _ ≤ ∑ i, largest h * Complex.normSq (z i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (eigen_le h i) (Complex.normSq_nonneg _)
    _ = largest h := by unfold mass at hm; rw [← Finset.mul_sum, hm,mul_one]

theorem max_rayleigh :
    IsGreatest (Set.range (fun v : UnitVec W => quad H v.val)) (largest h) := by
  obtain ⟨i,hi⟩ := largest_mem h
  refine ⟨⟨column h i,(quad_column h i).trans hi.symm⟩,?_⟩
  rintro _ ⟨v,rfl⟩
  exact quad_le h v

end

section

/-! ## At most one positive eigenvalue counted with multiplicity -/

variable {W : Type} [Fintype W] [DecidableEq W]
variable {H : CMatrix W} (h : H.IsHermitian)

theorem dot_basis (d : W → ℂ) (i : W) : d ⬝ᵥ basisVec i = d i := by
  simp [dotProduct,basisVec]

/-- If a diagonal form is nonpositive on the kernel of a linear functional,
at most one diagonal entry can be positive. -/
theorem diagonal_inertia (e : W → ℝ) (d : W → ℂ)
    (hn : ∀ z : W → ℂ, d ⬝ᵥ z = 0 → ∑ i, e i * Complex.normSq (z i) ≤ 0) :
    (univ.filter (fun i => 0 < e i)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  by_contra hij
  have di : d i ≠ 0 := by
    intro he
    have h := hn (basisVec i) (by rw [dot_basis,he])
    rw [sum_eq_single i] at h
    · simp [basisVec] at h
      exact hi'.not_ge h
    · intro k _ hk
      simp [basisVec,hk]
    · simp
  let z : W → ℂ := d j • basisVec i - d i • basisVec j
  have hz : d ⬝ᵥ z = 0 := by
    simp only [z,dotProduct_sub,dotProduct_smul,dot_basis,smul_eq_mul]
    ring
  have zj : z j ≠ 0 := by simp [z,basisVec,Ne.symm hij,di]
  apply (hn z hz).not_gt
  apply Finset.sum_pos' _ ⟨j,mem_univ j,mul_pos hj' (Complex.normSq_pos.mpr zj)⟩
  intro k _
  by_cases hk : k = i
  · subst k
    exact mul_nonneg hi'.le (Complex.normSq_nonneg _)
  by_cases hl : k = j
  · subst k
    exact mul_nonneg hj'.le (Complex.normSq_nonneg _)
  simp [z,basisVec,hk,hl]

theorem orthogonal_inertia (u : W → ℂ)
    (hn : ∀ w : W → ℂ, star u ⬝ᵥ w = 0 → quad H w ≤ 0) :
    (univ.filter (fun i => 0 < h.eigenvalues i)).card ≤ 1 := by
  apply diagonal_inertia _ (star u ᵥ* frame h)
  intro z hz
  rw [← quad_frame h]
  exact hn _ (by rw [Matrix.dotProduct_mulVec,hz])

omit [DecidableEq W] in
theorem orthogonal_nonpos {u : W → ℂ} (hd : (dyad u u - H).PosSemidef)
    (w : W → ℂ) (hw : star u ⬝ᵥ w = 0) : quad H w ≤ 0 := by
  have h₀ := (Complex.nonneg_iff.mp (hd.dotProduct_mulVec_nonneg w)).1
  simp only [dyad,sub_mulVec,vecMulVec_mulVec,hw, MulOpposite.op_zero,zero_smul,
    zero_sub,dotProduct_neg,Complex.neg_re,neg_nonneg] at h₀
  exact h₀

theorem rank_one_inertia {u : W → ℂ} (hd : (dyad u u - H).PosSemidef) :
    (univ.filter (fun i => 0 < h.eigenvalues i)).card ≤ 1 :=
  orthogonal_inertia h u (orthogonal_nonpos hd)

end

section

/-! ## Traceless Hermitian matrices, including the zero case -/
variable {W : Type} [Fintype W] [DecidableEq W]
variable {H : CMatrix W} (h : H.IsHermitian)

variable [Nonempty W]

theorem largest_nonneg (h₀ : H.trace = 0) : 0 ≤ largest h := by
  by_contra! hh
  have hs : ∑ i, h.eigenvalues i < 0 :=
    Finset.sum_neg (fun i _ => (eigen_le h i).trans_lt hh) univ_nonempty
  rw [← trace_real h,h₀,Complex.zero_re] at hs
  exact lt_irrefl _ hs

theorem abs_sum_twice (h₀ : H.trace = 0)
    (hc : (univ.filter (fun i => 0 < h.eigenvalues i)).card ≤ 1) :
    ∑ i, |h.eigenvalues i| = 2 * largest h := by
  obtain ⟨i,hi⟩ := largest_mem h
  have hip : 0 ≤ h.eigenvalues i := hi ▸ largest_nonneg h h₀
  have hn (j : W) (hj : j ≠ i) : h.eigenvalues j ≤ 0 := by
    by_contra! hp
    have hi' : 0 < h.eigenvalues i := (hp.trans_le (eigen_le h j)).trans_eq hi
    exact hj (card_le_one.mp hc j (mem_filter.mpr ⟨mem_univ j,hp⟩)
      i (mem_filter.mpr ⟨mem_univ i,hi'⟩))
  have he : (∑ j, (|h.eigenvalues j| + h.eigenvalues j)) = 2 * largest h := by
    rw [sum_eq_single i]
    · rw [abs_of_nonneg hip,hi,two_mul]
    · intro j _ hj
      rw [abs_of_nonpos (hn j hj),neg_add_cancel]
    · simp
  rwa [sum_add_distrib,← trace_real h,h₀,Complex.zero_re,add_zero] at he

theorem trace_norm_twice {u : W → ℂ} (h₀ : H.trace = 0)
    (hd : (dyad u u - H).PosSemidef) :
    traceNorm (pairing H) = 2 * largest h := by
  rw [trace_spectrum H h]
  exact abs_sum_twice h h₀ (rank_one_inertia h hd)

end

section

/-! ## Density matrices and their real convex hull -/

variable {W : Type} [Fintype W]

def states (W : Type) [Fintype W] : Set (CMatrix W) :=
  {M | M.PosSemidef ∧ M.trace = 1}

def pureSet (W : Type) [Fintype W] : Set (CMatrix W) :=
  Set.range (fun v : UnitVec W => (projector v).val)

theorem states_convex : Convex ℝ (states W) := by
  intro M hM N hN a b ha hb hab
  refine ⟨(hM.1.smul ha).add (hN.1.smul hb),?_⟩
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hM.2,hN.2,← add_smul,hab,one_smul]

theorem pure_states : pureSet W ⊆ states W := by
  rintro _ ⟨v,rfl⟩
  exact (projector v).property

theorem states_hull : states W = convexHull ℝ (pureSet W) := by
  refine Set.Subset.antisymm ?_ (convexHull_min pure_states states_convex)
  intro M hM
  obtain ⟨p,v,hp,hs,he⟩ := pure_decomposition (⟨M,hM⟩ : DensityMatrix W)
  change M = _ at he
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hp i) hs
    (fun i _ => subset_convexHull ℝ _ (show (projector (v i)).val ∈ pureSet W from
      ⟨v i,rfl⟩))

/-- Jensen's inequality for a finite ensemble, with no strict positivity
or full-rank hypothesis. -/
theorem finite_jensen {f : CMatrix W → ℝ} (hf : ConvexOn ℝ (states W) f)
    {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (R : I → DensityMatrix W) :
    f (∑ i, p i • (R i).val) ≤ ∑ i, p i * f (R i).val :=
  hf.map_sum_le (fun i _ => hp i) hs (fun i _ => (R i).property)

end

section

/-! ## The bipartition and its product states -/
variable {A B : Type} [Fintype A] [Fintype B]

/-- The second factor may be a vector on the entire frozen boundary. -/
def tensorVec (a : UnitVec A) (b : UnitVec B) : UnitVec (A × B) :=
  ⟨fun x => a.val x.1 * b.val x.2, by
    have hb := b.property
    unfold mass at hb ⊢
    rw [Fintype.sum_prod_type]
    simp only [map_mul,← Finset.mul_sum,hb,mul_one]
    exact a.property⟩

theorem tensor_projector (a : UnitVec A) (b : UnitVec B) :
    (projector (tensorVec a b)).val = kronecker (projector a).val (projector b).val := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  change (a.val i * b.val j) * conj (a.val k * b.val l) =
    (a.val i * conj (a.val k)) * (b.val j * conj (b.val l))
  rw [map_mul]
  ring

abbrev PairVec (A B : Type) [Fintype A] [Fintype B] := UnitVec A × UnitVec B

def productInput (z : PairVec A B) : DensityMatrix (A × B) :=
  projector (tensorVec z.1 z.2)

def productSet (A B : Type) [Fintype A] [Fintype B] : Set (CMatrix (A × B)) :=
  Set.range (fun z : PairVec A B => (productInput z).val)

def mixedProducts (A B : Type) [Fintype A] [Fintype B] : Set (CMatrix (A × B)) :=
  Set.range (fun z : DensityMatrix A × DensityMatrix B => kronecker z.1.val z.2.val)

def sepSet (A B : Type) [Fintype A] [Fintype B] : Set (CMatrix (A × B)) :=
  convexHull ℝ (productSet A B)

def Separable (R : DensityMatrix (A × B)) : Prop := R.val ∈ sepSet A B

theorem product_subset : productSet A B ⊆ states (A × B) := by
  rintro _ ⟨z,rfl⟩
  exact (productInput z).property

theorem sep_subset : sepSet A B ⊆ states (A × B) :=
  convexHull_min product_subset states_convex

theorem sep_convex : Convex ℝ (sepSet A B) := convex_convexHull _ _

theorem product_separable (z : PairVec A B) : Separable (productInput z) :=
  subset_convexHull ℝ (productSet A B) ⟨z,rfl⟩

end

section

variable {A B : Type} [Fintype A] [Fintype B]

/-- The product of two spectral ensembles is a finite ensemble of
normalized product vectors. No factorization is imposed inside B. -/
theorem tensor_mixture (R : DensityMatrix A) (S : DensityMatrix B) :
    kronecker R.val S.val ∈ sepSet A B := by
  obtain ⟨p,a,hp,hp₁,hR⟩ := pure_decomposition R
  obtain ⟨q,b,hq,hq₁,hS⟩ := pure_decomposition S
  let w := fun i : A × B => p i.1 * q i.2
  let z := fun i : A × B => (productInput (a i.1,b i.2)).val
  have hw : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w,← Finset.mul_sum,hq₁,mul_one,hp₁]
  have he : kronecker R.val S.val = ∑ i, w i • z i := by
    apply Matrix.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    change R.val i k * S.val j l = _
    rw [hR,hS,Fintype.sum_prod_type]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [w,z,productInput]
    rw [tensor_projector,Complex.ofReal_mul]
    change _ = _ * ((projector (a x)).val i k * (projector (b y)).val j l)
    ring
  rw [he]
  exact sep_convex.sum_mem (fun i _ => mul_nonneg (hp i.1) (hq i.2)) hw
    (fun i _ => product_separable (a i.1,b i.2))

theorem sep_mixed : sepSet A B = convexHull ℝ (mixedProducts A B) := by
  apply Set.Subset.antisymm
  · apply convexHull_mono
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact ⟨(projector a,projector b),(tensor_projector a b).symm⟩
  · apply convexHull_min _ sep_convex
    rintro _ ⟨⟨R,S⟩,rfl⟩
    exact tensor_mixture R S

theorem separable_iff (R : DensityMatrix (A × B)) :
    Separable R ↔ R.val ∈ convexHull ℝ (mixedProducts A B) := by
  rw [Separable,sep_mixed]

/-- The factor on the frozen boundary is shared by the two centre spins. -/
theorem product_component {L : ℕ} [NeZero L] {o : Torus L}
    (a : UnitVec (State (Spin o))) (b : UnitVec (State (Rim o))) (i : Label) :
    component i (tensorVec a b).val =
      a.val (fun _ => i.1) • (fun τ : Fibre o i.2 => b.val τ.val) := rfl

end

section

/-- An explicit finite pure-product ensemble characterization. -/
theorem separable_ensemble {A B : Type} [Fintype A] [Fintype B]
    (R : DensityMatrix (A × B)) :
    Separable R ↔ ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (z : I → PairVec A B),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ R.val = ∑ i, p i • (productInput (z i)).val := by
  rw [Separable,sepSet,mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨I,inst,p,M,hp,hs,hm,he⟩
    have hh (i : I) : ∃ z : PairVec A B, (productInput z).val = M i := hm i
    choose z hz using hh
    refine ⟨I,inst,p,z,hp,hs,?_⟩
    simp only [hz,he]
  · rintro ⟨I,inst,p,z,hp,hs,he⟩
    exact ⟨I,inst,p,fun i => (productInput (z i)).val,hp,hs,fun i => ⟨z i,rfl⟩,he.symm⟩

end

section

/-! ## Convexity of the actual channel distance -/

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D) {t : ℝ}

def testValue (t : ℝ) (M : CMatrix (Config A B)) (O : Mat (Config A B)) : ℝ :=
  pairing M (T p t O) - pairing M (limitMap p O)

def score (t : ℝ) (M : CMatrix (Config A B)) : ℝ :=
  traceNorm (testValue p t M)

theorem score_spectral (ht : 0 ≤ t) (R : DensityMatrix (Config A B)) :
    score p t R.val = spectralDistance (Tmatrix p t ht R) (Ximatrix p R) :=
  spectral_error p ht R

theorem test_two (ht : 0 ≤ t) {M : CMatrix (Config A B)} (hM : M ∈ states _)
    (O : Mat (Config A B)) (ho : Bound O 1) : |testValue p t M O| ≤ 2 := by
  let R : DensityMatrix (Config A B) := ⟨M,hM⟩
  let ρ := atTime p t ht (functional R)
  let σ := limitState p (functional R)
  change |ρ.read O - σ.read O| ≤ 2
  exact (abs_sub _ _).trans ((add_le_add (ρ.test ho) (σ.test ho)).trans (by norm_num))

theorem score_le_two (ht : 0 ≤ t) {M : CMatrix (Config A B)} (hM : M ∈ states _) :
    score p t M ≤ 2 := trace_le _ (test_two p ht hM)

theorem test_le_score (ht : 0 ≤ t) {M : CMatrix (Config A B)} (hM : M ∈ states _)
    (O : Mat (Config A B)) (ho : Bound O 1) : |testValue p t M O| ≤ score p t M :=
  test_le_trace _ (test_two p ht hM) O ho

theorem test_affine (t : ℝ) (M N : CMatrix (Config A B)) (a b : ℝ)
    (O : Mat (Config A B)) :
    testValue p t (a • M + b • N) O =
      a * testValue p t M O + b * testValue p t N O := by
  simp only [testValue,pairing,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,Complex.add_re,Complex.real_smul,real_mul_re]
  ring

theorem score_convex (ht : 0 ≤ t) : ConvexOn ℝ (states _) (score p t) := by
  refine ⟨states_convex,?_⟩
  intro M hM N hN a b ha hb _
  apply trace_le
  intro O ho
  rw [test_affine]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (test_le_score p ht hM _ ho) ha)
    (mul_le_mul_of_nonneg_left (test_le_score p ht hN _ ho) hb)

end

section

/-! ## Exact reduction of both suprema -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D) {t : ℝ}

variable (ht : 0 ≤ t)

def err (t : ℝ) (ht : 0 ≤ t) (R : DensityMatrix (Config A B)) : ℝ :=
  spectralDistance (Tmatrix p t ht R) (Ximatrix p R)

theorem err_bound {I : Type} (P : I → DensityMatrix (Config A B)) :
    BddAbove (Set.range (fun i => err p t ht (P i))) := by
  refine ⟨2,?_⟩
  rintro _ ⟨i,rfl⟩
  change err p t ht (P i) ≤ 2
  rw [err,← score_spectral]
  exact score_le_two p ht (P i).property

theorem ensemble_bound {I : Type} [Fintype I] (P : I → DensityMatrix (Config A B))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {R : DensityMatrix (Config A B)} (hr : R.val = ∑ i, w i • (P i).val) :
    err p t ht R ≤ ∑ i, w i * err p t ht (P i) := by
  simp only [err, ← score_spectral,hr]
  exact finite_jensen (score_convex p ht) w hw hs P

/-- An upper bound on the generators extends to their entire convex hull.
The lower direction uses actual membership of the generators. -/
theorem hull_sup {I J : Type} [Nonempty I]
    (P : I → DensityMatrix (Config A B)) (S : J → DensityMatrix (Config A B))
    (hall : ∀ j, (S j).val ∈ convexHull ℝ (Set.range fun i => (P i).val))
    (hin : ∀ i, ∃ j, S j = P i) :
    sSup (Set.range fun j => err p t ht (S j)) =
      sSup (Set.range fun i => err p t ht (P i)) := by
  let b := sSup (Set.range fun i => err p t ht (P i))
  have he (i : I) : score p t (P i).val ≤ b := by
    rw [score_spectral p ht]
    exact le_csSup (err_bound p ht P) (Set.mem_range_self i)
  have hJ : Nonempty J :=
    ⟨(hin (Classical.arbitrary I)).choose⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have h := convexHull_min (s := Set.range fun i => (P i).val)
      (by rintro _ ⟨i,rfl⟩; exact ⟨(P i).property,he i⟩)
      ((score_convex p ht).convex_le b) (hall j)
    change err p t ht (S j) ≤ b
    rw [err,← score_spectral]
    exact h.2
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hin i
    change err p t ht (P i) ≤ _
    rw [← hj]
    exact le_csSup (err_bound p ht S) (Set.mem_range_self j)

theorem all_to_pure :
    Audit.spectralSup p t ht =
      sSup (Set.range fun v : UnitVec (Config A B) => err p t ht (projector v)) := by
  let _ : Nonempty (UnitVec (Config A B)) := unit_nonempty
  exact hull_sup p ht projector id
    (fun R => by
      change R.val ∈ convexHull ℝ (pureSet _)
      rw [← states_hull]
      exact R.property)
    (fun v => ⟨projector v,rfl⟩)

abbrev SepInput (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] :=
  {R : DensityMatrix (Config A B) // Separable R}

def sepDistance (t : ℝ) (ht : 0 ≤ t) : ℝ :=
  sSup (Set.range fun R : SepInput A B => err p t ht R.val)

theorem sep_to_product :
    sepDistance p t ht =
      sSup (Set.range fun z : PairVec (State A) (State B) => err p t ht (productInput z)) := by
  let _ : Nonempty (PairVec (State A) (State B)) :=
    ⟨Classical.choice unit_nonempty,Classical.choice unit_nonempty⟩
  exact hull_sup p ht productInput (fun R : SepInput A B => R.val)
    (fun R => R.property) (fun z => ⟨⟨productInput z,product_separable z⟩,rfl⟩)

end

section

/-! ## The positive correction in Appendix B -/
variable {L : ℕ} [NeZero L] {o : Torus L} (m : Model) (hL : 3 ≤ L)
variable {t : ℝ} (ht : 0 ≤ t) (v : UnitVec (Cfg o))

def damped (m : Model) (t : ℝ) (v : UnitVec (Cfg o)) (x : Cfg o) : ℂ :=
  (exp (-(c m (label x)/2)*t) : ℂ) * v.val x

def part (i : Label) (f : Cfg o → ℂ) (x : Cfg o) : ℂ :=
  if label x = i then f x else 0

def diagonalWeight (m : Model) (t : ℝ) (i : Label) : ℝ :=
  exp (-c m i*t) - c m i * exp (-t)

def correction (m : Model) (t : ℝ) (v : UnitVec (Cfg o)) (i : Label) : Sq o :=
  diagonalWeight m t i • dyad (part i v.val) (part i v.val) +
  (c m (opp i) * exp (-t)) • dyad (part i (v.val ∘ rev)) (part i (v.val ∘ rev))

include ht in
theorem weight_nonneg (i : Label) : 0 ≤ diagonalWeight m t i := by
  have hc : c m i ≤ 1 := by
    have h : 0 < c m (opp i) := gBeta_pos _ _
    linarith only [c_pair m i,h]
  apply sub_nonneg.mpr
  calc
    _ ≤ 1 * exp (-t) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ ≤ _ := by
      rw [one_mul,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hc ht]

theorem dyad_psd {W : Type} [Fintype W] (w : W → ℂ) : (dyad w w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w

include ht in
theorem correction_psd (i : Label) : (correction m t v i).PosSemidef := by
  have hc : 0 ≤ c m (opp i) := (gBeta_pos _ _).le
  exact ((dyad_psd _).smul (weight_nonneg m ht i)).add
    ((dyad_psd _).smul (mul_nonneg hc (exp_pos _).le))

include ht in
theorem correction_sum_psd (s : Finset Label) :
    (∑ i ∈ s, correction m t v i).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (correction_psd m ht v i).add ih

theorem damped_block (t : ℝ) (i j : Label) :
    block i j (dyad (damped m t v) (damped m t v)) =
      exp (-((c m i + c m j)/2)*t) • dyad (component i v.val) (component j v.val) := by
  apply Matrix.ext
  intro τ υ
  simp only [block,submatrix_apply,dyad_apply,damped,label_place,map_mul,
    Complex.conj_ofReal,component,Matrix.smul_apply,Complex.real_smul]
  rw [show -((c m i + c m j)/2)*t = -(c m i/2)*t + -(c m j/2)*t by ring,
    exp_add,Complex.ofReal_mul]
  ring

end

section

variable {L : ℕ} [NeZero L] {o : Torus L} (m : Model) (hL : 3 ≤ L)
variable {t : ℝ} (ht : 0 ≤ t) (v : UnitVec (Cfg o))

theorem corr_off (t : ℝ) {i j : Label} (hn : i ≠ j) :
    block i j (∑ k, correction m t v k) = 0 := by
  apply Matrix.ext
  intro τ υ
  rw [block,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases hi : i = k
  · have hj : j ≠ k := fun e => hn (hi.trans e.symm)
    simp [correction,dyad_apply,part,label_place,hj]
  · simp [correction,dyad_apply,part,label_place,hi]

include hL in
theorem corr_same (t : ℝ) (i : Label) :
    block i i (∑ k, correction m t v k) =
      diagonalWeight m t i • dyad (component i v.val) (component i v.val) +
      (c m (opp i)*exp (-t)) • dyad (component (opp i) v.val) (component (opp i) v.val) := by
  apply Matrix.ext
  intro τ υ
  rw [block,Matrix.submatrix_apply,Matrix.sum_apply,sum_eq_single i]
  · simp [correction,dyad_apply,part,label_place,rev_place hL,component]
  · intro k _ hk
    simp [correction,dyad_apply,part,label_place,Ne.symm hk]
  · simp

/-- The actual difference Y is one dyad minus a positive block diagonal matrix. -/
theorem positive_correction :
    dyad (damped m t v) (damped m t v) - Y m hL t ht (projector v) =
      ∑ i, correction m t v i := by
  apply block_ext hL
  intro i j
  rw [block_sub,damped_block]
  unfold projector
  by_cases he : i = j
  · subst j
    rw [pure_same,corr_same m hL v t,add_self_div_two,diagonalWeight]
    module
  · rw [pure_off m hL ht v.val v.property he,corr_off m v t he,sub_self]

theorem dominates :
    (dyad (damped m t v) (damped m t v) - Y m hL t ht (projector v)).PosSemidef := by
  rw [positive_correction]
  exact correction_sum_psd m ht v univ

end

section

/-! ## Proposition 7, the pure-input spectral reduction -/
variable {L : ℕ} [NeZero L] {o : Torus L} (m : Model) (hL : 3 ≤ L)
variable {t : ℝ} (ht : 0 ≤ t) (v : UnitVec (Cfg o))

theorem Y_hermitian (R : DensityMatrix (Cfg o)) :
    (Y m hL t ht R).IsHermitian :=
  (Tmatrix (BallLayers.bath m hL o 1) t ht R).property.1.isHermitian.sub
    (Ximatrix (BallLayers.bath m hL o 1) R).property.1.isHermitian

theorem Y_traceless (R : DensityMatrix (Cfg o)) :
    (Y m hL t ht R).trace = 0 := by
  rw [RadiusOne.Y,Matrix.trace_sub,(Tmatrix (BallLayers.bath m hL o 1) t ht R).property.2,
    (Ximatrix (BallLayers.bath m hL o 1) R).property.2,sub_self]

theorem Y_orthogonal (w : Cfg o → ℂ) (hw : star (damped m t v) ⬝ᵥ w = 0) :
    quad (Y m hL t ht (projector v)) w ≤ 0 :=
  orthogonal_nonpos (dominates m hL ht v) w hw

/-- Positive eigenvalues counted with multiplicity. -/
theorem Y_inertia :
    (univ.filter (fun i => 0 < (Y_hermitian m hL ht (projector v)).eigenvalues i)).card ≤ 1 :=
  rank_one_inertia _ (dominates m hL ht v)

theorem Y_norm :
    traceNorm (pairing (Y m hL t ht (projector v))) =
      2 * largest (Y_hermitian m hL ht (projector v)) :=
  trace_norm_twice _ (Y_traceless m hL ht (projector v)) (dominates m hL ht v)

theorem Y_spectral :
    spectralDistance (Tmatrix (BallLayers.bath m hL o 1) t ht (projector v))
      (Ximatrix (BallLayers.bath m hL o 1) (projector v)) =
      2 * largest (Y_hermitian m hL ht (projector v)) :=
  abs_sum_twice _ (Y_traceless m hL ht (projector v)) (Y_inertia m hL ht v)

theorem pure_rayleigh :
    IsGreatest (Set.range (fun w : UnitVec (Cfg o) =>
      2 * quad (Y m hL t ht (projector v)) w.val))
      (spectralDistance (Tmatrix (BallLayers.bath m hL o 1) t ht (projector v))
        (Ximatrix (BallLayers.bath m hL o 1) (projector v))) := by
  rw [Y_spectral]
  obtain ⟨⟨w,hw⟩,_⟩ := max_rayleigh (Y_hermitian m hL ht (projector v))
  refine ⟨⟨w,congrArg (fun a : ℝ => 2*a) hw⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact mul_le_mul_of_nonneg_left (quad_le _ z) (by norm_num)

end

section

/-! ## Bounds on the two distances as unit-vector inequalities -/

theorem upper_test {I J : Type} [Nonempty I] (f : I → ℝ) (g : I → J → ℝ)
    (hb : BddAbove (Set.range f)) (hg : ∀ i, IsGreatest (Set.range (g i)) (f i)) (C : ℝ) :
    sSup (Set.range f) ≤ C ↔ ∀ i j, g i j ≤ C := by
  constructor
  · intro h i j
    exact ((hg i).2 (Set.mem_range_self j)).trans ((le_csSup hb (Set.mem_range_self i)).trans h)
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (hg i).1
    exact hj ▸ h i j

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

theorem all_rayleigh_iff (C : ℝ) :
    Audit.spectralSup (BallLayers.bath m hL o 1) t ht ≤ C ↔
    ∀ v w : UnitVec (Cfg o), 2 * quad (Y m hL t ht (projector v)) w.val ≤ C := by
  let _ : Nonempty (UnitVec (Cfg o)) := unit_nonempty
  rw [all_to_pure]
  exact upper_test
    (fun v : UnitVec (Cfg o) => err (BallLayers.bath m hL o 1) t ht (projector v))
    (fun v (w : UnitVec (Cfg o)) => 2 * quad (Y m hL t ht (projector v)) w.val)
    (err_bound _ ht projector) (fun v => pure_rayleigh m hL ht v) C

/-- The product restriction applies to the input alone. -/
theorem sep_rayleigh_iff (C : ℝ) :
    sepDistance (BallLayers.bath m hL o 1) t ht ≤ C ↔
    ∀ (z : PairVec (State (Spin o)) (State (Rim o))) (w : UnitVec (Cfg o)),
      2 * quad (Y m hL t ht (productInput z)) w.val ≤ C := by
  let _ : Nonempty (PairVec (State (Spin o)) (State (Rim o))) :=
    ⟨Classical.choice unit_nonempty,Classical.choice unit_nonempty⟩
  rw [sep_to_product]
  exact upper_test
    (fun z : PairVec (State (Spin o)) (State (Rim o)) =>
      err (BallLayers.bath m hL o 1) t ht (productInput z))
    (fun z (w : UnitVec (Cfg o)) => 2 * quad (Y m hL t ht (productInput z)) w.val)
    (err_bound _ ht productInput) (fun z => pure_rayleigh m hL ht (tensorVec z.1 z.2)) C

end

section

/-! ## The distances as exact suprema of two-vector tests -/

theorem supremum_of_bounds {I J : Type} [Nonempty I] [Nonempty J] (a : ℝ)
    (g : I → J → ℝ) (ha : ∀ C, a ≤ C ↔ ∀ i j, g i j ≤ C) :
    a = sSup (Set.range (fun z : I × J => g z.1 z.2)) := by
  let S := Set.range (fun z : I × J => g z.1 z.2)
  have hu : a ∈ upperBounds S := by
    rintro _ ⟨z,rfl⟩
    exact (ha a).mp le_rfl _ _
  apply le_antisymm
  · exact (ha _).mpr fun i j => le_csSup (s := S) ⟨a,hu⟩ (Set.mem_range_self (i,j))
  · exact csSup_le (Set.range_nonempty _) (fun _ hx => hu hx)

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

/-- The original trace-dual distance over all states, with κ = 0. -/
theorem ball_rayleigh :
    ballDistance m hL o 1 0 le_rfl t =
    sSup (Set.range (fun z : UnitVec (Cfg o) × UnitVec (Cfg o) =>
      2 * quad (Y m hL t ht (projector z.1)) z.2.val)) := by
  let _ : Nonempty (UnitVec (Cfg o)) := unit_nonempty
  have he : ballDistance m hL o 1 0 le_rfl t =
      Audit.spectralSup (BallLayers.bath m hL o 1) t ht := matrix_supremum _ ht
  rw [he]
  exact supremum_of_bounds _
    (fun v (w : UnitVec (Cfg o)) => 2 * quad (Y m hL t ht (projector v)) w.val)
    (all_rayleigh_iff m hL o ht)

theorem sep_rayleigh :
    sepDistance (BallLayers.bath m hL o 1) t ht =
    sSup (Set.range (fun z : PairVec (State (Spin o)) (State (Rim o)) × UnitVec (Cfg o) =>
      2 * quad (Y m hL t ht (productInput z.1)) z.2.val)) := by
  let _ : Nonempty (UnitVec (Cfg o)) := unit_nonempty
  let _ : Nonempty (PairVec (State (Spin o)) (State (Rim o))) :=
    ⟨Classical.choice unit_nonempty,Classical.choice unit_nonempty⟩
  exact supremum_of_bounds _
    (fun z (w : UnitVec (Cfg o)) => 2 * quad (Y m hL t ht (productInput z)) w.val)
    (sep_rayleigh_iff m hL o ht)

theorem sep_le_all :
    sepDistance (BallLayers.bath m hL o 1) t ht ≤
      Audit.spectralSup (BallLayers.bath m hL o 1) t ht := by
  rw [sep_rayleigh_iff]
  intro z w
  exact (all_rayleigh_iff m hL o ht _).mp le_rfl (tensorVec z.1 z.2) w

end

end
end IsingGraphBalls.Rayleigh
