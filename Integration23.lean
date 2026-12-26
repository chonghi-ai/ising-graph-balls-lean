import IsingGraphBalls_B23

set_option autoImplicit false
open IsingGraphBalls IsingGraphBalls.Gibbs IsingGraphBalls.Dynamics
  IsingGraphBalls.Davies IsingGraphBalls.BallLayers IsingGraphBalls.RadiusOne
  IsingGraphBalls.Rayleigh Finset Matrix Real
open scoped Classical ComplexOrder Matrix
namespace Checks23
noncomputable section
local instance bd {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

section
variable {A B : Type} [Fintype A] [Fintype B]

example (R : DensityMatrix A) :
    ∃ (p : A → ℝ) (v : A → UnitVec A), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      R.val = ∑ i, p i • dyad (v i).val (v i).val := pure_decomposition R

example (R : DensityMatrix A) (S : DensityMatrix B) :
    kronecker R.val S.val ∈ states (A × B) := sep_subset (tensor_mixture R S)

example (R : DensityMatrix (A × B)) (h : Separable R) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (z : I → PairVec A B),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      R.val = ∑ i, p i • kronecker (projector (z i).1).val (projector (z i).2).val := by
  obtain ⟨I,inst,p,z,hp,hs,he⟩ := (separable_ensemble R).mp h
  exact ⟨I,inst,p,z,hp,hs,by simpa only [productInput,tensor_projector] using he⟩

example (R : DensityMatrix (A × B)) (h : R.val ∈ convexHull ℝ (mixedProducts A B)) :
    Separable R := (separable_iff R).mpr h

example [Nonempty A] (h : (0 : CMatrix A).IsHermitian) :
    traceNorm (pairing (0 : CMatrix A)) = 2 * largest h := by
  apply trace_norm_twice h (u := 0) (by simp)
  rw [sub_zero]
  exact dyad_psd _

example [DecidableEq A] {D : ℝ} (p : Bath A B D) {t : ℝ} (ht : 0 ≤ t)
    {I : Type} [Fintype I] (P : I → DensityMatrix (Config A B))
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) (h1 : ∑ i, s i = 1)
    (R : DensityMatrix (Config A B)) (hr : R.val = ∑ i, s i • (P i).val) :
    atState p t (functional R) ≤ ∑ i, s i * atState p t (functional (P i)) := by
  simp only [spectral_error p ht]
  exact ensemble_bound p ht P s hs h1 hr
end

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t) (v w : UnitVec (Cfg o))

example (a : Torus 3) (v : UnitVec (Cfg a)) :
    (univ.filter fun k =>
      0 < (Y_hermitian m (by decide) (le_refl 0) (projector v)).eigenvalues k).card ≤ 1 :=
  Y_inertia m (by decide) (le_refl 0) v

example (a : Torus 4) (v : UnitVec (Cfg a)) :
    traceNorm (pairing (RadiusOne.Y m (by decide) t ht (projector v))) =
      2 * largest (Y_hermitian m (by decide) ht (projector v)) :=
  Y_norm m (by decide) ht v

example (R : DensityMatrix (Cfg o)) :
    (RadiusOne.Y m hL t ht R).IsHermitian ∧ (RadiusOne.Y m hL t ht R).trace = 0 :=
  ⟨Y_hermitian m hL ht R,Y_traceless m hL ht R⟩

example (hb : m.β = 0) (i : Label) :
    diagonalWeight m t i = exp (-(1/2)*t) - (1/2)*exp (-t) := by
  rw [diagonalWeight,c_zero m hb]

example (x : Cfg o) :
    (dyad (damped m t v) (damped m t v) - RadiusOne.Y m hL t ht (projector v)) x x ≥ 0 :=
  (dominates m hL ht v).diag_nonneg

example (hw : star (damped m t v) ⬝ᵥ w.val = 0) :
    quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤ 0 :=
  Y_orthogonal m hL ht v w.val hw

example : atState (bath m hL o 1) t (functional (projector v)) =
    2 * largest (Y_hermitian m hL ht (projector v)) :=
  (spectral_error _ ht _).trans (Y_spectral m hL ht v)

example : ∃ u : UnitVec (Cfg o), 2 * quad (RadiusOne.Y m hL t ht (projector v)) u.val =
    err (bath m hL o 1) t ht (projector v) := (pure_rayleigh m hL ht v).1

example : 2 * quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤
    Audit.spectralSup (bath m hL o 1) t ht :=
  (all_rayleigh_iff m hL o ht _).mp le_rfl v w

example (z : PairVec (State (Spin o)) (State (Rim o))) :
    2 * quad (RadiusOne.Y m hL t ht (productInput z)) w.val ≤
      sepDistance (bath m hL o 1) t ht :=
  (sep_rayleigh_iff m hL o ht _).mp le_rfl z w

example (C : ℝ)
    (hb : ∀ (a : UnitVec (State (Spin o))) (b : UnitVec (State (Rim o)))
      (w : UnitVec (Cfg o)), 2 * quad (RadiusOne.Y m hL t ht (projector (tensorVec a b))) w.val ≤ C) :
    sepDistance (bath m hL o 1) t ht ≤ C :=
  (sep_rayleigh_iff m hL o ht C).mpr (fun z => hb z.1 z.2)

example : sepDistance (bath m hL o 1) t ht ≤ ballDistance m hL o 1 0 le_rfl t := by
  exact (sep_le_all m hL o ht).trans_eq (matrix_supremum (bath m hL o 1) ht).symm

end
end Checks23
