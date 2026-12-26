import IsingGraphBalls_B02
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Ising graph balls. Batch 03. Centered squares to set mixing and Lemma 3

All Gibbs weights, boundary assignments and distances are those of Batches 01
and 02. Only the magnetization gap at the origin of centered squares is an
input estimate. The proof uses Holley's inequality from mathlib.

Main results in namespace IsingGraphBalls.Gibbs
* `eq2_implies_eq3` keeps the exponent and gives the new prefactor.
* `lemma3_of_eq2` proves both bounds in Lemma 3 directly from (2).
* `include_radius_zero` allows the input to start at radius one.
* `square_iff_set` verifies the exact reverse implication including radius zero.

Lean 4.37.1 with mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Boundary monotonicity from the finite-volume weights -/

def bottomSpin : Env := fun _ => false
def topSpin : Env := fun _ => true

theorem bottom_le (η : Env) : bottomSpin ≤ η := fun _ => Bool.false_le _
theorem le_topSpin (η : Env) : η ≤ topSpin := fun _ => Bool.le_true _

theorem put_mono {s : Finset Point} {σ τ : Spins s} {η ζ : Env} (hst : σ ≤ τ)
    (he : η ≤ ζ) : put s σ η ≤ put s τ ζ := by
  intro u
  by_cases hu : u ∈ s
  · rw [put_in _ _ hu,put_in _ _ hu]
    exact hst _
  · rw [put_out _ _ hu,put_out _ _ hu]
    exact he _

theorem put_meet {s : Finset Point} (σ τ : Spins s) {η ζ : Env} (h : η ≤ ζ) :
    put s (σ ⊓ τ) η = put s σ η ⊓ put s τ ζ := by
  funext u
  rw [Pi.inf_apply]
  by_cases hu : u ∈ s
  · rw [put_in _ _ hu,put_in _ _ hu,put_in _ _ hu]
    rfl
  · rw [put_out _ _ hu,put_out _ _ hu,put_out _ _ hu,inf_eq_left.mpr (h u)]

theorem put_join {s : Finset Point} (σ τ : Spins s) {η ζ : Env} (h : η ≤ ζ) :
    put s (σ ⊔ τ) ζ = put s σ η ⊔ put s τ ζ := by
  funext u
  rw [Pi.sup_apply]
  by_cases hu : u ∈ s
  · rw [put_in _ _ hu,put_in _ _ hu,put_in _ _ hu]
    rfl
  · rw [put_out _ _ hu,put_out _ _ hu,put_out _ _ hu,sup_eq_right.mpr (h u)]

theorem spin_modular (ξ ψ : Env) (x : Point) :
    spin ξ x + spin ψ x = spin (ξ ⊓ ψ) x + spin (ξ ⊔ ψ) x := by
  cases h : ξ x <;> cases h' : ψ x <;> norm_num [spin,h,h']

theorem bond_supermodular (ξ ψ : Env) (e : Point × Point) :
    bond ξ e + bond ψ e ≤ bond (ξ ⊓ ψ) e + bond (ξ ⊔ ψ) e := by
  cases a : ξ e.1 <;> cases b : ψ e.1 <;> cases c : ξ e.2 <;> cases d : ψ e.2 <;>
    norm_num [bond,spin,a,b,c,d]

theorem score_supermodular (m : Model) (s : Finset Point) (ξ ψ : Env) :
    score m s ξ + score m s ψ ≤ score m s (ξ ⊓ ψ) + score m s (ξ ⊔ ψ) := by
  have hfield := sum_congr (s₁ := s) rfl (fun x _ => spin_modular ξ ψ x)
  have hb := sum_le_sum (s := links s) (fun e _ => bond_supermodular ξ ψ e)
  simp only [sum_add_distrib] at hfield hb
  have hcoupling : 0 ≤ m.β*m.J/2 := div_nonneg
    (mul_nonneg m.beta_nonneg m.ferromagnetic.le) (by norm_num)
  have h₁ := congrArg (fun a : ℝ => m.β*m.h*a) hfield
  have h₂ := mul_le_mul_of_nonneg_left hb hcoupling
  unfold score
  linarith only [h₁,h₂]

theorem law_holley (m : Model) (s : Finset Point) {η ζ : Env} (h : η ≤ ζ)
    (σ τ : Spins s) :
    law m s η σ * law m s ζ τ ≤ law m s η (σ ⊓ τ) * law m s ζ (σ ⊔ τ) := by
  unfold law weight
  rw [div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add,put_meet σ τ h,put_join σ τ h]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (score_supermodular _ _ _ _))
    (mul_nonneg (partition_pos _ _ _).le (partition_pos _ _ _).le)

def expectation (m : Model) (s : Finset Point) (η : Env) (g : Env → ℝ) : ℝ :=
  ∑ σ, law m s η σ * g (put s σ η)

/-- Stochastic comparison for nonnegative increasing observables. An observable
may read exterior coordinates as well as the spins in the finite volume. -/
theorem expectation_mono (m : Model) (s : Finset Point) {η ζ : Env} (h : η ≤ ζ)
    {g : Env → ℝ} (h₀ : ∀ ξ, 0 ≤ g ξ) (hg : Monotone g) :
    expectation m s η g ≤ expectation m s ζ g := by
  let f : Spins s → ℝ := fun σ => g (put s σ η)
  have hm : Monotone f := fun _ _ hστ => hg (put_mono hστ le_rfl)
  have hh := holley (law m s η) (law m s ζ) f
    (fun _ => h₀ _) (fun _ => (law_pos _ _ _ _).le) (fun _ => (law_pos _ _ _ _).le)
    hm ((law_total m s η).trans (law_total m s ζ).symm) (law_holley m s h)
  unfold expectation
  calc
    _ = ∑ σ, f σ * law m s η σ := sum_congr rfl (fun _ _ => mul_comm _ _)
    _ ≤ ∑ σ, f σ * law m s ζ σ := hh
    _ ≤ _ := by
      apply sum_le_sum
      intro σ _
      rw [mul_comm (f σ)]
      exact mul_le_mul_of_nonneg_left (hg (put_mono le_rfl h)) (law_pos _ _ _ _).le

theorem bit_nonneg (x : Point) (ξ : Env) : 0 ≤ plusBit x ξ := by
  unfold plusBit
  split <;> norm_num

theorem bit_mono (x : Point) : Monotone (plusBit x) := by
  intro ξ ψ h
  have h' := Bool.le_iff_imp.mp (h x)
  unfold plusBit
  by_cases hx : ξ x = true
  · simp [hx,h' hx]
  · simp only [ite_eq_right hx]
    split <;> norm_num

theorem plus_mono (m : Model) (s : Finset Point) (x : Point) {η ζ : Env} (h : η ≤ ζ) :
    plus m s η x ≤ plus m s ζ x :=
  expectation_mono m s h (bit_nonneg x) (bit_mono x)

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## A total variation bound without constructing a joint coupling

If g takes values in [0,1] on configurations in F, both N+g and N+(1-g)
are increasing, where N is the number of plus spins on F. Comparing these two
observables with the extremal boundaries cancels the two unknown counts.
-/

def countPlus (F : Finset Point) (ξ : Env) : ℝ := ∑ x ∈ F, plusBit x ξ

theorem strict_count {F : Finset Point} {ξ ψ : Env}
    (h : ξ ≤ ψ) (hd : readOn F ξ ≠ readOn F ψ) :
    countPlus F ξ + 1 ≤ countPlus F ψ := by
  have hex : ∃ x ∈ F, ξ x ≠ ψ x := by
    by_contra! hn
    exact hd (funext fun v => hn v.val v.property)
  obtain ⟨x,hx,hne⟩ := hex
  have ha : ξ x = false := Bool.eq_false_iff.mpr
    (fun he => hne (he.trans (Bool.le_iff_imp.mp (h x) he).symm))
  have hb : ψ x = true := Bool.eq_true_of_not_eq_false (fun he => hne (ha.trans he.symm))
  have hrest : ∑ u ∈ F.erase x, plusBit u ξ ≤ ∑ u ∈ F.erase x, plusBit u ψ :=
    sum_le_sum fun u _ => bit_mono u h
  have h₁ : plusBit x ξ = 0 := by simp [plusBit,ha]
  have h₂ : plusBit x ψ = 1 := by simp [plusBit,hb]
  unfold countPlus
  rw [← add_sum_erase _ _ hx, ← add_sum_erase F (fun u => plusBit u ψ) hx, h₁, h₂]
  linarith

def testFn (F : Finset Point) (g : Spins F → ℝ) (ξ : Env) : ℝ :=
  countPlus F ξ + g (readOn F ξ)

theorem test_mono (F : Finset Point) {g : Spins F → ℝ} (hg : ∀ f, 0 ≤ g f ∧ g f ≤ 1) :
    Monotone (testFn F g) := by
  intro ξ ψ h
  unfold testFn
  by_cases he : readOn F ξ = readOn F ψ
  · rw [he]
    exact add_le_add_left (sum_le_sum fun x _ => bit_mono x h) _
  · linarith only [strict_count h he,(hg (readOn F ξ)).2,(hg (readOn F ψ)).1]

theorem projected_total (m : Model) (s F : Finset Point) (η : Env) :
    ∑ f, projected m s η F f = 1 := by
  unfold projected
  rw [sum_comm]
  simpa using law_total m s η

theorem mean_test (m : Model) (s F : Finset Point) (η : Env) (g : Spins F → ℝ) :
    expectation m s η (testFn F g) =
      (∑ x ∈ F, plus m s η x) + ∑ f, projected m s η F f * g f := by
  simp only [expectation, testFn, countPlus, plus, projected, mul_add, mul_sum,
    sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm (s := univ (α := Spins F))]
    simp [ite_mul]

theorem test_range (m : Model) (s F : Finset Point) (η ζ : Env)
    {g : Spins F → ℝ} (hg : ∀ f, 0 ≤ g f ∧ g f ≤ 1) :
    expectation m s η (testFn F g) - expectation m s ζ (testFn F g) ≤
    expectation m s topSpin (testFn F g) - expectation m s bottomSpin (testFn F g) := by
  have h₀ (ξ) : 0 ≤ testFn F g ξ :=
    add_nonneg (sum_nonneg fun x _ => bit_nonneg x ξ) (hg _).1
  exact sub_le_sub (expectation_mono m s (le_topSpin η) h₀ (test_mono F hg))
    (expectation_mono m s (bottom_le ζ) h₀ (test_mono F hg))

theorem bounded_test_le (m : Model) (s F : Finset Point) (η ζ : Env)
    {g : Spins F → ℝ} (hg : ∀ f, 0 ≤ g f ∧ g f ≤ 1) :
    (∑ f, projected m s η F f * g f) - (∑ f, projected m s ζ F f * g f) ≤
    ∑ x ∈ F, (plus m s topSpin x - plus m s bottomSpin x) := by
  have h₁ := test_range m s F η ζ hg
  have h₂ := test_range m s F ζ η (g := fun f => 1-g f)
    (fun f => ⟨sub_nonneg.mpr (hg f).2,sub_le_self _ (hg f).1⟩)
  simp only [mean_test, mul_sub, mul_one, sum_sub_distrib, projected_total] at h₁ h₂
  rw [sum_sub_distrib]
  linarith only [h₁,h₂]

/-- Valid for arbitrary exterior assignments, even if they are incomparable. -/
theorem tv_le_extremes (m : Model) (s F : Finset Point) (η ζ : Env) :
    (∑ f, |projected m s η F f - projected m s ζ F f|) / 2 ≤
    ∑ x ∈ F, (plus m s topSpin x - plus m s bottomSpin x) := by
  let g (f : Spins F) := if projected m s ζ F f ≤ projected m s η F f then (1:ℝ) else 0
  have hg (f : Spins F) : 0 ≤ g f ∧ g f ≤ 1 := by unfold g; split <;> norm_num
  have hp (f : Spins F) :
      |projected m s η F f - projected m s ζ F f| =
      2*(projected m s η F f * g f - projected m s ζ F f * g f)
        - (projected m s η F f - projected m s ζ F f) := by
    unfold g
    split
    · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring
  have hsum := sum_congr (s₁ := univ) rfl (fun f _ => hp f)
  simp only [sum_sub_distrib,← mul_sum,projected_total] at hsum
  linarith only [hsum,bounded_test_le m s F η ζ hg]

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Translation covariance. The input estimate only concerns the origin. -/

def Translates (s t : Finset Point) (a : Point) : Prop :=
  ∀ u, u ∈ s ↔ u+a ∈ t

variable {s t : Finset Point} {a : Point} {η ζ : Env}

def siteEquiv (h : Translates s t a) : ↥s ≃ ↥t :=
  Equiv.subtypeEquiv (Equiv.addRight a) h

def spinEquiv (h : Translates s t a) : Spins s ≃ Spins t :=
  (siteEquiv h).arrowCongr (Equiv.refl Bool)

theorem translate_put (h : Translates s t a) (hη : ∀ u, η u = ζ (u+a))
    (σ : Spins s) (u : Point) :
    put s σ η u = put t (spinEquiv h σ) ζ (u+a) := by
  by_cases hu : u ∈ s
  · rw [put_in _ _ hu, put_in _ _ ((h u).mp hu)]
    change σ ⟨u,hu⟩ = σ ((siteEquiv h).symm (siteEquiv h ⟨u,hu⟩))
    rw [Equiv.symm_apply_apply]
  · have hv : u+a ∉ t := fun hv => hu ((h u).mpr hv)
    rw [put_out _ _ hu,put_out _ _ hv,hη u]

theorem translate_links (h : Translates s t a) (e : Point × Point) :
    e ∈ links s ↔ (e.1+a,e.2+a) ∈ links t := by
  simp only [mem_links,Neighbors,add_sub_add_right_eq_sub,← h e.1,← h e.2]

theorem translate_score (m : Model) (h : Translates s t a)
    (hη : ∀ u, η u = ζ (u+a)) : score m s η = score m t ζ := by
  have hf : ∑ u ∈ s, spin η u = ∑ u ∈ t, spin ζ u := by
    refine sum_equiv (Equiv.addRight a) h ?_
    intro u _
    change spin η u = spin ζ (u+a)
    simp only [spin,hη]
  have hb : ∑ e ∈ links s, bond η e = ∑ e ∈ links t, bond ζ e := by
    refine sum_equiv ((Equiv.addRight a).prodCongr (Equiv.addRight a)) (translate_links h) ?_
    intro e _
    change bond η e = bond ζ (e.1+a,e.2+a)
    simp only [bond,spin,hη]
  rw [score,score,hf,hb]

theorem translate_law (m : Model) (h : Translates s t a) (hη : ∀ u, η u = ζ (u+a))
    (σ : Spins s) : law m s η σ = law m t ζ (spinEquiv h σ) := by
  have hw : ∀ τ, weight m s η τ = weight m t ζ (spinEquiv h τ) :=
    fun τ => congrArg exp (translate_score m h (translate_put h hη τ))
  have hp : partition m s η = partition m t ζ :=
    Fintype.sum_equiv (spinEquiv h) _ _ hw
  rw [law,law,hp,hw]

theorem translate_plus (m : Model) (h : Translates s t a)
    (hη : ∀ u, η u = ζ (u+a)) (x : Point) :
    plus m s η x = plus m t ζ (x+a) := by
  unfold plus
  refine Fintype.sum_equiv (spinEquiv h) _ _ ?_
  intro σ
  rw [translate_law m h hη,plusBit,plusBit,translate_put h hη]

theorem square_shift (n : ℕ) (a : Point) :
    Translates (square 0 n) (square a n) a := by
  intro u
  rw [mem_square,mem_square,add_sub_cancel_right,sub_zero]

theorem plus_square_shift (m : Model) (x : Point) (n : ℕ) (b : Bool) :
    plus m (square x n) (fun _ => b) x =
      plus m (square 0 n) (fun _ => b) 0 := by
  have ht := translate_plus (η := fun _ => b) (ζ := fun _ => b) m
    (square_shift n x) (fun _ => rfl) 0
  rw [zero_add] at ht
  exact ht.symm

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## The centered square inside an arbitrary finite set -/

def depth (s : Finset Point) (x : Point) : ℕ :=
  edgeDist (fun u => u ∈ s) x

variable {s : Finset Point} {x y : Point} {n : ℕ}

theorem depth_pos (hx : x ∈ s) : 1 ≤ depth s x := by
  let R := s.sup (fun u => (supNorm u).toNat)
  have hb : ∀ u ∈ s, supNorm u ≤ (R : ℤ) :=
    fun _ hu => Int.toNat_le.mp (le_sup (f := fun u => (supNorm u).toNat) hu)
  obtain ⟨v,hv,hd⟩ := nearest_exterior (Γ := fun u => u ∈ s) hx hb
  have hne : x ≠ v := fun e => hv.1 (e ▸ hx)
  change supNorm (x-v) = (depth s x : ℤ) at hd
  by_contra h
  apply hne
  simp only [supNorm,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at hd
  exact Prod.ext (by omega) (by omega)

theorem depth_le (x : Point) (hy : Rim s y) :
    (depth s x : ℤ) ≤ supNorm (x-y) := by
  have hn : 0 ≤ supNorm (x-y) := (abs_nonneg _).trans (le_max_left _ _)
  have hm : (supNorm (x-y)).toNat ∈ edgeDistances (fun v => v ∈ s) x :=
    ⟨y,hy,(Int.toNat_of_nonneg hn).symm⟩
  have h : depth s x ≤ (supNorm (x-y)).toNat := Nat.sInf_le hm
  omega

/-- One step towards x decreases the taxicab distance and stays inside the box. -/
theorem step_to_center (hy : y ∈ square x n) (hne : y ≠ x) :
    ∃ u ∈ square x n, Neighbors u y ∧ l1 (u-x) < l1 (y-x) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [mem_square,Neighbors,l1,Prod.fst_sub,Prod.snd_sub,
    ne_eq,Prod.mk.injEq,supNorm,abs_eq_max_neg] at hy hne ⊢
  by_cases h₁ : a < c
  · exact ⟨(c-1,d), by dsimp; omega⟩
  by_cases h₂ : c < a
  · exact ⟨(c+1,d), by dsimp; omega⟩
  by_cases h₃ : b < d
  · exact ⟨(c,d-1), by dsimp; omega⟩
  · exact ⟨(c,d+1), by dsimp; omega⟩

/-- Minimizing the taxicab distance among missing sites produces an exterior
neighbor in the same square. No connectedness or shape assumption is made. -/
theorem square_inside (hx : x ∈ s) (hn : n < depth s x) : square x n ⊆ s := by
  intro v hv
  by_contra hv'
  have hex : (square x n \ s).Nonempty := ⟨v,mem_sdiff.mpr ⟨hv,hv'⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image _ (fun u => l1 (u-x)) hex
  obtain ⟨hws,hwout⟩ := mem_sdiff.mp hw
  obtain ⟨u,hu,huv,hlt⟩ := step_to_center hws (fun e => hwout (e.symm ▸ hx))
  have hin : u ∈ s := by
    by_contra h
    exact (not_lt_of_ge (hmin u (mem_sdiff.mpr ⟨hu,h⟩))) hlt
  have hrim : Rim s w := ⟨hwout,u,hin,huv⟩
  have hdep := depth_le x hrim
  have hsup : supNorm (w-x) ≤ (n : ℤ) := mem_square.mp hws
  have hsymm : supNorm (x-w) = supNorm (w-x) := by
    simp only [supNorm,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg]
    omega
  omega

theorem depth_square (hx : x ∈ s) : square x (depth s x - 1) ⊆ s :=
  square_inside hx (by have := depth_pos hx; omega)

theorem center_mem (x : Point) (n : ℕ) : x ∈ square x n := by
  rw [mem_square]
  simp [supNorm]

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Resampling in the interior square and applying the origin estimate -/

/-- A representative of the exterior data of t. The assignment on t itself
is erased, so this boundary map does not read the resampled coordinates. -/
def outerData (s t : Finset Point) (η : Env) (σ : Spins s) : Env :=
  put t (allPlus t) (put s σ η)

theorem outer_rule (s t : Finset Point) (η : Env) :
    BoundaryRule s t η (outerData s t η) := by
  constructor
  · intro σ u hu
    exact put_out _ _ hu.1
  · intro σ τ h
    funext u
    unfold outerData
    by_cases hu : u ∈ t
    · rw [put_in _ _ hu, put_in _ _ hu]
    · rw [put_out _ _ hu, put_out _ _ hu, h u hu]

theorem resample_sandwich (m : Model) {s t : Finset Point} (ht : t ⊆ s)
    (η : Env) {x : Point} (hx : x ∈ t) :
    plus m t bottomSpin x ≤ plus m s η x ∧ plus m s η x ≤ plus m t topSpin x := by
  rw [resample_plus m ht hx η _ (outer_rule s t η)]
  have const_mean (c : ℝ) : ∑ σ, law m s η σ * c = c := by
    rw [← sum_mul, law_total, one_mul]
  constructor
  · refine (const_mean _).symm.trans_le ?_
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (plus_mono _ _ _ (bottom_le _)) (law_pos _ _ _ σ).le
  · refine le_trans ?_ (const_mean _).le
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (plus_mono _ _ _ (le_topSpin _)) (law_pos _ _ _ σ).le

/-- Expectation of the ±1 spin at x. -/
def magnetization (m : Model) (s : Finset Point) (η : Env) (x : Point) : ℝ :=
  ∑ σ, law m s η σ * spin (put s σ η) x

theorem magnetization_eq (m : Model) (s : Finset Point) (η : Env) (x : Point) :
    magnetization m s η x = 2*plus m s η x - 1 := by
  have h (σ : Spins s) : law m s η σ * spin (put s σ η) x =
      2 * (law m s η σ * plusBit x (put s σ η)) - law m s η σ := by
    cases hσ : put s σ η x <;> simp [spin,plusBit,hσ]
    ring
  unfold magnetization plus
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,law_total]

/-- Equation (2) only at the origin of Qₙ. No translated or set-valued
version of this input is used. -/
def SquareEstimate (m : Model) (a C₀ : ℝ) : Prop :=
  ∀ n : ℕ,
    magnetization m (square 0 n) topSpin 0 - magnetization m (square 0 n) bottomSpin 0 ≤
      C₀ * exp (-a*(n:ℝ))

theorem square_gap {m : Model} {a C₀ : ℝ} (h2 : SquareEstimate m a C₀)
    (x : Point) (n : ℕ) :
    plus m (square x n) topSpin x - plus m (square x n) bottomSpin x ≤
      (C₀/2) * exp (-a*(n:ℝ)) := by
  have ht : plus m (square x n) topSpin x = plus m (square 0 n) topSpin 0 :=
    plus_square_shift m x n true
  have hb : plus m (square x n) bottomSpin x = plus m (square 0 n) bottomSpin 0 :=
    plus_square_shift m x n false
  rw [ht,hb]
  have h := h2 n
  rw [magnetization_eq,magnetization_eq] at h
  linarith

theorem site_gap {m : Model} {a C₀ : ℝ} (h2 : SquareEstimate m a C₀)
    {s : Finset Point} {x : Point} (hx : x ∈ s) :
    plus m s topSpin x - plus m s bottomSpin x ≤
      (C₀/2 * exp a) * exp (-a*(depth s x:ℝ)) := by
  let n := depth s x - 1
  have hsub := depth_square hx
  have ht := (resample_sandwich m hsub topSpin (center_mem x n)).2
  have hb := (resample_sandwich m hsub bottomSpin (center_mem x n)).1
  have hn : (n:ℝ) = (depth s x:ℝ)-1 := by
    unfold n
    rw [Nat.cast_sub (depth_pos hx), Nat.cast_one]
  refine ((sub_le_sub ht hb).trans (square_gap h2 x n)).trans_eq ?_
  rw [hn, mul_assoc, ← exp_add]
  congr 2
  ring

/-- Equation (2) implies equation (3), with a₁ = a and C₁ = C₀ exp(a)/2.
The argument applies to every finite domain and every subset, including ∅. -/
theorem eq2_implies_eq3 {m : Model} {a C₀ : ℝ} (h2 : SquareEstimate m a C₀) :
    SetEstimate m a (C₀/2 * exp a) := by
  intro s F hf η ζ
  refine (tv_le_extremes m s F η ζ).trans ?_
  rw [mul_sum]
  exact sum_le_sum (fun _ hu => site_gap h2 (hf hu))

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## End-to-end implication and endpoint checks -/

theorem set_estimate_of_eq2 (m : Model)
    (h2 : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ a C₁ : ℝ, 0 < a ∧ 0 < C₁ ∧ SetEstimate m a C₁ := by
  obtain ⟨a,C₀,ha,hC,h⟩ := h2
  exact ⟨a,C₀/2 * exp a,ha,by positivity,eq2_implies_eq3 h⟩

/-- The full conclusion of Lemma 3 with only equation (2) as input.
The hypothesis and both output bounds use the Gibbs probabilities of Batch 02. -/
theorem lemma3_of_eq2 (m : Model)
    (h2 : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ C₂ a₂ M : ℝ, 0 < C₂ ∧ 0 < a₂ ∧ 0 < M ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 4*(ℓ+1) < L →
      let U := volume o z r ℓ
      ∀ y : Point, Rim U y → ∀ η ζ : Env, AgreeOff U y η ζ →
        (∀ x ∈ U, let D : ℝ := supNorm (x-y)
                  |plus m U η x - plus m U ζ x| ≤ C₂ * exp (-a₂*D / log (D+2))) ∧
        (∑ x ∈ U, |plus m U η x - plus m U ζ x|) ≤ M :=
  lemma3 m (set_estimate_of_eq2 m h2)

/-- An input statement restricted to n ≥ 1 suffices too. This covers depth
one by enlarging the constant, independently of the model parameters. -/
theorem include_radius_zero {m : Model} {a C₀ : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n →
      magnetization m (square 0 n) topSpin 0 - magnetization m (square 0 n) bottomSpin 0 ≤
        C₀ * exp (-a*(n:ℝ))) : SquareEstimate m a (max C₀ 2) := by
  intro n
  cases n with
  | zero =>
    rw [magnetization_eq,magnetization_eq,Nat.cast_zero,mul_zero,exp_zero,mul_one]
    apply le_trans _ (le_max_right _ _)
    linarith only [(plus_range m (square 0 0) topSpin 0).2,
      (plus_range m (square 0 0) bottomSpin 0).1]
  | succ n =>
    exact (h _ (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)

/-- At β=0 the hypothesis holds without any external estimate. -/
theorem zero_beta_square (m : Model) (hβ : m.β = 0) : SquareEstimate m 1 1 := by
  intro n
  let s := square (0 : Point) n
  have hn : (0 : Point) ∈ s := center_mem _ _
  have hw : weight m s topSpin = weight m s bottomSpin := by
    funext σ
    simp [weight,score,hβ]
  have hp : magnetization m s topSpin 0 = magnetization m s bottomSpin 0 := by
    unfold magnetization
    refine sum_congr rfl ?_
    intro σ _
    rw [law,law,partition,partition,hw,spin,spin,put_in _ _ hn,put_in _ _ hn]
  change magnetization m s topSpin 0 - magnetization m s bottomSpin 0 ≤ _
  rw [hp,sub_self]
  positivity

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Reverse check of the constants

Taking the singleton marginal at the origin of Qₙ recovers exactly the
original coefficient for every n ≥ 0.
-/

theorem center_depth (n : ℕ) : depth (square 0 n) 0 = n+1 := by
  have hb : ∀ v ∈ square 0 n, supNorm v ≤ (n:ℤ) := by
    intro v hv
    simpa only [sub_zero] using mem_square.mp hv
  obtain ⟨v,hv,he⟩ := nearest_exterior (Γ := fun v => v ∈ square 0 n)
    (center_mem 0 n) hb
  have hl : (n:ℤ) < supNorm v := by
    by_contra! h
    exact hv.1 (mem_square.mpr (by rwa [sub_zero]))
  have hs : supNorm (0-v) = supNorm v := by
    simp [supNorm]
  change supNorm (0-v) = (depth (square 0 n) 0:ℤ) at he
  have hr : Rim (square 0 n) ((n:ℤ)+1,0) := by
    refine ⟨?_,((n:ℤ),0),?_,?_⟩
    · change ((n:ℤ)+1,0) ∉ square 0 n
      rw [mem_square,sub_zero]
      simp only [supNorm,abs_eq_max_neg]
      omega
    · exact mem_square.mpr (by simp [supNorm])
    · simp [Neighbors,l1]
  have hu := depth_le 0 hr
  simp only [supNorm,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,abs_eq_max_neg] at hu
  omega

theorem projected_magnetization (m : Model) (s F : Finset Point) {x : Point}
    (hx : x ∈ F) (η : Env) :
    magnetization m s η x =
      ∑ f, projected m s η F f * (if f ⟨x,hx⟩ then (1:ℝ) else -1) := by
  unfold magnetization projected
  simp only [sum_mul]
  rw [sum_comm (s := univ (α := Spins F))]
  refine sum_congr rfl ?_
  intro σ _
  simp only [ite_mul,zero_mul,Fintype.sum_ite_eq]
  rfl

theorem magnetization_difference_le (m : Model) (s F : Finset Point) {x : Point}
    (hx : x ∈ F) (η ζ : Env) :
    magnetization m s η x - magnetization m s ζ x ≤
      ∑ f, |projected m s η F f - projected m s ζ F f| := by
  rw [projected_magnetization m s F hx,projected_magnetization m s F hx,← sum_sub_distrib]
  refine sum_le_sum ?_
  intro f _
  rw [← sub_mul]
  split
  · rw [mul_one]
    exact le_abs_self _
  · rw [mul_neg_one]
    exact neg_le_abs _

theorem eq3_implies_eq2 {m : Model} {a C₀ : ℝ}
    (h3 : SetEstimate m a (C₀/2 * exp a)) : SquareEstimate m a C₀ := by
  intro n
  have hs : ({0} : Finset Point) ⊆ square 0 n := singleton_subset_iff.mpr (center_mem _ _)
  have ht := h3 (square 0 n) {0} hs topSpin bottomSpin
  rw [sum_singleton] at ht
  have hd : edgeDist (fun u => u ∈ square 0 n) 0 = n+1 := center_depth n
  rw [hd,Nat.cast_add,Nat.cast_one,mul_assoc,← exp_add,
    show a + -a * ((n:ℝ)+1) = -a*(n:ℝ) by ring] at ht
  have hm := magnetization_difference_le m (square 0 n) {0} (mem_singleton_self 0)
    topSpin bottomSpin
  linarith only [ht,hm]

theorem square_iff_set (m : Model) (a C₀ : ℝ) :
    SquareEstimate m a C₀ ↔ SetEstimate m a (C₀/2 * exp a) :=
  ⟨eq2_implies_eq3,eq3_implies_eq2⟩

end
end IsingGraphBalls.Gibbs

-- Axiom reports for the principal statements.
#print axioms IsingGraphBalls.Gibbs.law_holley
#print axioms IsingGraphBalls.Gibbs.expectation_mono
#print axioms IsingGraphBalls.Gibbs.tv_le_extremes
#print axioms IsingGraphBalls.Gibbs.translate_plus
#print axioms IsingGraphBalls.Gibbs.depth_square
#print axioms IsingGraphBalls.Gibbs.resample_sandwich
#print axioms IsingGraphBalls.Gibbs.eq2_implies_eq3
#print axioms IsingGraphBalls.Gibbs.lemma3_of_eq2
#print axioms IsingGraphBalls.Gibbs.include_radius_zero
#print axioms IsingGraphBalls.Gibbs.zero_beta_square
#print axioms IsingGraphBalls.Gibbs.square_iff_set
