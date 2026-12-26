import IsingGraphBalls_B04
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Graph balls on the Ising torus, Batch 05. Slow mixing at zero field

Section 4 of *Rapid mixing on graph balls of the two-dimensional Ising torus* (v4).
The critical-point input is `FiniteSetCriterion`, an explicit least upper bound.
No assumption on square mixing is used for the lower bound.

* `phi_ge_one` includes the critical point by continuity. The free Gibbs law,
  a one-edge tilt, comparison and the outgoing edge count give `mag_lower`.
* `minus_distance` transports the dynamics back to the torus for L ≥ 2R+5.
* `spread_at_depth` bounds propagation by a discrete scan recursion followed
  by Poisson summation. At time (R+1)/64 the error is at most 4^(-(R+1)).
* `mixTime_mem` and `quarter_time` handle the real infimum and TV iteration.
* `explicit_lower` gives the constant log(2)/448. `section_four` quantifies
  over every R ≥ 1, every L ≥ 2R+5 and every center.
* `not_uniform_polylog` rules out every fixed nonnegative real exponent.
  For the converse in `polylog_iff`, (2) is assumed in the rapid regime.

Lean 4.37.1. Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Free boundary conditions and the finite-set function -/

variable {s : Finset Point} {x y : Point}

/-- Count each edge leaving the set once, from inside to outside. -/
def outgoing (s : Finset Point) : Finset (Point × Point) :=
  (links s).filter fun e => e.2 ∉ s

theorem mem_outgoing {e : Point × Point} :
    e ∈ outgoing s ↔ e.1 ∈ s ∧ e.2 ∉ s ∧ Neighbors e.1 e.2 := by
  rw [outgoing,mem_filter,mem_links]
  exact ⟨fun h => ⟨h.1.2.resolve_right h.2,h.2,h.1.1⟩,fun h => ⟨⟨h.2.2,.inl h.1⟩,h.2.1⟩⟩

def valAt (σ : Spins s) (x : Point) : ℝ := spin (put s σ bottomSpin) x

theorem val_in (σ : Spins s) (hx : x ∈ s) :
    valAt σ x = physical (σ ⟨x,hx⟩) := by rw [valAt,spin,put_in _ _ hx]; rfl

def innerBonds (s : Finset Point) := (links s).filter fun e => e.1 ∈ s ∧ e.2 ∈ s

/-- The factor 1/2 accounts for the two orientations of internal bonds. -/
def freeLog (b : ℝ) (σ : Spins s) :=
  b/2 * ∑ e ∈ innerBonds s, valAt σ e.1 * valAt σ e.2

def freeZ (b : ℝ) (s : Finset Point) := ∑ σ : Spins s, exp (freeLog b σ)

def freeLaw (b : ℝ) (σ : Spins s) := exp (freeLog b σ) / freeZ b s

def corr (b : ℝ) (s : Finset Point) (x : Point) :=
  ∑ σ : Spins s, freeLaw b σ * (valAt σ 0 * valAt σ x)

def phi (J β : ℝ) (s : Finset Point) : ℝ :=
  ∑ e ∈ outgoing s, Real.tanh (β*J) * corr (β*J) s e.1

theorem freeZ_pos (b : ℝ) (s : Finset Point) : 0 < freeZ b s :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem freeLaw_pos (b : ℝ) (σ : Spins s) : 0 < freeLaw b σ :=
  div_pos (exp_pos _) (freeZ_pos _ _)

theorem free_total (b : ℝ) (s : Finset Point) : ∑ σ : Spins s, freeLaw b σ = 1 := by
  simp only [freeLaw,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (freeZ_pos b s).ne'

theorem continuous_phi (J : ℝ) (s : Finset Point) : Continuous fun β => phi J β s := by
  have hc : Continuous (fun β : ℝ => β*J) := continuous_id.mul continuous_const
  have hw (σ : Spins s) : Continuous fun β : ℝ => exp (freeLog (β*J) σ) :=
    Real.continuous_exp.comp ((hc.div_const 2).mul continuous_const)
  have hz : Continuous (fun β : ℝ => freeZ (β*J) s) :=
    continuous_finsetSum _ (fun σ _ => hw σ)
  have ht : Continuous fun β : ℝ => Real.tanh (β*J) := by
    simp only [Real.tanh_eq]
    exact ((Real.continuous_exp.comp hc).sub (Real.continuous_exp.comp hc.neg)).div ((Real.continuous_exp.comp hc).add (Real.continuous_exp.comp hc.neg))
      (fun _ => (add_pos (exp_pos _) (exp_pos _)).ne')
  apply continuous_finsetSum
  intro e _
  apply ht.mul
  unfold corr
  exact continuous_finsetSum _ fun σ _ =>
    ((hw σ).div hz (fun _ => (freeZ_pos _ _).ne')).mul continuous_const

/-- External input. The critical inverse temperature is the least upper
bound of the temperatures witnessed by a strict finite-set inequality. -/
def FiniteSetCriterion (J βc : ℝ) : Prop :=
  IsLUB {b : ℝ | 0 ≤ b ∧ ∃ s : Finset Point, 0 ∈ s ∧ phi J b s < 1} βc

def AtOrAbove (m : Model) : Prop := ∀ s : Finset Point, 0 ∈ s → 1 ≤ phi m.J m.β s

/-- The endpoint is included by finite-volume continuity. -/
theorem phi_ge_one (m : Model) {βc : ℝ} (crit : FiniteSetCriterion m.J βc)
    (hβ : βc ≤ m.β) : AtOrAbove m := by
  intro s h0
  by_contra! h
  have ho : IsOpen {b : ℝ | phi m.J b s < 1} := isOpen_lt (continuous_phi _ _) continuous_const
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp ho m.β h
  have hm : m.β + ε/2 ∈ Metric.ball m.β ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have he : m.β + ε/2 ≤ βc :=
    crit.1 (show m.β + ε/2 ∈ {b : ℝ | 0 ≤ b ∧ ∃ s : Finset Point, 0 ∈ s ∧ phi m.J b s < 1}
      from ⟨by linarith [m.beta_nonneg],s,h0,hb hm⟩)
  linarith

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Spin reversal and a single boundary field -/

variable {s : Finset Point} {x : Point}

def reverseSpin (σ : Spins s) : Spins s := fun i => !(σ i)

theorem rev_twice (s : Finset Point) : Function.Involutive (@reverseSpin s) := by
  intro σ
  funext i
  simp [reverseSpin]

theorem val_reverse (σ : Spins s) (hx : x ∈ s) : valAt (reverseSpin σ) x = -valAt σ x := by
  rw [val_in _ hx,val_in _ hx]
  cases h : σ ⟨x,hx⟩ <;> simp [physical,reverseSpin,h]

theorem freeLog_reverse (b : ℝ) (σ : Spins s) :
    freeLog b (reverseSpin σ) = freeLog b σ := by
  unfold freeLog
  congr 1
  apply sum_congr rfl
  intro e he
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
  rw [val_reverse _ h₁,val_reverse _ h₂,neg_mul_neg]

theorem free_zero (b : ℝ) (hx : x ∈ s) :
    ∑ σ : Spins s, freeLaw b σ * valAt σ x = 0 := by
  let f := fun σ : Spins s => freeLaw b σ * valAt σ x
  have h : ∑ σ, f σ = ∑ σ, -f σ := by
    refine Fintype.sum_equiv ((rev_twice s).toPerm _) f (fun σ => -f σ) ?_
    intro σ
    change f σ = -f (reverseSpin σ)
    simp [f,freeLaw,freeLog_reverse,val_reverse _ hx]
  rw [sum_neg_distrib] at h
  change ∑ σ, f σ = 0
  linarith

def tilt (b : ℝ) (x : Point) (σ : Spins s) : ℝ :=
  freeLaw b σ * (1 + Real.tanh b * valAt σ x)

def tiltZ (b : ℝ) (s : Finset Point) : ℝ := freeZ b s * ((exp b + exp (-b))/2)

theorem tiltZ_pos (b : ℝ) (s : Finset Point) : 0 < tiltZ b s :=
  mul_pos (freeZ_pos b s) (by positivity)

theorem tilt_exp (b : ℝ) (x : Point) (σ : Spins s) :
    tilt b x σ = exp (freeLog b σ + b * valAt σ x) / tiltZ b s := by
  have hz := freeZ_pos b s
  have he := add_pos (exp_pos b) (exp_pos (-b))
  rw [tilt,freeLaw,tiltZ,Real.tanh_eq,exp_add]
  unfold valAt spin
  split
  · rw [mul_one]
    field_simp
    ring
  · rw [mul_neg_one]
    field_simp
    ring

theorem tilt_pos (b : ℝ) (x : Point) (σ : Spins s) : 0 < tilt b x σ := by
  rw [tilt_exp]
  exact div_pos (exp_pos _) (tiltZ_pos _ _)

theorem tilt_total (b : ℝ) (hx : x ∈ s) : ∑ σ : Spins s, tilt b x σ = 1 := by
  have eq (σ : Spins s) :
      tilt b x σ = freeLaw b σ + Real.tanh b * (freeLaw b σ * valAt σ x) := by
    unfold tilt; ring
  simp only [eq,sum_add_distrib,← mul_sum,free_total,free_zero b hx,mul_zero,add_zero]

/-- The magnetization obtained by tilting a single outgoing edge is
exactly the corresponding term of the finite-set function. -/
theorem tilt_identity (b : ℝ) (h0 : (0:Point) ∈ s) (x : Point) :
    ∑ σ : Spins s, tilt b x σ * valAt σ 0 = Real.tanh b * corr b s x := by
  have eq (σ : Spins s) :
      tilt b x σ * valAt σ 0 = freeLaw b σ * valAt σ 0 +
        Real.tanh b * (freeLaw b σ * (valAt σ 0 * valAt σ x)) := by unfold tilt; ring
  simp only [eq,sum_add_distrib,← mul_sum,free_zero b h0,zero_add,corr]

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Separating internal energy from the outgoing edge fields -/
variable {s : Finset Point} {x : Point}

theorem val_top (σ : Spins s) (hx : x ∈ s) :
    spin (put s σ topSpin) x = valAt σ x := by
  rw [valAt,spin,spin,put_in _ _ hx,put_in _ _ hx]

theorem link_reverse {e : Point × Point} (h : e ∈ links s) : e.swap ∈ links s := by
  obtain ⟨ha,hb⟩ := mem_links.mp h
  exact mem_links.mpr ⟨neighbor_symm ha,hb.symm⟩

theorem sum_flip_links (s : Finset Point) (f : Point × Point → ℝ) :
    ∑ e ∈ links s, f e.swap = ∑ e ∈ links s, f e :=
  sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) (fun _ he => link_reverse he)
    (fun _ he => link_reverse he) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem bond_decomp (σ : Spins s) :
    ∑ e ∈ links s, bond (put s σ topSpin) e =
      (∑ e ∈ innerBonds s, valAt σ e.1 * valAt σ e.2) +
        2 * ∑ e ∈ outgoing s, valAt σ e.1 := by
  let f := fun e : Point × Point => if e.2 ∉ s then valAt σ e.1 else 0
  rw [innerBonds,outgoing,sum_filter,sum_filter,two_mul]
  change _ = _ + ((∑ e ∈ links s, f e) + (∑ e ∈ links s, f e))
  conv_rhs => rhs; rhs; rw [← sum_flip_links s f]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have h := (mem_links.mp he).2
  by_cases ha : e.1 ∈ s
  · by_cases hb : e.2 ∈ s
    · simp [bond,f,ha,hb,val_top _ ha,val_top _ hb]
    · have h₀ : spin (put s σ topSpin) e.2 = 1 := by simp [spin,put_out _ _ hb,topSpin]
      simp [bond,f,ha,hb,val_top _ ha,h₀]
  · have hb := h.resolve_left ha
    have h₀ : spin (put s σ topSpin) e.1 = 1 := by simp [spin,put_out _ _ ha,topSpin]
    simp [bond,f,ha,hb,val_top _ hb,h₀]

theorem score_plus (m : Model) (h : m.h = 0) (σ : Spins s) :
    score m s (put s σ topSpin) =
      freeLog (m.β*m.J) σ + m.β*m.J * ∑ e ∈ outgoing s, valAt σ e.1 := by
  rw [score,h,bond_decomp,freeLog]
  ring

theorem flip_all (σ : Spins s) (u : Point) :
    spin (put s (reverseSpin σ) bottomSpin) u = -spin (put s σ topSpin) u := by
  by_cases hu : u ∈ s
  · rw [val_top _ hu]
    exact val_reverse σ hu
  · simp [spin,put_out _ _ hu,bottomSpin,topSpin]

theorem weight_flip (m : Model) (h : m.h = 0) (σ : Spins s) :
    weight m s bottomSpin (reverseSpin σ) = weight m s topSpin σ := by
  have he (e : Point × Point) :
      bond (put s (reverseSpin σ) bottomSpin) e = bond (put s σ topSpin) e := by
    rw [bond,bond,flip_all,flip_all,neg_mul_neg]
  simp only [weight,score,h,mul_zero,zero_mul,he]

theorem magnetization_flip (m : Model) (h : m.h = 0) (s : Finset Point) (x : Point) :
    magnetization m s bottomSpin x = -magnetization m s topSpin x := by
  have he : partition m s bottomSpin = partition m s topSpin :=
    (Fintype.sum_equiv ((rev_twice s).toPerm _) (weight m s topSpin) (weight m s bottomSpin)
      (fun σ => (weight_flip m h σ).symm)).symm
  unfold magnetization
  rw [← sum_neg_distrib]
  symm
  refine Fintype.sum_equiv ((rev_twice s).toPerm _) _ _ ?_
  intro σ
  change -(law m s topSpin σ * spin (put s σ topSpin) x) =
    law m s bottomSpin (reverseSpin σ) * spin (put s (reverseSpin σ) bottomSpin) x
  rw [law,law,he,weight_flip m h,flip_all,mul_neg]

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Holley comparison of one boundary field and all positive fields -/
variable {s : Finset Point} {e : Point × Point}

theorem val_mono (x : Point) : Monotone (fun σ : Spins s => valAt σ x) := by
  intro σ τ h
  have hh := put_mono h (le_refl bottomSpin) x
  change valAt σ x ≤ valAt τ x
  unfold valAt spin
  generalize put s σ bottomSpin x = b, put s τ bottomSpin x = c at *
  cases b <;> cases c <;> norm_num at *
  exact Bool.noConfusion (Bool.le_iff_imp.mp hh rfl)

theorem score_rest (m : Model) (h : m.h = 0) (he : e ∈ outgoing s) (σ : Spins s) :
    freeLog (m.β*m.J) σ + m.β*m.J * valAt σ e.1 =
      score m s (put s σ topSpin) -
        m.β*m.J * ∑ a ∈ (outgoing s).erase e, valAt σ a.1 := by
  rw [score_plus m h,sum_erase_eq_sub he]
  ring

theorem tilt_holley (m : Model) (h : m.h = 0) (he : e ∈ outgoing s) (σ τ : Spins s) :
    tilt (m.β*m.J) e.1 σ * law m s topSpin τ ≤
    tilt (m.β*m.J) e.1 (σ ⊓ τ) * law m s topSpin (σ ⊔ τ) := by
  have h₁ := score_supermodular m s (put s σ topSpin) (put s τ topSpin)
  rw [← put_meet σ τ (le_refl topSpin),← put_join σ τ (le_refl topSpin)] at h₁
  have h₂ : (∑ a ∈ (outgoing s).erase e, valAt (σ ⊓ τ) a.1) ≤
      ∑ a ∈ (outgoing s).erase e, valAt σ a.1 :=
    sum_le_sum fun a _ => val_mono a.1 inf_le_left
  rw [tilt_exp,tilt_exp,score_rest m h he,score_rest m h he,law,law,weight,weight,
    div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (tiltZ_pos _ _).le (partition_pos _ _ _).le)
  apply exp_le_exp.mpr
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)]

theorem single_le_plus (m : Model) (h : m.h = 0) (h0 : (0:Point) ∈ s) (he : e ∈ outgoing s) :
    Real.tanh (m.β*m.J) * corr (m.β*m.J) s e.1 ≤ magnetization m s topSpin 0 := by
  let g := fun σ : Spins s => valAt σ 0 + 1
  have hg : 0 ≤ g := by
    intro σ
    change 0 ≤ valAt σ 0 + 1
    unfold valAt spin
    split <;> norm_num
  have hm : Monotone g := fun _ _ hu => add_le_add (val_mono 0 hu) le_rfl
  have ht := tilt_total (m.β*m.J) (mem_outgoing.mp he).1
  have H := holley (tilt (m.β*m.J) e.1) (law m s topSpin) g hg
    (fun σ => (tilt_pos _ _ _).le) (fun σ => (law_pos _ _ _ _).le) hm
    (ht.trans (law_total _ _ _).symm) (tilt_holley m h he)
  have et (f : Spins s → ℝ) :
      (∑ σ, g σ * f σ) = (∑ σ, f σ * valAt σ 0) + ∑ σ, f σ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by unfold g; ring
  rw [et,et,ht,law_total,tilt_identity _ h0] at H
  simpa only [magnetization,val_top _ h0,add_le_add_iff_right] using H

theorem boundary_lower (m : Model) (h : m.h = 0) (h0 : (0:Point) ∈ s)
    (hs : 1 ≤ phi m.J m.β s) :
    1 ≤ (outgoing s).card * magnetization m s topSpin 0 := by
  have ht := sum_le_sum (s := outgoing s) fun _ he => single_le_plus m h h0 he
  rw [sum_const,nsmul_eq_mul] at ht
  exact hs.trans ht

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Exact edge boundary of a planar diamond -/
variable {R : ℕ} {u v : Point}

def diamond (R : ℕ) : Finset Point := (square 0 R).filter fun u => l1 u ≤ (R:ℤ)

theorem sup_le_taxicab (u : Point) : supNorm u ≤ l1 u := by
  simp only [supNorm,l1,abs_eq_max_neg]
  omega

@[simp] theorem mem_diamond : u ∈ diamond R ↔ l1 u ≤ (R:ℤ) := by
  rw [diamond,mem_filter,mem_square,sub_zero]
  exact ⟨And.right,fun h => ⟨(sup_le_taxicab _).trans h,h⟩⟩

theorem origin_in (R : ℕ) : (0:Point) ∈ diamond R := mem_diamond.mpr (by simp [l1])

theorem neighbor_step (h : Neighbors u v) : l1 v ≤ l1 u + 1 := by
  simp only [Neighbors,l1,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h ⊢
  omega

def sideEdge (R : ℕ) : Bool × Bool × ℤ → Point × Point
  | (true, true, t)   => (((R:ℤ)-|t|,t),((R:ℤ)-|t|+1,t))
  | (true, false, t)  => ((|t|-(R:ℤ),t),(|t|-(R:ℤ)-1,t))
  | (false, true, t)  => ((t,(R:ℤ)-|t|),(t,(R:ℤ)-|t|+1))
  | (false, false, t) => ((t,|t|-(R:ℤ)),(t,|t|-(R:ℤ)-1))

theorem sideEdge_inj (R : ℕ) : Function.Injective (sideEdge R) := by
  rintro ⟨a,b,t⟩ ⟨c,d,w⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [sideEdge,Prod.mk.injEq] <;> intro he <;>
    simp_all <;> omega

def edgeIndex (R : ℕ) : Finset (Bool × Bool × ℤ) :=
  univ ×ˢ (univ ×ˢ Icc (-(R:ℤ)) R)

theorem edge_membership (R : ℕ) (a : Bool × Bool × ℤ) (ha : a ∈ edgeIndex R) :
    sideEdge R a ∈ outgoing (diamond R) := by
  obtain ⟨p,q,t⟩ := a
  simp [edgeIndex] at ha
  have ht : |t| ≤ (R:ℤ) := abs_le.mpr ha
  cases p <;> cases q <;>
    simp only [sideEdge,mem_outgoing,mem_diamond,Neighbors,l1,Prod.fst_sub,Prod.snd_sub,
      sub_self,abs_eq_max_neg] at * <;> omega

theorem edge_surj (R : ℕ) (e : Point × Point) (he : e ∈ outgoing (diamond R)) :
    ∃ a, ∃ _ : a ∈ edgeIndex R, sideEdge R a = e := by
  obtain ⟨⟨x,y⟩,v⟩ := e
  obtain ⟨hx,hy,h⟩ := mem_outgoing.mp he
  change Neighbors (x,y) v at h
  have hn := mem_nbrs.mpr h
  change (x,y) ∈ diamond R at hx
  change v ∉ diamond R at hy
  simp only [mem_diamond,l1,abs_eq_max_neg] at hx
  simp only [nbrs,mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · refine ⟨(true,true,y),?_,?_⟩ <;>
      simp only [mem_diamond,edgeIndex,mem_product,mem_univ,mem_Icc,l1,sideEdge,Prod.mk.injEq,
        abs_eq_max_neg,true_and,and_true] at hy ⊢ <;> omega
  · refine ⟨(true,false,y),?_,?_⟩ <;>
      simp only [mem_diamond,edgeIndex,mem_product,mem_univ,mem_Icc,l1,sideEdge,Prod.mk.injEq,
        abs_eq_max_neg,true_and,and_true] at hy ⊢ <;> omega
  · refine ⟨(false,true,x),?_,?_⟩ <;>
      simp only [mem_diamond,edgeIndex,mem_product,mem_univ,mem_Icc,l1,sideEdge,Prod.mk.injEq,
        abs_eq_max_neg,true_and] at hy ⊢ <;> omega
  · refine ⟨(false,false,x),?_,?_⟩ <;>
      simp only [mem_diamond,edgeIndex,mem_product,mem_univ,mem_Icc,l1,sideEdge,Prod.mk.injEq,
        abs_eq_max_neg,true_and] at hy ⊢ <;> omega

theorem edge_count (R : ℕ) : (outgoing (diamond R)).card = 8*R+4 := by
  have he : (edgeIndex R).card = (outgoing (diamond R)).card :=
    card_bij (fun a _ => sideEdge R a) (edge_membership R)
      (fun _ _ _ _ h => sideEdge_inj R h) (edge_surj R)
  rw [← he,edgeIndex,card_product,card_product,card_univ,Fintype.card_bool,Int.card_Icc]
  omega

def mag (m : Model) (R : ℕ) := magnetization m (diamond R) topSpin 0

theorem mag_lower (m : Model) (h : m.h = 0) (hc : AtOrAbove m) (R : ℕ) :
    1 / (8*(R:ℝ)+4) ≤ mag m R := by
  have hm := boundary_lower m h (origin_in R) (hc _ (origin_in R))
  rw [edge_count] at hm
  push_cast at hm
  exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hm)

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## The active sites and their neighbours in an embedded ball -/
open scoped Classical
variable {L R : ℕ} {o : Torus L}

theorem active_inside (o : Torus L) {u : Point} (hu : u ∈ diamond R) :
    Active o (R+1) (project o u) := by
  have h := (ball_iff o (project o u) R).mpr ⟨u,mem_diamond.mp hu,rfl⟩
  exact ⟨Or.inl h, fun y hy => Or.inr ⟨project o u,h,hy⟩⟩

theorem outward_step (u : Point) : ∃ v, Neighbors u v ∧ l1 v = l1 u + 1 := by
  obtain ⟨x,y⟩ := u
  by_cases h : 0 ≤ x
  · exact ⟨(x+1,y),by simp [Neighbors,l1],by simp only [l1,abs_eq_max_neg]; omega⟩
  · exact ⟨(x-1,y),by simp [Neighbors,l1],by simp only [l1,abs_eq_max_neg]; omega⟩

theorem active_surj (hw : 2*R+5 ≤ L) (i : Site o (R+1)) :
    ∃ u ∈ diamond R, project o u = i.val := by
  obtain ⟨u,hu,he⟩ := (ball_iff o _ (R+1)).mp i.property.1
  obtain ⟨v,hv,hstep⟩ := outward_step u
  have hn : Adj i.val (project o v) := he ▸ adj_project o hv
  obtain ⟨w,hw',hwe⟩ := (ball_iff o _ (R+1)).mp (i.property.2 _ hn)
  have e : w = v := project_inj (w := (R:ℤ)+2) (by omega)
    ((sup_le_taxicab w).trans (by omega)) ((sup_le_taxicab v).trans (by omega)) hwe
  exact ⟨u,mem_diamond.mpr (by rw [e] at hw'; omega),he⟩

def projectSite (o : Torus L) (R : ℕ) (u : ↥(diamond R)) : Site o (R+1) :=
  ⟨project o u.val,active_inside _ u.property⟩

def identify (o : Torus L) (R : ℕ) (hw : 2*R+5 ≤ L) : ↥(diamond R) ≃ Site o (R+1) :=
  Equiv.ofBijective (projectSite o R) (by
    constructor
    · intro u v h
      apply Subtype.ext
      exact project_inj (by omega : 2*(R:ℤ) < L)
        ((sup_le_taxicab _).trans (mem_diamond.mp u.property))
        ((sup_le_taxicab _).trans (mem_diamond.mp v.property))
        (show project o u.val = project o v.val from congrArg Subtype.val h)
    · intro i
      obtain ⟨u,hu,h⟩ := active_surj hw i
      exact ⟨⟨u,hu⟩,Subtype.ext h⟩)

theorem projected_rim (hw : 2*R+5 ≤ L) (o : Torus L)
    {v : Point} (hv : Rim (diamond R) v) :
    Ball o (R+1) (project o v) ∧ ¬Active o (R+1) (project o v) := by
  obtain ⟨u,hu,hn⟩ := hv.2
  have h : l1 v ≤ (R:ℤ)+1 := (neighbor_step hn).trans (add_le_add_left (mem_diamond.mp hu) _)
  refine ⟨(ball_iff _ _ _).mpr ⟨v,by omega,rfl⟩,?_⟩
  intro ha
  obtain ⟨w,hw',e⟩ := active_surj hw (⟨_,ha⟩ : Site o (R+1))
  have he : w = v := project_inj (by omega : 2*((R:ℤ)+1)<L)
    ((sup_le_taxicab w).trans ((mem_diamond.mp hw').trans (by omega)))
    ((sup_le_taxicab v).trans h) (show project o w = project o v from e)
  exact hv.1 (he ▸ hw')

theorem sum_neighbors (hw : 2*R+5 ≤ L) {u : Point} (hu : u ∈ diamond R)
    (f : Torus L → ℝ) :
    ∑ v ∈ nbrs u, f (project o v) = ∑ b ∈ near (project o u), f b := by
  have h := (sup_le_taxicab u).trans (mem_diamond.mp hu)
  refine sum_bij (fun v _ => project o v) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hv => mem_near.mpr (adj_project o (mem_nbrs.mp hv))
  · exact fun _ ha _ hb => project_inj (by omega : 2*((R:ℤ)+1) < L)
      (neighbor_window h (mem_nbrs.mp ha)) (neighbor_window h (mem_nbrs.mp hb))
  · intro b hb
    obtain ⟨e,he,heq⟩ := mem_near.mp hb
    exact ⟨u+e,mem_nbrs.mpr (by rw [Neighbors,add_sub_cancel_left]; exact he),
      (project_add o u e).trans heq⟩

theorem embedded_p [NeZero L] (m : Model) (hL : 3 ≤ L) (hw : 2*R+5 ≤ L)
    (τ : Outside L) (i : ↥(diamond R)) (x : State (Site o (R+1))) :
    let j := identify o R hw
    (ising m hL o (R+1) τ).p (j i) x =
      (localChain m (diamond R) (fun v => τ (project o v))).p i (pull j.toEmbedding x) := by
  let j := identify o R hw
  let η := fun v => τ (project o v)
  have he (v : Point) (hv : v ∈ nbrs i.val) :
      put (diamond R) (pull j.toEmbedding x) η v = extend τ x (project o v) := by
    by_cases h : v ∈ diamond R
    · rw [put_in _ _ h]
      exact (extend_val τ x (j ⟨v,h⟩)).symm
    · have hn := (projected_rim hw o (v := v)
        ⟨h,i.val,i.property,mem_nbrs.mp hv⟩).2
      rw [put_out _ _ h,extend,dite_eq_right hn]
  have hs : nbrSum (extend τ x) (project o i.val) =
      ∑ v ∈ nbrs i.val, spin (put _ (pull j.toEmbedding x) η) v := by
    unfold nbrSum
    rw [← sum_neighbors (o := o) hw i.property (fun b => physical (extend τ x b))]
    apply sum_congr rfl
    intro v hv
    rw [spin,he v hv]
    rfl
  change logistic (m.β*m.h + m.β*m.J * nbrSum (extend τ x) (project o i.val)) =
    logistic (latticeField m _ η i (pull j.toEmbedding x))
  rw [hs]
  rfl

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Invariance under an exact relabeling of the sites -/
variable {A : Type} [Fintype A] [DecidableEq A] {D : ℝ}

variable {B : Type} [Fintype B] [DecidableEq B]
variable (p : Chain A D) (q : Chain B D) (j : A ≃ B)

def readEquiv {A B : Type} (e : A ≃ B) : State B ≃ State A :=
  e.symm.arrowCongr (Equiv.refl Bool)

/-- Both systems update corresponding sites with the same conditional probabilities. -/
def SameUpdates : Prop := ∀ i x, q.p (j i) x = p.p i (readEquiv j x)

theorem same_mass (h : SameUpdates p q j) (x : State B) :
    q.π x = p.π (readEquiv j x) := by
  have hm : q.Matches j.toEmbedding (fun _ => p.π) := by
    intro i u
    exact (h i u).trans (p.ratio i _)
  have he (y : State B) : q.π x / p.π (readEquiv j x) = q.π y / p.π (readEquiv j y) := by
    refine q.ratio_const j.toEmbedding (fun _ => p.π) (fun _ u => p.pos u) hm ?_
    intro b hb
    exact (hb ((mem_imageOf _ _).mpr (j.surjective b))).elim
  have hs := sum_congr (s₁ := univ) rfl fun y _ =>
    (div_eq_div_iff (p.pos _).ne' (p.pos _).ne' |>.mp (he y))
  rw [← mul_sum,← sum_mul,(readEquiv j).sum_comp p.π,p.mass,q.mass,one_mul,mul_one] at hs
  exact hs

theorem same_iter (h : SameUpdates p q j) (n : ℕ) (f : Obs A) (x : State B) :
    q.iter n (fun y => f (readEquiv j y)) x = p.iter n f (readEquiv j x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hc : clock B = clock A := by rw [clock,clock,Fintype.card_congr j]
    rw [Chain.iter,Chain.iter,Chain.scan,Chain.scan,hc,ih,← j.sum_comp
      (fun i => q.bath i (q.iter n (fun y => f (readEquiv j y))) x)]
    congr 2
    apply sum_congr rfl
    intro i _
    have he (b : Bool) : readEquiv j (setAt (j i) b x) = setAt i b (readEquiv j x) :=
      pull_set j.toEmbedding i x b
    rw [Chain.bath,Chain.bath,h i x,ih,ih,he,he]

theorem same_kernel (h : SameUpdates p q j) (t : ℝ) (x y : State B) :
    q.kernel t x y = p.kernel t (readEquiv j x) (readEquiv j y) := by
  have he : oneAt y = fun v => oneAt (readEquiv j y) (readEquiv j v) := by
    funext v
    simp [oneAt]
  have hc : clock B = clock A := by rw [clock,clock,Fintype.card_congr j]
  unfold Chain.kernel
  exact tsum_congr fun n => by rw [he,hc,same_iter p q j h n (oneAt (readEquiv j y))]

theorem same_tv (h : SameUpdates p q j) (t : ℝ) (x : State B) :
    q.tv t x = p.tv t (readEquiv j x) := by
  rw [Chain.tv,Chain.tv]
  congr 1
  exact Fintype.sum_equiv (readEquiv j) _ _ fun y => by
    rw [same_kernel p q j h,same_mass p q j h]

theorem same_distance (h : SameUpdates p q j) (t : ℝ) : q.distance t = p.distance t := by
  unfold Chain.distance
  apply le_antisymm
  · refine sup'_le _ _ fun x _ => ?_
    rw [same_tv p q j h]
    exact le_sup' _ (mem_univ _)
  · refine sup'_le _ _ fun x _ => ?_
    obtain ⟨y,rfl⟩ := (readEquiv j).surjective x
    rw [← same_tv p q j h]
    exact le_sup' _ (mem_univ _)

open scoped Classical
variable {L R : ℕ} {o : Torus L}

variable [NeZero L]

theorem embedded_distance (m : Model) (hL : 3 ≤ L) (hw : 2*R+5 ≤ L) (o : Torus L)
    (τ : Outside L) (t : ℝ) :
    (ising m hL o (R+1) τ).distance t =
      (localChain m (diamond R) (fun v => τ (project o v))).distance t :=
  same_distance _ _ (identify o R hw) (fun i x => embedded_p m hL hw τ i x) t

theorem minus_distance (m : Model) (hL : 3 ≤ L) (hw : 2*R+5 ≤ L) (o : Torus L) (t : ℝ) :
    (ising m hL o (R+1) (freeze (o := o) (r := R+1) ⊥)).distance t =
      (localChain m (diamond R) bottomSpin).distance t := by
  rw [embedded_distance m hL hw]
  have he : (fun v => freeze (o := o) (r := R+1) ⊥ (project o v)) = bottomSpin := by
    funext v
    unfold freeze bottomSpin
    split <;> rfl
  rw [he]

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Single-site evolution on the Boolean cube -/

variable {A : Type} [Fintype A] [DecidableEq A] {D : ℝ}

omit [Fintype A] [DecidableEq A] in
theorem bit_bounds (i : A) (x : State A) : 0 ≤ bit i x ∧ bit i x ≤ 1 := by
  unfold bit
  split <;> norm_num

omit [Fintype A] [DecidableEq A] in
theorem bit_incr (i : A) : Monotone (bit i) := by
  intro x y h
  have hh := h i
  unfold bit
  generalize x i = b, y i = c at *
  cases b <;> cases c <;> norm_num at *
  exact Bool.noConfusion (Bool.le_iff_imp.mp hh rfl)

variable (p q : Chain A D)

theorem iter_le {f g : Obs A} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : State A) :
    p.iter n f x ≤ p.iter n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact p.scan_le ih x

theorem iter_unit {f : Obs A} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ) (x : State A) :
    0 ≤ p.iter n f x ∧ p.iter n f x ≤ 1 := by
  constructor
  · simpa only [Chain.iter_const] using iter_le p (f := fun _ => 0) (fun y => (h y).1) n x
  · simpa only [Chain.iter_const] using iter_le p (g := fun _ => 1) (fun y => (h y).2) n x

theorem iter_compare (h : ∀ i x, q.p i x ≤ p.p i x)
    {f : Obs A} (hf : Monotone f) (n : ℕ) (x : State A) :
    q.iter n f x ≤ p.iter n f x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Chain.iter,Chain.iter]
    apply (q.scan_le ih x).trans
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (clock_pos A).le)
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    have h₁ := sub_nonneg.mpr (p.iter_mono n hf (at_le (i := i) (le_refl x) (Bool.false_le true)))
    unfold Chain.bath
    linarith only [mul_nonneg (sub_nonneg.mpr (h i x)) h₁]

theorem scan_bit (i : A) (x : State A) :
    clock A * (p.scan (bit i) x - bit i x) = p.p i x - bit i x := by
  rw [p.generator,sum_eq_single i]
  · simp [Chain.bath,bit]
  · intro a _ ha
    simp only [Chain.bath,bit,at_ne _ _ (Ne.symm ha)]
    ring
  · simp

theorem bit_recursion (i : A) (n : ℕ) (x : State A) :
    clock A * p.iter (n+1) (bit i) x =
      (clock A-1) * p.iter n (bit i) x + p.iter n (p.p i) x := by
  rw [← p.iter_plus n 1,← p.iter_repr n,← p.iter_repr n (bit i),← p.iter_repr n (p.p i),
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  change clock A * (_ * p.scan (bit i) y) = _
  linarith only [congrArg (fun z => p.iter n (oneAt y) x * z) (scan_bit p i y)]

theorem iter_count (s : Finset A) (n : ℕ) (x : State A) :
    p.iter n (inCount s) x = ∑ j ∈ s, p.iter n (bit j) x := by
  rw [← p.iter_repr]
  simp only [inCount,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => p.iter_repr n (bit j) x

/-- A function of spins in s of oscillation at most one has its
increment controlled by the increment of the plus count in s. -/
def Reads (s : Finset A) (f : Obs A) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y

theorem count_minus {s : Finset A} {f : Obs A}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hs : Reads s f) :
    Monotone (fun x => inCount s x - f x) := by
  apply mono_of_edges
  intro i x
  by_cases h : i ∈ s
  · have e : inCount s (setAt i true x) - inCount s (setAt i false x) = 1 := by
      rw [inCount,inCount,← sum_sub_distrib,sum_eq_single i]
      · simp [bit]
      · intro j _ hj
        simp only [bit,at_ne _ _ hj,sub_self]
      · exact fun h' => (h' h).elim
    linarith only [e,(hf (setAt i true x)).2,(hf (setAt i false x)).1]
  · have he (j : A) (hj : j ∈ s) : setAt i false x j = setAt i true x j := by
      have hn : j ≠ i := fun e => h (e ▸ hj)
      rw [at_ne _ _ hn,at_ne _ _ hn]
    have e : inCount s (setAt i false x) = inCount s (setAt i true x) := by
      apply sum_congr rfl
      intro j hj
      rw [bit,bit,he j hj]
    rw [e,hs _ _ he]

def discrepancy (n : ℕ) (i : A) := p.iter n (bit i) ⊤ - q.iter n (bit i) ⊤

theorem increment_bound (h : ∀ i x, q.p i x ≤ p.p i x)
    (n : ℕ) {s : Finset A} {f : Obs A}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hs : Reads s f) :
    p.iter n f ⊤ - q.iter n f ⊤ ≤ ∑ j ∈ s, discrepancy p q n j := by
  have he := iter_compare p q h (count_minus hf hs) n ⊤
  rw [p.iter_sub,q.iter_sub,iter_count,iter_count] at he
  unfold discrepancy
  rw [sum_sub_distrib]
  linarith

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Finite propagation from a local recursion and Poisson uniformization -/
variable {A : Type} [Fintype A] [DecidableEq A] {D : ℝ}

variable (p q : Chain A D) (K : ℕ) (core : ℕ → A → Prop)

/-- A site at depth d+2 reads the same local rule in the two chains.
It depends on at most K sites at depth at least d+1. -/
def InteriorRules : Prop :=
  ∀ d i, core (d+2) i → p.p i = q.p i ∧ ∃ s : Finset A,
    s.card ≤ K ∧ (∀ j ∈ s, core (d+1) j) ∧ Reads s (p.p i)

def major (N : ℝ) (K n d : ℕ) : ℝ := (1+16*K/N)^n / 16^d

theorem major_pos {N : ℝ} (hN : 0 < N) (K n d : ℕ) : 0 < major N K n d := by
  unfold major
  positivity

theorem major_zero {N : ℝ} (hN : 0 < N) (K n : ℕ) : 1 ≤ major N K n 0 := by
  simp only [major,pow_zero,div_one]
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem major_step {N : ℝ} (hN : 0 < N) (K n d : ℕ) :
    N * major N K (n+1) (d+1) =
      N * major N K n (d+1) + K * major N K n d := by
  unfold major
  rw [pow_succ,pow_succ 16]
  field_simp

theorem spread_discrete (hK : 1 ≤ K) (h : ∀ i x, q.p i x ≤ p.p i x)
    (hr : InteriorRules p q K core) (n d : ℕ) (i : A) (hi : core d i) :
    discrepancy p q n i ≤ major (clock A) K n d := by
  have hn := clock_pos A
  induction n generalizing d i with
  | zero =>
    simp only [discrepancy,Chain.iter,sub_self]
    exact (major_pos hn _ _ _).le
  | succ n ih =>
    cases d with
    | zero =>
      have hp := (iter_unit p (bit_bounds i) (n+1) ⊤).2
      have hq := (iter_unit q (bit_bounds i) (n+1) ⊤).1
      exact (sub_le_self _ hq).trans (hp.trans (major_zero hn K (n+1)))
    | succ d =>
      have hf : p.iter n (p.p i) ⊤ - q.iter n (q.p i) ⊤ ≤ K * major (clock A) K n d := by
        cases d with
        | zero =>
          have hp := (iter_unit p (p.prob i) n ⊤).2
          have hq := (iter_unit q (q.prob i) n ⊤).1
          exact (sub_le_self _ hq).trans (hp.trans (one_le_mul_of_one_le_of_one_le
            (by exact_mod_cast hK) (major_zero hn K n)))
        | succ d =>
          obtain ⟨he,s,hs,hcore,hrd⟩ := hr d i hi
          rw [← he]
          apply (increment_bound p q h n (p.prob i) hrd).trans
          have hb := sum_le_sum (s := s) fun j hj => ih _ j (hcore j hj)
          rw [sum_const,nsmul_eq_mul] at hb
          exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (major_pos hn _ _ _).le)
      apply le_of_mul_le_mul_left _ hn
      rw [major_step hn,discrepancy,mul_sub,bit_recursion,bit_recursion]
      have hh := mul_le_mul_of_nonneg_left (ih _ _ hi) (sub_nonneg.mpr (clock_ge A))
      unfold discrepancy at hh
      linarith only [hh,hf,major_pos hn K n (d+1)]

theorem spread_time (hK : 1 ≤ K) (h : ∀ i x, q.p i x ≤ p.p i x)
    (hr : InteriorRules p q K core) (d : ℕ) (i : A) (hi : core d i) {t : ℝ} (ht : 0 ≤ t) :
    p.flow t (bit i) ⊤ - q.flow t (bit i) ⊤ ≤ exp (16*K*t) / 16^d := by
  have hn := clock_pos A
  have he : clock A*t*(1+16*K/clock A) - clock A*t = 16*K*t := by field_simp; ring
  have hs := (poisson_series (clock A*t) (1+16*K/clock A)).div_const (16^d)
  rw [he] at hs
  apply hasSum_le _ ((p.series_test ht (bit i) ⊤).sub (q.series_test ht (bit i) ⊤)) hs
  intro n
  rw [← mul_sub,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (spread_discrete p q K core hK h hr n d i hi)
    (poisson_nonneg (mul_nonneg hn.le ht) _)

theorem exp_one_small : exp 1 ≤ 4 := by
  have h : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  exact (mul_self_le_mul_self (exp_pos _).le h).trans (by norm_num)

theorem spread_at_depth (hK : 1 ≤ K) (h : ∀ i x, q.p i x ≤ p.p i x)
    (hr : InteriorRules p q K core) (d : ℕ) (i : A) (hi : core d i) {t : ℝ}
    (ht : 0 ≤ t) (hsmall : 16*K*t ≤ d) :
    p.flow t (bit i) ⊤ - q.flow t (bit i) ⊤ ≤ 1 / 4^d := by
  apply (spread_time p q K core hK h hr d i hi ht).trans
  have hu : exp (16*K*t) ≤ 4^d := by
    have he : exp (d:ℝ) = (exp 1)^d := by rw [← exp_natCast_mul,mul_one]
    exact (exp_le_exp.mpr hsmall).trans (he.trans_le
      (pow_le_pow_left₀ (exp_pos _).le exp_one_small _))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (4:ℝ)^d)).trans
  rw [← mul_pow]
  norm_num

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Applying the propagation bound at the center -/

def upper (m : Model) (R : ℕ) := localChain m (diamond R) topSpin
def lower (m : Model) (R : ℕ) := localChain m (diamond R) bottomSpin
def center (R : ℕ) : ↥(diamond R) := ⟨0,origin_in R⟩

def deep (R d : ℕ) (i : ↥(diamond R)) : Prop := l1 i.val + d ≤ (R:ℤ) + 1

def adjacent {R : ℕ} (i : ↥(diamond R)) : Finset (↥(diamond R)) :=
  univ.filter fun j => j.val ∈ nbrs i.val

theorem adjacent_spec {R : ℕ} {i j : ↥(diamond R)} :
    j ∈ adjacent i ↔ Neighbors i.val j.val := by simp [adjacent,mem_nbrs]

theorem degree_four {R : ℕ} (i : ↥(diamond R)) : (adjacent i).card ≤ 4 := by
  apply (card_le_card_of_injOn (s := adjacent i) (t := nbrs i.val) Subtype.val
    (fun j hj => (mem_filter.mp hj).2) Subtype.val_injective.injOn).trans
  unfold nbrs
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_insert_le _ _).trans
  simp

theorem ordered_rules (m : Model) (R : ℕ) (i : ↥(diamond R)) (σ : Spins (diamond R)) :
    (lower m R).p i σ ≤ (upper m R).p i σ := by
  apply logistic_mono
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ diamond R
  · rw [val_top _ hv]
    exact le_rfl
  · norm_num [spin,put_out _ _ hv,bottomSpin,topSpin]

theorem inner_rule (m : Model) {R d : ℕ} (i : ↥(diamond R)) (hi : deep R (d+2) i)
    (η ζ : Env) (σ τ : Spins (diamond R)) (he : ∀ j ∈ adjacent i, σ j = τ j) :
    (localChain m (diamond R) η).p i σ = (localChain m (diamond R) ζ).p i τ := by
  change logistic (latticeField m _ η i σ) = logistic (latticeField m _ ζ i τ)
  unfold latticeField
  have e (v : Point) (hv : v ∈ nbrs i.val) :
      spin (put (diamond R) σ η) v = spin (put (diamond R) τ ζ) v := by
    have hn := neighbor_step (mem_nbrs.mp hv)
    have h : v ∈ diamond R := mem_diamond.mpr (by unfold deep at hi; omega)
    rw [spin,spin,put_in _ _ h,put_in _ _ h,he ⟨v,h⟩ (adjacent_spec.mpr (mem_nbrs.mp hv))]
  rw [sum_congr rfl e]

theorem diamond_rules (m : Model) (R : ℕ) :
    InteriorRules (upper m R) (lower m R) 4 (deep R) := by
  intro d i hi
  refine ⟨funext (fun σ => inner_rule m i hi _ _ σ σ (fun _ _ => rfl)),
    adjacent i,degree_four i,?_,fun σ τ he => inner_rule m i hi _ _ σ τ he⟩
  intro j hj
  have h := neighbor_step (adjacent_spec.mp hj)
  unfold deep at *
  omega

def testTime (R : ℕ) : ℝ := ((R:ℝ)+1)/64
theorem testTime_pos (R : ℕ) : 0 < testTime R := by unfold testTime; positivity

theorem center_bound (m : Model) (R : ℕ) :
    (upper m R).flow (testTime R) (bit (center R)) ⊤ -
      (lower m R).flow (testTime R) (bit (center R)) ⊤ ≤ 1/4^(R+1) := by
  apply spread_at_depth _ _ 4 (deep R) (by decide) (ordered_rules m R)
    (diamond_rules m R) _ _ _ (testTime_pos R).le
  · unfold testTime; push_cast; linarith
  · simp [deep,center,l1]

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Total variation and a one-site persistence bound -/
variable {A : Type} [Fintype A] [DecidableEq A] {D : ℝ}

variable (p : Chain A D)

def mean (f : Obs A) : ℝ := ∑ x, p.π x * f x

theorem mean_flow {t : ℝ} (ht : 0 ≤ t) (f : Obs A) : mean p (p.flow t f) = mean p f := by
  simp only [mean,Chain.flow,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,p.stationary ht]

theorem top_start {t : ℝ} (ht : 0 ≤ t) {f : Obs A} (hf : Monotone f) :
    mean p f ≤ p.flow t f ⊤ := by
  rw [← mean_flow p ht f]
  have he := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (p.flow_mono ht hf (show x ≤ ⊤ from le_top)) (p.pos x).le
  rwa [← sum_mul,p.mass,one_mul] at he

/-- Centering the test function at the middle of its range gives the TV normalization. -/
theorem tv_test {f : Obs A} {a b t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ y, a ≤ f y ∧ f y ≤ b) (x : State A) :
    |p.flow t f x - mean p f| ≤ p.tv t x * (b-a) := by
  let c := (a+b)/2
  have e : p.flow t f x - mean p f =
      ∑ y, (p.kernel t x y - p.π y) * (f y-c) := by
    simp only [Chain.flow,mean,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,
      (p.stochastic ht x).2,p.mass,one_mul]
    ring
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : p.tv t x * (b-a) = ∑ y, |p.kernel t x y - p.π y| * ((b-a)/2) := by
    rw [Chain.tv,← sum_mul]
    ring
  rw [he]
  apply sum_le_sum
  intro y _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold c
  exact abs_le.mpr ⟨by linarith [(hf y).1],by linarith [(hf y).2]⟩

theorem bit_test {t : ℝ} (ht : 0 ≤ t) (i : A) :
    p.flow t (bit i) ⊤ - mean p (bit i) ≤ p.distance t := by
  have h := tv_test p ht (bit_bounds i) ⊤
  rw [sub_zero,mul_one] at h
  exact (le_abs_self _).trans (h.trans (le_sup' _ (mem_univ _)))

theorem persist_discrete (i : A) (n : ℕ) :
    (1 - 1/clock A)^n ≤ p.iter n (bit i) ⊤ := by
  have hn := clock_pos A
  have hn' := clock_ge A
  induction n with
  | zero => simp [Chain.iter,bit]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ hn
    rw [bit_recursion,pow_succ]
    have h : clock A * ((1-1/clock A)^n * (1-1/clock A)) =
        (clock A-1) * (1-1/clock A)^n := by field_simp
    rw [h]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hn')).trans
      (le_add_of_nonneg_right (iter_unit p (p.prob i) n ⊤).1)

theorem persist_time (i : A) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) ≤ p.flow t (bit i) ⊤ := by
  have hn := clock_pos A
  have e : clock A*t * (1-1/clock A) - clock A*t = -t := by field_simp; ring
  have hs := poisson_series (clock A*t) (1-1/clock A)
  rw [e] at hs
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (persist_discrete p i n)
    (poisson_nonneg (mul_nonneg hn.le ht) n)) hs (p.series_test ht (bit i) ⊤)

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## The center event detects slow equilibration -/

theorem center_mean (m : Model) (R : ℕ) (η : Env) :
    magnetization m (diamond R) η 0 =
      2 * mean (localChain m (diamond R) η) (bit (center R)) - 1 := by
  rw [magnetization_eq]
  have h : plus m (diamond R) η 0 = mean (localChain m (diamond R) η) (bit (center R)) := by
    apply sum_congr rfl
    intro σ _
    rw [plusBit,put_in _ _ (origin_in R)]
    rfl
  rw [h]

theorem mean_gap (m : Model) (h : m.h = 0) (R : ℕ) :
    mean (upper m R) (bit (center R)) - mean (lower m R) (bit (center R)) = mag m R := by
  have hf := magnetization_flip m h (diamond R) 0
  rw [center_mean,center_mean] at hf
  rw [mag,center_mean]
  unfold upper lower
  linarith

theorem witness (m : Model) (h : m.h = 0) (R : ℕ) :
    mag m R - 1/4^(R+1) ≤ (lower m R).distance (testTime R) := by
  have hf := top_start (upper m R) (testTime_pos R).le (bit_incr (center R))
  have hu := bit_test (lower m R) (testTime_pos R).le (center R)
  linarith only [hf,hu,mean_gap m h R,center_bound m R]

theorem radius_arith {R : ℕ} (hR : 1 ≤ R) :
    1/(32*(R:ℝ)+16) ≤ 1/(8*(R:ℝ)+4) - 1/4^(R+1) := by
  have h : 4*(8*(R:ℝ)+4) ≤ 3*4^(R+1) := by
    induction R, hR using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ _ (n+1)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : 32*(R:ℝ)+16 = 4*(8*(R:ℝ)+4) := by ring
  rw [he]
  have hb : 1/4^(R+1) ≤ (3:ℝ)/(4*(8*(R:ℝ)+4)) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [h])
  have he' : 1/(4*(8*(R:ℝ)+4)) + 3/(4*(8*(R:ℝ)+4)) = 1/(8*(R:ℝ)+4) := by
    rw [← add_div]
    field_simp
    ring
  linarith only [hb,he']

/-- At the manuscript time the witness is positive even at R = 1. -/
theorem witness_lower (m : Model) (h : m.h = 0) (hc : AtOrAbove m)
    {R : ℕ} (hR : 1 ≤ R) :
    1/(32*(R:ℝ)+16) ≤ (lower m R).distance (testTime R) :=
  (radius_arith hR).trans ((sub_le_sub (mag_lower m h hc R) le_rfl).trans (witness m h R))

theorem persistence_witness (m : Model) (h : m.h = 0) (hc : AtOrAbove m)
    (R : ℕ) {t : ℝ} (ht : 0 ≤ t) : exp (-t) - 1/2 ≤ (lower m R).distance t := by
  have hf := magnetization_flip m h (diamond R) 0
  rw [center_mean] at hf
  have ha : 0 ≤ mag m R := (by positivity : (0:ℝ) ≤ 1/(8*(R:ℝ)+4)).trans (mag_lower m h hc R)
  have hu := bit_test (lower m R) ht (center R)
  have hp := persist_time (lower m R) (center R) ht
  unfold lower mag at *
  linarith only [hf,ha,hu,hp]

theorem basic_delay (m : Model) (h : m.h = 0) (hc : AtOrAbove m) (R : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hm : (lower m R).distance t ≤ 1/4) : log (4/3) ≤ t := by
  have hp := persistence_witness m h hc R ht
  have he : exp (-t) ≤ 3/4 := by linarith
  rw [exp_neg] at he
  rw [← exp_le_exp,exp_log (by norm_num)]
  exact (div_le_iff₀ (by norm_num)).mpr (by
    have he' := (inv_le_iff_one_le_mul₀ (exp_pos t)).mp he
    linarith)

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Pairwise TV diameter and its submultiplicativity -/

variable {A : Type} [Fintype A] [DecidableEq A] {D : ℝ}

variable (p : Chain A D)

def between (t : ℝ) (x y : State A) : ℝ :=
  (∑ z, |p.kernel t x z - p.kernel t y z|) / 2

def diameter (t : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun xy : State A × State A => between p t xy.1 xy.2)

theorem between_le (t : ℝ) (x y : State A) : between p t x y ≤ diameter p t :=
  le_sup' (fun xy : State A × State A => between p t xy.1 xy.2) (mem_univ (x,y))

theorem diameter_nonneg (t : ℝ) : 0 ≤ diameter p t :=
  (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (between_le p t ⊤ ⊥)

theorem diameter_unit {t : ℝ} (ht : 0 ≤ t) : diameter p t ≤ 1 := by
  apply sup'_le
  rintro ⟨x,y⟩ _
  change between p t x y ≤ 1
  rw [between,div_le_iff₀ (by norm_num)]
  have h (z : State A) : |p.kernel t x z - p.kernel t y z| ≤ p.kernel t x z + p.kernel t y z := by
    simpa only [abs_of_nonneg ((p.stochastic ht x).1 z),
      abs_of_nonneg ((p.stochastic ht y).1 z)] using abs_sub (p.kernel t x z) (p.kernel t y z)
  apply (sum_le_sum (s := univ) fun z _ => h z).trans
  rw [sum_add_distrib,(p.stochastic ht x).2,(p.stochastic ht y).2]
  norm_num

theorem diameter_vs_tv (t : ℝ) : diameter p t ≤ 2*p.distance t := by
  apply sup'_le
  rintro ⟨x,y⟩ _
  have hx : p.tv t x ≤ p.distance t := le_sup' _ (mem_univ x)
  have hy : p.tv t y ≤ p.distance t := le_sup' _ (mem_univ y)
  have hh (z : State A) : |p.kernel t x z - p.kernel t y z| ≤
      |p.kernel t x z - p.π z| + |p.kernel t y z - p.π z| := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_sub (p.kernel t x z - p.π z) (p.kernel t y z - p.π z)
  have he := sum_le_sum (s := univ) fun z _ => hh z
  rw [sum_add_distrib] at he
  change between p t x y ≤ _
  unfold between
  unfold Chain.tv at hx hy
  linarith only [he,hx,hy]

theorem distance_vs_diameter {t : ℝ} (ht : 0 ≤ t) : p.distance t ≤ diameter p t := by
  apply sup'_le
  intro x _
  have he (z : State A) : p.kernel t x z - p.π z =
      ∑ y, p.π y * (p.kernel t x z - p.kernel t y z) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,p.mass,one_mul,p.stationary ht]
  rw [Chain.tv,div_le_iff₀ (by norm_num)]
  have hs (z : State A) : |p.kernel t x z - p.π z| ≤
      ∑ y, p.π y * |p.kernel t x z - p.kernel t y z| := by
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun y _ => by rw [abs_mul,abs_of_pos (p.pos y)]
  apply (sum_le_sum (s := univ) fun z _ => hs z).trans
  rw [sum_comm]
  simp only [← mul_sum]
  have hu := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (between_le p t x y)) (p.pos y).le
  rwa [← sum_mul,p.mass,one_mul] at hu

theorem pair_test {t : ℝ} (ht : 0 ≤ t) {f : Obs A} {b : ℝ}
    (hf : ∀ x y, f x - f y ≤ b) (x y : State A) :
    |p.flow t f x - p.flow t f y| ≤ between p t x y * b := by
  obtain ⟨u,_,hu⟩ := exists_min_image univ f univ_nonempty
  let c := f u + b/2
  have he : p.flow t f x - p.flow t f y =
      ∑ z, (p.kernel t x z - p.kernel t y z) * (f z-c) := by
    simp only [Chain.flow,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,
      (p.stochastic ht x).2,(p.stochastic ht y).2,one_mul]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hr : between p t x y * b = ∑ z, |p.kernel t x z - p.kernel t y z| * (b/2) := by
    rw [between,← sum_mul]
    ring
  rw [hr]
  apply sum_le_sum
  intro z _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold c
  exact abs_le.mpr ⟨by linarith only [hu z (mem_univ z)],by linarith only [hf z u]⟩

theorem diameter_submul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    diameter p (s+t) ≤ diameter p s * diameter p t := by
  apply sup'_le
  rintro ⟨x,y⟩ _
  let f := fun z => if p.kernel (s+t) y z ≤ p.kernel (s+t) x z then (1/2:ℝ) else -1/2
  have hf : ∀ u v, f u - f v ≤ 1 := by
    intro u v; unfold f; split <;> split <;> norm_num
  have he (u v : State A) : p.flow t f u - p.flow t f v ≤ diameter p t := by
    have h := pair_test p ht hf u v
    rw [mul_one] at h
    exact (le_abs_self _).trans (h.trans (between_le _ _ _ _))
  have h := (le_abs_self _).trans ((pair_test p hs he x y).trans
    (mul_le_mul_of_nonneg_right (between_le _ _ _ _) (diameter_nonneg _ _)))
  rw [← p.flow_add hs ht] at h
  change between p (s+t) x y ≤ _
  apply le_trans _ h
  rw [between,Chain.flow,Chain.flow,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro z _
  unfold f
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; linarith

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Mixing time as a real infimum and the iteration at the threshold -/
variable {A : Type} [Fintype A] [DecidableEq A] {D : ℝ}

variable (p : Chain A D)

def mixSet (a : ℝ) : Set ℝ := {t : ℝ | 0 ≤ t ∧ p.distance t ≤ a}

def mixTime (a : ℝ) := sInf (mixSet p a)

theorem distance_continuous : ContinuousOn p.distance (Set.Ici 0) := by
  apply ContinuousOn.finset_sup'_apply (f := fun x t => p.tv t x)
  intro x _
  unfold Chain.tv
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro y _
  have h : ContinuousOn (fun t => p.kernel t x y) (Set.Ici 0) :=
    fun _ ht => (p.backward x y ht).continuousAt.continuousWithinAt
  exact (h.sub continuousOn_const).abs

theorem mixSet_closed (a : ℝ) : IsClosed (mixSet p a) :=
  isClosed_Ici.isClosed_le (distance_continuous p) continuousOn_const

theorem mixSet_nonempty (hd : 1 ≤ D) {a : ℝ} (ha : 0 < a) : (mixSet p a).Nonempty := by
  let k := Fintype.card A + 1
  have hk : 0 < k := Nat.succ_pos _
  have hr := rate_range hk hd
  obtain ⟨T,hT,ht⟩ := choose_time hk hr.1 ha
  refine ⟨T,hT.le,?_⟩
  have hs : Fintype.card A ≤ k := Nat.le_succ _
  apply (p.distance_le hr.2 (p.whole hd hk hs) hT.le).trans
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (Fintype.card A:ℝ) ≤ k)
    (exp_pos _).le).trans ht

theorem mixTime_mem (hd : 1 ≤ D) {a : ℝ} (ha : 0 < a) :
    0 ≤ mixTime p a ∧ p.distance (mixTime p a) ≤ a :=
  (mixSet_closed p a).csInf_mem (mixSet_nonempty p hd ha) ⟨0,fun _ h => h.1⟩

theorem quarter_power {t : ℝ} (ht : 0 ≤ t) (hm : p.distance t ≤ 1/4) (n : ℕ) :
    diameter p (n*t) ≤ (1/2)^n := by
  have he : diameter p t ≤ 1/2 := by linarith only [hm,diameter_vs_tv p t]
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    exact diameter_unit p le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    apply (diameter_submul p (by positivity : 0 ≤ (n:ℝ)*t) ht).trans
    exact mul_le_mul ih he (diameter_nonneg _ _) (by positivity)

theorem quarter_iterate {t T : ℝ} (ht : 0 < t) (hm : p.distance t ≤ 1/4) (hT : 0 ≤ T) :
    p.distance T ≤ (1/2)^⌊T/t⌋₊ := by
  let n := ⌊T/t⌋₊
  have h : (n:ℝ)*t ≤ T := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hr := sub_nonneg.mpr h
  have he := diameter_submul p (by positivity : 0 ≤ (n:ℝ)*t) hr
  rw [add_sub_cancel] at he
  apply (distance_vs_diameter p hT).trans
  exact he.trans ((mul_le_of_le_one_right (diameter_nonneg _ _) (diameter_unit p hr)).trans
    (quarter_power p ht.le hm n))

theorem quarter_time {T : ℝ} (hd : 1 ≤ D) (hp : 0 < mixTime p (1/4)) (hT : 0 ≤ T) :
    p.distance T ≤ (1/2)^⌊T / mixTime p (1/4)⌋₊ :=
  quarter_iterate p hp (mixTime_mem p hd (by norm_num : (0:ℝ) < 1/4)).2 hT

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## A uniform constant, without a finite-radius exception -/

def slowRate : ℝ := log 2 / 448

theorem slowRate_pos : 0 < slowRate :=
  div_pos (log_pos (by norm_num)) (by norm_num)

theorem log_pos_radius (R : ℕ) : 0 < log ((R:ℝ)+2) :=
  log_pos (by linarith [Nat.cast_nonneg (α := ℝ) R])

theorem floor_exponent {n R : ℕ} (he : 1/(32*(R:ℝ)+16) ≤ (1/2)^n) :
    ((n:ℝ)+1) * log 2 ≤ 7 * log ((R:ℝ)+2) := by
  have h := log_le_log (by positivity) he
  rw [log_div one_ne_zero (by positivity),log_one,zero_sub,log_pow,log_div one_ne_zero
    (by norm_num),log_one,zero_sub] at h
  have hr : (0:ℝ) ≤ R := by positivity
  have hb : log (32*(R:ℝ)+16) ≤ log (2^5*((R:ℝ)+2)) :=
    log_le_log (by positivity) (by norm_num; linarith)
  rw [log_mul (by norm_num) (by positivity),log_pow] at hb
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2) (le_add_of_nonneg_left hr)
  push_cast at hb
  linarith only [h,hb,h2]

theorem rate_arith {R : ℕ} {t : ℝ} (ht : 0 < t)
    (he : 1/(32*(R:ℝ)+16) ≤ (1/2)^⌊testTime R/t⌋₊) :
    slowRate * R / log ((R:ℝ)+2) ≤ t := by
  have hf := floor_exponent he
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h₁ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (testTime R/t)) h2
  have hu := (lt_of_lt_of_le h₁ hf).le
  rw [div_mul_eq_mul_div,div_le_iff₀ ht,testTime] at hu
  rw [slowRate,div_le_iff₀ (log_pos_radius R)]
  linarith only [hu,h2]

theorem delay_quarter (m : Model) (h : m.h = 0) (hc : AtOrAbove m)
    (R : ℕ) : log (4/3) ≤ mixTime (lower m R) (1/4) := by
  have hm := mixTime_mem (lower m R) (cost_ge m) (by norm_num : (0:ℝ) < 1/4)
  exact basic_delay m h hc R hm.1 hm.2

theorem planar_lower (m : Model) (h : m.h = 0) (hc : AtOrAbove m)
    {R : ℕ} (hR : 1 ≤ R) :
    slowRate * R / log ((R:ℝ)+2) ≤ mixTime (lower m R) (1/4) := by
  have hp : 0 < mixTime (lower m R) (1/4) :=
    (log_pos (by norm_num : (1:ℝ) < 4/3)).trans_le (delay_quarter m h hc R)
  exact rate_arith hp ((witness_lower m h hc hR).trans
    (quarter_time (lower m R) (cost_ge m) hp (testTime_pos R).le))

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## The lower bound of Theorem 1 for all embedded graph balls -/
open scoped Classical
variable {L R : ℕ} {o : Torus L}

variable [NeZero L]

def minusBall (m : Model) (hL : 3 ≤ L) (o : Torus L) (R : ℕ) :=
  ising m hL o (R+1) (freeze (o := o) (r := R+1) ⊥)

theorem embedded_mixTime (m : Model) (hL : 3 ≤ L) (hw : 2*R+5 ≤ L) (o : Torus L) (a : ℝ) :
    mixTime (minusBall m hL o R) a = mixTime (lower m R) a := by
  have he : (minusBall m hL o R).distance = (lower m R).distance :=
    funext (minus_distance m hL hw o)
  unfold mixTime mixSet
  rw [he]

theorem torus_witness (m : Model) (h : m.h = 0) (hc : AtOrAbove m)
    (hR : 1 ≤ R) (hL : 3 ≤ L) (hw : 2*R+5 ≤ L) (o : Torus L) :
    1/(32*(R:ℝ)+16) ≤ (minusBall m hL o R).distance (testTime R) := by
  rw [minusBall,minus_distance m hL hw]
  exact witness_lower m h hc hR

/-- Direct version with just the finite-set inequalities at the given β. -/
theorem explicit_lower (m : Model) (h : m.h = 0) (hc : AtOrAbove m)
    (hR : 1 ≤ R) (hL : 3 ≤ L) (hw : 2*R+5 ≤ L) (o : Torus L) :
    max (log (4/3)) ((log 2 / 448)*R / log ((R:ℝ)+2)) ≤ mixTime (minusBall m hL o R) (1/4) := by
  rw [embedded_mixTime m hL hw]
  exact max_le (delay_quarter m h hc R) (planar_lower m h hc hR)

/-- The section 4 estimate from the critical-point characterization.
The statement includes equality at the critical point and at L = 2R+5. -/
theorem section_four (m : Model) {βc : ℝ} (h : m.h = 0)
    (crit : FiniteSetCriterion m.J βc) (hβ : βc ≤ m.β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ R : ℕ, 1 ≤ R → ∀ L : ℕ, ∀ hw : 2*R+5 ≤ L,
      letI : NeZero L := ⟨by omega⟩
      ∀ o : Torus L, c₀ * R / log ((R:ℝ)+2) ≤
        mixTime (ising m (by omega : 3 ≤ L) o (R+1) (freeze (o := o) (r := R+1) ⊥)) (1/4) := by
  refine ⟨slowRate,slowRate_pos,?_⟩
  intro R hR L hw
  let : NeZero L := ⟨by omega⟩
  intro o
  exact (le_max_right _ _).trans
    (explicit_lower m h (phi_ge_one m crit hβ) hR (by omega) hw o)

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## Uniform polynomial bounds in the logarithm of the entire ball size -/
open scoped Classical
variable {L : ℕ} [NeZero L]

def ballSize (o : Torus L) (r : ℕ) := Fintype.card {x : Torus L // Ball o r x}

/-- The exponent is real and the same constants must work for all frozen boundaries. -/
def UniformPolylog (m : Model) : Prop :=
  ∃ (p C : ℝ), 0 ≤ p ∧ 0 < C ∧ ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (o : Torus L) (r : ℕ) (τ : State (Boundary o r)),
    mixTime (ising m hL o r (freeze τ)) (1/4) ≤ C * log ((ballSize o r:ℝ)+2)^p

theorem log_ball_ge_one (o : Torus L) (r : ℕ) : 1 ≤ log ((ballSize o r:ℝ)+2) := by
  have ho : Ball o r o := by
    induction r with
    | zero => rfl
    | succ r ih => exact Or.inl ih
  have hn : 1 ≤ ballSize o r := Fintype.card_pos_iff.mpr ⟨⟨o,ho⟩⟩
  have he : exp 1 ≤ 3 := by
    have h : exp (1/8) ≤ 8/7 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1:ℝ) = (8:ℕ)*(1/8) by norm_num,exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le h 8).trans (by norm_num)
  apply (le_log_iff_exp_le (by positivity)).mpr
  exact he.trans (by linarith [show (1:ℝ) ≤ ballSize o r by exact_mod_cast hn])

theorem log_ball_le {R : ℕ} (o : Torus L) (h : L = 2*R+5) :
    log ((ballSize o (R+1):ℝ)+2) ≤ 6*log ((R:ℝ)+2) := by
  have hn : ballSize o (R+1) ≤ (2*R+5)^2 := by
    apply (Fintype.card_subtype_le (Ball o (R+1))).trans
    rw [Fintype.card_prod,ZMod.card,← pow_two,h]
  have hc : (ballSize o (R+1):ℝ) ≤ (2*(R:ℝ)+5)^2 := by exact_mod_cast hn
  have hr := Nat.cast_nonneg (α := ℝ) R
  have hb : (ballSize o (R+1):ℝ)+2 ≤ 2^4*((R:ℝ)+2)^2 := by nlinarith
  apply (log_le_log (by positivity) hb).trans
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [log_le_log (by norm_num : (0:ℝ) < 2) (le_add_of_nonneg_left hr)]

theorem beats_log_power (k : ℕ) (C : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ C*(6*log ((R:ℝ)+2))^k < slowRate*R / log ((R:ℝ)+2) := by
  have hs := slowRate_pos
  let F : ℝ := (k+2).factorial
  have hF : 0 < F := by unfold F; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (exp (3*C*6^k*F/slowRate))
  have hr : (0:ℝ) < R := (exp_pos _).trans hR
  have hp : 1 ≤ R := Nat.succ_le_of_lt (by exact_mod_cast hr)
  refine ⟨R,hp,?_⟩
  let x := log ((R:ℝ)+2)
  have hx : 0 < x := log_pos_radius R
  have hb : 3*C*6^k*F < x*slowRate :=
    (div_lt_iff₀ hs).mp ((lt_log_iff_exp_lt (by positivity : 0 < (R:ℝ)+2)).mpr
      (by linarith only [hR]))
  have he : x^(k+2) ≤ ((R:ℝ)+2)*F := by
    have ha := pow_div_factorial_le_exp x hx.le (k+2)
    rw [show exp x = (R:ℝ)+2 from exp_log (by positivity)] at ha
    exact (div_le_iff₀ hF).mp ha
  by_contra! hn
  have ha : slowRate*R ≤ C*6^k*x^(k+1) := by
    rw [pow_succ]
    have hw := (div_le_iff₀ hx).mp hn
    rw [mul_pow] at hw
    unfold x
    linarith only [hw]
  have h1 : (R:ℝ)+2 ≤ 3*R := by linarith [show (1:ℝ) ≤ R by exact_mod_cast hp]
  have h2 : slowRate*((R:ℝ)+2) ≤ 3*C*6^k*x^(k+1) := by
    linarith only [mul_le_mul_of_nonneg_left h1 hs.le,ha]
  have h3 := mul_le_mul_of_nonneg_left he hs.le
  rw [pow_succ x (k+1)] at h3
  linarith only [h3,mul_le_mul_of_nonneg_right h2 hF.le,
    mul_lt_mul_of_pos_right hb (pow_pos hx (k+1))]

end
end IsingGraphBalls.Slow

namespace IsingGraphBalls.Slow
open Finset Real FiniteShell Gibbs Dynamics
noncomputable section

/-! ## The two directions of the final assertion of Theorem 1 -/
open scoped Classical

/-- The obstruction needs only the finite-set criterion. -/
theorem not_uniform_polylog (m : Model) {βc : ℝ} (h : m.h = 0)
    (crit : FiniteSetCriterion m.J βc) (hβ : βc ≤ m.β) : ¬ UniformPolylog m := by
  rintro ⟨p,C,_,hC,hu⟩
  obtain ⟨k,hk⟩ := exists_nat_gt p
  obtain ⟨R,hR,hr⟩ := beats_log_power k C
  let L := 2*R+5
  let : NeZero L := ⟨by unfold L; omega⟩
  have hL : 3 ≤ L := by unfold L; omega
  let o : Torus L := 0
  have hl := (le_max_right _ _).trans (explicit_lower m h (phi_ge_one m crit hβ)
    hR hL (show 2*R+5 ≤ L from le_rfl) o)
  have ht := rpow_le_rpow_of_exponent_le (log_ball_ge_one o (R+1)) hk.le
  rw [rpow_natCast] at ht
  have hw := ht.trans (pow_le_pow_left₀ (log_pos_radius _).le (log_ball_le o rfl) k)
  exact (not_le.mpr hr) (hl.trans ((hu L hL o (R+1) ⊥).trans
    (mul_le_mul_of_nonneg_left hw hC.le)))

theorem polylog_of_rapid {m : Model} (hr : Rapid m) : UniformPolylog m := by
  obtain ⟨c,hc,hu⟩ := hr
  refine ⟨1,2/c,zero_le_one,by positivity,?_⟩
  intro L _ hL o r τ
  rw [rpow_one]
  let b : ℝ := ballSize o r
  let t := 2/c * log (b+2)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have ht : 0 ≤ t := mul_nonneg (by positivity) (log_pos_radius _).le
  have hs : (Fintype.card (Site o r):ℝ) ≤ b := by
    have ha : Fintype.card (Site o r) ≤ ballSize o r :=
      Fintype.card_subtype_mono (Active o r) (Ball o r) (fun _ hx => hx.1)
    unfold b
    exact_mod_cast ha
  apply csInf_le (s := mixSet (ising m hL o r (freeze τ)) (1/4)) ⟨0,fun _ h => h.1⟩
  refine ⟨ht,(hu L hL o r (freeze τ) t ht).trans ?_⟩
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
  have he : -c*t = -(2*log (b+2)) := by unfold t; field_simp
  rw [he,exp_neg,two_mul,exp_add,exp_log (by positivity),← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Only the upper implication uses the square estimate from section 2. -/
theorem polylog_iff (m : Model) {βc : ℝ} (crit : FiniteSetCriterion m.J βc)
    (h₂ : m.β < βc ∨ m.h ≠ 0 → ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    UniformPolylog m ↔ m.β < βc ∨ m.h ≠ 0 := by
  constructor
  · intro hu
    by_contra! hn
    exact not_uniform_polylog m hn.2 crit hn.1 hu
  · exact fun h => polylog_of_rapid (rapid_of_eq2 m (h₂ h))

end
end IsingGraphBalls.Slow

-- Axiom reports for the principal results.
#print axioms IsingGraphBalls.Slow.phi_ge_one
#print axioms IsingGraphBalls.Slow.tilt_identity
#print axioms IsingGraphBalls.Slow.boundary_lower
#print axioms IsingGraphBalls.Slow.edge_count
#print axioms IsingGraphBalls.Slow.mag_lower
#print axioms IsingGraphBalls.Slow.projected_rim
#print axioms IsingGraphBalls.Slow.minus_distance
#print axioms IsingGraphBalls.Slow.spread_at_depth
#print axioms IsingGraphBalls.Slow.center_bound
#print axioms IsingGraphBalls.Slow.torus_witness
#print axioms IsingGraphBalls.Slow.basic_delay
#print axioms IsingGraphBalls.Slow.diameter_submul
#print axioms IsingGraphBalls.Slow.mixTime_mem
#print axioms IsingGraphBalls.Slow.quarter_time
#print axioms IsingGraphBalls.Slow.explicit_lower
#print axioms IsingGraphBalls.Slow.section_four
#print axioms IsingGraphBalls.Slow.not_uniform_polylog
#print axioms IsingGraphBalls.Slow.polylog_of_rapid
#print axioms IsingGraphBalls.Slow.polylog_iff
