import IsingGraphBalls_B25

/-!
# Batch 26. Approach to the sharp coefficient

Rapid mixing on graph balls of the two-dimensional Ising torus, v6,
Appendix B, equation (15) and the parameter-family criterion.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* F_one uses the exact classical distance and equation (14). F_strict
  holds at every finite time on the domain of the normalized excess.
* eq15 allows every entry of a Trial to vary. eq15_explicit uses the
  original LayerBound.F and tanh. gt_iff_at and eq15_a give the version
  using a = β (4J + |h|), including models with a = 0.
* optimal_least links the supremum of F on nonempty active sets to the
  full comparison over all balls, including those with empty active set.
* family_sharp, family_positive and sharp_sequence treat arbitrary
  nonempty sets of models. No attainment of the parameter infimum is assumed.
  The general bound for positive infimum is only an upper bound.
-/

set_option autoImplicit false
namespace IsingGraphBalls.Sharpness
open Finset Real Gibbs Dynamics Davies RadiusOne LayerBound Filter Topology BallLayers
open scoped Classical ComplexOrder
noncomputable section

local instance bd {L : ℕ} {o : Torus L} {r : ℕ} : DecidableEq (Boundary o r) :=
  fun _ _ => Classical.propDecidable _

section

/-! ## The scalar parameters in Appendix B -/

def a (m : Model) : ℝ := m.β * (4*m.J + |m.h|)
def p (m : Model) : ℝ := 1 - cStar m
def g (m : Model) : ℝ := 1 - 2*cStar m
def theta (m : Model) : ℝ := g m / (1 + g m)

variable (m : Model)

theorem a_nonneg : 0 ≤ a m :=
  mul_nonneg m.beta_nonneg (add_nonneg (mul_nonneg (by norm_num) m.ferromagnetic.le)
    (abs_nonneg _))

theorem star_a : cStar m = 1 / (1 + exp (2*a m)) := by
  rw [cStar_formula,a,mul_assoc]

theorem p_bounds : 1/2 ≤ p m ∧ p m < 1 := by
  obtain ⟨hl,hu⟩ := OneBounds.star_interval m
  unfold p
  constructor <;> linarith only [hl,hu]

theorem g_bounds : 0 ≤ g m ∧ g m < 1 := by
  obtain ⟨hl,hu⟩ := OneBounds.star_interval m
  unfold g
  constructor <;> linarith only [hl,hu]

theorem p_pos : 0 < p m := by linarith only [(p_bounds m).1]

theorem twice_p : 2 * p m = 1 + g m := by unfold p g; ring

theorem g_exp : g m * (1 + exp (2 * a m)) = exp (2 * a m) - 1 := by
  rw [g,star_a,sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  ring

theorem g_tanh : g m = Real.tanh (a m) := by
  rw [Real.tanh_eq,eq_div_iff (by positivity)]
  apply mul_right_cancel₀ (exp_pos (a m)).ne'
  rw [mul_assoc,add_mul,sub_mul,← exp_add,← exp_add,neg_add_cancel,exp_zero,← two_mul,
    add_comm (exp _)]
  exact g_exp m

theorem g_exp_neg : g m * (1 + exp (-2 * a m)) = 1 - exp (-2 * a m) := by
  apply mul_right_cancel₀ (exp_pos (2 * a m)).ne'
  rw [mul_assoc,add_mul,sub_mul,one_mul,← exp_add,
    show -2 * a m + 2 * a m = 0 by ring,exp_zero,add_comm (exp _)]
  exact g_exp m

/-- Global estimates avoid dividing by a or g, which may be zero. -/
theorem g_le : g m ≤ 2 * a m := by
  linarith only [g_exp_neg m,mul_nonneg (g_bounds m).1 (exp_pos (-2*a m)).le,
    Real.add_one_le_exp (-2*a m)]

theorem a_times : a m * (1-g m) ≤ g m := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a m))
    (sub_nonneg.mpr (g_bounds m).2.le)
  linarith only [g_exp m,h]

theorem a_le (h : g m ≤ 1/2) : a m ≤ 2*g m := by
  linarith only [a_times m,mul_le_mul_of_nonneg_left h (a_nonneg m)]

theorem theta_formula : theta m = (1 - exp (-2*a m))/2 := by
  rw [theta,div_eq_iff (by linarith only [(g_bounds m).1] : 1 + g m ≠ 0)]
  linarith only [g_exp_neg m]

theorem theta_bounds : 0 ≤ theta m ∧ theta m < 1/2 := by
  constructor
  · exact div_nonneg (g_bounds m).1 (by linarith only [(g_bounds m).1])
  · rw [theta_formula]
    linarith only [exp_pos (-2*a m)]

theorem theta_mul : theta m * p m = g m / 2 := by
  have he : theta m * (1+g m) = g m := div_mul_cancel₀ _
    (by linarith only [(g_bounds m).1] : 1 + g m ≠ 0)
  rw [← twice_p] at he
  linarith only [he]

end

section

/-! ## The normalized excess on a true radius-one ball -/

def atten (m : Model) (t : ℝ) := exp (-(g m * t) / 2)
def tailTerm (m : Model) (t : ℝ) := p m * exp (-(p m * t))

variable (m : Model) {t : ℝ} (ht : 0 ≤ t)

include ht in
theorem atten_le : atten m t ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (g_bounds m).1 ht)) (by norm_num))

theorem tail_pos (t : ℝ) : 0 < tailTerm m t := mul_pos (p_pos m) (exp_pos _)

include ht in
theorem tail_compare :
    exp (-t) / 2 ≤ tailTerm m t ∧ tailTerm m t ≤ exp (-t/2) := by
  unfold tailTerm
  obtain ⟨hp,hq⟩ := p_bounds m
  constructor
  · rw [show exp (-t)/2 = 1/2 * exp (-t) by ring]
    exact mul_le_mul hp (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hq.le ht]))
      (exp_pos _).le (p_pos m).le
  · calc
      _ ≤ 1 * exp (-(p m*t)) := mul_le_mul_of_nonneg_right hq.le (exp_pos _).le
      _ ≤ _ := by rw [one_mul,exp_le_exp]; linarith only [mul_le_mul_of_nonneg_right hp ht]

theorem scale_q (t : ℝ) :
    exp (cStar m * t) * exp (-t/2) = atten m t := by
  unfold atten g
  rw [← exp_add]
  congr 1
  ring

theorem scale_classical (t : ℝ) :
    exp (cStar m * t) * ((1-cStar m) * exp (-t)) = tailTerm m t := by
  unfold tailTerm p
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

theorem scale_star (t : ℝ) :
    exp (cStar m * t) * exp (-cStar m * t) = 1 := by
  rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]

variable {L : ℕ} [NeZero L] (hL : 3 ≤ L) (o : Torus L)

theorem F_one (hV : Nonempty (Site o 1)) :
    9/5 * atten m t - 2 * tailTerm m t ≤ F m hL o 1 t ht hV ∧
    F m hL o 1 t ht hV ≤ 8/5 + 1/5 * atten m t - 9/5 * tailTerm m t := by
  obtain ⟨hl,hu⟩ := OneBounds.eq14_spectral m hL o ht
  rw [F,(geometry o hL).1,Nat.cast_one,div_one,classical_exact m hL o ht]
  have hs := (exp_pos (cStar m*t)).le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hs,scale_q m t,scale_classical m t]
  · linarith only [mul_le_mul_of_nonneg_left hu hs,scale_q m t,scale_classical m t,
      scale_star m t]

end

section

/-! ## Pointwise strictness and a uniform bound at fixed parameters -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

theorem one_deficit (hV : Nonempty (Site o 1)) :
    (1-atten m t+9*tailTerm m t)/5 ≤ 9/5 - F m hL o 1 t ht hV ∧
    9/5 - F m hL o 1 t ht hV ≤ 9/5 * (1-atten m t) + 2*tailTerm m t := by
  obtain ⟨hl,hu⟩ := F_one m ht hL o hV
  constructor <;> linarith only [hl,hu]

theorem radius_pos {r : ℕ} (hV : Nonempty (Site o r)) (hL : 3 ≤ L) : 1 ≤ r := by
  by_contra! h
  have h0 : r = 0 := by omega
  subst r
  exact (empty_zero hL o).false hV.some

theorem F_strict (r : ℕ) (hV : Nonempty (Site o r)) :
    F m hL o r t ht hV < 9/5 := by
  by_cases h : r = 1
  · subst r
    linarith only [(one_deficit m hL o ht hV).1,atten_le m ht,tail_pos m t]
  · have hr : 2 ≤ r := by have := radius_pos o hV hL; omega
    exact (F_le_three_halves m hL o r hr ht).trans_lt (by norm_num)

theorem convex_decay (t : ℝ) :
    atten m t ≤ 1-theta m + theta m * exp (-(p m*t)) := by
  obtain ⟨hl,hu⟩ := theta_bounds m
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(p m*t)))
    (show 0 ≤ 1-theta m by linarith only [hu]) hl (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,
    mul_neg,← mul_assoc,theta_mul] at h
  unfold atten
  rwa [show -(g m * t)/2 = -(g m / 2 * t) by ring]

def ceiling (a₀ : ℝ) := (17 + exp (-2*a₀))/10

theorem ceiling_eq : ceiling (a m) = 9/5 - theta m / 5 := by
  rw [ceiling,theta_formula]
  ring

theorem ceiling_anti : Antitone ceiling := by
  intro x y h
  unfold ceiling
  have he : exp (-2*y) ≤ exp (-2*x) := exp_le_exp.mpr (by linarith only [h])
  linarith only [he]

theorem ceiling_lt {a₀ : ℝ} (ha : 0 < a₀) : ceiling a₀ < 9/5 := by
  have he : exp (-2*a₀) < 1 := exp_lt_one_iff.mpr (by linarith only [ha])
  unfold ceiling
  linarith only [he]

theorem F_ceiling (r : ℕ) (hV : Nonempty (Site o r)) :
    F m hL o r t ht hV ≤ ceiling (a m) := by
  rw [ceiling_eq]
  have hθ := (theta_bounds m).2
  by_cases h : r = 1
  · subst r
    have hn : theta m ≤ 9*p m := by linarith only [hθ,(p_bounds m).1]
    have hu := (F_one m ht hL o hV).2
    unfold tailTerm at hu
    linarith only [hu,convex_decay m t,
      mul_le_mul_of_nonneg_right hn (exp_pos (-(p m*t))).le]
  · have hr : 2 ≤ r := by have := radius_pos o hV hL; omega
    exact (F_le_three_halves m hL o r hr ht).trans (by linarith only [hθ])

end

section

/-! ## A varying torus, ball, model and time -/

/-- Each entry of a sequence includes all data of the normalized problem.
Only the active set, not the frozen boundary, must be nonempty. -/
structure Trial where
  m : Model
  L : ℕ
  hL : 3 ≤ L
  o : Torus L
  r : ℕ
  t : ℝ
  ht : 0 ≤ t
  hV : Nonempty (Site o r)

namespace Trial

def excess (x : Trial) : ℝ :=
  let _ : NeZero x.L := ⟨by have := x.hL; omega⟩
  F x.m x.hL x.o x.r x.t x.ht x.hV

variable (x : Trial)

theorem strict : x.excess < 9/5 := by
  let _ : NeZero x.L := ⟨by have := x.hL; omega⟩
  exact F_strict x.m x.hL x.o x.ht x.r x.hV

theorem bound : x.excess ≤ ceiling (a x.m) := by
  let _ : NeZero x.L := ⟨by have := x.hL; omega⟩
  exact F_ceiling x.m x.hL x.o x.ht x.r x.hV

theorem radius_one_of_large (h : 3/2 < x.excess) : x.r = 1 := by
  let _ : NeZero x.L := ⟨by have := x.hL; omega⟩
  have hp := radius_pos x.o x.hV x.hL
  by_contra he
  have hr : 2 ≤ x.r := by omega
  exact h.not_ge (F_le_three_halves x.m x.hL x.o x.r hr x.ht)

theorem deficit (hr : x.r = 1) :
    (1-atten x.m x.t + 9*tailTerm x.m x.t)/5 ≤ 9/5 - x.excess ∧
    9/5 - x.excess ≤ 9/5 * (1-atten x.m x.t) + 2*tailTerm x.m x.t := by
  rcases x with ⟨m,L,hL,o,r,t,ht,hV⟩
  change r = 1 at hr
  subst r
  let _ : NeZero L := ⟨by omega⟩
  exact one_deficit m hL o ht hV

end Trial

end

section

/-! ## Limits of the two terms in the deficit -/

variable {ι : Type*} (x : ι → Trial) {l : Filter ι}

theorem atten_iff :
    Tendsto (fun n => atten (x n).m (x n).t) l (𝓝 1) ↔
    Tendsto (fun n => g (x n).m * (x n).t) l (𝓝 0) := by
  constructor
  · intro h
    have h' := (h.log one_ne_zero).const_mul (-2)
    rw [log_one,mul_zero] at h'
    apply h'.congr'
    filter_upwards with n
    simp only [atten,log_exp]
    ring
  · intro h
    have h' := (h.neg.div_const 2).rexp
    rw [neg_zero,zero_div,exp_zero] at h'
    exact h'

theorem tail_iff :
    Tendsto (fun n => tailTerm (x n).m (x n).t) l (𝓝 0) ↔
    Tendsto (fun n => (x n).t) l atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro b
    filter_upwards [h.eventually_lt_const (show 0 < exp (-b)/2 by positivity)] with n hn
    have he : exp (-(x n).t) < exp (-b) := by
      linarith only [hn,(tail_compare (x n).m (x n).ht).1]
    exact (neg_lt_neg_iff.mp (exp_lt_exp.mp he)).le
  · intro h
    have hu := tendsto_exp_neg_atTop_nhds_zero.comp
      (h.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (tail_pos _ _).le) ?_
    intro n
    change tailTerm _ _ ≤ exp (-((x n).t / 2))
    rw [← neg_div]
    exact (tail_compare _ (x n).ht).2

/-- Equivalence at diverging times, including sequences containing a = 0. -/
theorem gt_iff_at (ht : Tendsto (fun n => (x n).t) l atTop) :
    Tendsto (fun n => g (x n).m * (x n).t) l (𝓝 0) ↔
    Tendsto (fun n => a (x n).m * (x n).t) l (𝓝 0) := by
  constructor
  · intro h
    have hu := h.const_mul 2
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun n => mul_nonneg (a_nonneg _) (x n).ht) ?_
    filter_upwards [ht.eventually_ge_atTop 1,h.eventually_le_const
      (show (0 : ℝ) < 1/2 by norm_num)] with n h₁ h₂
    have hg : g (x n).m ≤ 1/2 :=
      (le_mul_of_one_le_right (g_bounds _).1 h₁).trans h₂
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (a_le _ hg) (x n).ht
  · intro h
    have hu := h.const_mul 2
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => mul_nonneg (g_bounds _).1 (x n).ht) ?_
    intro n
    exact (mul_le_mul_of_nonneg_right (g_le _) (x n).ht).trans_eq (mul_assoc _ _ _)

end

section

/-! ## Equation (15) in both directions -/

variable {ι : Type*} (x : ι → Trial) {l : Filter ι}

theorem eventually_one (hf : Tendsto (fun n => (x n).excess) l (𝓝 (9/5))) :
    ∀ᶠ n in l, (x n).r = 1 := by
  filter_upwards [hf.eventually_const_lt (show (3:ℝ)/2 < 9/5 by norm_num)] with n hn
  exact (x n).radius_one_of_large hn

theorem deficit_vanishes (hf : Tendsto (fun n => (x n).excess) l (𝓝 (9/5))) :
    Tendsto (fun n => atten (x n).m (x n).t) l (𝓝 1) ∧
    Tendsto (fun n => tailTerm (x n).m (x n).t) l (𝓝 0) := by
  have hr := eventually_one x hf
  have hd := (hf.const_sub (9/5)).const_mul 5
  rw [sub_self,mul_zero] at hd
  constructor
  · have hl := hd.const_sub 1
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
      (Eventually.of_forall fun n => atten_le _ (x n).ht)
    filter_upwards [hr] with n hn
    linarith only [((x n).deficit hn).1,tail_pos (x n).m (x n).t]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun n => (tail_pos _ _).le) ?_
    filter_upwards [hr] with n hn
    linarith only [((x n).deficit hn).1,atten_le (x n).m (x n).ht,tail_pos (x n).m (x n).t]

theorem approach (hr : ∀ᶠ n in l, (x n).r = 1)
    (ht : Tendsto (fun n => (x n).t) l atTop)
    (hg : Tendsto (fun n => g (x n).m * (x n).t) l (𝓝 0)) :
    Tendsto (fun n => (x n).excess) l (𝓝 (9/5)) := by
  have hl := (((atten_iff x).mpr hg).const_mul (9/5)).sub (((tail_iff x).mpr ht).const_mul 2)
  rw [mul_one,mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (x n).strict.le)
  filter_upwards [hr] with n hn
  linarith only [((x n).deficit hn).2]

theorem along :
    Tendsto (fun n => (x n).excess) l (𝓝 (9/5)) ↔
    (∀ᶠ n in l, (x n).r = 1) ∧ Tendsto (fun n => (x n).t) l atTop ∧
    Tendsto (fun n => g (x n).m * (x n).t) l (𝓝 0) := by
  constructor
  · intro hf
    obtain ⟨ha,hb⟩ := deficit_vanishes x hf
    exact ⟨eventually_one x hf,(tail_iff x).mp hb,(atten_iff x).mp ha⟩
  · rintro ⟨hr,ht,hg⟩
    exact approach x hr ht hg

theorem eq15 (s : ℕ → Trial) :
    Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) ↔
    (∀ᶠ n in atTop, (s n).r = 1) ∧ Tendsto (fun n => (s n).t) atTop atTop ∧
    Tendsto (fun n => g (s n).m * (s n).t) atTop (𝓝 0) :=
  along s

theorem eq15_a (s : ℕ → Trial) :
    Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) ↔
    (∀ᶠ n in atTop, (s n).r = 1) ∧ Tendsto (fun n => (s n).t) atTop atTop ∧
    Tendsto (fun n => a (s n).m * (s n).t) atTop (𝓝 0) := by
  rw [eq15]
  exact ⟨fun ⟨hr,ht,hg⟩ => ⟨hr,ht,(gt_iff_at s ht).mp hg⟩,
    fun ⟨hr,ht,ha⟩ => ⟨hr,ht,(gt_iff_at s ht).mpr ha⟩⟩

end

section

/-! ## Equation (15) directly in the original variables -/

/-- The period, centre, radius, model and time may all vary. The proof of
nonzero period is immaterial, as is the choice of witnesses for hV. -/
theorem eq15_explicit (m : ℕ → Model) (L : ℕ → ℕ) (nz : ∀ n, NeZero (L n))
    (hL : ∀ n, 3 ≤ L n) (o : ∀ n, Torus (L n)) (r : ℕ → ℕ) (t : ℕ → ℝ)
    (ht : ∀ n, 0 ≤ t n) (hV : ∀ n, Nonempty (Site (o n) (r n))) :
    Tendsto (fun n => @F (L n) (nz n) (m n) (hL n) (o n) (r n) (t n) (ht n) (hV n))
      atTop (𝓝 (9/5)) ↔
    (∀ᶠ n in atTop, r n = 1) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n => Real.tanh (a (m n)) * t n) atTop (𝓝 0) := by
  simp_rw [← g_tanh]
  exact eq15 (fun n => ⟨m n,L n,hL n,o n,r n,t n,ht n,hV n⟩)

end

section

/-! ## The optimal coefficient on a family of models -/

/-- The upper half of the original full trace-norm comparison. This tests
every ball, including those with no active sites. -/
def Admissible (S : Set Model) (C : ℝ) : Prop :=
  ∀ m ∈ S, ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
    (t : ℝ), 0 ≤ t → ballDistance m hL o r 0 le_rfl t ≤
      2 * classicalMax m hL o r t + exp (-cStar m * t) * (C * Fintype.card (Site o r))

def values (S : Set Model) : Set ℝ :=
  {z | ∃ x : Trial, x.m ∈ S ∧ x.excess = z}

def optimal (S : Set Model) : ℝ := sSup (values S)
def floorA (S : Set Model) : ℝ := sInf (a '' S)

section
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

include ht in
theorem lower_all (r : ℕ) :
    2 * classicalMax m hL o r t ≤ ballDistance m hL o r 0 le_rfl t := by
  have h := Davies.distance_lower (bath m hL o r) ht
  rw [max_classical] at h
  exact h

include ht in
theorem empty_bound (r : ℕ) (he : IsEmpty (Site o r)) (C : ℝ) :
    ballDistance m hL o r 0 le_rfl t ≤
      2 * classicalMax m hL o r t + exp (-cStar m * t) * (C * Fintype.card (Site o r)) := by
  have h := Davies.distance_upper (bath m hL o r) ht
  have hκ : (bath m hL o r).κ = 0 := rfl
  rw [max_classical,prefactor,ite_eq_left hκ,Fintype.card_eq_zero_iff.mpr he] at h
  rw [Fintype.card_eq_zero_iff.mpr he]
  simpa only [Nat.cast_zero,mul_zero,zero_mul,zero_add,add_zero,ballDistance] using h

theorem F_bound_iff (r : ℕ) (hV : Nonempty (Site o r)) (C : ℝ) :
    F m hL o r t ht hV ≤ C ↔
    ballDistance m hL o r 0 le_rfl t ≤
      2 * classicalMax m hL o r t + exp (-cStar m * t) * (C * Fintype.card (Site o r)) := by
  have he : ballDistance m hL o r 0 le_rfl t =
      Audit.spectralSup (bath m hL o r) t ht := matrix_supremum _ ht
  rw [he,F_le_iff]

theorem excess_mk (r : ℕ) (hV : Nonempty (Site o r)) :
    (Trial.mk m L hL o r t ht hV).excess = F m hL o r t ht hV := rfl

end

theorem admissible_iff (S : Set Model) (C : ℝ) :
    Admissible S C ↔ C ∈ upperBounds (values S) := by
  constructor
  · rintro h _ ⟨x,hm,rfl⟩
    let _ : NeZero x.L := ⟨by have := x.hL; omega⟩
    exact (F_bound_iff x.m x.hL x.o x.ht x.r x.hV C).mpr
      (h x.m hm x.L x.hL x.o x.r x.t x.ht)
  · intro h m hm L nz hL o r t ht
    rcases isEmpty_or_nonempty (Site o r) with he | hn
    · exact empty_bound m hL o ht r he C
    · apply (F_bound_iff m hL o ht r hn C).mp
      exact h ⟨⟨m,L,hL,o,r,t,ht,hn⟩,hm,rfl⟩

/-- A single small torus suffices to witness sharpness. -/
def unitBall (m : Model) (t : ℝ) (ht : 0 ≤ t) : Trial :=
  ⟨m,3,by decide,0,1,t,ht,⟨RadiusOne.center 0⟩⟩

variable {S : Set Model} (hS : S.Nonempty)

include hS in
theorem values_nonempty : (values S).Nonempty := by
  obtain ⟨m,hm⟩ := hS
  exact ⟨_,unitBall m 0 le_rfl,hm,rfl⟩

theorem values_bounded (S : Set Model) : BddAbove (values S) := by
  refine ⟨9/5,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact x.strict.le

include hS in
theorem optimal_le_iff (C : ℝ) : optimal S ≤ C ↔ Admissible S C := by
  rw [optimal,admissible_iff,csSup_le_iff (values_bounded S) (values_nonempty hS)]
  rfl

include hS in
theorem optimal_least : IsLeast {C | Admissible S C} (optimal S) :=
  ⟨(optimal_le_iff hS _).mp le_rfl,fun C hC => (optimal_le_iff hS C).mpr hC⟩

include hS in
theorem optimal_iff (C : ℝ) :
    IsLeast {b | Admissible S b} C ↔ optimal S = C :=
  ⟨fun h => (optimal_least hS).unique h,fun h => h ▸ optimal_least hS⟩

end

section

/-! ## A family separated from zero -/

theorem parameter_bdd (S : Set Model) : BddBelow (a '' S) := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,_,rfl⟩
  exact a_nonneg m

variable {S : Set Model} (hS : S.Nonempty)

theorem floorA_le {m : Model} (hm : m ∈ S) : floorA S ≤ a m :=
  csInf_le (parameter_bdd S) (Set.mem_image_of_mem a hm)

include hS

theorem floorA_nonneg : 0 ≤ floorA S := by
  apply le_csInf (hS.image a)
  rintro _ ⟨m,_,rfl⟩
  exact a_nonneg m

theorem optimal_bound : optimal S ≤ (17 + exp (-2 * floorA S))/10 := by
  apply csSup_le (values_nonempty hS)
  rintro _ ⟨x,hm,rfl⟩
  exact x.bound.trans (ceiling_anti (floorA_le hm))

theorem optimal_upper : optimal S ≤ 9/5 := by
  have h := (optimal_bound hS).trans (ceiling_anti (floorA_nonneg hS))
  norm_num [ceiling] at h
  exact h

theorem optimal_strict (h : 0 < floorA S) : optimal S < 9/5 :=
  (optimal_bound hS).trans_lt (ceiling_lt h)

end

section

/-! ## A family with infimum zero, possibly unattained -/

def step (n : ℕ) : ℝ := (n : ℝ) + 1

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_limit : Tendsto step atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  exact Eventually.of_forall fun n => by change (n : ℝ) ≤ (n : ℝ) + 1; linarith

variable {S : Set Model} (hS : S.Nonempty)
include hS

theorem small_model (h : floorA S = 0) (n : ℕ) :
    ∃ m ∈ S, a m < 1 / (step n)^2 := by
  have hlt : sInf (a '' S) < 1 / (step n)^2 := by
    rw [← show floorA S = sInf (a '' S) from rfl,h]
    exact one_div_pos.mpr (sq_pos_of_pos (step_pos n))
  obtain ⟨_,⟨m,hm,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (hS.image a) hlt
  exact ⟨m,hm,ha⟩

/-- A diagonal choice of parameters works even without any zero in the family.
The torus, centre and radius stay fixed. -/
theorem sharp_sequence (h : floorA S = 0) :
    ∃ s : ℕ → Trial,
      (∀ n, (s n).m ∈ S ∧ (s n).L = 3 ∧ (s n).r = 1 ∧
        (s n).t = step n ∧ a (s n).m < 1 / (step n)^2) ∧
      Tendsto (fun n => (s n).excess) atTop (𝓝 (9/5)) := by
  choose u hu ha using small_model hS h
  let s := fun n => unitBall (u n) (step n) (step_pos n).le
  refine ⟨s,fun n => ⟨hu n,rfl,rfl,rfl,ha n⟩,?_⟩
  apply (eq15_a s).mpr
  refine ⟨Eventually.of_forall fun _ => rfl,step_limit,?_⟩
  have hi : Tendsto (fun n => 1 / step n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => mul_nonneg (a_nonneg _) (step_pos n).le) ?_
  intro n
  change a (u n) * step n ≤ 1 / step n
  rw [le_div_iff₀ (step_pos n),mul_assoc,← sq]
  exact ((lt_div_iff₀ (sq_pos_of_pos (step_pos n))).mp (ha n)).le

theorem optimal_of_zero (h : floorA S = 0) : optimal S = 9/5 := by
  obtain ⟨s,hs,hl⟩ := sharp_sequence hS h
  apply le_antisymm (optimal_upper hS)
  apply le_of_tendsto hl
  exact Eventually.of_forall fun n =>
    le_csSup (values_bounded S) ⟨s n,(hs n).1,rfl⟩

theorem optimal_eq_iff : optimal S = 9/5 ↔ floorA S = 0 := by
  refine ⟨fun h => ?_, optimal_of_zero hS⟩
  exact (floorA_nonneg hS).eq_or_lt.resolve_right
    (fun hp => (optimal_strict hS hp).ne h) |>.symm

theorem family_sharp :
    IsLeast {C | Admissible S C} (9/5) ↔ sInf (a '' S) = 0 :=
  (optimal_iff hS _).trans (optimal_eq_iff hS)

theorem family_positive (h : 0 < floorA S) :
    optimal S ≤ (17 + exp (-2*floorA S))/10 ∧
      (17 + exp (-2*floorA S))/10 < 9/5 :=
  ⟨optimal_bound hS,ceiling_lt h⟩

end

section

/-! ## Compatibility with the original unrestricted comparison -/

theorem admissible_univ (C : ℝ) :
    Admissible Set.univ C ↔ Review.UniformCoefficient C := by
  constructor
  · intro h m L nz hL o r t ht
    have hu := h m (Set.mem_univ m) L hL o r t ht
    rw [ballDistance,matrix_supremum _ ht,add_comm,mul_comm (exp _)] at hu
    exact hu
  · intro h m _ L nz hL o r t ht
    rw [ballDistance,matrix_supremum _ ht,add_comm,mul_comm (exp _)]
    exact h m L hL o r t ht

theorem family_comparison {S : Set Model} (hS : S.Nonempty)
    {m : Model} (hm : m ∈ S) {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (o : Torus L) (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    2 * classicalMax m hL o r t ≤ ballDistance m hL o r 0 le_rfl t ∧
    ballDistance m hL o r 0 le_rfl t ≤
      2 * classicalMax m hL o r t + optimal S * Fintype.card (Site o r) * exp (-cStar m*t) := by
  refine ⟨lower_all m hL o ht r,?_⟩
  rw [mul_comm _ (exp _)]
  exact (optimal_least hS).1 m hm L hL o r t ht

theorem endpoint_not_attained {S : Set Model} (hS : S.Nonempty) (h : floorA S = 0) :
    optimal S ∉ values S := by
  rw [optimal_of_zero hS h]
  rintro ⟨x,_,hx⟩
  exact x.strict.ne hx

end

end
end IsingGraphBalls.Sharpness
