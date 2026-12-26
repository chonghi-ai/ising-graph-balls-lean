import IsingGraphBalls_B03
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Graph balls on the Ising torus, Batch 04. Rate-one dynamics

Section 3 of *Rapid mixing on graph balls of the two-dimensional Ising torus* (v4).
The only mixing input in the final theorems is (2), at the origin of centered
squares. All locally updated laws are the Ising laws of Batches 02 and 03.

* `section_three` derives (1) with C = 1 by comparing block and one-site
  dissipation on increasing signed densities. `explicit_bound` gives the rate.
* `Chain.initial`, `Chain.semigroup`, `Chain.backward`, `Chain.stationary`,
  `heat_rule` and `boundary_only` specify and check the dynamics.
* `equation_four` and `section_three_intervals` also give the manuscript's
  random-color count inequality and interval estimate. `rapid_by_censoring`
  finishes this second proof. We compare ordered expectations in place of
  explicitly constructing probability spaces of paths and Wasserstein couplings.
* `Chain.peres_winkler` handles finite schedules. For real-time intervals
  `Chain.interpolate` uses the same local inequality directly on the flows.

Lean 4.37.1. Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## The Boolean cube and one-site heat baths -/

abbrev State (A : Type) := A → Bool
abbrev Obs (A : Type) := State A → ℝ

variable {A : Type} [DecidableEq A]

def setAt (i : A) (b : Bool) (x : State A) : State A := fun j => if j = i then b else x j

@[simp] theorem at_same (i : A) (b : Bool) (x : State A) : setAt i b x i = b := by simp [setAt]
theorem at_ne {i j : A} (b : Bool) (x : State A) (h : j ≠ i) :
    setAt i b x j = x j := ite_eq_right h
@[simp] theorem at_twice (i : A) (b c : Bool) (x : State A) :
    setAt i b (setAt i c x) = setAt i b x := by
  funext j
  by_cases h : j = i <;> simp [setAt,h]

theorem at_self {i : A} {b : Bool} {x : State A} (h : x i = b) : setAt i b x = x := by
  funext j
  by_cases hj : j = i <;> simp [setAt,hj,h]

theorem at_le {i : A} {b c : Bool} {x y : State A} (h : x ≤ y) (hb : b ≤ c) :
    setAt i b x ≤ setAt i c y := by
  intro j
  by_cases hj : j = i
  · simpa only [hj,at_same] using hb
  · simpa only [at_ne _ _ hj] using h j

theorem lower_le (i : A) (x : State A) : setAt i false x ≤ x := by
  exact (at_le (i := i) (le_refl x) (Bool.false_le (x i))).trans (at_self rfl).le

variable [Fintype A]

theorem mono_of_edges {f : Obs A}
    (h : ∀ (i : A) x, f (setAt i false x) ≤ f (setAt i true x)) : Monotone f := by
  suffices H : ∀ s : Finset A, ∀ x y, x ≤ y → (∀ j ∉ s, x j = y j) → f x ≤ f y from
    fun x y hxy => H univ x y hxy (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y _ ha
    exact le_of_eq (congrArg f (funext fun j => ha j (notMem_empty _)))
  | @insert i s hi ih =>
    intro x y hxy ha
    have h₁ : f x ≤ f (setAt i (y i) x) := by
      by_cases he : x i = y i
      · rw [at_self he]
      have hx : x i = false := Bool.eq_false_iff.mpr
        (fun e => he (e.trans (Bool.le_iff_imp.mp (hxy i) e).symm))
      have hy : y i = true := by cases a : y i; exact (he (hx.trans a.symm)).elim; rfl
      simpa only [hy,at_self hx] using h i x
    apply h₁.trans
    apply ih
    · exact (at_le hxy le_rfl).trans (at_self rfl).le
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    rw [at_ne _ _ hji]
    exact ha j (by simp [hji,hj])

def bit (i : A) (x : State A) : ℝ := if x i then 1 else 0
def total (x : State A) : ℝ := ∑ i, bit i x
def inCount (s : Finset A) (x : State A) : ℝ := ∑ i ∈ s, bit i x

omit [DecidableEq A] in
theorem total_nonneg (x : State A) : 0 ≤ total x := by
  apply sum_nonneg
  intro i _
  unfold bit
  split <;> norm_num

theorem total_edge (i : A) (x : State A) :
    total (setAt i true x) = total (setAt i false x) + 1 := by
  rw [← sub_eq_iff_eq_add',total,total,← sum_sub_distrib]
  rw [sum_eq_single i]
  · simp [bit]
  · intro j _ hj
    simp [bit,at_ne _ _ hj]
  · simp

theorem total_incr : Monotone (total (A := A)) :=
  mono_of_edges (fun i x => by rw [total_edge]; linarith)

structure Chain (A : Type) [Fintype A] [DecidableEq A] (D : ℝ) where
  π : State A → ℝ
  pos : ∀ x, 0 < π x
  mass : ∑ x, π x = 1
  p : A → Obs A
  ratio : ∀ i x, p i x = π (setAt i true x) / (π (setAt i true x) + π (setAt i false x))
  inc : ∀ i, Monotone (p i)
  floor : ∀ i x, 1 ≤ D * (1 - p i x)

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem prob (i : A) (x : State A) : 0 ≤ q.p i x ∧ q.p i x ≤ 1 := by
  rw [q.ratio]
  have a := q.pos (setAt i true x)
  have b := q.pos (setAt i false x)
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

@[simp] theorem p_at (i : A) (b : Bool) (x : State A) :
    q.p i (setAt i b x) = q.p i x := by rw [q.ratio,q.ratio,at_twice,at_twice]

def bath (i : A) (f : Obs A) (x : State A) : ℝ :=
  q.p i x * f (setAt i true x) + (1-q.p i x) * f (setAt i false x)

@[simp] theorem bath_at (i : A) (f : Obs A) (b : Bool) (x : State A) :
    q.bath i f (setAt i b x) = q.bath i f x := by simp [bath]

theorem bath_mono (i : A) {f : Obs A} (hf : Monotone f) : Monotone (q.bath i f) := by
  intro x y hxy
  have ha := mul_le_mul_of_nonneg_left (hf (at_le (i := i) hxy (le_refl true))) (q.prob i x).1
  have hb := mul_le_mul_of_nonneg_left (hf (at_le (i := i) hxy (le_refl false)))
    (sub_nonneg.mpr (q.prob i x).2)
  have hc := mul_nonneg (sub_nonneg.mpr (q.inc i hxy))
    (sub_nonneg.mpr (hf (at_le (i := i) (le_refl y) (Bool.false_le true))))
  unfold bath
  linarith only [ha,hb,hc]

def flipAt (i : A) (x : State A) : State A := setAt i (!(x i)) x

omit [Fintype A] in
theorem inv_flip (i : A) : Function.Involutive (flipAt i) := by
  intro x
  simp only [flipAt,at_same,Bool.not_not,at_twice]
  exact at_self rfl

theorem bath_balance (i : A) (f : Obs A) (x : State A) :
    q.π x * (q.bath i f x - f x) =
      -(q.π (flipAt i x) * (q.bath i f (flipAt i x) - f (flipAt i x))) := by
  have he : (q.π (setAt i true x) + q.π (setAt i false x)) * q.bath i f x =
      q.π (setAt i true x) * f (setAt i true x) + q.π (setAt i false x) * f (setAt i false x) := by
    rw [bath,q.ratio]
    have hs := add_pos (q.pos (setAt i true x)) (q.pos (setAt i false x))
    field_simp
    ring
  unfold flipAt
  rw [bath_at]
  cases hx : x i <;> simp only [Bool.not_false,Bool.not_true,at_self hx] at he ⊢ <;> linarith only [he]

theorem bath_stat (i : A) (f : Obs A) :
    ∑ x, q.π x * q.bath i f x = ∑ x, q.π x * f x := by
  let H := fun x => q.π x * (q.bath i f x - f x)
  have h : ∑ x, H x = ∑ x, -H x :=
    Fintype.sum_equiv ((inv_flip i).toPerm _) H (fun x => -H x) (q.bath_balance i f)
  simp only [H, sum_neg_distrib, mul_sub, sum_sub_distrib] at h
  linarith

theorem bath_pair (i : A) (g f : Obs A) :
    ∑ x, q.π x * (g x * q.bath i f x) = ∑ x, q.π x * (q.bath i g x * f x) := by
  rw [← q.bath_stat i (fun x => g x * q.bath i f x),
    ← q.bath_stat i (fun x => q.bath i g x * f x)]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [bath,p_at,at_twice]
  ring

end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Comparing block discrepancies with single-site dissipation -/
variable {A : Type} [Fintype A] [DecidableEq A]

def clearOn (s : Finset A) (x : State A) : State A := fun i => if i ∈ s then false else x i

omit [Fintype A] in
theorem clear_le (s : Finset A) (x : State A) : clearOn s x ≤ x := by
  intro i
  unfold clearOn
  split
  · exact Bool.false_le _
  · exact le_rfl

omit [Fintype A] in
theorem clear_insert (s : Finset A) (i : A) (x : State A) :
    clearOn (insert i s) x = clearOn s (setAt i false x) := by
  funext j
  by_cases h : j = i <;> by_cases hj : j ∈ s <;> simp [clearOn,setAt,hj,h]

namespace Chain
variable {D : ℝ} (q : Chain A D)
def br (g f : Obs A) : ℝ := ∑ x, q.π x * (g x * f x)
def dropAt (g : Obs A) (i : A) : ℝ := q.br g total - q.br g (q.bath i total)
def loss (g : Obs A) : ℝ := ∑ i, q.dropAt g i

theorem br_sub (g f h : Obs A) :
    q.br g (fun x => f x - h x) = q.br g f - q.br g h := by simp [br,mul_sub,sum_sub_distrib]

theorem br_mul (g : Obs A) (c : ℝ) (f : Obs A) :
    q.br g (fun x => c * f x) = c * q.br g f := by
  unfold br
  rw [mul_sum]
  exact sum_congr rfl (fun x _ => by ring)

theorem br_sum {ι : Type} (g : Obs A) (s : Finset ι) (f : ι → Obs A) :
    q.br g (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, q.br g (f i) := by
  simp only [br,mul_sum]
  rw [sum_comm]

theorem drop_eq (g : Obs A) (i : A) :
    q.dropAt g i = ∑ x, q.π x * ((1-q.p i x) * (g x - g (setAt i false x))) := by
  have h : ∑ x, q.π x * (g (setAt i false x) * total x) =
      ∑ x, q.π x * (g (setAt i false x) * q.bath i total x) := by
    rw [q.bath_pair i (fun x => g (setAt i false x))]
    refine sum_congr rfl ?_
    intro x _
    simp only [bath,at_twice]
    ring
  unfold dropAt br
  have he (a b c d : ℝ) (hc : c = d) : a-b = (a-c)-(b-d) := by rw [hc]; ring
  rw [he _ _ _ _ h]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  rw [bath,total_edge]
  cases hx : x i
  · simp only [at_self hx]; ring
  · have ht := total_edge i x
    rw [at_self hx] at ht
    rw [ht]
    ring

theorem drop_nonneg {g : Obs A} (hg : Monotone g) (i : A) : 0 ≤ q.dropAt g i := by
  rw [q.drop_eq]
  exact sum_nonneg fun x _ => mul_nonneg (q.pos x).le (mul_nonneg
    (sub_nonneg.mpr (q.prob i x).2) (sub_nonneg.mpr (hg (lower_le i x))))

theorem down_cost (hd : 1 ≤ D) {f : Obs A} (hf : ∀ x, 0 ≤ f x) (i : A) :
    (∑ x, q.π x * f (setAt i false x)) ≤ D * ∑ x, q.π x * f x := by
  rw [← q.bath_stat i f,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm D]
  apply mul_le_mul_of_nonneg_left _ (q.pos x).le
  have h := mul_le_mul_of_nonneg_right (q.floor i x) (hf (setAt i false x))
  have h' := mul_nonneg (show 0 ≤ D by linarith)
    (mul_nonneg (q.prob i x).1 (hf (setAt i true x)))
  unfold bath
  linarith only [h,h']

theorem clear_cost (hd : 1 ≤ D) {g : Obs A} (hg : Monotone g) (s : Finset A) :
    (∑ x, q.π x * (g x - g (clearOn s x))) ≤ D ^ s.card * ∑ i ∈ s, q.dropAt g i := by
  induction s using Finset.induction_on with
  | empty =>
    have e (x : State A) : clearOn ∅ x = x := by funext i; simp [clearOn]
    simp [e]
  | @insert i s hi ih =>
    have hD : 0 ≤ D := by linarith
    have h1 : (∑ x, q.π x * (g x - g (setAt i false x))) ≤ D * q.dropAt g i := by
      rw [q.drop_eq,mul_sum]
      apply sum_le_sum
      intro x _
      rw [mul_left_comm D, ← mul_assoc D]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sub_nonneg.mpr
        (hg (lower_le i x))) (q.floor i x)) (q.pos x).le
    have h2 := (q.down_cost hd (f := fun x => g x - g (clearOn s x))
      (fun x => sub_nonneg.mpr (hg (clear_le s x))) i).trans (mul_le_mul_of_nonneg_left ih hD)
    have h3 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := s.card) hd)
      (mul_nonneg hD (q.drop_nonneg hg i))
    rw [card_insert_of_notMem hi,pow_succ,sum_insert hi]
    have he (x : State A) : g x - g (clearOn (insert i s) x) =
        (g x - g (setAt i false x)) + (g (setAt i false x) - g (clearOn s (setAt i false x))) := by
      rw [clear_insert]; ring
    simp only [he,mul_add,sum_add_distrib]
    linarith only [h1,h2,h3]

/-- A block mean must exactly cancel against any observable of the complement. -/
def Centered (s : Finset A) (f : Obs A) : Prop :=
  ∀ g : Obs A, q.br (fun x => g (clearOn s x)) (fun x => inCount s x - f x) = 0

theorem compare_block (hd : 1 ≤ D) {g : Obs A} (hg : Monotone g)
    {s : Finset A} {f : Obs A} (hc : q.Centered s f) (hf : ∀ x, 0 ≤ f x)
    {k : ℕ} (hs : s.card ≤ k) :
    q.br g (fun x => inCount s x - f x) ≤ ((k:ℝ) * D^k) * ∑ i ∈ s, q.dropAt g i := by
  have h0 : 0 ≤ ∑ i ∈ s, q.dropAt g i := sum_nonneg fun i _ => q.drop_nonneg hg i
  have h1 := (q.clear_cost hd hg s).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hd hs) h0)
  rw [mul_assoc,← sub_zero (q.br g _),← hc g]
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k))
  unfold br
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  have hm : inCount s x ≤ (k:ℝ) := calc
    _ ≤ ∑ _i ∈ s, (1:ℝ) := sum_le_sum fun i _ => by unfold bit; split <;> norm_num
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hs
  have h := mul_le_mul_of_nonneg_left (show inCount s x - f x ≤ (k:ℝ) by linarith [hf x])
    (mul_nonneg (q.pos x).le (sub_nonneg.mpr (hg (clear_le s x))))
  linarith only [h]
end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Coercivity on increasing signed densities -/
variable {A : Type} [Fintype A] [DecidableEq A]

def uniformRate (k : ℕ) (D : ℝ) : ℝ := 1 / (2 * (k:ℝ) * D^k)

theorem rate_range {k : ℕ} (hk : 0 < k) {D : ℝ} (hd : 1 ≤ D) :
    0 < uniformRate k D ∧ uniformRate k D ≤ 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : 1 ≤ 2 * (k:ℝ) * D^k :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hd)
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num)⟩

namespace Chain
variable {D : ℝ} (q : Chain A D)

def Good (g : Obs A) : Prop := Monotone g ∧ ∀ f : Obs A, Monotone f → 0 ≤ q.br g f

def Speed (c : ℝ) : Prop := ∀ g : Obs A, q.Good g → c * q.br g total ≤ q.loss g

theorem via_cover {Z : Type} [Fintype Z] (s : Z → Finset A) (f : Z → Obs A)
    {k : ℕ} {b : ℝ} (hd : 1 ≤ D) (hk : 0 < k) (hb : 0 < b)
    (hs : ∀ z, (s z).card ≤ k)
    (hcov : ∀ a : A → ℝ, (∑ z, ∑ i ∈ s z, a i) = b * ∑ i, a i)
    (hc : ∀ z, q.Centered (s z) (f z)) (hf : ∀ z x, 0 ≤ f z x)
    (hm : Monotone fun x => b/2 * total x - ∑ z, f z x) :
    q.Speed (uniformRate k D) := by
  intro g hg
  have h := sum_le_sum (s := univ) fun z _ => q.compare_block hd hg.1 (hc z) (hf z) (hs z)
  have e : (∑ z, q.br g (inCount (s z))) = b * q.br g total := by
    change (∑ z, q.br g (fun x => ∑ i ∈ s z, bit i x)) = b * q.br g (fun x => ∑ i, bit i x)
    simp only [q.br_sum]
    exact hcov (fun i => q.br g (bit i))
  simp only [q.br_sub,sum_sub_distrib,e,← mul_sum,hcov] at h
  have u := hg.2 _ hm
  rw [q.br_sub,q.br_mul,q.br_sum] at u
  have hD : 0 < D := by linarith
  unfold uniformRate loss
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [h,u]

theorem whole (hd : 1 ≤ D) {k : ℕ} (hk : 0 < k) (hs : Fintype.card A ≤ k) :
    q.Speed (uniformRate k D) := by
  let a := ∑ x, q.π x * total x
  refine q.via_cover (fun _ : Unit => univ) (fun _ _ => a) hd hk (b := 1)
    one_pos (fun _ => by simpa using hs) (fun f => by simp) ?_ ?_ ?_
  · intro z g
    have e (x : State A) : clearOn univ x = ⊥ := by funext i; simp [clearOn]
    unfold br
    simp only [e,inCount]
    simp only [mul_sub,sum_sub_distrib,mul_left_comm (q.π _) (g ⊥),← mul_sum,← sum_mul,q.mass,one_mul]
    change g ⊥ * a - g ⊥ * a = 0
    exact sub_self _
  · exact fun _ _ => sum_nonneg fun x _ => mul_nonneg (q.pos x).le (total_nonneg x)
  · intro x y hxy
    exact sub_le_sub (mul_le_mul_of_nonneg_left (total_incr hxy) (by norm_num : (0:ℝ) ≤ 1/2)) le_rfl
end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Random scan, with one null update to include the empty chain -/
variable {A : Type} [Fintype A] [DecidableEq A]

def clock (A : Type) [Fintype A] : ℝ := 1 + Fintype.card A

theorem clock_ge (A : Type) [Fintype A] : 1 ≤ clock A := by simp [clock]
theorem clock_pos (A : Type) [Fintype A] : 0 < clock A := one_pos.trans_le (clock_ge A)

namespace Chain
variable {D : ℝ} (q : Chain A D)

def scan (f : Obs A) (x : State A) : ℝ :=
  (clock A)⁻¹ * (f x + ∑ i, q.bath i f x)

theorem scan_mono {f : Obs A} (hf : Monotone f) : Monotone (q.scan f) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (add_le_add (hf h)
    (sum_le_sum fun i _ => q.bath_mono i hf h)) (inv_nonneg.mpr (clock_pos A).le)

theorem br_scan (g f : Obs A) :
    q.br g (q.scan f) = (clock A)⁻¹ * (q.br g f + ∑ i, q.br g (q.bath i f)) := by
  unfold scan
  rw [q.br_mul]
  have ha (f h : Obs A) : q.br g (fun x => f x + h x) = q.br g f + q.br g h := by
    simp only [br,mul_add,sum_add_distrib]
  rw [ha,q.br_sum]

theorem symmetric (g f : Obs A) : q.br (q.scan g) f = q.br g (q.scan f) := by
  have he (a b : Obs A) : q.br a b = q.br b a := sum_congr rfl fun _ _ => by rw [mul_comm (a _)]
  rw [he,br_scan,br_scan,he f g]
  congr 2
  exact sum_congr rfl fun i _ => (he _ _).trans (q.bath_pair i g f).symm

theorem scan_const (a : ℝ) : q.scan (fun _ => a) = fun _ => a := by
  have h (x : State A) (i : A) : q.bath i (fun _ => a) x = a := by unfold bath; ring
  funext x
  rw [scan,inv_mul_eq_div,div_eq_iff (clock_pos A).ne']
  simp only [h,sum_const,card_univ,nsmul_eq_mul,clock]
  ring

theorem stat_scan (f : Obs A) : ∑ x, q.π x * q.scan f x = ∑ x, q.π x * f x := by
  simpa only [br,q.scan_const,one_mul] using (q.symmetric (fun _ => 1) f).symm

theorem br_scan_total (g : Obs A) :
    q.br g (q.scan total) = q.br g total - (clock A)⁻¹ * q.loss g := by
  rw [q.br_scan]
  unfold loss dropAt
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have h := clock_pos A
  field_simp
  unfold clock
  ring

def iter : ℕ → Obs A → Obs A
  | 0, f => f
  | n+1, f => q.scan (iter n f)

theorem iter_mono (n : ℕ) {f : Obs A} (hf : Monotone f) : Monotone (q.iter n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact q.scan_mono ih

theorem stat_iter (n : ℕ) (f : Obs A) :
    ∑ x, q.π x * q.iter n f x = ∑ x, q.π x * f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,q.stat_scan,ih]

def atom (x : State A) (y : State A) : ℝ := if x = y then (q.π x)⁻¹ else 0
def gap : Obs A := fun x => q.atom ⊤ x - q.atom ⊥ x

theorem br_atom (x : State A) (f : Obs A) : q.br (q.atom x) f = f x := by
  simp [br,atom,← mul_assoc,(q.pos x).ne']

theorem gap_eq (f : Obs A) : q.br q.gap f = f ⊤ - f ⊥ := by
  have h : q.br q.gap f = q.br (q.atom ⊤) f - q.br (q.atom ⊥) f := by
    simp [br,gap,sub_mul,mul_sub,sum_sub_distrib]
  rw [h,br_atom,br_atom]

theorem gap_good : q.Good q.gap := by
  refine ⟨?_,fun f hf => by rw [gap_eq]; exact sub_nonneg.mpr (hf bot_le)⟩
  intro x y hxy
  apply sub_le_sub
  · by_cases hx : ⊤ = x
    · rw [le_antisymm hxy (hx ▸ le_top : y ≤ x)]
    simp only [atom,ite_eq_right hx]
    split
    · exact inv_nonneg.mpr (q.pos _).le
    · exact le_rfl
  · by_cases hy : ⊥ = y
    · rw [le_antisymm hxy (hy ▸ bot_le : y ≤ x)]
    simp only [atom,ite_eq_right hy]
    split
    · exact inv_nonneg.mpr (q.pos _).le
    · exact le_rfl

theorem good_scan {g : Obs A} (hg : q.Good g) : q.Good (q.scan g) := by
  refine ⟨q.scan_mono hg.1, fun f hf => ?_⟩
  rw [q.symmetric]
  exact hg.2 _ (q.scan_mono hf)

theorem decay {c : ℝ} (hc : c ≤ 1) (hs : q.Speed c) (n : ℕ)
    (g : Obs A) (hg : q.Good g) :
    q.br g (q.iter n total) ≤ (1 - c / clock A)^n * q.br g total := by
  have h0 := clock_pos A
  have h1 : 0 ≤ 1 - c / clock A := sub_nonneg.mpr ((div_le_one h0).mpr (hc.trans (clock_ge A)))
  induction n generalizing g with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter,← q.symmetric]
    apply (ih _ (q.good_scan hg)).trans
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h1 n)
    rw [q.symmetric,q.br_scan_total,div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (hs g hg) (inv_nonneg.mpr h0.le)]

theorem extrema {c : ℝ} (hc : c ≤ 1) (hs : q.Speed c) (n : ℕ) :
    q.iter n total ⊤ - q.iter n total ⊥ ≤
      (1 - c / clock A)^n * Fintype.card A := by
  have h := q.decay hc hs n _ q.gap_good
  rw [gap_eq,gap_eq] at h
  simpa [total,bit] using h
end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## From the extremal plus-count gap to arbitrary starts -/
variable {A : Type} [Fintype A] [DecidableEq A]

def oneAt (y x : State A) : ℝ := if x = y then 1 else 0

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem scan_le {f g : Obs A} (h : ∀ x, f x ≤ g x) (x : State A) :
    q.scan f x ≤ q.scan g x := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (clock_pos A).le)
  exact add_le_add (h _) (sum_le_sum fun i _ => add_le_add
    (mul_le_mul_of_nonneg_left (h _) (q.prob i x).1)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (q.prob i x).2)))

theorem iter_prob (n : ℕ) (x y : State A) :
    0 ≤ q.iter n (oneAt y) x ∧ q.iter n (oneAt y) x ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [iter,oneAt]; split <;> norm_num
  | succ n ih =>
    rw [iter]
    exact ⟨by simpa only [q.scan_const] using q.scan_le (f := fun _ => 0) (fun z => (ih z).1) x,
      by simpa only [q.scan_const] using q.scan_le (g := fun _ => 1) (fun z => (ih z).2) x⟩

theorem iter_repr (n : ℕ) (f : Obs A) (x : State A) :
    ∑ y, q.iter n (oneAt y) x * f y = q.iter n f x := by
  induction n generalizing x with
  | zero => simp [iter,oneAt]
  | succ n ih =>
    simp only [iter,scan,bath,add_mul,sum_mul,mul_assoc,← mul_sum,sum_add_distrib]
    rw [sum_comm (s := univ (α := State A)) (t := univ (α := A))]
    rw [sum_comm (s := univ (α := State A)) (t := univ (α := A))]
    simp only [← mul_sum,ih]

theorem iter_add (n : ℕ) (f g : Obs A) (x : State A) :
    q.iter n (fun z => f z + g z) x = q.iter n f x + q.iter n g x := by
  rw [← q.iter_repr,← q.iter_repr n f,← q.iter_repr n g]
  simp only [mul_add,sum_add_distrib]

theorem iter_sub (n : ℕ) (f g : Obs A) (x : State A) :
    q.iter n (fun z => f z - g z) x = q.iter n f x - q.iter n g x := by
  rw [← q.iter_repr,← q.iter_repr n f,← q.iter_repr n g]
  simp only [mul_sub,sum_sub_distrib]

theorem iter_const (n : ℕ) (b : ℝ) : q.iter n (fun _ => b) = fun _ => b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,ih,q.scan_const]

theorem test_le {f : Obs A} (hf : ∀ u v, f u - f v ≤ 1)
    (n : ℕ) (x y : State A) :
    q.iter n f x - q.iter n f y ≤ q.iter n total ⊤ - q.iter n total ⊥ := by
  have h₁ : Monotone (fun z => total z + f z) := by
    apply mono_of_edges
    intro i z
    rw [total_edge]
    linarith only [hf (setAt i false z) (setAt i true z)]
  have h₂ : Monotone (fun z => total z - f z) := by
    apply mono_of_edges
    intro i z
    rw [total_edge]
    linarith only [hf (setAt i true z) (setAt i false z)]
  have a := q.iter_mono n h₁ (show x ≤ ⊤ from le_top)
  have b := q.iter_mono n h₁ (show ⊥ ≤ y from bot_le)
  have d := q.iter_mono n h₂ (show y ≤ ⊤ from le_top)
  have e := q.iter_mono n h₂ (show ⊥ ≤ x from bot_le)
  simp only [q.iter_add,q.iter_sub] at a b d e
  linarith only [a,b,d,e]

theorem test_decay {c : ℝ} (hc : c ≤ 1) (hs : q.Speed c) {f : Obs A}
    (hf : ∀ u v, f u - f v ≤ 1) (n : ℕ) (x : State A) :
    q.iter n f x - ∑ y, q.π y * f y ≤ (1-c/clock A)^n * Fintype.card A := by
  have h := sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (q.test_le hf n x y) (q.pos y).le
  rw [← sum_mul,mass,one_mul] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul,q.mass,one_mul,q.stat_iter] at h
  exact h.trans (q.extrema hc hs n)
end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Rate-one-per-site uniformization -/

def poisson (u : ℝ) (n : ℕ) : ℝ := exp (-u) * (u^n / n.factorial)

theorem poisson_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ poisson u n := by
  unfold poisson
  positivity

theorem poisson_series (u a : ℝ) :
    HasSum (fun n => poisson u n * a^n) (exp (u*a-u)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (u*a)).mul_left (exp (-u))
  rw [← Real.exp_eq_exp_ℝ,← exp_add,neg_add_eq_sub] at h
  exact h.congr_fun fun n => by simp only [poisson,mul_pow]; ring

theorem poisson_mass (u : ℝ) : HasSum (poisson u) 1 := by
  simpa only [one_pow,mul_one,sub_self,exp_zero] using poisson_series u 1

variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

/-- The uniformizing clock has one dummy mark and one mark per site. -/
def kernel (t : ℝ) (x y : State A) : ℝ :=
  ∑' n, poisson (clock A*t) n * q.iter n (oneAt y) x

def tv (t : ℝ) (x : State A) : ℝ := (∑ y, |q.kernel t x y - q.π y|) / 2
def distance (t : ℝ) : ℝ := univ.sup' univ_nonempty (q.tv t)

theorem generator (f : Obs A) (x : State A) :
    clock A * (q.scan f x - f x) = ∑ i, (q.bath i f x - f x) := by
  rw [scan,mul_sub,mul_inv_cancel_left₀ (clock_pos A).ne',sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,clock]
  ring

theorem series {t : ℝ} (ht : 0 ≤ t) (x y : State A) :
    HasSum (fun n => poisson (clock A*t) n * q.iter n (oneAt y) x) (q.kernel t x y) := by
  have h := poisson_nonneg (mul_nonneg (clock_pos A).le ht)
  exact (Summable.of_nonneg_of_le (fun n => mul_nonneg (h n) (q.iter_prob n x y).1)
    (fun n => mul_le_of_le_one_right (h n) (q.iter_prob n x y).2)
    (poisson_mass (clock A*t)).summable).hasSum

theorem series_test {t : ℝ} (ht : 0 ≤ t) (f : Obs A) (x : State A) :
    HasSum (fun n => poisson (clock A*t) n * q.iter n f x) (∑ y, q.kernel t x y * f y) := by
  have h := hasSum_sum (s := univ) fun y _ => (q.series ht x y).mul_right (f y)
  exact h.congr_fun fun n => by simp only [mul_assoc,← mul_sum,q.iter_repr]

theorem stochastic {t : ℝ} (ht : 0 ≤ t) (x : State A) :
    (∀ y, 0 ≤ q.kernel t x y) ∧ ∑ y, q.kernel t x y = 1 := by
  constructor
  · exact fun y => tsum_nonneg fun n =>
      mul_nonneg (poisson_nonneg (mul_nonneg (clock_pos A).le ht) n) (q.iter_prob n x y).1
  have h := q.series_test ht (fun _ => 1) x
  simp only [iter_const,mul_one] at h
  exact h.unique (poisson_mass _)

theorem stationary {t : ℝ} (ht : 0 ≤ t) (y : State A) :
    ∑ x, q.π x * q.kernel t x y = q.π y := by
  have h := hasSum_sum (s := univ) fun x _ => (q.series ht x y).mul_left (q.π x)
  refine h.unique (((poisson_mass (clock A*t)).mul_right (q.π y) |>.congr_fun ?_)
    |> (fun h => by simpa only [one_mul] using h))
  intro n
  simp only [mul_left_comm (q.π _) (poisson _ _),← mul_sum,q.stat_iter]
  simp [oneAt]

theorem continuous_test {c t : ℝ} (hc : c ≤ 1) (hs : q.Speed c)
    (ht : 0 ≤ t) {f : Obs A} (hf : ∀ u v, f u - f v ≤ 1) (x : State A) :
    (∑ y, q.kernel t x y * f y) - ∑ y, q.π y * f y ≤ Fintype.card A * exp (-c*t) := by
  have h₁ := (q.series_test ht f x).sub ((poisson_mass (clock A*t)).mul_right (∑ y, q.π y * f y))
  rw [one_mul] at h₁
  have h₂ := (poisson_series (clock A*t) (1-c/clock A)).mul_right (Fintype.card A : ℝ)
  have he : clock A*t*(1-c/clock A)-clock A*t = -c*t := by
    have h := clock_pos A
    field_simp
    ring
  rw [he,mul_comm (exp _)] at h₂
  refine hasSum_le (fun n => ?_) h₁ h₂
  rw [← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.test_decay hc hs hf n x)
    (poisson_nonneg (mul_nonneg (clock_pos A).le ht) n)

theorem tv_le {c t : ℝ} (hc : c ≤ 1) (hs : q.Speed c)
    (ht : 0 ≤ t) (x : State A) : q.tv t x ≤ Fintype.card A * exp (-c*t) := by
  let f := fun y => if q.π y ≤ q.kernel t x y then (1/2:ℝ) else -1/2
  have hf : ∀ u v, f u - f v ≤ 1 := by
    intro u v
    unfold f
    split <;> split <;> norm_num
  apply le_trans _ (q.continuous_test hc hs ht hf x)
  rw [tv,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold f
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; linarith

theorem distance_le {c t : ℝ} (hc : c ≤ 1) (hs : q.Speed c)
    (ht : 0 ≤ t) : q.distance t ≤ Fintype.card A * exp (-c*t) :=
  sup'_le _ _ fun x _ => q.tv_le hc hs ht x

end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## The actual periodic Ising Hamiltonian, with arbitrary frozen spins -/
open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

abbrev Site (o : Torus L) (r : ℕ) := {x : Torus L // Active o r x}
abbrev Outside (L : ℕ) := Torus L → Bool

def extend (τ : Outside L) (x : State (Site o r)) (a : Torus L) : Bool :=
  if h : Active o r a then x ⟨a,h⟩ else τ a

@[simp] theorem extend_val (τ : Outside L) (x : State (Site o r)) (i : Site o r) :
    extend τ x i.val = x i := dite_eq_left i.property

theorem extend_other (τ : Outside L) (x : State (Site o r)) (i : Site o r)
    {a : Torus L} (h : a ≠ i.val) (b : Bool) :
    extend τ (setAt i b x) a = extend τ x a := by
  by_cases ha : Active o r a
  · have e : (⟨a,ha⟩ : Site o r) ≠ i := fun he => h (congrArg Subtype.val he)
    simp only [extend,dite_eq_left ha,at_ne _ _ e]
  · simp only [extend,dite_eq_right ha]

theorem extend_mono (τ : Outside L) {x y : State (Site o r)} (h : x ≤ y) :
    extend τ x ≤ extend τ y := by
  intro a
  unfold extend
  split
  · exact h _
  · exact le_rfl

def physical (b : Bool) : ℝ := if b then 1 else -1
def near (a : Torus L) := (nbrs 0).image (project a)

theorem mem_near {a b : Torus L} : b ∈ near a ↔ Adj a b := by
  simp only [near,mem_image,mem_nbrs,Neighbors,sub_zero,Adj]

theorem near_symm (a b : Torus L) : b ∈ near a ↔ a ∈ near b := by
  have h : ∀ a b : Torus L, Adj a b → Adj b a := by
    rintro u _ ⟨e,he,rfl⟩
    exact ⟨-e,by simpa [l1] using he,by rw [← project_add,add_neg_cancel,project_zero]⟩
  rw [mem_near,mem_near]
  exact ⟨h a b,h b a⟩

theorem near_size (a : Torus L) : (near a).card ≤ 4 := by
  apply card_image_le.trans
  unfold nbrs
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_insert_le _ _).trans
  simp

theorem no_loop (hL : 3 ≤ L) (a : Torus L) : a ∉ near a := by
  intro ha
  obtain ⟨e,he,heq⟩ := mem_near.mp ha
  have hu : supNorm e ≤ 1 := by simp only [supNorm,l1,abs_eq_max_neg] at *; omega
  have hh := project_inj (w := 1) (by omega : 2*(1:ℤ) < L) hu
    (show supNorm 0 ≤ 1 by simp [supNorm]) (heq.trans (project_zero a).symm)
  simp [hh,l1] at he

def nbrSum (u : Outside L) (a : Torus L) := ∑ b ∈ near a, physical (u b)
variable [NeZero L]

def cross (u v : Outside L) : ℝ := ∑ a, physical (u a) * nbrSum v a

theorem cross_symm (u v : Outside L) : cross u v = cross v u := by
  have h (a : Torus L) (v : Outside L) : nbrSum v a =
      ∑ b, if b ∈ near a then physical (v b) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  simp only [cross,h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [near_symm a b]
  split <;> ring

def energyLog (m : Model) (u : Outside L) : ℝ :=
  m.β*m.h * (∑ a, physical (u a)) + m.β*m.J/2 * cross u u

def localField (m : Model) (τ : Outside L) (i : Site o r) (x : State (Site o r)) : ℝ :=
  m.β*m.h + m.β*m.J * nbrSum (extend τ x) i.val

omit [NeZero L] in
theorem local_fixed (hL : 3 ≤ L) (τ : Outside L) (i : Site o r) (x : State (Site o r))
    (b : Bool) : nbrSum (extend τ (setAt i b x)) i.val = nbrSum (extend τ x) i.val := by
  refine sum_congr rfl fun a ha => ?_
  rw [extend_other τ x i (show a ≠ i.val from fun e => no_loop hL _ (e ▸ ha))]

theorem one_change (τ : Outside L) (i : Site o r) (x : State (Site o r)) (f : Torus L → ℝ) :
    (∑ a, physical (extend τ (setAt i true x) a) * f a) -
    (∑ a, physical (extend τ (setAt i false x) a) * f a) = 2 * f i.val := by
  rw [← sum_sub_distrib,sum_eq_single i.val]
  · simp [physical]; ring
  · intro a _ ha
    rw [extend_other τ x i ha,extend_other τ x i ha,sub_self]
  · simp

theorem field_change (m : Model) (hL : 3 ≤ L) (τ : Outside L) (i : Site o r)
    (x : State (Site o r)) :
    energyLog m (extend τ (setAt i true x)) - energyLog m (extend τ (setAt i false x)) =
      2 * localField m τ i x := by
  let u := extend τ (setAt i true x)
  let v := extend τ (setAt i false x)
  have h (w : Outside L) : cross u w - cross v w = 2 * nbrSum w i.val :=
    one_change τ i x (nbrSum w)
  have h1 := h u
  have h2 := h v
  have e1 : nbrSum u i.val = nbrSum (extend τ x) i.val := local_fixed hL τ i x true
  have e2 : nbrSum v i.val = nbrSum (extend τ x) i.val := local_fixed hL τ i x false
  rw [cross_symm v u,e1] at h1
  rw [e2] at h2
  have h3 : cross u u - cross v v = 4 * nbrSum (extend τ x) i.val := by linarith
  have h4 := one_change τ i x (fun _ => 1)
  simp only [mul_one] at h4
  unfold energyLog localField
  unfold u v at h3
  linarith only [congrArg (fun b : ℝ => m.β*m.h*b) h4,congrArg (fun b : ℝ => m.β*m.J/2*b) h3]

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Single-site conditional probabilities on the torus -/
open scoped Classical
variable {L : ℕ} [NeZero L] {o z : Torus L} {r ℓ : ℕ}

def cost (m : Model) := 1 + exp (budget m)
theorem cost_ge (m : Model) : 1 ≤ cost m := le_add_of_nonneg_right (exp_pos _).le

def logistic (h : ℝ) : ℝ := 1 - 1 / (1+exp (2*h))

theorem logistic_mono : Monotone logistic := by
  intro a b h
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (exp_le_exp.mpr (by linarith : 2*a ≤ 2*b)) 1)) 1

theorem logistic_tanh (x : ℝ) : logistic x = (1 + Real.tanh x)/2 := by
  rw [logistic,Real.tanh_eq,two_mul,exp_add,exp_neg]
  have hx := exp_pos x
  field_simp
  ring

omit [NeZero L] in
theorem field_mono (m : Model) (τ : Outside L) (i : Site o r) : Monotone (localField m τ i) := by
  intro x y h
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
  apply sum_le_sum
  intro a _
  have hh := extend_mono τ h a
  generalize extend τ x a = b, extend τ y a = c at *
  cases b <;> cases c <;> norm_num [physical] at *
  exact Bool.noConfusion (Bool.le_iff_imp.mp hh rfl)

omit [NeZero L] in
theorem field_le (m : Model) (τ : Outside L) (i : Site o r) (x : State (Site o r)) :
    2 * localField m τ i x ≤ budget m := by
  have h : nbrSum (extend τ x) i.val ≤ 4 := calc
    _ ≤ ∑ _a ∈ near i.val, (1:ℝ) := sum_le_sum fun _ _ => by unfold physical; split <;> norm_num
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast near_size i.val
  unfold budget localField
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self m.h) m.beta_nonneg,
    mul_le_mul_of_nonneg_left h (mul_nonneg m.beta_nonneg m.ferromagnetic.le)]

def boltz (m : Model) (τ : Outside L) (x : State (Site o r)) : ℝ := exp (energyLog m (extend τ x))

def torusLaw (m : Model) (τ : Outside L) (x : State (Site o r)) : ℝ :=
  boltz m τ x / ∑ y : State (Site o r), boltz m τ y

theorem normalizer (m : Model) (τ : Outside L) :
    0 < ∑ y : State (Site o r), boltz m τ y :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem torus_ratio (m : Model) (hL : 3 ≤ L) (τ : Outside L) (i : Site o r)
    (x : State (Site o r)) :
    logistic (localField m τ i x) = torusLaw m τ (setAt i true x) /
      (torusLaw m τ (setAt i true x) + torusLaw m τ (setAt i false x)) := by
  have hu : 0 < boltz m τ (setAt i true x) := exp_pos _
  have hv : 0 < boltz m τ (setAt i false x) := exp_pos _
  have h := normalizer (o := o) (r := r) m τ
  rw [logistic,← field_change m hL,exp_sub]
  change 1 - 1 / (1 + boltz m τ (setAt i true x) / boltz m τ (setAt i false x)) = _
  unfold torusLaw
  field_simp
  ring

/-- Spins outside the ball may be filled arbitrarily. Only neighbours of the
active sites enter the updates. The Hamiltonian includes a constant frozen part. -/
def ising (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ) (τ : Outside L) :
    Chain (Site o r) (cost m) where
  π := torusLaw m τ
  pos := fun _ => div_pos (exp_pos _) (normalizer _ _)
  mass := by
    unfold torusLaw
    simp only [div_eq_mul_inv,← sum_mul]
    rw [mul_inv_cancel₀ (normalizer (o := o) (r := r) m τ).ne']
  p := fun i x => logistic (localField m τ i x)
  ratio := torus_ratio m hL τ
  inc := fun i => logistic_mono.comp (field_mono _ _ _)
  floor := by
    intro i x
    rw [logistic,sub_sub_cancel,cost,← div_eq_mul_one_div]
    exact (one_le_div (by positivity)).mpr (add_le_add le_rfl (exp_le_exp.mpr (field_le _ _ _ _)))

theorem heat_rule (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ) (τ : Outside L)
    (i : Site o r) (x : State (Site o r)) :
    (ising m hL o r τ).p i x =
      (1 + Real.tanh (m.β*m.h + m.β*m.J * ∑ a ∈ near i.val, physical (extend τ x a)))/2 :=
  logistic_tanh _

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## A finite conditional-law criterion from one-site ratios -/
variable {A : Type} [Fintype A] [DecidableEq A]

variable {I : Type} [Fintype I] [DecidableEq I]

def imageOf (j : I ↪ A) := univ.image j
def pull (j : I ↪ A) (x : State A) : State I := fun i => x (j i)

omit [Fintype A] [DecidableEq I] in
theorem mem_imageOf (j : I ↪ A) (a : A) : a ∈ imageOf j ↔ ∃ i, j i = a := by
  simp [imageOf]

omit [Fintype A] [Fintype I] in
theorem pull_set (j : I ↪ A) (i : I) (x : State A) (b : Bool) :
    pull j (setAt (j i) b x) = setAt i b (pull j x) := by
  funext u
  simp [setAt,pull]

omit [Fintype A] [DecidableEq I] in
theorem count_pull (j : I ↪ A) (x : State A) : inCount (imageOf j) x = total (pull j x) := by
  rw [inCount,imageOf,sum_image j.injective.injOn]
  rfl

omit [Fintype A] in
theorem clear_same {s : Finset A} {x y : State A} (h : ∀ a ∉ s, x a = y a) :
    clearOn s x = clearOn s y := by
  funext a
  unfold clearOn
  split
  · rfl
  · next ha => exact h a ha

omit [Fintype A] in
theorem const_fiber {F : Obs A} {s : Finset A}
    (h : ∀ a ∈ s, ∀ x, F (setAt a true x) = F (setAt a false x))
    {x y : State A} (he : ∀ a ∉ s, x a = y a) : F x = F y := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact congrArg F (funext fun a => he a (notMem_empty _))
  | @insert i s hi ih =>
    have ha := h i (mem_insert_self _ _) x
    trans F (setAt i (y i) x)
    · cases hx : x i <;> cases hy : y i <;> rw [← at_self hx] <;> rw [at_twice] <;>
        first | exact ha | exact ha.symm
    apply ih (fun a hm => h a (mem_insert_of_mem hm))
    intro a hne
    by_cases heq : a = i
    · simp [heq]
    rw [at_ne _ _ heq]
    exact he a (by simp [heq,hne])

def exchangePart (j : I ↪ A) (p : State A × State I) : State A × State I :=
  (Function.extend j p.2 p.1, pull j p.1)

omit [Fintype A] [DecidableEq I] in
theorem exchangePart_out (j : I ↪ A) (p : State A × State I)
    (a : A) (ha : a ∉ imageOf j) : (exchangePart j p).1 a = p.1 a :=
  Function.extend_apply' _ _ a (mt (mem_imageOf j a).mpr ha)

omit [Fintype A] [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem exchangePart_in (j : I ↪ A) (p : State A × State I) :
    pull j (exchangePart j p).1 = p.2 := funext (j.injective.extend_apply _ _)

omit [Fintype A] [DecidableEq I] in
theorem exchangePart_twice (j : I ↪ A) : Function.Involutive (exchangePart j) := by
  intro p
  refine Prod.ext ?_ (exchangePart_in j p)
  funext a
  by_cases h : a ∈ imageOf j
  · obtain ⟨i,rfl⟩ := (mem_imageOf j a).mp h
    exact congrFun (exchangePart_in j (exchangePart j p)) i
  rw [exchangePart_out j _ a h,exchangePart_out j _ a h]

namespace Chain
variable {D : ℝ} (q : Chain A D) (j : I ↪ A) (w : State A → State I → ℝ)

/-- Matching conditionals for every single spin inside the block. -/
def Matches : Prop := ∀ i x,
  let W := w (clearOn (imageOf j) x)
  q.p (j i) x = W (setAt i true (pull j x)) /
    (W (setAt i true (pull j x)) + W (setAt i false (pull j x)))

theorem ratio_const (hp : ∀ x u, 0 < w x u) (hm : q.Matches j w) {x y : State A}
    (hxy : ∀ a ∉ imageOf j, x a = y a) :
    q.π x / w (clearOn (imageOf j) x) (pull j x) =
    q.π y / w (clearOn (imageOf j) y) (pull j y) := by
  refine const_fiber (F := fun x => q.π x / w (clearOn (imageOf j) x) (pull j x)) ?_ hxy
  intro a ha u
  obtain ⟨i,rfl⟩ := (mem_imageOf j a).mp ha
  have e (b : Bool) : clearOn (imageOf j) (setAt (j i) b u) = clearOn (imageOf j) u := by
    apply clear_same
    intro a h
    exact at_ne b u (fun he => h (he.symm ▸ ha))
  rw [e,e,pull_set,pull_set]
  have h := (q.ratio (j i) u).symm.trans (hm i u)
  rw [div_eq_div_iff (add_pos (q.pos _) (q.pos _)).ne' (add_pos (hp _ _) (hp _ _)).ne'] at h
  rw [div_eq_div_iff (hp _ _).ne' (hp _ _).ne']
  linarith only [h]

theorem center_from_ratios (hp : ∀ x u, 0 < w x u) (h1 : ∀ x, ∑ u, w x u = 1)
    (hm : q.Matches j w) :
    q.Centered (imageOf j) (fun x => ∑ u, w (clearOn (imageOf j) x) u * total u) := by
  intro g
  let c := clearOn (imageOf j)
  let H := fun p : State A × State I =>
    q.π p.1 * w (c p.1) p.2 * (g (c p.1) * (total (pull j p.1) - total p.2))
  have he (p : State A × State I) : H p = -H (exchangePart j p) := by
    have hh := exchangePart_out j p
    have hx := q.ratio_const j w hp hm hh
    rw [div_eq_div_iff (hp _ _).ne' (hp _ _).ne',exchangePart_in,clear_same hh] at hx
    unfold H c
    rw [exchangePart_in,clear_same hh]
    change _ = -(q.π _ * w _ (pull j p.1) * (g _ * (total p.2 - total (pull j p.1))))
    rw [hx]
    ring
  have hh : ∑ p, H p = ∑ p, -H p :=
    Fintype.sum_equiv ((exchangePart_twice j).toPerm _) H (fun p => -H p) he
  rw [sum_neg_distrib] at hh
  have h0 : ∑ p, H p = 0 := by linarith
  rw [Fintype.sum_prod_type] at h0
  rw [← h0]
  unfold br
  apply sum_congr rfl
  intro x _
  have e (u : State I) : H (x,u) = q.π x * (g (c x) *
      (w (c x) u * total (pull j x) - w (c x) u * total u)) := by
    unfold H
    dsimp only
    ring
  simp only [count_pull,e,← mul_sum,sum_sub_distrib,← sum_mul,h1,one_mul,c]

end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Identification of a lifted block and its conditional law -/
open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

def embedBlock (o z : Torus L) (r ℓ : ℕ) (hw : 4*(ℓ+1) < L) :
    ↥(volume o z r ℓ) ↪ Site o r where
  toFun u := ⟨project z u.val,(mem_volume.mp u.property).1⟩
  inj' := by
    intro u v h
    exact Subtype.ext (project_inj (w := (ℓ:ℤ)) (by omega)
      (mem_volume.mp u.property).2 (mem_volume.mp v.property).2
      (show project z u.val = project z v.val from congrArg Subtype.val h))

def region (o z : Torus L) (r ℓ : ℕ) (hw : 4*(ℓ+1) < L) := imageOf (embedBlock o z r ℓ hw)

theorem in_region (hw : 4*(ℓ+1) < L) (a : Site o r) :
    a ∈ region o z r ℓ hw ↔ Block o z r ℓ a.val := by
  rw [region,mem_imageOf,block_image]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u.val,mem_volume.mp u.property,congrArg Subtype.val hu⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨⟨v,mem_volume.mpr hv⟩,Subtype.ext he⟩

theorem region_size (hw : 4*(ℓ+1) < L) :
    (region o z r ℓ hw).card ≤ (2*ℓ+1)^2 := by
  rw [region,imageOf,card_image_of_injective _ (embedBlock o z r ℓ hw).injective,
      card_univ,Fintype.card_coe,← square_card 0 ℓ]
  apply card_le_card
  intro a ha
  exact mem_square.mpr (by rw [sub_zero]; exact (mem_volume.mp ha).2)

theorem project_near (hw : 4*(ℓ+1) < L) {u : Point} (hu : supNorm u ≤ ℓ)
    (f : Torus L → ℝ) :
    ∑ v ∈ nbrs u, f (project z v) = ∑ b ∈ near (project z u), f b := by
  refine sum_bij (fun v _ => project z v) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => mem_near.mpr (adj_project z (mem_nbrs.mp h))
  · exact fun _ ha _ hb => project_inj (by omega : 2*((ℓ:ℤ)+1) < L)
      (neighbor_window hu (mem_nbrs.mp ha)) (neighbor_window hu (mem_nbrs.mp hb))
  · intro b hb
    obtain ⟨e,he,heq⟩ := mem_near.mp hb
    exact ⟨u+e,mem_nbrs.mpr (by rw [Neighbors,add_sub_cancel_left]; exact he),
      (project_add z u e).trans heq⟩

def lifted (τ : Outside L) (z : Torus L) (x : State (Site o r)) : Env :=
  fun u => extend τ x (project z u)

theorem lifted_rim (τ : Outside L) (hw : 4*(ℓ+1) < L) (x : State (Site o r))
    {v : Point} (hv : Rim (volume o z r ℓ) v) :
    lifted τ z (clearOn (region o z r ℓ hw) x) v = lifted τ z x v := by
  have h := (exterior_image (o := o) (r := r) (z := z)
    (by omega : 2*((ℓ:ℤ)+1) < L) (project z v)).mpr ⟨v,rim_volume.mp hv,rfl⟩
  unfold lifted extend
  split
  · next ha =>
    have h₀ : (⟨project z v,ha⟩ : Site o r) ∉ region o z r ℓ hw := mt (in_region hw _).mp h.1
    exact ite_eq_right h₀
  · rfl

theorem field_lift (τ : Outside L) (hw : 4*(ℓ+1) < L) (x : State (Site o r))
    (u : ↥(volume o z r ℓ)) :
    let j := embedBlock o z r ℓ hw
    let η := lifted τ z (clearOn (region o z r ℓ hw) x)
    ∑ v ∈ nbrs u.val, spin (put _ (setAt u true (pull j x)) η) v =
      nbrSum (extend τ x) (project z u.val) := by
  let j := embedBlock o z r ℓ hw
  let U := volume o z r ℓ
  let η := lifted τ z (clearOn (region o z r ℓ hw) x)
  change (∑ v ∈ nbrs u.val, spin (put U (setAt u true (pull j x)) η) v) =
    ∑ b ∈ near (project z u.val), physical (extend τ x b)
  rw [← project_near (z := z) hw (mem_volume.mp u.property).2 (fun b => physical (extend τ x b))]
  apply sum_congr rfl
  intro v hv
  have h : put U (setAt u true (pull j x)) η v = extend τ x (project z v) := by
    by_cases h₁ : v ∈ U
    · let a : ↥U := ⟨v,h₁⟩
      have hn : a ≠ u := fun h => not_own_neighbor u.val ((congrArg Subtype.val h : v = u.val) ▸ hv)
      rw [put_in _ _ h₁,at_ne _ _ hn]
      exact (extend_val τ x (j a)).symm
    · rw [put_out _ _ h₁]
      exact lifted_rim τ hw x ⟨h₁,u.val,u.property,mem_nbrs.mp hv⟩
  rw [spin,h]
  rfl

theorem toggle_set {s : Finset Point} (u : ↥s) (x : Spins s) :
    toggle u.val (setAt u true x) = setAt u false x := by
  funext v
  by_cases h : v = u
  · subst v; simp [toggle]
  · have h' : v.val ≠ u.val := fun e => h (Subtype.ext e)
    simp [toggle,h',at_ne _ _ h]

def blockLaw (m : Model) (τ : Outside L) (o z : Torus L) (r ℓ : ℕ)
    (x : State (Site o r)) := law m (volume o z r ℓ) (lifted τ z x)

variable [NeZero L]

theorem match_lift (m : Model) (τ : Outside L) (hL : 3 ≤ L) (hw : 4*(ℓ+1) < L) :
    (ising m hL o r τ).Matches (embedBlock o z r ℓ hw) (blockLaw m τ o z r ℓ) := by
  intro u x
  let j := embedBlock o z r ℓ hw
  let U := volume o z r ℓ
  let η := lifted τ z (clearOn (region o z r ℓ hw) x)
  have ht := heat_bath m U η (setAt u true (pull j x)) u.property
    (by rw [put_in _ _ u.property,at_same])
  rw [toggle_set,field_lift τ hw x u] at ht
  exact (heat_rule m hL o r τ (j u) x).trans ht.symm

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Coverage and possible exterior hits, counted over all torus centers -/
open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

theorem reverse_proj {y : Torus L} {v : Point} (h : project z v = y) :
    project y (-v) = z := by rw [← h,← project_add,add_neg_cancel,project_zero]

theorem cover_set (hw : 4*(ℓ+1) < L) (a : Site o r) :
    a ∈ region o z r ℓ hw ↔ z ∈ (square 0 ℓ).image (project a.val) := by
  rw [in_region,mem_image]
  constructor
  · rintro ⟨_,u,hu,h⟩
    exact ⟨-u,mem_square.mpr (by simpa [supNorm] using hu),reverse_proj h⟩
  · rintro ⟨u,hu,h⟩
    rw [mem_square,sub_zero] at hu
    exact ⟨a.property,-u,by simpa [supNorm] using hu,reverse_proj h⟩

theorem cover_size (hw : 4*(ℓ+1) < L) (a : Torus L) :
    ((square 0 ℓ).image (project a)).card = (2*ℓ+1)^2 := by
  rw [card_image_of_injOn,square_card]
  intro u hu v hv
  have hu' := mem_square.mp hu
  have hv' := mem_square.mp hv
  rw [sub_zero] at hu' hv'
  exact project_inj (by omega : 2*(ℓ:ℤ)<L) hu' hv'

theorem covers [NeZero L] (hw : 4*(ℓ+1) < L) (a : Site o r → ℝ) :
    (∑ z : Torus L, ∑ i ∈ region o z r ℓ hw, a i) =
    (((2*ℓ+1)^2 : ℕ):ℝ) * ∑ i, a i := by
  have e (z : Torus L) : (∑ i ∈ region o z r ℓ hw, a i) =
      ∑ i, if z ∈ (square 0 ℓ).image (project i.val) then a i else 0 := by
    simp only [← cover_set hw,sum_ite_mem,univ_inter]
  simp only [e]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_mem _ _ (fun _ => a i),univ_inter,sum_const,cover_size hw,nsmul_eq_mul]

def faces (ℓ : ℕ) : Finset Point :=
  let t := Icc (-(ℓ:ℤ)) (ℓ:ℤ)
  let p : Finset ℤ := {-(ℓ:ℤ)-1, (ℓ:ℤ)+1}
  (p ×ˢ t) ∪ (t ×ˢ p)

theorem face_size (ℓ : ℕ) : (faces ℓ).card ≤ 4*(2*ℓ+1) := by
  have hp : ({-(ℓ:ℤ)-1, (ℓ:ℤ)+1} : Finset ℤ).card = 2 := by
    rw [card_insert_of_notMem,card_singleton]
    simp only [mem_singleton]; omega
  unfold faces
  apply (card_union_le _ _).trans
  rw [card_product,card_product,hp,Int.card_Icc]
  omega

theorem on_face {a : Site o r} {v : Point}
    (hv : Rim (volume o z r ℓ) v) (he : project z v = a.val) :
    z ∈ (faces ℓ).image (project a.val) := by
  have hx : ¬ supNorm v ≤ ℓ := by
    intro h
    exact hv.1 (mem_volume.mpr ⟨by rw [he]; exact a.property,h⟩)
  obtain ⟨u,hu,hn⟩ := hv.2
  have h₁ := (mem_volume.mp hu).2
  refine mem_image.mpr ⟨-v,?_,reverse_proj he⟩
  simp only [faces,mem_union,mem_product,mem_insert,mem_singleton,mem_Icc,
    Prod.fst_neg,Prod.snd_neg]
  simp only [supNorm,Neighbors,l1,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at hx h₁ hn
  omega

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Block means and the summable influence input -/
open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

def blockMean (m : Model) (τ : Outside L) (o : Torus L) (r ℓ : ℕ)
    (z : Torus L) (x : State (Site o r)) : ℝ :=
  ∑ u ∈ volume o z r ℓ, plus m (volume o z r ℓ) (lifted τ z x) u

theorem mean_nonneg (m : Model) (τ : Outside L) (x : State (Site o r)) :
    0 ≤ blockMean m τ o r ℓ z x := sum_nonneg fun _ _ => (plus_range _ _ _ _).1

theorem agree_mean (m : Model) (τ : Outside L) {x y : State (Site o r)}
    (h : ∀ v, Rim (volume o z r ℓ) v → lifted τ z x v = lifted τ z y v) :
    blockMean m τ o r ℓ z x = blockMean m τ o r ℓ z y := by
  let U := volume o z r ℓ
  have hw : weight m U (lifted τ z x) = weight m U (lifted τ z y) := by
    funext σ
    unfold weight
    apply congrArg exp
    apply score_local
    intro u hu
    rcases hu with hin|hr
    · rw [put_in _ _ hin,put_in _ _ hin]
    · rw [put_out _ _ hr.1,put_out _ _ hr.1,h u hr]
  apply sum_congr rfl
  intro u hu
  unfold plus
  apply sum_congr rfl
  intro σ _
  unfold law partition plusBit
  rw [put_in _ _ hu,put_in _ _ hu,hw]

theorem mean_eq (m : Model) (s : Finset Point) (η : Env) :
    (∑ u ∈ s, plus m s η u) = ∑ σ, law m s η σ * total σ := by
  rw [← sum_coe_sort s (plus m s η)]
  simp only [plus,total,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro v _
  rw [plusBit,put_in _ _ v.property]
  rfl

theorem centered_lift [NeZero L] (m : Model) (τ : Outside L) (hL : 3 ≤ L)
    (hw : 4*(ℓ+1) < L) :
    (ising m hL o r τ).Centered (region o z r ℓ hw) (blockMean m τ o r ℓ z) := by
  have h := (ising m hL o r τ).center_from_ratios (embedBlock o z r ℓ hw)
    (blockLaw m τ o z r ℓ) (fun _ _ => law_pos _ _ _ _) (fun _ => law_total _ _ _)
    (match_lift m τ hL hw)
  have e : blockMean m τ o r ℓ z = fun x : State (Site o r) =>
      ∑ u, blockLaw m τ o z r ℓ (clearOn (region o z r ℓ hw) x) u * total u := by
    funext x
    rw [← agree_mean (x := clearOn (region o z r ℓ hw) x) (y := x) m τ
      (fun _ hv => lifted_rim τ hw x hv)]
    exact mean_eq m _ _
  rw [e]
  exact h

def Influence (m : Model) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Torus n) (R l : ℕ), 4*(l+1) < n →
    let U := volume a b R l
    ∀ y, Rim U y → ∀ η ζ, AgreeOff U y η ζ →
      (∑ u ∈ U, |plus m U η u - plus m U ζ u|) ≤ M

theorem influence_of_square (m : Model)
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ M : ℝ, 0 < M ∧ Influence m M := by
  obtain ⟨_,_,M,_,_,hM,h⟩ := lemma3_of_eq2 m h₂
  exact ⟨M,hM,fun n a b R l hw y hy η ζ ha => (h n a b R l hw y hy η ζ ha).2⟩

theorem mean_edge {m : Model} {M : ℝ} (hM : 0 < M) (hm : Influence m M)
    (τ : Outside L) (hw : 4*(ℓ+1) < L) (a : Site o r) (x : State (Site o r))
    (z : Torus L) :
    blockMean m τ o r ℓ z (setAt a true x) - blockMean m τ o r ℓ z (setAt a false x) ≤
      if z ∈ (faces ℓ).image (project a.val) then M else 0 := by
  have eq (v : Point) (hne : project z v ≠ a.val) :
      lifted τ z (setAt a true x) v = lifted τ z (setAt a false x) v :=
    (extend_other τ x a hne true).trans (extend_other τ x a hne false).symm
  by_cases hit : ∃ y, Rim (volume o z r ℓ) y ∧ project z y = a.val
  · obtain ⟨y,hy,he⟩ := hit
    rw [ite_eq_left (on_face hy he),blockMean,blockMean,← sum_sub_distrib]
    apply le_trans _ (hm L o z r ℓ hw y hy (lifted τ z (setAt a true x))
      (lifted τ z (setAt a false x)) ?_)
    · exact sum_le_sum fun _ _ => le_abs_self _
    · intro v hv hne
      apply eq
      intro heq
      exact hne (project_inj (by omega : 2*((ℓ:ℤ)+1) < L) (exterior_window (rim_volume.mp hv))
        (exterior_window (rim_volume.mp hy)) (heq.trans he.symm))
  · have h : ∀ v, Rim (volume o z r ℓ) v → project z v ≠ a.val :=
      fun v hv he => hit ⟨v,hv,he⟩
    rw [agree_mean m τ (fun v hv => eq v (h v hv)),sub_self]
    split <;> linarith

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Uniform rapid mixing on every graph ball -/
open scoped Classical
variable {L : ℕ} [NeZero L] {o z : Torus L} {r ℓ : ℕ}

theorem mean_edge_sum {m : Model} {M : ℝ} (hM : 0 < M) (hm : Influence m M)
    (τ : Outside L) (hw : 4*(ℓ+1) < L) (a : Site o r) (x : State (Site o r)) :
    (∑ z, blockMean m τ o r ℓ z (setAt a true x)) -
    (∑ z, blockMean m τ o r ℓ z (setAt a false x)) ≤ 4*(2*(ℓ:ℝ)+1)*M := by
  rw [← sum_sub_distrib]
  apply (sum_le_sum fun z _ => mean_edge hM hm τ hw a x z).trans
  rw [sum_ite_mem _ _ (fun _ => M),univ_inter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hM.le
  exact_mod_cast (card_image_le (s := faces ℓ) (f := project a.val)).trans (face_size ℓ)

theorem mean_slope {m : Model} {M : ℝ} (hM : 0 < M) (hm : Influence m M)
    (τ : Outside L) (hw : 4*(ℓ+1) < L) (hℓ : 8*M ≤ 2*(ℓ:ℝ)+1) :
    Monotone (fun x : State (Site o r) =>
      (((2*ℓ+1)^2 : ℕ):ℝ)/2 * total x - ∑ z, blockMean m τ o r ℓ z x) := by
  apply mono_of_edges
  intro a x
  rw [total_edge]
  push_cast
  have h := mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ 2*(ℓ:ℝ)+1)
  linarith only [h,mean_edge_sum hM hm τ hw a x]

def sizeBound (ℓ : ℕ) := (4*(ℓ+1))^2

theorem sizeBound_pos (ℓ : ℕ) : 0 < sizeBound ℓ := by unfold sizeBound; positivity

theorem graph_speed {m : Model} {M : ℝ} (hM : 0 < M) (hm : Influence m M)
    (hℓ : 8*M ≤ 2*(ℓ:ℝ)+1) (hL : 3 ≤ L) (o : Torus L) (r : ℕ) (τ : Outside L) :
    (ising m hL o r τ).Speed (uniformRate (sizeBound ℓ) (cost m)) := by
  by_cases hw : 4*(ℓ+1) < L
  · have he : (2*ℓ+1)^2 ≤ sizeBound ℓ := Nat.pow_le_pow_left (by omega) _
    exact (ising m hL o r τ).via_cover (fun z => region o z r ℓ hw)
      (blockMean m τ o r ℓ) (cost_ge m) (sizeBound_pos ℓ)
      (by positivity : 0 < (((2*ℓ+1)^2 : ℕ):ℝ))
      (fun _ => (region_size hw).trans he) (covers hw)
      (fun _ => centered_lift m τ hL hw) (fun _ _ => mean_nonneg _ _ _)
      (mean_slope hM hm τ hw hℓ)
  · apply (ising m hL o r τ).whole (cost_ge m) (sizeBound_pos ℓ)
    apply (Fintype.card_subtype_le (Active o r)).trans
    rw [Fintype.card_prod,ZMod.card,← pow_two]
    exact Nat.pow_le_pow_left (by omega) _

/-- Equation (1) with C = 1 and an explicit (conservative) exponent. -/
theorem explicit_bound {m : Model} {M : ℝ} (hM : 0 < M) (hm : Influence m M)
    (hℓ : 8*M ≤ 2*(ℓ:ℝ)+1) (hL : 3 ≤ L) (o : Torus L) (r : ℕ) (τ : Outside L)
    {t : ℝ} (ht : 0 ≤ t) :
    (ising m hL o r τ).distance t ≤
      Fintype.card (Site o r) * exp (-uniformRate (sizeBound ℓ) (cost m) * t) :=
  (ising m hL o r τ).distance_le (rate_range (sizeBound_pos ℓ) (cost_ge m)).2
    (graph_speed hM hm hℓ hL o r τ) ht

def Rapid (m : Model) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (a : Torus n) (R : ℕ) (τ : Outside n) (t : ℝ), 0 ≤ t →
    (ising m hn a R τ).distance t ≤ Fintype.card (Site a R) * exp (-c*t)

theorem rapid_of_influence {m : Model} {M : ℝ} (hM : 0 < M) (hm : Influence m M) :
    Rapid m := by
  obtain ⟨l,hl⟩ := exists_nat_gt (4*M)
  exact ⟨uniformRate (sizeBound l) (cost m),(rate_range (sizeBound_pos l) (cost_ge m)).1,
    fun _ _ hn a R τ _ ht => explicit_bound hM hm
      (by linarith : 8*M ≤ 2*(l:ℝ)+1) hn a R τ ht⟩

/-- The upper bound of Theorem 1, assuming only the centered-square estimate (2). -/
theorem rapid_of_eq2 (m : Model)
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) : Rapid m := by
  obtain ⟨_,hM,hm⟩ := influence_of_square m h₂
  exact rapid_of_influence hM hm

theorem rapid_beta_zero (m : Model) (h : m.β = 0) : Rapid m :=
  rapid_of_eq2 m ⟨1,1,one_pos,one_pos,zero_beta_square m h⟩

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Initial state and Chapman–Kolmogorov identity -/

theorem poisson_conv (u v : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), poisson u k * poisson v (n-k)) = poisson (u+v) n := by
  unfold poisson
  rw [neg_add_rev,exp_add,add_pow,div_eq_mul_inv (∑ _k ∈ _, _),sum_mul,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hk))]
  field_simp

variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem initial (x y : State A) : q.kernel 0 x y = if x = y then 1 else 0 := by
  unfold kernel
  rw [tsum_eq_single 0]
  · simp [poisson,iter,oneAt]
  · intro n hn
    simp [poisson,zero_pow hn]

theorem iter_plus (n k : ℕ) (f : Obs A) :
    q.iter n (q.iter k f) = q.iter (n+k) f := by
  induction n with
  | zero => rw [iter,zero_add]
  | succ n ih => rw [Nat.succ_add,iter,ih]; rfl

theorem abs_series {t : ℝ} (ht : 0 ≤ t) (x y : State A) :
    Summable fun n => ‖poisson (clock A*t) n * q.iter n (oneAt y) x‖ := by
  convert (q.series ht x y).summable using 1
  funext n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (poisson_nonneg (mul_nonneg (clock_pos A).le ht) _) (q.iter_prob _ _ _).1)]

theorem semigroup {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : State A) :
    ∑ z, q.kernel s x z * q.kernel t z y = q.kernel (s+t) x y := by
  have h := hasSum_sum (s := univ) fun z _ =>
    hasSum_sum_range_mul_of_summable_norm (q.abs_series hs x z) (q.abs_series ht z y)
  unfold kernel
  symm
  apply HasSum.tsum_eq
  refine h.congr_fun fun n => ?_
  rw [sum_comm,mul_add (clock A),← poisson_conv,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have he : q.iter n (oneAt y) x =
      ∑ z, q.iter k (oneAt z) x * q.iter (n-k) (oneAt y) z := by
    rw [q.iter_repr,q.iter_plus,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [he,mul_sum]
  exact sum_congr rfl fun z _ => by ring
end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Verification of the backward equation in real time -/

def genSeries (a : ℕ → ℝ) (u : ℝ) := ∑' n, u^n / n.factorial * a n

theorem gen_bound {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    {u R : ℝ} (hu : |u| ≤ R) (n : ℕ) : ‖u^n / n.factorial * a n‖ ≤ R^n / n.factorial := by
  rw [norm_mul,norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (ha _).1]
  exact (mul_le_of_le_one_right (by positivity) (ha _).2).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu _) (Nat.cast_nonneg _))

theorem gen_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (u : ℝ) :
    Summable fun n => u^n / n.factorial * a n :=
  .of_norm_bounded (NormedSpace.expSeries_div_hasSum_exp |u|).summable
    (gen_bound ha le_rfl)

theorem gen_deriv {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (u : ℝ) :
    HasDerivAt (genSeries a) (genSeries (fun n => a (n+1)) u) u := by
  let R := |u|+1
  let g := fun (n : ℕ) (z : ℝ) => z^(n+1) / (n+1).factorial * a (n+1)
  let g' := fun (n : ℕ) (z : ℝ) => z^n / n.factorial * a (n+1)
  have hd (n : ℕ) (z : ℝ) : HasDerivAt (g n) (g' n z) z := by
    apply (((hasDerivAt_pow (n+1) z).div_const _).mul_const _).congr_deriv
    simp only [g',Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
    field_simp
  have hb : u ∈ Set.Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (NormedSpace.expSeries_div_hasSum_exp R).summable isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => hd n z) (fun n z hz => gen_bound (a := fun k => a (k+1)) (fun k => ha _)
      (abs_lt.mpr hz).le n) hb ((summable_nat_add_iff 1).mpr (gen_summable ha u)) hb
  have he : genSeries a = (fun z => a 0 + ∑' n, g n z) := by
    funext z
    simpa [genSeries,g] using (gen_summable ha z).tsum_eq_zero_add
  rw [he]
  exact h.const_add _

variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem kernel_exp (x y : State A) (t : ℝ) :
    q.kernel t x y =
    exp (-(clock A*t)) * genSeries (fun n => q.iter n (oneAt y) x) (clock A*t) := by
  simp only [kernel,poisson,mul_assoc,genSeries,tsum_mul_left]

theorem scan_exp (x y : State A) {t : ℝ} (ht : 0 ≤ t) :
    q.scan (fun z => q.kernel t z y) x = exp (-(clock A*t)) *
      genSeries (fun n => q.iter (n+1) (oneAt y) x) (clock A*t) := by
  have h := hasSum_sum (s := univ) fun z _ =>
    (q.series ht z y).mul_left (q.iter 1 (oneAt z) x)
  have he (n : ℕ) : ∑ z, q.iter 1 (oneAt z) x *
      (poisson (clock A*t) n * q.iter n (oneAt y) z) =
      poisson (clock A*t) n * q.iter (n+1) (oneAt y) x := by
    simp only [mul_left_comm (q.iter _ _ _) (poisson _ _),← mul_sum]
    rw [q.iter_repr,q.iter_plus,add_comm 1]
  rw [q.iter_repr 1 (fun z => q.kernel t z y)] at h
  have h' := (h.congr_fun (fun n => (he n).symm)).tsum_eq.symm
  simp only [poisson,mul_assoc,tsum_mul_left] at h'
  exact h'

/-- P'(t)(x,y) = ∑ᵢ (Kᵢ-I)P(t)(x,y), also at t=0. -/
theorem backward (x y : State A) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => q.kernel s x y)
      (∑ i, (q.bath i (fun z => q.kernel t z y) x - q.kernel t x y)) t := by
  let a := fun n => q.iter n (oneAt y) x
  have hd : HasDerivAt (fun s : ℝ => clock A*s) (clock A) t := by
    simpa using (hasDerivAt_id' t).const_mul (clock A)
  have hz := (Real.hasDerivAt_exp (-(clock A*t))).comp t hd.neg
  have hg := (gen_deriv (a := a) (fun n => q.iter_prob n x y) (clock A*t)).comp t hd
  have he : (fun s => q.kernel s x y) = fun s => exp (-(clock A*s)) * genSeries a (clock A*s) :=
    funext (q.kernel_exp x y)
  rw [he,← q.generator (fun z => q.kernel t z y),q.scan_exp x y ht,q.kernel_exp x y t]
  apply (hz.mul hg).congr_deriv
  simp only [Function.comp_apply,Pi.neg_apply,a]
  ring
end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Boundary-only formulation and degenerate cases -/

variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} {q q' : Chain A D}

/-- Equal local rules determine the normalized positive law on the whole cube. -/
theorem eq_of_p (he : q.p = q'.p) : q = q' := by
  have h (x y : State A) : q.π x / q'.π x = q.π y / q'.π y := by
    refine const_fiber (F := fun z => q.π z / q'.π z) (s := univ) ?_ (by simp)
    intro i _ z
    have h := (q.ratio i z).symm.trans ((congrFun (congrFun he i) z).trans (q'.ratio i z))
    rw [div_eq_div_iff (add_pos (q.pos _) (q.pos _)).ne'
      (add_pos (q'.pos _) (q'.pos _)).ne'] at h
    rw [div_eq_div_iff (q'.pos _).ne' (q'.pos _).ne']
    linarith only [h]
  have eq : q.π = q'.π := by
    funext x
    have hh := sum_congr (s₁ := univ) rfl fun y _ =>
      (div_eq_div_iff (q'.pos x).ne' (q'.pos y).ne').mp (h x y)
    simpa only [← mul_sum,← sum_mul,q.mass,q'.mass,mul_one,one_mul] using hh
  cases q
  cases q'
  rw [Chain.mk.injEq]
  exact ⟨eq,he⟩

theorem empty_distance (q : Chain A D) (h : Fintype.card A = 0) {t : ℝ} (ht : 0 ≤ t) :
    q.distance t = 0 := by
  have : IsEmpty A := Fintype.card_eq_zero_iff.mp h
  have h1 (x y : State A) : q.kernel t x y = 1 := by
    change (fun z => q.kernel t x z) y = 1
    exact (sum_eq_single_of_mem y (mem_univ y) (f := q.kernel t x) (fun z _ hne => (hne (Subsingleton.elim z y)).elim)).symm.trans (q.stochastic ht x).2
  have h2 (y : State A) : q.π y = 1 := by
    exact (sum_eq_single_of_mem y (mem_univ y) (f := q.π) (fun z _ hne => (hne (Subsingleton.elim z y)).elim)).symm.trans q.mass
  simp [distance,tv,h1,h2]

end Chain
open scoped Classical
variable {L : ℕ} [NeZero L] {o z : Torus L} {r ℓ : ℕ}

abbrev Boundary (o : Torus L) (r : ℕ) := {a : Torus L // Ball o r a ∧ ¬Active o r a}

def freeze (τ : State (Boundary o r)) : Outside L :=
  fun a => if ha : Ball o r a ∧ ¬Active o r a then τ ⟨a,ha⟩ else false

omit [NeZero L] in
@[simp] theorem freeze_val (τ : State (Boundary o r)) (a : Boundary o r) :
    freeze τ a.val = τ a := dite_eq_left a.property

theorem boundary_only (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
    {τ τ' : Outside L} (h : ∀ a : Boundary o r, τ a.val = τ' a.val) :
    ising m hL o r τ = ising m hL o r τ' := by
  apply Chain.eq_of_p
  funext i x
  rw [heat_rule,heat_rule]
  have en (a : Torus L) (ha : a ∈ near i.val) : extend τ x a = extend τ' x a := by
    unfold extend
    split
    · rfl
    · next hn => exact h ⟨a,i.property.2 a (mem_near.mp ha),hn⟩
  rw [sum_congr (s₁ := near i.val) rfl fun a ha => congrArg physical (en a ha)]

/-- Equation (1) with the original quantifiers. The exponent is chosen
before the torus size, graph ball, frozen spins and real time. -/
theorem section_three (m : Model)
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 3 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ (a : Torus n) (R : ℕ) (τ : State (Boundary a R)) (t : ℝ), 0 ≤ t →
        (ising m hn a R (freeze τ)).distance t ≤ Fintype.card (Site a R) * exp (-c*t) := by
  obtain ⟨c,hc,h⟩ := rapid_of_eq2 m h₂
  refine ⟨c,hc,?_⟩
  intro n hn
  let : NeZero n := ⟨by omega⟩
  exact fun a R τ t ht => h n hn a R (freeze τ) t ht

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ## Additional checks on the censored proof in the manuscript -/
variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem local_covariance (i : A) {g f : Obs A} (hg : Monotone g) (hf : Monotone f)
    (x : State A) : q.bath i g x * q.bath i f x ≤ q.bath i (fun y => g y * f y) x := by
  have e := at_le (i := i) (le_refl x) (Bool.false_le true)
  have h := mul_nonneg (mul_nonneg (q.prob i x).1 (sub_nonneg.mpr (q.prob i x).2))
    (mul_nonneg (sub_nonneg.mpr (hg e)) (sub_nonneg.mpr (hf e)))
  unfold bath
  linarith only [h]

theorem deletion (i : A) {g f : Obs A} (hg : Monotone g) (hf : Monotone f) :
    q.br g (q.bath i f) ≤ q.br g f := by
  unfold br
  rw [← q.bath_stat i (fun x => g x * q.bath i f x),← q.bath_stat i (fun x => g x * f x)]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (q.pos x).le
  have he : q.bath i (fun y => g y * q.bath i f y) x = q.bath i g x * q.bath i f x := by
    simp only [bath,at_twice,p_at]
    ring
  rw [he]
  exact q.local_covariance i hg hf x

def schedule : List A → Obs A → Obs A
  | [], f => f
  | i :: l, f => q.bath i (schedule l f)

theorem schedule_mono (l : List A) {f : Obs A} (hf : Monotone f) :
    Monotone (q.schedule l f) := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact q.bath_mono i ih

theorem censor {l k : List A} (h : l.Sublist k) {g f : Obs A} (hg : Monotone g)
    (hf : Monotone f) : q.br g (q.schedule k f) ≤ q.br g (q.schedule l f) := by
  induction h generalizing g with
  | slnil => exact le_rfl
  | cons i _ ih =>
    rw [schedule]
    exact (q.deletion i hg (q.schedule_mono _ hf)).trans (ih hg)
  | cons_cons i _ ih =>
    rw [schedule,schedule]
    unfold br
    rw [q.bath_pair i g,q.bath_pair i g]
    exact ih (q.bath_mono i hg)

/-- Both extremal comparisons for every fixed sequence of clock marks.
Only the update uniforms have been averaged out. -/
theorem peres_winkler {l k : List A} (h : l.Sublist k) {f : Obs A} (hf : Monotone f) :
    q.schedule k f ⊤ ≤ q.schedule l f ⊤ ∧ q.schedule l f ⊥ ≤ q.schedule k f ⊥ := by
  have a : Monotone (q.atom ⊤) := by
    intro x y hxy
    by_cases hx : ⊤ = x
    · rw [le_antisymm hxy (hx ▸ le_top : y ≤ x)]
    simp only [atom,ite_eq_right hx]
    split
    · exact inv_nonneg.mpr (q.pos _).le
    · exact le_rfl
  have b : Monotone (fun x => -q.atom ⊥ x) := by
    intro x y hxy
    apply neg_le_neg
    by_cases hy : ⊥ = y
    · rw [le_antisymm hxy (hy ▸ bot_le : y ≤ x)]
    simp only [atom,ite_eq_right hy]
    split
    · exact inv_nonneg.mpr (q.pos _).le
    · exact le_rfl
  have u := q.censor h a hf
  have v := q.censor h b hf
  have e (f : Obs A) : q.br (fun x => -q.atom ⊥ x) f = -f ⊥ := by
    rw [← q.br_atom ⊥ f]
    simp [br,neg_mul]
  rw [q.br_atom,q.br_atom] at u
  rw [e,e,neg_le_neg_iff] at v
  exact ⟨u,v⟩
end Chain

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Coloring all centers, including those outside the ball -/
variable {A : Type} [Fintype A] [DecidableEq A]

theorem greedy (d : A → Finset A) (sym : ∀ a b, a ∈ d b → b ∈ d a)
    (self : ∀ a, a ∈ d a) {k : ℕ} (hk : 0 < k) (hd : ∀ a, (d a).card ≤ k) :
    ∃ χ : A → Fin k, ∀ a b, b ∈ d a → χ a = χ b → a = b := by
  suffices h : ∀ s : Finset A, ∃ χ : A → Fin k,
      ∀ a ∈ s, ∀ b ∈ s, b ∈ d a → χ a = χ b → a = b by
    obtain ⟨χ,hχ⟩ := h univ
    exact ⟨χ,fun a b => hχ a (mem_univ a) b (mem_univ b)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hk⟩,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨χ,hχ⟩ := ih
    have hn : ((d a).erase a |>.image χ).card < (univ : Finset (Fin k)).card := by
      rw [card_univ,Fintype.card_fin]
      have := card_erase_add_one (self a)
      exact lt_of_le_of_lt card_image_le (by have := hd a; omega)
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hn
    let ψ := fun b => if b = a then c else χ b
    have neq (b : A) (hb : b ≠ a) (hm : b ∈ d a) : ψ a ≠ ψ b := by
      intro he
      simp only [ψ,ite_eq_left rfl,ite_eq_right hb] at he
      exact hc (mem_image.mpr ⟨b,mem_erase.mpr ⟨hb,hm⟩,he.symm⟩)
    refine ⟨ψ,?_⟩
    intro b hb v hv h he
    by_cases h1 : b = a
    · subst b
      by_contra hv'
      exact neq v (Ne.symm hv') h he
    by_cases h2 : v = a
    · subst v
      exact (neq b h1 (sym a b h) he.symm).elim
    simp only [ψ,ite_eq_right h1,ite_eq_right h2] at he
    exact hχ b ((mem_insert.mp hb).resolve_left h1) v ((mem_insert.mp hv).resolve_left h2) h he

open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

def side (ℓ : ℕ) := 2*ℓ+1
def colors (ℓ : ℕ) := (2 * side ℓ+1)^2

def GoodColor (ℓ : ℕ) (χ : Torus L → Fin (colors ℓ)) : Prop :=
  ∀ a b, χ a = χ b → ∀ u v : Point, supNorm u ≤ ℓ → supNorm v ≤ ℓ →
    project a u = project b v ∨ Adj (project a u) (project b v) → a = b

theorem color_centers (L ℓ : ℕ) [NeZero L] :
    ∃ χ : Torus L → Fin (colors ℓ), GoodColor ℓ χ := by
  let d := fun a : Torus L => (square 0 (side ℓ)).image (project a)
  have hs : ∀ a b, a ∈ d b → b ∈ d a := by
    intro a b ha
    obtain ⟨u,hu,he⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨-u,mem_square.mpr (by simpa [supNorm] using mem_square.mp hu),
      reverse_proj he⟩
  have hi : ∀ a, a ∈ d a := fun a =>
    mem_image.mpr ⟨0,center_mem _ _,project_zero a⟩
  have hd : ∀ a, (d a).card ≤ colors ℓ := fun a =>
    card_image_le.trans (square_card 0 (side ℓ)).le
  obtain ⟨χ,hχ⟩ := greedy d hs hi (by unfold colors; positivity) hd
  refine ⟨χ,?_⟩
  intro a b he u v hu hv h
  apply hχ a b _ he
  obtain ⟨w,hw,e⟩ : ∃ w, supNorm w ≤ (ℓ:ℤ)+1 ∧ project a w = project b v := by
    rcases h with h|⟨e,he,hh⟩
    · exact ⟨u,by omega,h⟩
    · exact ⟨u+e,step_window hu he,(project_add _ _ _).trans hh⟩
  refine mem_image.mpr ⟨w+(-v),mem_square.mpr ?_,?_⟩
  · rw [sub_zero]
    simp only [supNorm,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,side,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,abs_eq_max_neg] at *
    omega
  · rw [project_add,e,← project_add,add_neg_cancel,project_zero]

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Actual block dynamics and a common relaxation time -/

def latticeField (m : Model) (U : Finset Point) (η : Env) (i : ↥U) (x : Spins U) : ℝ :=
  m.β*m.h + m.β*m.J * ∑ v ∈ nbrs i.val, spin (put U x η) v

theorem lattice_change (m : Model) (U : Finset Point) (η : Env) (i : ↥U) (x : Spins U) :
    logistic (latticeField m U η i x) =
      law m U η (setAt i true x) / (law m U η (setAt i true x) + law m U η (setAt i false x)) := by
  have h := heat_bath m U η (setAt i true x) i.property (by rw [put_in _ _ i.property,at_same])
  have hs : ∑ v ∈ nbrs i.val, spin (put U (setAt i true x) η) v =
      ∑ v ∈ nbrs i.val, spin (put U x η) v := by
    apply sum_congr rfl
    intro v hv
    by_cases ha : v ∈ U
    · have hn : (⟨v,ha⟩ : ↥U) ≠ i :=
        fun he => not_own_neighbor _ ((congrArg Subtype.val he : v = i.val) ▸ hv)
      rw [spin,spin,put_in _ _ ha,put_in _ _ ha,at_ne _ _ hn]
    · rw [spin,spin,put_out _ _ ha,put_out _ _ ha]
  rw [toggle_set,hs] at h
  rw [logistic_tanh]
  exact h.symm

theorem lattice_cap (m : Model) (U : Finset Point) (η : Env) (i : ↥U) (x : Spins U) :
    2*latticeField m U η i x ≤ budget m := by
  have h₁ : (nbrs i.val).card ≤ 4 := by
    unfold nbrs
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    simp
  have h : ∑ v ∈ nbrs i.val, spin (put U x η) v ≤ 4 := calc
    _ ≤ ∑ _v ∈ nbrs i.val, (1:ℝ) := sum_le_sum fun _ _ => by unfold spin; split <;> norm_num
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast h₁
  unfold latticeField budget
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self m.h) m.beta_nonneg,
    mul_le_mul_of_nonneg_left h (mul_nonneg m.beta_nonneg m.ferromagnetic.le)]

def localChain (m : Model) (U : Finset Point) (η : Env) : Chain (↥U) (cost m) where
  π := law m U η
  pos := law_pos m U η
  mass := law_total m U η
  p := fun i x => logistic (latticeField m U η i x)
  ratio := lattice_change m U η
  inc := by
    intro i x y hxy
    apply logistic_mono
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
    apply sum_le_sum
    intro a _
    have hh := put_mono hxy (le_refl η) a
    unfold spin
    generalize put U x η a = b, put U y η a = c at *
    cases b <;> cases c <;> norm_num at *
    exact Bool.noConfusion (Bool.le_iff_imp.mp hh rfl)
  floor := by
    intro i x
    rw [logistic,sub_sub_cancel,cost,← div_eq_mul_one_div]
    exact (one_le_div (by positivity)).mpr (add_le_add le_rfl (exp_le_exp.mpr (lattice_cap _ _ _ _ _)))

theorem local_same (m : Model) {U : Finset Point} {η ζ : Env}
    (h : ∀ v, Rim U v → η v = ζ v) : localChain m U η = localChain m U ζ := by
  apply Chain.eq_of_p
  funext i x
  change logistic (latticeField m U η i x) = logistic (latticeField m U ζ i x)
  unfold latticeField
  have e (v : Point) (hv : v ∈ nbrs i.val) :
      spin (put U x η) v = spin (put U x ζ) v := by
    by_cases ha : v ∈ U
    · rw [spin,spin,put_in _ _ ha,put_in _ _ ha]
    · rw [spin,spin,put_out _ _ ha,put_out _ _ ha,h v ⟨ha,i.val,i.property,mem_nbrs.mp hv⟩]
  rw [sum_congr rfl e]

theorem choose_time {k : ℕ} {c ζ : ℝ} (hk : 0 < k) (hc : 0 < c) (hz : 0 < ζ) :
    ∃ T : ℝ, 0 < T ∧ (k:ℝ) * exp (-c*T) ≤ ζ := by
  let a := log (ζ / k)
  refine ⟨(1+|a|)/c,by positivity,?_⟩
  have h : -c*((1+|a|)/c) ≤ a := by
    have he : -c*((1+|a|)/c) = -(1+|a|) := by field_simp
    rw [he]
    linarith [neg_le_abs a]
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < k)]
  exact (exp_le_exp.mpr h).trans_eq (exp_log (by positivity))

variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem count_error {c t : ℝ} (hc : c ≤ 1) (hs : q.Speed c)
    (ht : 0 ≤ t) (x : State A) :
    |(∑ y, q.kernel t x y * total y) - ∑ y, q.π y * total y| ≤
      Fintype.card A * ((Fintype.card A:ℝ) * exp (-c*t)) := by
  have e (i : A) :
      |(∑ y, q.kernel t x y * bit i y) - ∑ y, q.π y * bit i y| ≤
        Fintype.card A * exp (-c*t) := by
    have h : ∀ u v, bit i u - bit i v ≤ 1 := by
      intro u v; unfold bit; split <;> split <;> norm_num
    have hn : ∀ u v, -bit i u - -bit i v ≤ 1 := by
      intro u v; linarith only [h v u]
    have h' := q.continuous_test hc hs ht (f := fun y => -bit i y) hn x
    simp only [mul_neg,sum_neg_distrib] at h'
    exact abs_le.mpr ⟨by linarith only [h'],q.continuous_test hc hs ht h x⟩
  simp only [total,mul_sum]
  rw [sum_comm,sum_comm (f := fun y i => q.π y * bit i y),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => e i

end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### The single-flip estimate for one random color interval -/
open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

def area (ℓ : ℕ) : ℝ := (2*(ℓ:ℝ)+1)^2

def Relaxed (m : Model) (ℓ : ℕ) (T ζ : ℝ) : Prop :=
  0 < T ∧ ∀ (U : Finset Point), U.card ≤ (side ℓ)^2 → ∀ η : Env,
    let q := localChain m U η
    q.distance T ≤ ζ ∧ ∀ σ : Spins U,
      |(∑ u, q.kernel T σ u * total u) - ∑ v ∈ U, plus m U η v| ≤ area ℓ * ζ

theorem relaxation (m : Model) (ℓ : ℕ) {ζ : ℝ} (hz : 0 < ζ) :
    ∃ T, Relaxed m ℓ T ζ := by
  let k := side ℓ ^ 2
  have hk : 0 < k := by unfold k side; positivity
  have hc := rate_range hk (cost_ge m)
  obtain ⟨T,hT,he⟩ := choose_time hk hc.1 hz
  refine ⟨T,hT,?_⟩
  intro U hu η
  let q := localChain m U η
  have hsize : Fintype.card ↥U ≤ k := by rw [Fintype.card_coe]; exact hu
  have hs := q.whole (cost_ge m) hk hsize
  have ha : (Fintype.card ↥U:ℝ) ≤ k := by exact_mod_cast hsize
  have h1 := (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans he
  refine ⟨(q.distance_le hc.2 hs hT.le).trans h1,fun σ => ?_⟩
  rw [mean_eq]
  apply (q.count_error hc.2 hs hT.le σ).trans
  have hk' : (k:ℝ) = area ℓ := by simp [area,k,side]
  exact mul_le_mul (ha.trans_eq hk') h1 (by positivity) (by unfold area; positivity)

def evolved (m : Model) (τ : Outside L) (o : Torus L) (r ℓ : ℕ)
    (hw : 4*(ℓ+1) < L) (T : ℝ) (z : Torus L) (x : State (Site o r)) : ℝ :=
  let q := localChain m (volume o z r ℓ) (lifted τ z x)
  ∑ u, q.kernel T (pull (embedBlock o z r ℓ hw) x) u * total u

theorem volume_card (o z : Torus L) (r ℓ : ℕ) :
    (volume o z r ℓ).card ≤ side ℓ ^ 2 := by
  rw [side,← square_card 0 ℓ]
  apply card_le_card
  intro u hu
  exact mem_square.mpr (by rw [sub_zero]; exact (mem_volume.mp hu).2)

theorem unaffected (m : Model) (τ : Outside L) (hw : 4*(ℓ+1) < L) (T : ℝ)
    (a : Site o r) (x : State (Site o r))
    (h : a ∉ region o z r ℓ hw) (h' : z ∉ (faces ℓ).image (project a.val)) :
    evolved m τ o r ℓ hw T z (setAt a true x) = evolved m τ o r ℓ hw T z (setAt a false x) := by
  let j := embedBlock o z r ℓ hw
  have e : pull j (setAt a true x) = pull j (setAt a false x) := by
    funext u
    have hn : j u ≠ a := fun he => h ((mem_imageOf _ _).mpr ⟨u,he⟩)
    simp only [pull,at_ne _ _ hn]
  have er (v : Point) (hv : Rim (volume o z r ℓ) v) :
      lifted τ z (setAt a true x) v = lifted τ z (setAt a false x) v := by
    have hn : project z v ≠ a.val := fun he => h' (on_face hv he)
    exact (extend_other τ x a hn true).trans (extend_other τ x a hn false).symm
  simp only [evolved,local_same m er,show embedBlock o z r ℓ hw = j from rfl,e]

theorem interval_edge {m : Model} {M T ζ : ℝ} (hM : 0 < M) (hm : Influence m M)
    (hz : 0 < ζ) (hT : Relaxed m ℓ T ζ) (τ : Outside L) (hw : 4*(ℓ+1) < L)
    (a : Site o r) (x : State (Site o r)) (z : Torus L) :
    evolved m τ o r ℓ hw T z (setAt a true x) - evolved m τ o r ℓ hw T z (setAt a false x) ≤
      (if a ∈ region o z r ℓ hw then 2 * area ℓ * ζ else 0) +
      (if z ∈ (faces ℓ).image (project a.val) then M + 2 * area ℓ * ζ else 0) := by
  have he (y : State (Site o r)) :
      |evolved m τ o r ℓ hw T z y - blockMean m τ o r ℓ z y| ≤ area ℓ * ζ :=
    (hT.2 _ (volume_card o z r ℓ) (lifted τ z y)).2 _
  have h₁ := (abs_le.mp (he (setAt a true x))).2
  have h₂ := (abs_le.mp (he (setAt a false x))).1
  have h₃ := mean_edge hM hm τ hw a x z
  have h₀ : 0 ≤ area ℓ * ζ := by unfold area; positivity
  by_cases ha : a ∈ region o z r ℓ hw
  · rw [ite_eq_left ha]
    split <;> rename_i h <;> simp only [h,↓reduceIte] at h₃ <;> linarith only [h₀,h₁,h₂,h₃]
  · rw [ite_eq_right ha]
    split
    · next h => rw [ite_eq_left h] at h₃; linarith only [h₁,h₂,h₃]
    · next h => rw [unaffected m τ hw T a x ha h]; simp

variable [NeZero L]

theorem interval_sum {m : Model} {M T ζ : ℝ} (hM : 0 < M) (hm : Influence m M)
    (hz : 0 < ζ) (hT : Relaxed m ℓ T ζ) (τ : Outside L) (hw : 4*(ℓ+1) < L)
    (a : Site o r) (x : State (Site o r)) :
    (∑ z, evolved m τ o r ℓ hw T z (setAt a true x)) -
    (∑ z, evolved m τ o r ℓ hw T z (setAt a false x)) ≤
      area ℓ * (2 * area ℓ * ζ) + 4*(2*(ℓ:ℝ)+1)*(M + 2 * area ℓ * ζ) := by
  rw [← sum_sub_distrib]
  apply (sum_le_sum fun z _ => interval_edge hM hm hz hT τ hw a x z).trans
  rw [sum_add_distrib]
  apply add_le_add
  · simp only [cover_set hw]
    rw [sum_ite_mem _ _ (fun _ => 2 * area ℓ * ζ),univ_inter,sum_const,nsmul_eq_mul,cover_size hw]
    simp [area]
  · rw [sum_ite_mem _ _ (fun _ => M + 2 * area ℓ * ζ),univ_inter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold area; positivity)
    exact_mod_cast (card_image_le (s := faces ℓ) (f := project a.val)).trans (face_size ℓ)

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Equation (4) as a difference of expected plus counts -/
open scoped Classical
variable {L : ℕ} [NeZero L] {o z : Torus L} {r ℓ : ℕ}

/-- Expected count when only one color evolves. Disjoint nonadjacent blocks
are run with their respective frozen exteriors. No joint sample space is
needed for this observable. -/
def colorCount (m : Model) (τ : Outside L) (o : Torus L) (r ℓ : ℕ)
    (hw : 4*(ℓ+1) < L) (T : ℝ) (χ : Torus L → Fin (colors ℓ))
    (d : Fin (colors ℓ)) (x : State (Site o r)) : ℝ :=
  total x + ∑ z with χ z = d,
    (evolved m τ o r ℓ hw T z x - inCount (region o z r ℓ hw) x)

def averageCount (m : Model) (τ : Outside L) (o : Torus L) (r ℓ : ℕ)
    (hw : 4*(ℓ+1) < L) (T : ℝ) (χ : Torus L → Fin (colors ℓ))
    (x : State (Site o r)) : ℝ :=
  (∑ d, colorCount m τ o r ℓ hw T χ d x) / (colors ℓ:ℝ)

theorem colors_pos (ℓ : ℕ) : 0 < (colors ℓ:ℝ) := by unfold colors; positivity

theorem average_eq (m : Model) (τ : Outside L) (hw : 4*(ℓ+1) < L) (T : ℝ)
    (χ : Torus L → Fin (colors ℓ)) (x : State (Site o r)) :
    averageCount m τ o r ℓ hw T χ x =
      ((colors ℓ:ℝ) * total x + ((∑ z, evolved m τ o r ℓ hw T z x) - area ℓ * total x)) /
        (colors ℓ:ℝ) := by
  unfold averageCount colorCount inCount
  rw [sum_add_distrib,sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_sub_distrib,covers hw (fun i => bit i x)]
  simp [total,area]

def delta (ℓ : ℕ) (M ζ : ℝ) : ℝ :=
  (area ℓ * (1-2 * area ℓ * ζ) - 4*(2*(ℓ:ℝ)+1)*(M+2 * area ℓ * ζ)) / colors ℓ

theorem equation_four {m : Model} {M T ζ : ℝ} (hM : 0 < M) (hm : Influence m M)
    (hz : 0 < ζ) (hT : Relaxed m ℓ T ζ) (τ : Outside L) (hw : 4*(ℓ+1) < L)
    (χ : Torus L → Fin (colors ℓ)) (a : Site o r) (x : State (Site o r)) :
    averageCount m τ o r ℓ hw T χ (setAt a true x) -
    averageCount m τ o r ℓ hw T χ (setAt a false x) ≤ 1 - delta ℓ M ζ := by
  rw [average_eq,average_eq,total_edge,delta,← sub_div,← div_self (colors_pos ℓ).ne',
    ← sub_div]
  simp only [div_self (colors_pos ℓ).ne']
  exact div_le_div_of_nonneg_right (by linarith only [interval_sum hM hm hz hT τ hw a x])
    (colors_pos ℓ).le

theorem choose_zeta {M : ℝ} (hM : 0 < M) (hs : 8*M ≤ 2*(ℓ:ℝ)+1) :
    ∃ ζ, 0 < ζ ∧ 0 < delta ℓ M ζ ∧ delta ℓ M ζ < 1 := by
  have ha : 0 < area ℓ := by unfold area; positivity
  let ζ := 1 / (32 * area ℓ)
  have hζ : 2 * area ℓ * ζ = 1/16 := by unfold ζ; field_simp; ring
  have h₁ : 4*(2*(ℓ:ℝ)+1)*M ≤ area ℓ / 2 := by
    unfold area
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(ℓ:ℝ)+1)]
  have h₂ : 2*(ℓ:ℝ)+1 ≤ area ℓ := by unfold area; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have h₃ : area ℓ < (colors ℓ:ℝ) := by
    unfold colors area side
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  refine ⟨ζ,by unfold ζ; positivity,?_⟩
  rw [delta,hζ]
  exact ⟨div_pos (by linarith) (colors_pos _),
    (div_lt_one (colors_pos _)).mpr (by linarith [mul_pos (by positivity : 0 < 2*(ℓ:ℝ)+1) hM])⟩

theorem censored_interval (m : Model)
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ (ℓ : ℕ) (M ζ T : ℝ), 1 ≤ ℓ ∧ 0 < M ∧ Influence m M ∧
      0 < ζ ∧ Relaxed m ℓ T ζ ∧ 0 < delta ℓ M ζ ∧ delta ℓ M ζ < 1 ∧
      ∀ (n : ℕ) [NeZero n] (hw : 4*(ℓ+1) < n),
      ∃ χ : Torus n → Fin (colors ℓ), GoodColor ℓ χ ∧
      ∀ (a : Torus n) (R : ℕ) (τ : Outside n),
      Monotone (fun x : State (Site a R) =>
        (1-delta ℓ M ζ)*total x - averageCount m τ a R ℓ hw T χ x) := by
  obtain ⟨M,hM,hm⟩ := influence_of_square m h₂
  obtain ⟨l,hl⟩ := exists_nat_gt (4*M)
  have hp : (0:ℝ) < l := by linarith
  obtain ⟨ζ,hz,hd,hd'⟩ := choose_zeta hM (by linarith : 8*M ≤ 2*(l:ℝ)+1)
  obtain ⟨T,hT⟩ := relaxation m l hz
  refine ⟨l,M,ζ,T,by exact_mod_cast hp,hM,hm,hz,hT,hd,hd',?_⟩
  intro n _ hw
  obtain ⟨χ,hχ⟩ := color_centers n l
  refine ⟨χ,hχ,?_⟩
  intro a R τ
  apply mono_of_edges
  intro i x
  rw [total_edge]
  linarith only [equation_four hM hm hz hT τ hw χ i x]

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Continuous-time comparison on increasing observables -/
variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

def flow (t : ℝ) (f : Obs A) (x : State A) := ∑ y, q.kernel t x y * f y

@[simp] theorem flow_zero (f : Obs A) : q.flow 0 f = f := by
  funext x
  simp [flow,q.initial]

theorem flow_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Obs A) :
    q.flow (s+t) f = q.flow s (q.flow t f) := by
  funext x
  simp only [flow,← q.semigroup hs ht,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem flow_mono {t : ℝ} (ht : 0 ≤ t) {f : Obs A} (hf : Monotone f) :
    Monotone (q.flow t f) := by
  intro x y h
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (q.iter_mono n hf h)
    (poisson_nonneg (mul_nonneg (clock_pos A).le ht) n))
    (q.series_test ht f x) (q.series_test ht f y)

theorem iter_pair (n : ℕ) (g f : Obs A) :
    q.br (q.iter n g) f = q.br g (q.iter n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iter,q.symmetric,ih]
    have e : q.iter n (q.scan f) = q.iter (n+1) f := q.iter_plus n 1 f
    rw [e]

theorem flow_pair {t : ℝ} (ht : 0 ≤ t) (g f : Obs A) :
    q.br (q.flow t g) f = q.br g (q.flow t f) := by
  have h₁ := hasSum_sum (s := univ) fun x _ =>
    ((q.series_test ht g x).mul_right (f x)).mul_left (q.π x)
  have h₂ := hasSum_sum (s := univ) fun x _ =>
    ((q.series_test ht f x).mul_left (g x)).mul_left (q.π x)
  apply h₁.unique
  refine h₂.congr_fun fun n => ?_
  simp only [mul_assoc,mul_left_comm (q.π _) (poisson _ _),mul_left_comm (g _) (poisson _ _),
    ← mul_sum]
  exact congrArg (poisson (clock A*t) n * ·) (q.iter_pair n g f)

theorem flow_good {t : ℝ} (ht : 0 ≤ t) {g : Obs A} (hg : q.Good g) :
    q.Good (q.flow t g) := by
  refine ⟨q.flow_mono ht hg.1,fun f hf => ?_⟩
  rw [q.flow_pair ht]
  exact hg.2 _ (q.flow_mono ht hf)

def gen (s : Finset A) (f : Obs A) (x : State A) := ∑ i ∈ s, (q.bath i f x - f x)

theorem flow_diff {t : ℝ} (ht : 0 ≤ t) (f : Obs A) (x : State A) :
    HasDerivAt (fun u => q.flow u f x) (q.gen univ (q.flow t f) x) t := by
  have h := HasDerivAt.fun_sum (u := univ) fun y _ => (q.backward x y ht).mul_const (f y)
  apply h.congr_deriv
  simp only [gen,bath,flow,sum_mul,sub_mul,add_mul,mul_sum,mul_assoc,
    sum_sub_distrib,sum_add_distrib]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  rw [sum_comm]

theorem gen_compare (s : Finset A) {g f : Obs A} (hg : Monotone g) (hf : Monotone f) :
    q.br (q.gen univ g) f ≤ q.br g (q.gen s f) := by
  have he (u : Finset A) (g f : Obs A) :
      q.br g (q.gen u f) = -∑ i ∈ u, (q.br g f - q.br g (q.bath i f)) := by
    unfold gen
    rw [q.br_sum g u (fun i x => q.bath i f x - f x)]
    simp only [q.br_sub,← sum_neg_distrib,neg_sub]
  have hx (f g : Obs A) : q.br f g = q.br g f :=
    sum_congr rfl fun x _ => by rw [mul_comm (f x)]
  have hh (i : A) : q.br f (q.bath i g) = q.br g (q.bath i f) :=
    (hx _ _).trans (q.bath_pair i g f).symm
  rw [hx,he,he,hx f g]
  simp only [hh,neg_le_neg_iff]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ =>
    sub_nonneg.mpr (q.deletion i hg hf)

end Chain
end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Deleting updates off a block throughout a real interval -/
variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem interpolate {s : Finset A} {T : ℝ} (ht : 0 ≤ T)
    {g : Obs A} (hg : Monotone g) (u : ℝ → Obs A)
    (hu : ∀ t, 0 ≤ t → Monotone (u t))
    (hd : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun v => u v x) (q.gen s (u t) x) t) :
    q.br (q.flow T g) (u 0) ≤ q.br g (u T) := by
  let H := fun t => q.br (q.flow (T-t) g) (u t)
  have dk (t : ℝ) (h : t ∈ Set.Icc 0 T) : ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt H d t := by
    have h' := sub_nonneg.mpr h.2
    refine ⟨_,sub_nonneg.mpr (q.gen_compare s (q.flow_mono h' hg) (hu t h.1)),?_⟩
    have e (x : State A) : HasDerivAt (fun v => q.flow (T-v) g x)
        (-(q.gen univ (q.flow (T-t) g) x)) t := by
      simpa only [Function.comp_def,mul_neg_one] using
        (q.flow_diff h' g x).comp t ((hasDerivAt_id' t).const_sub T)
    have a := HasDerivAt.fun_sum (u := univ) fun x _ =>
      ((e x).mul (hd t h.1 x)).const_mul (q.π x)
    apply a.congr_deriv
    unfold br
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hm : MonotoneOn H (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · intro t h
      obtain ⟨_,_,hd⟩ := dk t h
      exact hd.continuousAt.continuousWithinAt
    · intro t h
      obtain ⟨_,_,hd⟩ := dk t (interior_subset h)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t h
      obtain ⟨d,hd,h'⟩ := dk t (interior_subset h)
      rwa [h'.deriv]
  simpa only [H,sub_zero,sub_self,flow_zero] using
    hm (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,ht⟩)
      (show T ∈ Set.Icc 0 T from ⟨ht,le_rfl⟩) ht

theorem br_no_growth {T : ℝ} (ht : 0 ≤ T) {g f : Obs A} (hg : Monotone g) (hf : Monotone f) :
    q.br (q.flow T g) f ≤ q.br g f := by
  exact q.interpolate (s := ∅) ht hg (fun _ => f) (fun _ _ => hf)
    (fun t _ x => by simpa [gen] using hasDerivAt_const t (f x))

/-- Comparison of two chains on a common ordered state space. -/
theorem two_baths {q' : Chain A D} (h : ∀ i x, q.p i x ≤ q'.p i x)
    {f : Obs A} (hf : Monotone f) {t : ℝ} (ht : 0 ≤ t) {x y : State A} (hxy : x ≤ y) :
    q.flow t f x ≤ q'.flow t f y := by
  have he (n : ℕ) (x : State A) : q.iter n f x ≤ q'.iter n f x := by
    induction n generalizing x with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iter,iter]
      apply (q.scan_le ih x).trans
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (clock_pos A).le)
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i _
      have h₁ := sub_nonneg.mpr (q'.iter_mono n hf
        (at_le (i := i) (le_refl x) (Bool.false_le true)))
      unfold bath
      linarith only [mul_nonneg (sub_nonneg.mpr (h i x)) h₁]
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left
    ((he n x).trans (q'.iter_mono n hf hxy)) (poisson_nonneg (mul_nonneg (clock_pos A).le ht) n))
    (q.series_test ht f x) (q'.series_test ht f y)
end Chain

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Censored flow equals the finite lifted dynamics on each block -/
open scoped Classical
variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ}

theorem evolved_zero (m : Model) (τ : Outside L) (hw : 4*(ℓ+1) < L)
    (x : State (Site o r)) :
    evolved m τ o r ℓ hw 0 z x = inCount (region o z r ℓ hw) x := by
  rw [region,count_pull]
  exact congrFun ((localChain m (volume o z r ℓ) (lifted τ z x)).flow_zero total)
    (pull (embedBlock o z r ℓ hw) x)

theorem evolved_mono (m : Model) (τ : Outside L) (hw : 4*(ℓ+1) < L)
    {t : ℝ} (ht : 0 ≤ t) : Monotone (evolved m τ o r ℓ hw t z) := by
  intro x y hxy
  let U := volume o z r ℓ
  let j := embedBlock o z r ℓ hw
  have hh : lifted τ z x ≤ lifted τ z y := fun _ => extend_mono τ hxy _
  apply (localChain m U (lifted τ z x)).two_baths (q' := localChain m U (lifted τ z y))
    (f := total) (x := pull j x) (y := pull j y) _ total_incr ht (fun i => hxy (j i))
  intro i σ
  apply logistic_mono
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
  apply sum_le_sum
  intro v _
  have h := put_mono (le_refl σ) hh v
  unfold spin
  generalize put U σ (lifted τ z x) v = a, put U σ (lifted τ z y) v = b at *
  cases a <;> cases b <;> norm_num at *
  exact Bool.noConfusion (Bool.le_iff_imp.mp h rfl)

theorem evolved_set (m : Model) (τ : Outside L) (hw : 4*(ℓ+1) < L) (t : ℝ)
    (x : State (Site o r)) (i : ↥(volume o z r ℓ)) (b : Bool) :
    let j := embedBlock o z r ℓ hw
    evolved m τ o r ℓ hw t z (setAt (j i) b x) =
      (localChain m _ (lifted τ z x)).flow t total (setAt i b (pull j x)) := by
  let j := embedBlock o z r ℓ hw
  have h (v : Point) (hv : Rim (volume o z r ℓ) v) : project z v ≠ (j i).val := by
    intro he
    have hn := (exterior_image (o := o) (r := r) (z := z)
      (by omega : 2*((ℓ:ℤ)+1) < L) (project z v)).mpr ⟨v,rim_volume.mp hv,rfl⟩
    rw [he] at hn
    exact hn.1 ((in_region hw (j i)).mp ((mem_imageOf j _).mpr ⟨i,rfl⟩))
  have e := local_same m (U := volume o z r ℓ)
    (η := lifted τ z (setAt (j i) b x)) (ζ := lifted τ z x)
    (fun v hv => extend_other τ x (j i) (h v hv) b)
  simp only [evolved,Chain.flow,show embedBlock o z r ℓ hw = j from rfl,e,pull_set]

variable [NeZero L]

theorem inside_p (m : Model) (τ : Outside L) (hL : 3 ≤ L) (hw : 4*(ℓ+1) < L)
    (x : State (Site o r)) (i : ↥(volume o z r ℓ)) :
    let j := embedBlock o z r ℓ hw
    (ising m hL o r τ).p (j i) x = (localChain m _ (lifted τ z x)).p i (pull j x) := by
  let j := embedBlock o z r ℓ hw
  let U := volume o z r ℓ
  let y := clearOn (region o z r ℓ hw) x
  have e : localChain m U (lifted τ z y) = localChain m U (lifted τ z x) :=
    local_same m (fun _ hv => lifted_rim τ hw x hv)
  change (ising m hL o r τ).p (j i) x = (localChain m U (lifted τ z x)).p i (pull j x)
  rw [← e,Chain.ratio (localChain _ _ _)]
  exact match_lift m τ hL hw i x

theorem evolved_diff (m : Model) (τ : Outside L) (hL : 3 ≤ L) (hw : 4*(ℓ+1) < L)
    {t : ℝ} (ht : 0 ≤ t) (x : State (Site o r)) :
    HasDerivAt (fun v => evolved m τ o r ℓ hw v z x)
      ((ising m hL o r τ).gen (region o z r ℓ hw) (evolved m τ o r ℓ hw t z) x) t := by
  let j := embedBlock o z r ℓ hw
  let q := localChain m (volume o z r ℓ) (lifted τ z x)
  apply (q.flow_diff ht total (pull j x)).congr_deriv
  rw [Chain.gen,Chain.gen,region,imageOf,sum_image j.injective.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [Chain.bath,Chain.bath,inside_p m τ hL hw x i,evolved_set m τ hw t x i,
    evolved_set m τ hw t x i]
  rfl

theorem censored_block (m : Model) (τ : Outside L) (hL : 3 ≤ L) (hw : 4*(ℓ+1) < L)
    {T : ℝ} (hT : 0 ≤ T) {g : Obs (Site o r)} (hg : Monotone g) :
    let q := ising m hL o r τ
    q.br (q.flow T g) (inCount (region o z r ℓ hw)) ≤ q.br g (evolved m τ o r ℓ hw T z) := by
  have h := (ising m hL o r τ).interpolate (s := region o z r ℓ hw) hT hg
    (fun t => evolved m τ o r ℓ hw t z)
    (fun _ ht => evolved_mono m τ hw ht) (fun _ ht x => evolved_diff m τ hL hw ht x)
  rw [show evolved m τ o r ℓ hw 0 z = inCount (region o z r ℓ hw) from
    funext (evolved_zero m τ hw)] at h
  exact h

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### From the random-color count to the full extremal chains -/
open scoped Classical
variable {L : ℕ} [NeZero L] {o z : Torus L} {r ℓ : ℕ}

theorem area_le (ℓ : ℕ) : area ℓ ≤ (colors ℓ:ℝ) := by
  unfold area colors side
  push_cast
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) ℓ]

theorem full_to_average (m : Model) (τ : Outside L) (hL : 3 ≤ L) (hw : 4*(ℓ+1) < L)
    {T : ℝ} (hT : 0 ≤ T) {g : Obs (Site o r)} (hg : Monotone g)
    (χ : Torus L → Fin (colors ℓ)) :
    let q := ising m hL o r τ
    q.br (q.flow T g) total ≤ q.br g (averageCount m τ o r ℓ hw T χ) := by
  let q := ising m hL o r τ
  let Y := evolved m τ o r ℓ hw T
  let K : ℝ := colors ℓ
  have h₁ : (K-area ℓ)*q.br (q.flow T g) total ≤ (K-area ℓ)*q.br g total :=
    mul_le_mul_of_nonneg_left (q.br_no_growth hT hg total_incr) (sub_nonneg.mpr (area_le ℓ))
  have h₂ : area ℓ * q.br (q.flow T g) total ≤ ∑ z, q.br g (Y z) := by
    have he : (fun x : State (Site o r) => ∑ z, inCount (region o z r ℓ hw) x) =
        (fun x => area ℓ * total x) := by
      funext x
      unfold inCount
      rw [covers hw (fun i => bit i x)]
      simp [area,total]
    rw [← q.br_mul,← he,q.br_sum _ univ (fun z => inCount (region o z r ℓ hw))]
    exact sum_le_sum fun z _ => censored_block m τ hL hw hT hg
  have h₃ : (fun x => K * averageCount m τ o r ℓ hw T χ x) =
      (fun x => K * total x - (area ℓ * total x - ∑ z, Y z x)) := by
    funext x
    rw [average_eq]
    unfold K Y
    rw [mul_div_cancel₀ _ (colors_pos ℓ).ne']
    ring
  change q.br (q.flow T g) total ≤ q.br g _
  apply le_of_mul_le_mul_left _ (show 0 < K from colors_pos ℓ)
  rw [← q.br_mul g,h₃,q.br_sub,q.br_mul,q.br_sub,q.br_mul,q.br_sum]
  linarith only [h₁,h₂]

theorem full_contraction {m : Model} {T δ : ℝ} (hT : 0 < T) (hL : 3 ≤ L)
    (hw : 4*(ℓ+1) < L) (τ : Outside L) (χ : Torus L → Fin (colors ℓ))
    (hs : Monotone fun x : State (Site o r) =>
      (1-δ)*total x - averageCount m τ o r ℓ hw T χ x) :
    let q := ising m hL o r τ
    ∀ g, q.Good g → q.br (q.flow T g) total ≤ (1-δ)*q.br g total := by
  intro q g hg
  have h := hg.2 _ hs
  rw [q.br_sub,q.br_mul] at h
  exact (full_to_average m τ hL hw hT.le hg.1 χ).trans (sub_nonneg.mp h)

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Iterating the interval inequality, including the last partial interval -/
variable {A : Type} [Fintype A] [DecidableEq A]

namespace Chain
variable {D : ℝ} (q : Chain A D)

theorem distance_extrema {t : ℝ} (ht : 0 ≤ t) :
    q.distance t ≤ q.br (q.flow t q.gap) total := by
  rw [q.flow_pair ht,q.gap_eq]
  apply sup'_le
  intro x _
  let f := fun y => if q.π y ≤ q.kernel t x y then (1/2:ℝ) else -1/2
  have hf : ∀ u v, f u - f v ≤ 1 := by
    intro u v
    unfold f
    split <;> split <;> norm_num
  have h : q.flow t f x - (∑ y, q.π y * f y) ≤ q.flow t total ⊤ - q.flow t total ⊥ := by
    have h₁ := (q.series_test ht f x).sub ((poisson_mass (clock A*t)).mul_right (∑ y, q.π y * f y))
    rw [one_mul] at h₁
    refine hasSum_le ?_ h₁ ((q.series_test ht total ⊤).sub (q.series_test ht total ⊥))
    intro n
    rw [← mul_sub,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (poisson_nonneg (mul_nonneg (clock_pos A).le ht) _)
    have he := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (q.test_le hf n x y) (q.pos y).le
    rw [← sum_mul,mass,one_mul] at he
    simpa only [mul_sub,sum_sub_distrib,← sum_mul,q.mass,one_mul,q.stat_iter] using he
  apply le_trans _ h
  rw [tv,flow,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  unfold f
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; linarith

theorem intervals {T δ : ℝ} (hT : 0 < T) (hd : δ < 1)
    (hs : ∀ g, q.Good g → q.br (q.flow T g) total ≤ (1-δ)*q.br g total)
    {t : ℝ} (ht : 0 ≤ t) :
    q.distance t ≤ Fintype.card A * (1-δ)^⌊t/T⌋₊ := by
  have hi (n : ℕ) : q.br (q.flow (n*T) q.gap) total ≤ Fintype.card A * (1-δ)^n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,q.flow_zero,q.gap_eq]
      simp [total,bit]
    | succ n ih =>
      have h₀ : 0 ≤ (n:ℝ)*T := by positivity
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ T,q.flow_add hT.le h₀]
      apply (hs _ (q.flow_good h₀ q.gap_good)).trans
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd.le)]
  let n := ⌊t/T⌋₊
  have h₀ : 0 ≤ (n:ℝ)*T := by positivity
  have he : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (by positivity))
  have h := q.br_no_growth (sub_nonneg.mpr he) (q.flow_mono h₀ q.gap_good.1) total_incr
  rw [← q.flow_add (sub_nonneg.mpr he) h₀,sub_add_cancel] at h
  exact (q.distance_extrema ht).trans (h.trans (hi n))
end Chain
open scoped Classical

/-- The large-torus interval bound in the last display of Section 3.
This second route uses (4) and continuous-time censoring, independently of
the direct infinitesimal estimate for large tori. -/
theorem section_three_intervals (m : Model)
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ (ℓ : ℕ) (T δ : ℝ), 1 ≤ ℓ ∧ 0 < T ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n), 4*(ℓ+1) < n →
        ∀ (a : Torus n) (R : ℕ) (τ : Outside n) (t : ℝ), 0 ≤ t →
          (ising m hn a R τ).distance t ≤ Fintype.card (Site a R) * (1-δ)^⌊t/T⌋₊ := by
  obtain ⟨ℓ,M,ζ,T,hℓ,_,_,_,hT,hd,hd',h⟩ := censored_interval m h₂
  refine ⟨ℓ,T,delta ℓ M ζ,hℓ,hT.1,hd,hd',?_⟩
  intro n _ hn hw a R τ t ht
  obtain ⟨χ,_,hχ⟩ := h n hw
  exact (ising m hn a R τ).intervals hT.1 hd'
    (full_contraction hT.1 hn hw τ χ (hχ a R τ)) ht

end
end IsingGraphBalls.Dynamics

namespace IsingGraphBalls.Dynamics
open Finset Real FiniteShell Gibbs
noncomputable section

/-! ### Completing the interval route on both size ranges -/
open scoped Classical

theorem interval_exp {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ) (hd' : δ < 1) (t : ℝ) :
    (1-δ)^⌊t/T⌋₊ ≤ exp δ * exp (-(δ/T)*t) := by
  have he : 1-δ ≤ exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hd'.le) he ⌊t/T⌋₊).trans
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  have hh := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  field_simp
  linarith only [hh]

theorem rapid_by_censoring (m : Model)
    (h₂ : ∃ a C₀ : ℝ, 0 < a ∧ 0 < C₀ ∧ SquareEstimate m a C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n) (a : Torus n) (R : ℕ)
        (τ : State (Boundary a R)) (t : ℝ), 0 ≤ t →
        (ising m hn a R (freeze τ)).distance t ≤ C * Fintype.card (Site a R) * exp (-c*t) := by
  obtain ⟨ℓ,T,δ,_,hT,hd,hd',h⟩ := section_three_intervals m h₂
  let b := uniformRate (sizeBound ℓ) (cost m)
  let c := min (δ/T) b
  have hb := rate_range (sizeBound_pos ℓ) (cost_ge m)
  refine ⟨exp δ,c,exp_pos _,lt_min (div_pos hd hT) hb.1,?_⟩
  intro n _ hn a R τ t ht
  have hrate (u : ℝ) (hu : c ≤ u) : exp (-u*t) ≤ exp (-c*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) ht)
  by_cases hw : 4*(ℓ+1) < n
  · apply (h n hn hw a R (freeze τ) t ht).trans
    have he := (interval_exp hT hd hd' t).trans
      (mul_le_mul_of_nonneg_left (hrate _ (min_le_left _ _)) (exp_pos _).le)
    rw [mul_comm (exp δ),mul_assoc]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  · let q := ising m hn a R (freeze τ)
    have hk : Fintype.card (Site a R) ≤ sizeBound ℓ := by
      apply (Fintype.card_subtype_le (Active a R)).trans
      rw [Fintype.card_prod,ZMod.card,← pow_two]
      exact Nat.pow_le_pow_left (by omega) _
    apply (q.distance_le hb.2 (q.whole (cost_ge m) (sizeBound_pos ℓ) hk) ht).trans
    exact mul_le_mul (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp_iff.mpr hd.le))
      (hrate _ (min_le_right _ _)) (exp_pos _).le (by positivity)

end
end IsingGraphBalls.Dynamics

-- Axiom reports for the principal results.
#print axioms IsingGraphBalls.Dynamics.heat_rule
#print axioms IsingGraphBalls.Dynamics.boundary_only
#print axioms IsingGraphBalls.Dynamics.Chain.initial
#print axioms IsingGraphBalls.Dynamics.Chain.semigroup
#print axioms IsingGraphBalls.Dynamics.Chain.stochastic
#print axioms IsingGraphBalls.Dynamics.Chain.stationary
#print axioms IsingGraphBalls.Dynamics.Chain.backward
#print axioms IsingGraphBalls.Dynamics.Chain.empty_distance
#print axioms IsingGraphBalls.Dynamics.centered_lift
#print axioms IsingGraphBalls.Dynamics.explicit_bound
#print axioms IsingGraphBalls.Dynamics.section_three
#print axioms IsingGraphBalls.Dynamics.rapid_beta_zero
#print axioms IsingGraphBalls.Dynamics.color_centers
#print axioms IsingGraphBalls.Dynamics.Chain.peres_winkler
#print axioms IsingGraphBalls.Dynamics.equation_four
#print axioms IsingGraphBalls.Dynamics.section_three_intervals
#print axioms IsingGraphBalls.Dynamics.rapid_by_censoring
