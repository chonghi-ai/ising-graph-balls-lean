import IsingGraphBalls_B07
import IsingGraphBalls_B10

/-!
# Batch 16. Weighted histories for Ising graph balls

Revision 6, Section 5, equations (8) and (9).
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* WordBound and eq8_to_eq9 give the implication for one input and one time.
  The first-gain argument avoids an explicit ordered-simplex integral.
* LocalBound, local_to_eq8, flagged_replace and local_to_marked give the
  support-based interface, including a second proof by marked powers.
* matrix_word_iff and ball_eq8_to_eq9 use the unhalved trace norm.
* weighted_ball_comparison uses a pointwise bound on the sum of the frozen weights.
  constant_word_test and ball_constant_two check the two proof routes.

Only the implication is needed here. The geometric construction of
nonconstant local certificates is a separate task.
-/

set_option autoImplicit false
namespace IsingGraphBalls.WeightedHistory
open Finset Real Gibbs Dynamics Slow Davies Audit WeightedPinching Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## Individual histories, in dual coordinates

A non-normalized output is a real linear functional on tests. Appending
a map to the word precomposes the current functional with its adjoint.
The time index records the sum of the waiting times, even for an empty word.
-/

section Paths
variable {W I : Type} [Fintype W] [Fintype I]

abbrev Output (W : Type) := Mat W →ₗ[ℝ] ℝ

def jumpMap (k : Jump W) : Mat W →ₗ[ℝ] Mat W where
  toFun := gain k
  map_add' := by
    intro O P
    funext x y
    unfold gain
    split <;> simp only [Pi.add_apply, smul_add, ite_true, ite_false, add_zero, *]
  map_smul' := by
    intro c O
    funext x y
    change gain k (c • O) x y = c • gain k O x y
    unfold gain
    split
    · exact smul_comm (k.rate x) c (O (k.move x) (k.move y))
    · exact (smul_zero _).symm

def quiet (j : I → Jump W) (t : ℝ) : Op W :=
  sandOp (fun x => Real.exp (-t * halfLoss j x))

theorem quiet_entry (j : I → Jump W) (t : ℝ) (O : Mat W) (x y : W) :
    quiet j t O x y = Real.exp (-t * (halfLoss j x + halfLoss j y)) • O x y := by
  change (Real.exp _ * Real.exp _) • O x y = _
  rw [mul_add, Real.exp_add]

theorem quiet_zero (j : I → Jump W) (O : Mat W) : quiet j 0 O = O := by
  funext x y
  simp [quiet_entry]

theorem quiet_add (j : I → Jump W) (r t : ℝ) (O : Mat W) :
    quiet j (r+t) O = quiet j r (quiet j t O) := by
  funext x y
  simp only [quiet_entry, neg_add, add_mul, Real.exp_add, smul_smul]

inductive Word (j : I → Jump W) (ρ : Density W) :
    ℝ → Finset I → Output W → Prop where
  | start : Word j ρ 0 ∅ ρ.read
  | wait {r s η} (h : Word j ρ r s η) {t : ℝ} (ht : 0 ≤ t) :
      Word j ρ (r+t) s (η.comp (quiet j t).toLinearMap)
  | hit {r s η} (h : Word j ρ r s η) (k : I) :
      Word j ρ r (insert k s) (η.comp (jumpMap (j k)))

variable {j : I → Jump W} {ρ : Density W} {r : ℝ} {s : Finset I} {η : Output W}

theorem Word.nonneg (h : Word j ρ r s η) : 0 ≤ r := by
  induction h with
  | start => exact le_rfl
  | wait _ ht ih => exact add_nonneg ih ht
  | hit _ _ ih => exact ih

theorem Word.positive (h : Word j ρ r s η) : ∀ O, Pos O → 0 ≤ η O := by
  induction h with
  | start => exact ρ.pos
  | wait _ _ ih => exact fun _ ho => ih _ (ho.sandwiched _)
  | hit _ k ih => exact fun _ ho => ih _ (gain_positive (j k) ho)

theorem eye_positive : Pos (eye W) := fun v => (form_eye v).symm ▸ mass_nn v

/-- A positive lower bound on the effect of no jumps on a bounded time interval. -/
theorem quiet_lower (j : I → Jump W) {t T₀ : ℝ} (ht : 0 ≤ t) (hle : t ≤ T₀) :
    Pos (quiet j t (eye W) - Real.exp (-(T₀ * (2 * ‖halfLoss j‖))) • eye W) := by
  let c := Real.exp (-(T₀ * (2 * ‖halfLoss j‖)))
  let a (x : W) := Real.exp (-t * (halfLoss j x + halfLoss j x)) - c
  have ha (x : W) : 0 ≤ a x := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    apply neg_le_neg
    have hx : halfLoss j x ≤ ‖halfLoss j‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (halfLoss j) x)
    exact (mul_le_mul_of_nonneg_left (by linarith : halfLoss j x + halfLoss j x ≤
      2 * ‖halfLoss j‖) ht).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have he : quiet j t (eye W) - c • eye W = sandwich (fun x => √(a x)) (eye W) := by
    funext x y
    by_cases e : x = y
    · subst y
      simp only [Pi.sub_apply, quiet_entry, Pi.smul_apply, sandwich, Real.mul_self_sqrt (ha x),
        a, sub_smul]
    · simp [quiet_entry, sandwich, eye, e]
  rw [show Real.exp (-(T₀ * (2 * ‖halfLoss j‖))) = c from rfl, he]
  exact eye_positive.sandwiched _

end Paths

/-! ## Passing from words to the marked semigroup

Differentiate with respect to the remaining time. The two loss terms
cancel and each summand appends one gain after a nonnegative wait.
-/

section Summation
variable {W I : Type} [Fintype W] [Fintype I]

theorem flagged_zero (j : I → Jump W) (F : Flags I W) : flagged j 0 F = F := by
  have hz : (0:ℝ) • marked j = 0 := by
    ext G s x y
    change (0:ℝ) • marked j G s x y = 0
    simp
  rw [flagged, hz, NormedSpace.exp_zero]
  rfl

theorem flagged_unit (j : I → Jump W) {r : ℝ} (hr : 0 ≤ r) :
    flagged j r (fun _ => eye W) = fun _ => eye W := by
  have h := flagged_mask j (fun _ => True) univ (by simp) (eye W) r
  rw [unital (normal j) hr] at h
  rw [show mask (fun _ : Finset I => True) (eye W) = fun _ => eye W by
    funext s; simp [mask]] at h
  exact h

theorem flagged_deriv (j : I → Jump W) (F : Flags I W) (r : ℝ) :
    HasDerivAt (fun u => flagged j u F) (marked j (flagged j r F)) r := by
  have h := (hasDerivAt_exp_smul_const' (marked j) r).clm_apply (hasDerivAt_const r F)
  rw [map_zero, add_zero] at h
  exact h

theorem first_gain_deriv (j : I → Jump W) (F : Flags I W) (s : Finset I) (t r : ℝ) :
    HasDerivAt (fun u => quiet j (t-u) (flagged j u F s))
      (quiet j (t-r) (∑ k, gain (j k) (flagged j r F (insert k s)))) r := by
  refine hasDerivAt_pi.mpr (fun x => hasDerivAt_pi.mpr (fun y => ?_))
  have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (flagged_deriv j F r) s) x) y
  let L := halfLoss j x + halfLoss j y
  have hd : HasDerivAt (fun u => Real.exp (-(t-u) * L))
      (Real.exp (-(t-r) * L) * L) r := by
    simpa only [neg_neg, one_mul, Pi.neg_apply] using
      ((((hasDerivAt_id' r).const_sub t).neg).mul_const L).exp
  have hp := hd.smul he
  simp only [marked_entry, smul_sub, smul_smul, L, sub_add_cancel] at hp
  simp only [quiet_entry, Finset.sum_apply]
  exact hp

theorem first_gain_mono (j : I → Jump W) (F : Flags I W) (s : Finset I)
    (η : Output W) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r ∈ Set.Icc 0 t, ∀ k, 0 ≤ η (quiet j (t-r)
      (gain (j k) (flagged j r F (insert k s))))) :
    η (quiet j t (F s)) ≤ η (flagged j t F s) := by
  let f (r : ℝ) := η (quiet j (t-r) (flagged j r F s))
  have hd (r : ℝ) : HasDerivAt f
      (η (quiet j (t-r) (∑ k, gain (j k) (flagged j r F (insert k s))))) r :=
    η.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (first_gain_deriv j F s t r)
  have hm : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(hd r).deriv, map_sum, map_sum]
    exact sum_nonneg (fun k _ => h r (interior_subset hr) k)
  simpa only [f, sub_zero, sub_self, quiet_zero, flagged_zero] using
    hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

end Summation

section Transfer
variable {W I : Type} [Fintype W] [Fintype I]

def buffered (F : Flags I W) (b : ℝ) : Flags I W := F + b • (fun _ => eye W)

theorem flagged_buffer (j : I → Jump W) (F : Flags I W) (b : ℝ) (s : Finset I)
    {r : ℝ} (hr : 0 ≤ r) (η : Output W) :
    η (flagged j r (buffered F b) s) = η (flagged j r F s) + b * η (eye W) := by
  rw [buffered, map_add, map_smul, flagged_unit j hr]
  change η (flagged j r F s + b • eye W) = _
  rw [map_add, map_smul, smul_eq_mul]

/-- Positivity on final words at one fixed time and one fixed input suffices.
Adding a scalar multiple of the unit gives an initial lower bound. Splitting
off the first gain improves the error by a uniform geometric factor. -/
theorem transfer (j : I → Jump W) (ρ : Density W) {T₀ : ℝ} (hT : 0 ≤ T₀)
    (F : Flags I W) {b : ℝ} (hb : 0 ≤ b) (lower : ∀ s, Pos (F s + b • eye W))
    (terminal : ∀ s η, Word j ρ T₀ s η → 0 ≤ η (F s)) :
    0 ≤ ρ.read (flagged j T₀ F ∅) := by
  let c := Real.exp (-(T₀ * (2 * ‖halfLoss j‖)))
  have hc : 0 < c := Real.exp_pos _
  have hq : 0 ≤ 1 - c :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have iteration (n : ℕ) :
      ∀ {u s η}, Word j ρ u s η → ∀ {t}, 0 ≤ t → u+t = T₀ →
        0 ≤ η (flagged j t F s) + (b * (1-c)^n) * η (eye W) := by
    induction n with
    | zero =>
      intro u s η path t ht _
      rw [pow_zero, mul_one, ← flagged_buffer j F b s ht η]
      exact path.positive _ (flagged_pos j ht (F := buffered F b) lower s)
    | succ n ih =>
      intro u s η path t ht htotal
      let a := b * (1-c)^n
      have ha : 0 ≤ a := mul_nonneg hb (pow_nonneg hq _)
      have hm : η (quiet j t (buffered F a s)) ≤ η (flagged j t (buffered F a) s) := by
        apply first_gain_mono j _ _ _ ht
        intro r hr k
        have ext := (path.wait (sub_nonneg.mpr hr.2)).hit k
        have hx := ih ext hr.1 (by linarith)
        rw [← flagged_buffer j F a _ hr.1] at hx
        exact hx
      rw [flagged_buffer j F a s ht η] at hm
      change η (quiet j t (F s + a • eye W)) ≤ _ at hm
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul] at hm
      have he : 0 ≤ η (quiet j t (F s)) := by
        have hw := path.wait ht
        rw [htotal] at hw
        exact terminal _ _ hw
      have hlo := path.positive _ (quiet_lower j ht (by linarith [path.nonneg] : t ≤ T₀))
      change 0 ≤ η (quiet j t (eye W) - c • eye W) at hlo
      rw [map_sub, map_smul, smul_eq_mul] at hlo
      rw [pow_succ, ← mul_assoc b]
      change 0 ≤ η (flagged j t F s) + a * (1-c) * η (eye W)
      linarith only [hm, he, mul_nonneg ha hlo]
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq (by linarith : 1-c < 1)
  have hz : Tendsto (fun n : ℕ => ρ.read (flagged j T₀ F ∅) + (b * (1-c)^n) * ρ.read (eye W))
      atTop (𝓝 (ρ.read (flagged j T₀ F ∅))) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((lim.const_mul b).mul_const (ρ.read (eye W))).const_add (ρ.read (flagged j T₀ F ∅))
  exact ge_of_tendsto hz (Eventually.of_forall fun n =>
    iteration n Word.start hT (zero_add _))

end Transfer

section Dual
variable {W I : Type} [Fintype W] [Fintype I]

theorem order_test (η : Output W) (hp : ∀ O, Pos O → 0 ≤ η O) {M X : Mat W}
    (hplus : Pos (M + X)) (hminus : Pos (M - X)) : |η X| ≤ η M := by
  have h₁ := hp _ hplus
  have h₂ := hp _ hminus
  rw [map_add] at h₁
  rw [map_sub] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem transfer_abs (j : I → Jump W) (ρ : Density W) {t : ℝ} (ht : 0 ≤ t)
    (M : Flags I W) (hm : ∀ s, Pos (M s)) (X : Mat W) (hx : Bound X 2)
    (h : ∀ s η, Word j ρ t s η → |η X| ≤ η (M s)) :
    |ρ.read (evolve (gen j univ) t X)| ≤ ρ.read (flagged j t M ∅) := by
  obtain ⟨hp, hn⟩ := bound_iff.mp hx
  have h₁ := transfer j ρ ht (M + fun _ => X) (b := 2) (by norm_num)
    (by
      intro s
      change Pos (M s + X + (2:ℝ) • eye W)
      rw [add_assoc, add_comm X]
      exact (hm s).plus hp)
    (by
      intro s η hw
      change 0 ≤ η (M s + X)
      rw [map_add]
      linarith only [(abs_le.mp (h s η hw)).1])
  have h₂ := transfer j ρ ht (M - fun _ => X) (b := 2) (by norm_num)
    (by
      intro s
      change Pos (M s - X + (2:ℝ) • eye W)
      rw [sub_add_eq_add_sub, add_sub_assoc]
      exact (hm s).plus hn)
    (by
      intro s η hw
      change 0 ≤ η (M s - X)
      rw [map_sub]
      exact sub_nonneg.mpr (abs_le.mp (h s η hw)).2)
  rw [map_add, Pi.add_apply, flag_all, map_add] at h₁
  rw [map_sub, Pi.sub_apply, flag_all, map_sub] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Dual

/-! ## The two quantities in v6 (8) and (9)

The finite set s records used marks, whereas unseen s consists of omitted
XY sites. Only the active marks can have nonzero gain at κ = 0.
-/

section BathWords
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}

def unseen (s : Finset (Mark A B)) : Finset A := univ.filter fun i => Sum.inl i ∉ s

def diagonal (d : A → State B → ℝ) (i : A) : Mat (Config A B) :=
  charge Prod.snd (d i)

def missing (d : A → State B → ℝ) : Flags (Mark A B) (Config A B) :=
  ∑ i : A, mask (fun s => Sum.inl i ∉ s) (diagonal d i)

omit [Fintype B] in
theorem missing_eq (d : A → State B → ℝ) (s : Finset (Mark A B)) :
    missing d s = ∑ i ∈ unseen s, diagonal d i := by
  simp only [missing, Finset.sum_apply, mask, unseen, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : Sum.inl i ∈ s <;> simp [h]

theorem missing_pos (d : A → State B → ℝ) (s : Finset (Mark A B)) : Pos (missing d s) := by
  rw [missing_eq]
  exact Pos.total (fun _ _ => eye_positive.sandwiched _)

omit [DecidableEq A] in
theorem diagonal_entry (d : A → State B → ℝ) (hd : ∀ i τ, 0 ≤ d i τ)
    (i : A) (x y : Config A B) : diagonal d i x y = d i x.2 • eye _ x y := by
  by_cases he : x = y
  · subst y
    simp only [diagonal, charge, sandwich, Real.mul_self_sqrt (hd i _)]
  · simp [diagonal, charge, sandwich, eye, he]

variable (p : Bath A B D)

theorem active_or_zero (hk : p.κ = 0) {t : ℝ} {s : Finset (Mark A B)}
    {ρ : Density (Config A B)} {η : Output (Config A B)}
    (hw : Word (jumps p) ρ t s η) : s ⊆ checkedSites A B ∨ η = 0 := by
  induction hw with
  | start => exact Or.inl (empty_subset _)
  | wait _ _ ih =>
    rcases ih with h | rfl
    · exact Or.inl h
    · exact Or.inr rfl
  | @hit r s η _ k ih =>
    rcases ih with h | rfl
    · cases k with
      | inl i =>
        left
        intro k hmem
        rcases mem_addMark.mp hmem with rfl | hh
        · exact mem_image_of_mem _ (mem_univ i)
        · exact h hh
      | inr k =>
        right
        have hz (O : Mat (Config A B)) : jumpMap (jumps p (.inr k)) O = 0 := by
          funext x y
          change gain (jumps p (.inr k)) O x y = 0
          cases k <;> simp [gain, jumps, jumpZ, hk]
        apply LinearMap.ext
        intro O
        change η (jumpMap (jumps p (.inr k)) O) = 0
        rw [hz, map_zero]
    · exact Or.inr rfl

/-- Equation (8) for a specified input and a specified final time.
No estimate is assumed for shorter or longer times, or for other inputs. -/
def WordBound (d : A → State B → ℝ) (ρ : Density (Config A B)) (t : ℝ) : Prop :=
  ∀ s η, Word (jumps p) ρ t s η → s ⊆ checkedSites A B →
    traceNorm (fun O => η O - η (survive p O)) ≤ ∑ i ∈ unseen s, η (diagonal d i)

/-- This is the norm of T_t acting on the input difference ρ - Πρ. -/
def coherence (ρ : Density (Config A B)) (t : ℝ) :=
  traceNorm (fun O => ρ.read (T p t O) - ρ.read (survive p (T p t O)))

theorem test_two {O : Mat (Config A B)} (ho : Bound O 1) : Bound (O - survive p O) 2 :=
  (ho.minus (ho.pinched (sector p))).mono (by norm_num)

theorem word_test (hk : p.κ = 0) {d : A → State B → ℝ}
    {ρ : Density (Config A B)} {t : ℝ} (h₈ : WordBound p d ρ t)
    {O : Mat (Config A B)} (ho : Bound O 1) (s : Finset (Mark A B))
    (η : Output (Config A B)) (hw : Word (jumps p) ρ t s η) :
    |η (O - survive p O)| ≤ η (missing d s) := by
  rcases active_or_zero p hk hw with hs | rfl
  · rw [map_sub, missing_eq, map_sum]
    refine le_trans (test_le_trace (fun X => η X - η (survive p X))
      (b := η ((2:ℝ) • eye _)) ?_ O ho) (h₈ s η hw hs)
    intro X hx
    rw [← map_sub]
    obtain ⟨hp, hn⟩ := bound_iff.mp (test_two p hx)
    exact order_test η hw.positive hp hn
  · simp

end BathWords

section Comparison
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def sectorMap : Op (Config A B) := LinearMap.toContinuousLinearMap {
  toFun := survive p
  map_add' := by
    intro O P
    funext x y
    by_cases h : sector p x = sector p y <;> simp [survive, pinch, blocks, h]
  map_smul' := by
    intro c O
    funext x y
    change survive p (c • O) x y = c • survive p O x y
    by_cases h : sector p x = sector p y <;> simp [survive, pinch, blocks, h] }

theorem sector_commutes (O : Mat (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    T p t (survive p O) = survive p (T p t O) := by
  refine intertwine (generator p) (generator p) (sectorMap p) ?_ O ht
  intro X
  change gen (jumps p) univ (survive p X) = survive p (gen (jumps p) univ X)
  funext x y
  by_cases h : sector p x = sector p y <;>
    simp [gen_entry, gain, survive, pinch, blocks, moves_sector, h]

/-- The marked expectation is exactly the sum of the expectations for
single omitted gains. The loss in gen is taken over the full index type. -/
theorem missing_identity (d : A → State B → ℝ) (ρ : Density (Config A B)) (t : ℝ) :
    ρ.read (flagged (jumps p) t (missing d) ∅) =
      ∑ i : A, ρ.read (evolve (gen (jumps p) (exceptGain (Sum.inl i))) t (diagonal d i)) := by
  rw [missing, map_sum, Finset.sum_apply, map_sum]
  exact sum_congr rfl fun i _ => congrArg ρ.read
    (flag_miss (jumps p) (.inl i) (diagonal d i) t)

/-- B10 applied before taking any uniform upper bound over boundary spins. -/
theorem missing_decay (d : A → State B → ℝ) (ρ : Density (Config A B))
    {t : ℝ} (ht : 0 ≤ t) :
    ρ.read (flagged (jumps p) t (missing d) ∅) ≤
      Real.exp (-(1/D)*t) * ρ.read (∑ i, diagonal d i) := by
  rw [missing_identity, map_sum, mul_sum]
  apply sum_le_sum
  intro i _
  exact weighted_killed (jumps p) (.inl i) (fun x => √(d i x.2))
    (fun k x => by rw [moves_boundary]) ρ (fun x => p.floor i x) ht

theorem coherence_le (ρ : Density (Config A B)) {t b : ℝ} (ht : 0 ≤ t)
    (h : ∀ O, Bound O 1 → |ρ.read (T p t (O - survive p O))| ≤ b) :
    coherence p ρ t ≤ b := by
  apply trace_le
  intro O ho
  simpa only [map_sub, sector_commutes p O ht] using h O ho

theorem word_to_marked (hk : p.κ = 0) {d : A → State B → ℝ}
    {ρ : Density (Config A B)} {t : ℝ} (ht : 0 ≤ t) (h₈ : WordBound p d ρ t) :
    coherence p ρ t ≤ ρ.read (flagged (jumps p) t (missing d) ∅) := by
  apply coherence_le p ρ ht
  intro O ho
  exact transfer_abs (jumps p) ρ ht (missing d) (missing_pos d) (O - survive p O)
    (test_two p ho) (word_test p hk h₈ ho)

/-- v6, (8) implies (9). The same input is used on both sides.
The square-root representation of the charges even permits zero weights. -/
theorem eq8_to_eq9 (hk : p.κ = 0) (d : A → State B → ℝ) (ρ : Density (Config A B))
    {t : ℝ} (ht : 0 ≤ t) (h₈ : WordBound p d ρ t) :
    coherence p ρ t ≤ Real.exp (-(1/D)*t) * ρ.read (∑ i, diagonal d i) :=
  (word_to_marked p hk ht h₈).trans (missing_decay p d ρ ht)

end Comparison

/-! ## Local certificates for later geometric arguments

The relation R is only a necessary condition on surviving matrix units.
It need not characterize their support exactly. Zero-rate transitions
impose no condition. In particular the unused Z marks are harmless.
-/

section Support
variable {W I : Type} [Fintype W] [Fintype I]
variable {j : I → Jump W} {R : Finset I → W → W → Prop}

structure Reach (j : I → Jump W) (R : Finset I → W → W → Prop) : Prop where
  start : ∀ x y, R ∅ x y
  step : ∀ i s x y, R s x y → (j i).label x = (j i).label y →
    (j i).rate x ≠ 0 → R (addMark i s) ((j i).move x) ((j i).move y)

omit [Fintype W] [Fintype I] in
theorem Reach.gain_zero (hr : Reach j R) {i : I} {s : Finset I} {O : Mat W}
    (ho : ∀ x y, R (addMark i s) x y → O x y = 0) (x y : W) (hxy : R s x y) :
    gain (j i) O x y = 0 := by
  unfold gain
  split
  · next he =>
      by_cases hz : (j i).rate x = 0
      · rw [hz, zero_smul]
      · rw [ho _ _ (hr.step _ _ _ _ hxy he hz), smul_zero]
  · rfl

theorem Word.vanish {ρ : Density W} {t : ℝ} {s : Finset I} {η : Output W}
    (hw : Word j ρ t s η) (hr : Reach j R) :
    ∀ O : Mat W, (∀ x y, R s x y → O x y = 0) → η O = 0 := by
  induction hw with
  | start =>
    intro O h
    rw [show O = 0 by funext x y; exact h x y (hr.start x y), map_zero]
  | wait _ _ ih =>
    intro O h
    apply ih
    intro x y hxy
    change quiet _ _ O x y = 0
    rw [quiet_entry, h x y hxy, smul_zero]
  | hit _ k ih =>
    intro O h
    exact ih (gain (j k) O) (hr.gain_zero (i := k) h)

theorem Word.replace {ρ : Density W} {t : ℝ} {s : Finset I} {η : Output W}
    (hw : Word j ρ t s η) (hr : Reach j R) {H X : Mat W}
    (h : ∀ x y, R s x y → H x y = X x y) : η H = η X := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hw.vanish hr _ (fun x y hxy => sub_eq_zero.mpr (h x y hxy))

/-- Generalized B07 hit_zero, with an arbitrary terminal family. -/
theorem flagged_vanish (hr : Reach j R) (F : Flags I W)
    (hF : ∀ s x y, R s x y → F s x y = 0) (t : ℝ) : flagged j t F ∅ = 0 := by
  have h (n : ℕ) : ∀ s x y, R s x y → ((t • marked j)^n) F s x y = 0 := by
    induction n with
    | zero => rw [pow_zero]; exact hF
    | succ n ih =>
      intro s x y hxy
      rw [pow_succ']
      change t • marked j (((t • marked j)^n) F) s x y = 0
      rw [marked_entry, ih _ _ _ hxy, smul_zero, sub_zero]
      suffices (∑ i, gain (j i) ((((t • marked j)^n) F) (insert i s)) x y) = 0 by
        rw [this, smul_zero]
      exact sum_eq_zero fun i _ => hr.gain_zero (i := i) (ih _) x y hxy
  funext x y
  have hv := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (series_flags (t • marked j) F) ∅) x) y
  apply tendsto_nhds_unique hv
  apply tendsto_const_nhds.congr
  intro z
  simp only [Finset.sum_apply, Pi.smul_apply, h _ ∅ x y (hr.start x y),
    smul_zero, sum_const_zero, Pi.zero_apply]

theorem flagged_replace (hr : Reach j R) (H : Flags I W) (X : Mat W)
    (h : ∀ s x y, R s x y → H s x y = X x y) (t : ℝ) :
    flagged j t H ∅ = evolve (gen j univ) t X := by
  have he := flagged_vanish hr (H - fun _ => X)
    (fun s x y hxy => sub_eq_zero.mpr (h s x y hxy)) t
  rw [map_sub, Pi.sub_apply, flag_all, sub_eq_zero] at he
  exact he

end Support

section LocalOrder
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)
variable {R : Finset (Mark A B) → Config A B → Config A B → Prop}

/-- The local task for B17 and later batches. One can choose the test H
separately for each visited set, depending on O but independently of ρ. -/
def LocalBound (d : A → State B → ℝ)
    (R : Finset (Mark A B) → Config A B → Config A B → Prop) : Prop :=
  ∀ O, Bound O 1 → ∀ s, ∃ H : Mat (Config A B),
    (∀ x y, R s x y → H x y = (O - survive p O) x y) ∧
    Pos (missing d s + H) ∧ Pos (missing d s - H)

theorem local_to_eq8 {d : A → State B → ℝ} (hr : Reach (jumps p) R)
    (hc : LocalBound p d R) (ρ : Density (Config A B)) (t : ℝ) :
    WordBound p d ρ t := by
  intro s η hw _
  apply trace_le
  intro O ho
  obtain ⟨H, he, hp, hn⟩ := hc O ho s
  have h := order_test η hw.positive hp hn
  rw [hw.replace hr he, map_sub, missing_eq, map_sum] at h
  exact h

/-- Independent direct route by B07 power series and positivity. -/
theorem local_to_marked {d : A → State B → ℝ} (hr : Reach (jumps p) R)
    (hc : LocalBound p d R) (ρ : Density (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    coherence p ρ t ≤ ρ.read (flagged (jumps p) t (missing d) ∅) := by
  apply coherence_le p ρ ht
  intro O ho
  choose H he hord using hc O ho
  have hp := flagged_pos (jumps p) ht (F := missing d + H) (fun s => (hord s).1) ∅
  have hn := flagged_pos (jumps p) ht (F := missing d - H) (fun s => (hord s).2) ∅
  have eq := flagged_replace hr H (O - survive p O) he t
  rw [map_add, Pi.add_apply, eq] at hp
  rw [map_sub, Pi.sub_apply, eq] at hn
  exact order_test ρ.read ρ.pos hp hn

theorem local_to_eq9 {d : A → State B → ℝ} (hr : Reach (jumps p) R)
    (hc : LocalBound p d R) (ρ : Density (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    coherence p ρ t ≤ Real.exp (-(1/D)*t) * ρ.read (∑ i, diagonal d i) :=
  (local_to_marked p hr hc ρ ht).trans (missing_decay p d ρ ht)

/-- On the surviving sector only the classical remainder is needed. -/
theorem state_remainder (ρ : Density (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    atState p t ρ ≤ coherence p ρ t + 2 * Davies.classical p t := by
  apply trace_le
  intro O ho
  have h₁ : |ρ.read (T p t O) - ρ.read (survive p (T p t O))| ≤ coherence p ρ t := by
    refine test_le_trace (fun X => ρ.read (T p t X) - ρ.read (survive p (T p t X)))
      (b := 2) ?_ O ho
    intro X hx
    rw [← map_sub]
    exact ρ.test (test_two p (full_bound (jumps p) ht hx))
  have h₂ := ρ.test (classical_remainder p O ho t)
  rw [← surviving_evolution p O ht, sector_commutes p O ht, map_sub] at h₂
  change |ρ.read (T p t O) - ρ.read (limitMap p O)| ≤ _
  exact (abs_sub_le _ (ρ.read (survive p (T p t O))) _).trans (add_le_add h₁ h₂)

theorem comparison_of_marked {d : A → State B → ℝ}
    (hd : ∀ i τ, 0 ≤ d i τ) {b t : ℝ} (ht : 0 ≤ t) (hb : ∀ τ, (∑ i, d i τ) ≤ b)
    (hm : ∀ ρ, coherence p ρ t ≤ ρ.read (flagged (jumps p) t (missing d) ∅)) :
    2 * Davies.classical p t ≤ distance p t ∧
    distance p t ≤ Real.exp (-(1/D)*t) * b + 2 * Davies.classical p t := by
  refine ⟨distance_lower p ht, csSup_le ⟨_, pureAt (⊤,⊤), rfl⟩ ?_⟩
  rintro _ ⟨ρ, rfl⟩
  apply (state_remainder p ρ ht).trans
  apply add_le_add_left
  apply (hm ρ).trans
  rw [missing_identity]
  exact bath_sum p d hd ρ ht hb

theorem comparison_of_words (hk : p.κ = 0) {d : A → State B → ℝ}
    (hd : ∀ i τ, 0 ≤ d i τ) {b t : ℝ} (ht : 0 ≤ t) (hb : ∀ τ, (∑ i, d i τ) ≤ b)
    (h₈ : ∀ ρ, WordBound p d ρ t) :
    2 * Davies.classical p t ≤ distance p t ∧
    distance p t ≤ Real.exp (-(1/D)*t) * b + 2 * Davies.classical p t :=
  comparison_of_marked p hd ht hb (fun ρ => word_to_marked p hk ht (h₈ ρ))

theorem comparison_of_local {d : A → State B → ℝ}
    (hd : ∀ i τ, 0 ≤ d i τ) {b t : ℝ} (ht : 0 ≤ t) (hb : ∀ τ, (∑ i, d i τ) ≤ b)
    (hr : Reach (jumps p) R) (hc : LocalBound p d R) :
    2 * Davies.classical p t ≤ distance p t ∧
    distance p t ≤ Real.exp (-(1/D)*t) * b + 2 * Davies.classical p t :=
  comparison_of_marked p hd ht hb (fun ρ => local_to_marked p hr hc ρ ht)

end LocalOrder

/-! ## Reusable easy cases and a constant-weight regression -/

section Regression
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}

theorem missing_dominates (d : A → State B → ℝ) (hd : ∀ i τ, 0 ≤ d i τ)
    (s : Finset (Mark A B)) {b : ℝ} (hb : ∀ τ, b ≤ ∑ i ∈ unseen s, d i τ) :
    Pos (missing d s - b • eye (Config A B)) := by
  let u := fun x : Config A B => √((∑ i ∈ unseen s, d i x.2) - b)
  have h : missing d s - b • eye (Config A B) = sandwich u (eye _) := by
    funext x y
    rw [missing_eq]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, diagonal_entry d hd]
    by_cases he : x = y
    · subst y
      simp only [sandwich, u, Real.mul_self_sqrt (sub_nonneg.mpr (hb _)), sub_smul, sum_smul]
    · simp [sandwich, eye, he]
  rw [h]
  exact eye_positive.sandwiched _

variable (p : Bath A B D)

theorem enough_weight (d : A → State B → ℝ) (hd : ∀ i τ, 0 ≤ d i τ)
    (s : Finset (Mark A B)) (hs : ∀ τ, 2 ≤ ∑ i ∈ unseen s, d i τ)
    {O : Mat (Config A B)} (ho : Bound O 1) :
    Pos (missing d s + (O - survive p O)) ∧ Pos (missing d s - (O - survive p O)) := by
  have hm := missing_dominates d hd s hs
  obtain ⟨hp, hn⟩ := bound_iff.mp (test_two p ho)
  constructor
  · simpa only [← add_assoc, sub_add_cancel] using hm.plus hp
  · simpa only [← add_sub_assoc, sub_add_cancel] using hm.plus hn

omit [Fintype B] in
theorem agreement_reach : Reach (jumps p) (agrees p) where
  start := by simp [agrees]
  step := fun k s x y h e _ => agree_step p k s x y h e

/-- A visited XY site certifies spin agreement there. With one or more
omissions an overall charge of two suffices for this elementary test. -/
theorem constant_local (hk : p.κ = 0) :
    LocalBound p (fun _ _ => 2) (agrees p) := by
  intro O ho s
  by_cases hs : checkedSites A B ⊆ s
  · refine ⟨0, ?_, ?_, ?_⟩
    · intro x y h
      simp [survive, pinch, blocks, visited_agree p hk s x y hs h]
    · rw [add_zero]; exact missing_pos _ _
    · rw [sub_zero]; exact missing_pos _ _
  · refine ⟨O - survive p O, fun _ _ _ => rfl, enough_weight p _ (by intros; norm_num) s ?_ ho⟩
    intro τ
    obtain ⟨k, hk', hn⟩ := Finset.not_subset.mp hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk'
    have hi : i ∈ unseen s := mem_filter.mpr ⟨mem_univ _, hn⟩
    exact single_le_sum (f := fun _ => (2:ℝ)) (fun _ _ => by norm_num) hi

/-- Regression through (8) itself and the word-to-semigroup argument. -/
theorem constant_word_test (hk : p.κ = 0) (ρ : Density (Config A B))
    {t : ℝ} (ht : 0 ≤ t) :
    coherence p ρ t ≤ 2 * Fintype.card A * Real.exp (-(1/D)*t) := by
  let d : A → State B → ℝ := fun _ _ => 2
  have h₈ := local_to_eq8 p (agreement_reach p) (constant_local p hk) ρ t
  have h := eq8_to_eq9 p hk d ρ ht h₈
  have he (i : A) : diagonal d i = (2:ℝ) • eye (Config A B) := by
    funext x y
    exact diagonal_entry d (by intros; norm_num [d]) i x y
  rw [map_sum] at h
  simp only [he, map_smul, smul_eq_mul, ρ.unit, mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

end Regression

/-! ## Matrix formulation, including zero and non-normalized word outputs -/

section Matrices
open Matrix
open scoped Matrix
variable {W I : Type} [Fintype W] [Fintype I]

/-- A word output has a positive matrix representative. Add the initial
density before normalizing so that no division by a possibly zero trace
is needed. Removing that density gives the original functional back. -/
theorem Word.matrix {j : I → Jump W} {ρ : Density W} {t : ℝ} {s : Finset I}
    {η : Output W} (hw : Word j ρ t s η) :
    ∃ S : Matrix W W ℂ, S.PosSemidef ∧ ∀ O, pairing S O = η O := by
  let a := η (eye W) + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (hw.positive _ eye_positive) zero_lt_one
  let σ : Density W := {
    read := a⁻¹ • (η + ρ.read)
    pos := fun O ho => mul_nonneg (inv_nonneg.mpr ha.le) (add_nonneg (hw.positive O ho) (ρ.pos O ho))
    unit := by
      change a⁻¹ * (η (eye W) + ρ.read (eye W)) = 1
      rw [ρ.unit]
      exact inv_mul_cancel₀ ha.ne' }
  let S := a • matrixOf σ - matrixOf ρ
  have he (O : Mat W) : pairing S O = η O := by
    rw [show pairing S O = a * pairing (matrixOf σ) O - pairing (matrixOf ρ) O by
      simp only [S, pairing, sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        Complex.sub_re, Complex.smul_re, smul_eq_mul], reconstruct, reconstruct]
    change a * (a⁻¹ * (η O + ρ.read O)) - ρ.read O = _
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, add_sub_cancel_right]
  have hh : S.IsHermitian := ((matrix_hermitian σ).smul (show IsSelfAdjoint a from rfl)).sub
    (matrix_hermitian ρ)
  refine ⟨S, ?_, he⟩
  rw [hh.posSemidef_iff_eigenvalues_nonneg]
  intro i
  rw [hh.eigenvalues_eq i]
  let v := (hh.eigenvectorBasis i).ofLp
  change 0 ≤ (star v ⬝ᵥ (S *ᵥ v)).re
  rw [← rank_pair, he]
  exact hw.positive _ (rank_positive _)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

/-- Full trace norm (sum of absolute eigenvalues), and the diagonal trace
cost in the original configuration basis. -/
def MatrixWordBound (d : A → State B → ℝ) (ρ : Density (Config A B)) (t : ℝ) : Prop :=
  ∀ s η, Word (jumps p) ρ t s η → s ⊆ checkedSites A B →
    ∀ S : Matrix (Config A B) (Config A B) ℂ, ∀ hS : S.PosSemidef,
      (∀ O, pairing S O = η O) →
      (∑ k, |(discard_hermitian (sector p) hS).eigenvalues k|) ≤
      ∑ i ∈ unseen s, ∑ x : Config A B, d i x.2 * (S x x).re

theorem matrix_word_iff {d : A → State B → ℝ} (hd : ∀ i τ, 0 ≤ d i τ)
    (ρ : Density (Config A B)) (t : ℝ) :
    MatrixWordBound p d ρ t ↔ WordBound p d ρ t := by
  have eq (s : Finset (Mark A B)) (η : Output (Config A B))
      (S : Matrix (Config A B) (Config A B) ℂ) (hS : S.PosSemidef)
      (he : ∀ O, pairing S O = η O) :
      ((∑ k, |(discard_hermitian (sector p) hS).eigenvalues k|) ≤
        ∑ i ∈ unseen s, ∑ x : Config A B, d i x.2 * (S x x).re) ↔
      traceNorm (fun O => η O - η (survive p O)) ≤ ∑ i ∈ unseen s, η (diagonal d i) := by
    have hnorm : (fun O => η O - η (survive p O)) =
        pairing (WeightedPinching.discard (sector p) S) := by
      funext O
      rw [discard_pair, he, map_sub]
      rfl
    have hsum (i : A) : η (diagonal d i) = ∑ x : Config A B, d i x.2 * (S x x).re := by
      rw [← he]
      exact charge_pair Prod.snd (d i) (hd i) S
    rw [hnorm, trace_spectrum _ (discard_hermitian (sector p) hS)]
    simp only [hsum]
  constructor
  · intro h s η hw hs
    obtain ⟨S, hS, he⟩ := hw.matrix
    exact (eq s η S hS he).mp (h s η hw hs S hS he)
  · intro h s η hw hs S hS he
    exact (eq s η S hS he).mpr (h s η hw hs)

end Matrices

section Spectrum
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def pinchedInput (ρ : Density (Config A B)) : Density (Config A B) where
  read := ρ.read.comp (sectorMap p).toLinearMap
  pos := fun _ ho => ρ.pos _ (ho.pinched (sector p))
  unit := by
    change ρ.read (survive p (eye _)) = 1
    have h : survive p (eye _) = eye _ := by
      funext x y
      by_cases he : x = y
      · subst y; simp [survive, pinch, blocks]
      · simp [survive, pinch, blocks, eye, he]
    rw [h, ρ.unit]

def pinchedMatrix (R : DensityMatrix (Config A B)) : DensityMatrix (Config A B) :=
  asMatrix (pinchedInput p (functional R))

theorem pinched_entry (R : DensityMatrix (Config A B)) (x y : Config A B) :
    (pinchedMatrix p R).val x y = if sector p x = sector p y then R.val x y else 0 := by
  have he (z : ℂ) : survive p (unitEntry y x z) =
      if sector p x = sector p y then unitEntry y x z else 0 := by
    funext i k
    by_cases hi : y = i
    · subst i
      by_cases hk : x = k
      · subst k
        by_cases h : sector p x = sector p y
        · simp only [survive, pinch, blocks, ite_eq_left h.symm, ite_eq_left h]
        · simp [survive, pinch, blocks, h, Ne.symm h]
      · by_cases h : sector p x = sector p y <;> simp [survive, pinch, blocks, unitEntry, hk, h]
    · by_cases h : sector p x = sector p y <;> simp [survive, pinch, blocks, unitEntry, hi, h]
  change (⟨(functional R).read (survive p (unitEntry y x 1)),
    -(functional R).read (survive p (unitEntry y x Complex.I))⟩ : ℂ) = _
  rw [he, he]
  split
  · exact congrArg (fun S : DensityMatrix (Config A B) => S.val x y) (matrix_functional R)
  · simp; rfl

theorem spectral_coherence (R : DensityMatrix (Config A B)) {t : ℝ} (ht : 0 ≤ t) :
    coherence p (functional R) t =
      spectralDistance (Tmatrix p t ht R) (Tmatrix p t ht (pinchedMatrix p R)) := by
  unfold Tmatrix pinchedMatrix
  rw [functional_matrix]
  exact difference_norm (atTime p t ht (functional R))
    (atTime p t ht (pinchedInput p (functional R)))

/-- Matrix form of (8) ⇒ (9). The initial trace uses the same matrix R
for all i, without a supremum over its diagonal or a factor of 1/2. -/
theorem matrix_eq8_to_eq9 (hk : p.κ = 0) (d : A → State B → ℝ)
    (hd : ∀ i τ, 0 ≤ d i τ) (R : DensityMatrix (Config A B)) {t : ℝ} (ht : 0 ≤ t)
    (h₈ : MatrixWordBound p d (functional R) t) :
    spectralDistance (Tmatrix p t ht R) (Tmatrix p t ht (pinchedMatrix p R)) ≤
      Real.exp (-(1/D)*t) * ∑ i, ∑ x : Config A B, d i x.2 * (R.val x x).re := by
  have h := eq8_to_eq9 p hk d (functional R) ht ((matrix_word_iff p hd _ _).mp h₈)
  rw [spectral_coherence p R ht, map_sum] at h
  have he (i : A) : (functional R).read (diagonal d i) =
      ∑ x : Config A B, d i x.2 * (R.val x x).re :=
    charge_pair Prod.snd (d i) (hd i) R.val
  simpa only [he] using h

end Spectrum

/-! ## Specialization to the graph balls of v6 -/

section Balls
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

/-- The state-dependent inequality in the normalization of v6, on every
ball. No lower bound on the radius or on the number of active sites. -/
theorem ball_eq8_to_eq9 (d : Site o r → State (Boundary o r) → ℝ)
    (hd : ∀ i τ, 1 ≤ d i τ) {t : ℝ} (ht : 0 ≤ t) :
    let p := ballBath m hL o r 0 le_rfl
    letI : DecidableEq (Boundary o r) := fun _ _ => Classical.propDecidable _
    ∀ R : DensityMatrix (Config (Site o r) (Boundary o r)), MatrixWordBound p d (functional R) t →
      spectralDistance (Tmatrix p t ht R) (Tmatrix p t ht (pinchedMatrix p R)) ≤
      Real.exp (-(1/(1+Real.exp (2*m.β*(4*m.J+|m.h|))))*t) *
        ∑ i, ∑ x : Config (Site o r) (Boundary o r), d i x.2 * (R.val x x).re := by
  intro p R h
  exact matrix_eq8_to_eq9 p rfl d (fun i τ => zero_le_one.trans (hd i τ)) R ht h

theorem weighted_ball_comparison {d : Site o r → State (Boundary o r) → ℝ}
    (hd : ∀ i τ, 0 ≤ d i τ) {b t : ℝ} (ht : 0 ≤ t) (hb : ∀ τ, (∑ i, d i τ) ≤ b)
    {R : Finset (Mark (Site o r) (Boundary o r)) →
      Config (Site o r) (Boundary o r) → Config (Site o r) (Boundary o r) → Prop}
    (hr : Reach (jumps (ballBath m hL o r 0 le_rfl)) R)
    (hc : LocalBound (ballBath m hL o r 0 le_rfl) d R) :
    let p := ballBath m hL o r 0 le_rfl
    let δ := 2 * classicalMax m hL o r t
    δ ≤ spectralSup p t ht ∧ spectralSup p t ht ≤ b * Real.exp (-(1/cost m)*t) + δ := by
  have h := comparison_of_local (ballBath m hL o r 0 le_rfl) hd ht hb hr hc
  rw [max_classical, matrix_supremum _ ht, mul_comm _ b] at h
  exact h

/-- Regression through the direct marked proof, in the identical form
of B07 comparison_two and without invoking that theorem. -/
theorem ball_constant_two {t : ℝ} (ht : 0 ≤ t) :
    let p := ballBath m hL o r 0 le_rfl
    let δ := 2 * classicalMax m hL o r t
    δ ≤ spectralSup p t ht ∧ spectralSup p t ht ≤
      2 * Fintype.card (Site o r) * Real.exp (-(1/(1+Real.exp (2*m.β*(4*m.J+|m.h|))))*t) + δ := by
  let p := ballBath m hL o r 0 le_rfl
  exact weighted_ball_comparison m hL o r (d := fun _ _ => 2) (by intros; norm_num)
    (b := 2 * Fintype.card (Site o r)) ht (by intro τ; simp [mul_comm])
    (agreement_reach p) (constant_local p rfl)

end Balls

end
end IsingGraphBalls.WeightedHistory
