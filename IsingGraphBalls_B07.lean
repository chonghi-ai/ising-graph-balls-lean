import IsingGraphBalls_B06
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-!
# Ising graph balls. Batch 07, semantic audit and an independent comparison

Lean 4.37.1, mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
Import the original six files without modification.

* `geometry_v4`, `statics_v4`, `clock_v4`, `fast_v4`, `slow_v4` check the
  classical statements, including time normalization and both thresholds.
* `full_energy`, `tensor_XY`, `modes`, `pauli_support` and `support_Z` identify
  the actual restriction by tensor support, including β = 0.
* `trace_duality` checks the complex trace pairing. `xi_entries` and
  `memory_v4` identify the surviving boundary partial trace.
* `comparison_two` gives coefficient 2 on the active sites for κ = 0.
  This is a separate proof. It does not use the two-pass pinching estimate.
  The auxiliary variable is a SET of gains used, not a sequence of jumps.
  `flagged_pos` gives its positivity. `no_hit` estimates a single missed gain.
  `hit_zero` treats the event that every required gain was used.
* `recover_four_and_thirteen` and `uniform_four` spell out consequences.
* `large_radius` rules out any fixed lower radius cutoff in the slow regime.
* The final commands check transitive dependencies and all imported local proof axioms.
-/

set_option autoImplicit false
namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## A marked evolution recording the set of gains already used -/
variable {W I : Type} [Fintype W] [Fintype I]

abbrev Flags (I W : Type) := Finset I → Mat W
abbrev FlagOp (I W : Type) [Fintype I] [Fintype W] := Flags I W →L[ℝ] Flags I W

def marked (j : I → Jump W) : FlagOp I W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F s x y =>
      (∑ i, gain (j i) (F (insert i s)) x y) - (halfLoss j x + halfLoss j y) • F s x y
    map_add' := by
      intro F H
      funext s x y
      simp only [Pi.add_apply,smul_add]
      rw [← add_sub_add_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold gain; split <;> simp only [Pi.add_apply,smul_add,add_zero]
    map_smul' := by
      intro c F
      funext s x y
      change (∑ i, gain (j i) (c • F (insert i s)) x y) - _ =
        c • ((∑ i, gain (j i) (F (insert i s)) x y) - _)
      rw [smul_sub,smul_sum]
      congr 1
      · apply sum_congr rfl
        intro i _
        unfold gain
        split
        · simp only [Pi.smul_apply]; exact smul_comm _ _ _
        · simp only [smul_zero]
      · simp only [Pi.smul_apply]; exact smul_comm _ _ _ }

theorem marked_entry (j : I → Jump W) (F : Flags I W) (s : Finset I) (x y : W) :
    marked j F s x y = (∑ i, gain (j i) (F (insert i s)) x y) -
    (halfLoss j x + halfLoss j y) • F s x y := rfl

def corrOp (j : I → Jump W) : FlagOp I W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F s => sandOp (halfLoss j) (F s)
    map_add' := by intro F H; funext s; simp
    map_smul' := by intro c F; funext s; simp }

def flagged (j : I → Jump W) (t : ℝ) : FlagOp I W := NormedSpace.exp (t • marked j)

theorem series_flags (G : FlagOp I W) (F : Flags I W) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ • ((G^n) F)) (NormedSpace.exp G F) := by
  let f := ContinuousLinearMap.apply ℝ (Flags I W) F
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) G).map f f.continuous

theorem flag_pos_exp (G : FlagOp I W) (hg : ∀ F, (∀ s, Pos (F s)) → ∀ s, Pos (G F s))
    {t : ℝ} (ht : 0 ≤ t) {F : Flags I W} (hF : ∀ s, Pos (F s)) (s : Finset I) :
    Pos (NormedSpace.exp (t • G) F s) := by
  have hp (n : ℕ) : ∀ u, Pos (((t • G)^n) F u) := by
    induction n with
    | zero => rw [pow_zero]; exact hF
    | succ n ih =>
      rw [pow_succ']
      exact fun u => (hg _ ih u).scale ht
  have c := tendsto_pi_nhds.mp (series_flags (t • G) F) s
  apply pos_closed.mem_of_tendsto c
  refine Eventually.of_forall fun r => ?_
  simp only [Finset.sum_apply]
  exact Pos.total fun n _ => (hp n s).scale (by positivity)

theorem marked_step (j : I → Jump W) (ε : ℝ) (hε : 0 < ε) (F : Flags I W)
    (hf : ∀ s, Pos (F s)) (s : Finset I) :
    Pos ((ε⁻¹ • (1:FlagOp I W) + (marked j + ε • corrOp j)) F s) := by
  have hg : Pos (∑ i, gain (j i) (F (insert i s))) :=
    Pos.total fun i _ => gain_positive _ (hf _)
  have hp := (((hf s).sandwiched (fun x => 1-ε*halfLoss j x)).plus
    (hg.scale hε.le)).scale (inv_nonneg.mpr hε.le)
  convert hp using 1
  funext x y
  change ε⁻¹ • F s x y + (marked j F s x y + ε • ((halfLoss j x*halfLoss j y) • F s x y)) =
    ε⁻¹ • (((1-ε*halfLoss j x)*(1-ε*halfLoss j y)) • F s x y +
      ε • (∑ i, gain (j i) (F (insert i s))) x y)
  rw [marked_entry]
  simp only [Finset.sum_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
  have hn : (ε:ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  field_simp
  ring

theorem flagged_pos (j : I → Jump W) {t : ℝ} (ht : 0 ≤ t) {F : Flags I W}
    (hf : ∀ s, Pos (F s)) (s : Finset I) : Pos (flagged j t F s) := by
  have he (ε : ℝ) (hε : 0 < ε) :
      Pos (NormedSpace.exp (t • (marked j + ε • corrOp j)) F s) := by
    have h := flag_pos_exp _ (marked_step j ε hε) ht hf s
    rw [exp_shift_time] at h
    have hh := h.scale (inv_nonneg.mpr (exp_pos (t*ε⁻¹)).le)
    change Pos ((exp (t*ε⁻¹))⁻¹ • (exp (t*ε⁻¹) •
      (NormedSpace.exp (t • (marked j + ε • corrOp j)) F s))) at hh
    rwa [inv_smul_smul₀ (exp_pos _).ne'] at hh
  have hc : Continuous (fun ε : ℝ => NormedSpace.exp (t • (marked j + ε • corrOp j)) F s) :=
    continuous_apply s |>.comp ((exp_perturb (marked j) (corrOp j) t).clm_apply continuous_const)
  have hl := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hm : Pos (NormedSpace.exp (t • (marked j + (0:ℝ) • corrOp j)) F s) :=
    pos_closed.mem_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with ε hε using he ε hε)
  have hz : (0:ℝ) • corrOp j = 0 := by
    ext F u x y
    change (0:ℝ) • corrOp j F u x y = 0
    simp
  rwa [hz,add_zero] at hm

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## Constant tests, avoidance of one jump and a union bound -/
variable {W I : Type} [Fintype W] [Fintype I] (j : I → Jump W)

def mask (P : Finset I → Prop) (O : Mat W) : Flags I W :=
  fun s => if P s then O else 0

def embed (P : Finset I → Prop) : Mat W →L[ℝ] Flags I W :=
  LinearMap.toContinuousLinearMap {
    toFun := mask P
    map_add' := by intro O H; funext s; by_cases e : P s <;> simp [mask,e]
    map_smul' := by intro c O; funext s; by_cases e : P s <;> simp [mask,e] }

theorem flagged_mask (P : Finset I → Prop) (b : Finset I)
    (hp : ∀ i s, P (insert i s) ↔ P s ∧ i ∈ b) (O : Mat W) (t : ℝ) :
    flagged j t (mask P O) = mask P (evolve (gen j b) t O) := by
  let f : Mat W →L[ℝ] Flags I W := embed P
  have hf (H : Mat W) : marked j (f H) = f (gen j b H) := by
    change marked j (mask P H) = mask P (gen j b H)
    funext s x y
    rw [marked_entry]
    by_cases h : P s
    · simp only [mask,hp,h,true_and,ite_true,gen_entry]
      congr 1
      calc
        _ = ∑ i, if i ∈ b then gain (j i) H x y else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ b <;> simp [hi,gain]
        _ = _ := by rw [← sum_filter,show univ.filter (fun i => i ∈ b) = b by ext; simp]
    · simp [mask,hp,h,gain]
  have hi (n : ℕ) : ((t • marked j)^n) (f O) = f (((t • gen j b)^n) O) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' (t • gen j b)]
      change t • marked j (((t • marked j)^n) (f O)) =
        f (t • gen j b (((t • gen j b)^n) O))
      rw [ih,hf,map_smul]
  have hs := (power_series (t • gen j b) O).map f f.continuous
  apply (series_flags (t • marked j) (f O)).unique
  exact hs.congr_fun fun n => by simp only [Function.comp_apply,map_smul,hi]

theorem flag_all (O : Mat W) (t : ℝ) :
    flagged j t (fun _ => O) ∅ = evolve (gen j univ) t O := by
  have h := flagged_mask j (fun _ => True) univ (by simp) O t
  rw [show mask (fun _ : Finset I => True) O = fun _ => O by funext; simp [mask]] at h
  simpa only [mask,ite_true] using congrFun h ∅

theorem flag_miss (i : I) (O : Mat W) (t : ℝ) :
    flagged j t (mask (fun s => i ∉ s) O) ∅ = evolve (gen j (univ.erase i)) t O := by
  have h := flagged_mask j (fun s => i ∉ s) (univ.erase i)
    (fun k s => by simp [and_comm,ne_comm]) O t
  simpa [mask] using congrFun h ∅

/-- Survival for a single missing gain, by a scalar differential inequality.
This uses positivity of the marked evolution, without the sector estimates. -/
theorem no_hit (i : I) {a t : ℝ} (ha : ∀ x, a ≤ (j i).rate x)
    (ht : 0 ≤ t) (v : W → ℂ) :
    Davies.form (evolve (gen j (univ.erase i)) t (eye W)) v ≤ exp (-a*t)*Davies.mass v := by
  let G := gen j (univ.erase i)
  let r := fun u => Davies.form (evolve G u (eye W)) v
  let d := fun u => Davies.form (evolve G u (G (eye W))) v
  have hp : Pos (0 - (a • eye W + G (eye W))) := by
    have eq : 0 - (a • eye W + G (eye W)) =
        sandwich (fun x => √((j i).rate x-a)) (eye W) := by
      funext x y
      simp only [G,Pi.sub_apply,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,gen_eye,
        sum_erase_eq_sub (mem_univ i)]
      by_cases h : x = y
      · subst y
        simp only [sandwich,eye,ite_true,Real.mul_self_sqrt (sub_nonneg.mpr (ha x)),
          Complex.real_smul,Complex.ofReal_sub,mul_one]
        ring
      · simp [h,eye,sandwich]
    rw [eq]
    exact Pos.sandwiched (fun w => by rw [form_eye]; exact mass_nn w) _
  have decay (u : ℝ) (hu : 0 ≤ u) : a * r u + d u ≤ 0 := by
    have hm (s : Finset I) : Pos (mask (fun b => i ∉ b) (0 - (a • eye W + G (eye W))) s) := by
      unfold mask
      split
      · exact hp
      · intro w; simp
    have hv := flagged_pos j hu hm ∅ v
    rw [flag_miss,map_sub,map_zero,map_add,map_smul,form_sub,form_zero,form_add,form_smul] at hv
    exact sub_nonneg.mp hv
  have der (u : ℝ) : HasDerivAt (fun s => exp (a*s)*r s)
      (exp (a*u)*a*r u + exp (a*u)*d u) u := by
    have h : HasDerivAt r (d u) u :=
      (readForm v).hasFDerivAt.comp_hasDerivAt u (evolve_deriv G (eye W) u)
    exact ((hasDerivAt_id' u).const_mul a |>.exp |>.mul h).congr_deriv (by ring)
  have mono : AntitoneOn (fun u => exp (a*u)*r u) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u =>
      exp (a*u)*a*r u + exp (a*u)*d u) (convex_Ici _)
      (fun s _ => (der s).continuousAt.continuousWithinAt)
      (fun s _ => (der s).hasDerivWithinAt)
    intro s hs
    rw [mul_assoc,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (decay s (interior_subset hs))
  have hm := mono (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht
  simp only [r,mul_zero,exp_zero,one_mul,evolve_zero,form_eye] at hm
  rw [neg_mul,Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm]
  exact hm

def missed (K : Finset I) (s : Finset I) : Prop := ¬K ⊆ s
def majorant (K : Finset I) : Flags I W := ∑ i ∈ K, mask (fun s => i ∉ s) (eye W)

omit [Fintype I] in
theorem majorant_eq (K s : Finset I) (v : W → ℂ) :
    Davies.form (majorant K s) v = ((K \ s).card:ℝ) * Davies.mass v := by
  simp only [majorant,Finset.sum_apply,form_sum,mask]
  calc
    _ = ∑ i ∈ K, if i ∉ s then Davies.mass v else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h,form_eye]
    _ = _ := by
      rw [← sum_filter,show K.filter (fun i => i ∉ s) = K \ s by ext; simp]
      simp [sum_const,nsmul_eq_mul]

omit [Fintype I] in
theorem majorant_pos (K : Finset I) {O : Mat W} (ho : Bound O 2) (s : Finset I) :
    Pos (((2:ℝ) • majorant (W := W) K + mask (missed K) O : Flags I W) s) := by
  intro v
  simp only [Pi.add_apply,Pi.smul_apply,form_add,form_smul,majorant_eq,mask]
  split
  · next hm =>
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hm
    have hp : (1:ℝ) ≤ ((K \ s).card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show (K \ s).Nonempty from ⟨i,mem_sdiff.mpr ⟨hi,hni⟩⟩)
    nlinarith only [mul_le_mul_of_nonneg_right hp (mass_nn v),(abs_le.mp (ho v)).1]
  · rw [form_zero,add_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (mass_nn _))

theorem missed_bound (K : Finset I) {a t : ℝ} (ha : ∀ i ∈ K, ∀ x, a ≤ (j i).rate x)
    (ht : 0 ≤ t) {O : Mat W} (ho : Bound O 2) :
    Bound (flagged j t (mask (missed K) O) ∅) (2*K.card*exp (-a*t)) := by
  intro v
  have hub : Davies.form (flagged j t (majorant K) ∅) v ≤
      (K.card:ℝ)*exp (-a*t)*Davies.mass v := by
    rw [majorant,map_sum,Finset.sum_apply,form_sum,mul_assoc]
    apply le_trans (b := ∑ _i ∈ K, exp (-a*t)*Davies.mass v)
    · apply sum_le_sum
      intro i hi
      rw [flag_miss]
      exact no_hit j i (ha i hi) ht v
    · simp [sum_const,nsmul_eq_mul]
  have hn : Bound (-O) 2 := by simpa using ho.scale (-1)
  have hn' : mask (missed K) (-O) = -mask (missed K) O := by
    funext s; by_cases e : missed K s <;> simp [mask,e]
  have h1 := flagged_pos j ht (majorant_pos K ho) ∅ v
  have h2 := flagged_pos j ht (majorant_pos K hn) ∅ v
  rw [hn',← sub_eq_add_neg] at h2
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    form_add,form_sub,form_smul] at h1 h2
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,hub]

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## The completely visited part annihilates the unwanted entries -/
variable {W I : Type} [Fintype W] [Fintype I] (j : I → Jump W)

def addMark {ι : Type} (k : ι) (s : Finset ι) := insert k s
theorem mem_addMark {ι : Type} {k i : ι} {s : Finset ι} :
    i ∈ addMark k s ↔ i = k ∨ i ∈ s := mem_insert

theorem hit_zero (K : Finset I) (R : Finset I → W → W → Prop)
    (start : ∀ x y, R ∅ x y)
    (step : ∀ i s x y, R s x y → (j i).label x = (j i).label y →
      R (insert i s) ((j i).move x) ((j i).move y))
    (O : Mat W) (last : ∀ s x y, K ⊆ s → R s x y → O x y = 0) (t : ℝ) :
    flagged j t (mask (fun s => K ⊆ s) O) ∅ = 0 := by
  let F : Flags I W := mask (fun s => K ⊆ s) O
  have h (n : ℕ) : ∀ s x y, R s x y → ((t • marked j)^n) F s x y = 0 := by
    induction n with
    | zero =>
      intro s x y hr
      rw [pow_zero]
      change mask _ O s x y = 0
      by_cases hs : K ⊆ s
      · simp only [mask,hs,ite_true,last s x y hs hr]
      · simp [mask,hs]
    | succ n ih =>
      intro s x y hr
      rw [pow_succ']
      change t • marked j (((t • marked j)^n) F) s x y = 0
      rw [marked_entry,ih _ _ _ hr,smul_zero,sub_zero]
      suffices (∑ i, gain (j i) ((((t • marked j)^n) F) (insert i s)) x y) = 0 by
        rw [this,smul_zero]
      apply sum_eq_zero
      intro i _
      unfold gain
      split
      · next he => rw [ih _ _ _ (step i s x y hr he),smul_zero]
      · rfl
  funext x y
  have hv := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (series_flags (t • marked j) F) ∅) x) y
  apply tendsto_nhds_unique hv
  apply tendsto_const_nhds.congr
  intro z
  simp only [Finset.sum_apply,Pi.smul_apply,h _ ∅ x y (start x y),smul_zero,sum_const_zero,
    Pi.zero_apply]

theorem hit_bound (K : Finset I) (R : Finset I → W → W → Prop)
    (start : ∀ x y, R ∅ x y)
    (step : ∀ i s x y, R s x y → (j i).label x = (j i).label y →
      R (insert i s) ((j i).move x) ((j i).move y))
    (O : Mat W) (last : ∀ s x y, K ⊆ s → R s x y → O x y = 0)
    {a t : ℝ} (ha : ∀ i ∈ K, ∀ x, a ≤ (j i).rate x) (ht : 0 ≤ t) (ho : Bound O 2) :
    Bound (evolve (gen j univ) t O) (2*K.card*exp (-a*t)) := by
  have hd : (fun _ : Finset I => O) =
      mask (missed K) O + mask (fun s => K ⊆ s) O := by
    funext s
    by_cases e : K ⊆ s <;> simp [mask,missed,e]
  rw [← flag_all j O t,hd,map_add,Pi.add_apply,hit_zero j K R start step O last t,add_zero]
  exact missed_bound j K ha ht ho

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

def checkedSites (A B : Type) [Fintype A] [DecidableEq A] : Finset (Mark A B) := univ.image Sum.inl

/-- On a nonzero gain path the two active spins coincide at every visited
site. Only if the active configurations coincide do we compare the fields. -/
def agrees (s : Finset (Mark A B)) (x y : Config A B) : Prop :=
  (∀ i, Sum.inl i ∈ s → x.1 i = y.1 i) ∧
  (x.1 = y.1 → ∀ i, Sum.inl i ∈ s → p.field i x.2 = p.field i y.2)

omit [Fintype B] in
theorem agree_step (k : Mark A B) (s : Finset (Mark A B)) (x y : Config A B)
    (hr : agrees p s x y) (he : (jumps p k).label x = (jumps p k).label y) :
    agrees p (addMark k s) ((jumps p k).move x) ((jumps p k).move y) := by
  constructor
  · intro i hi
    apply (moves_spin p k i x y).mpr
    rcases mem_addMark.mp hi with hh | hh
    · subst k; exact congrArg Prod.fst he
    · exact hr.1 i hh
  · intro h i hi
    have hx := (moves_equal p k x y).mp h
    rw [moves_boundary,moves_boundary]
    rcases mem_addMark.mp hi with hh | hh
    · subst k
      apply (p.same i x.1 x.2 y.2).mp
      rw [hx]
      have e : p.freq i (x.1,x.2) = p.freq i (y.1,y.2) := congrArg Prod.snd he
      rwa [hx] at e
    · exact hr.2 hx i hh

omit [Fintype B] in
theorem visited_agree (hk : p.κ = 0) (s : Finset (Mark A B)) (x y : Config A B)
    (h : checkedSites A B ⊆ s) (hr : agrees p s x y) : sector p x = sector p y := by
  have hs (i : A) : (Sum.inl i : Mark A B) ∈ s := h (mem_image_of_mem _ (mem_univ i))
  have hx : x.1 = y.1 := funext fun i => hr.1 i (hs i)
  exact (sector_iff p x y).mpr ⟨hx,(memory_iff p _ _).mpr ⟨fun i => hr.2 hx i (hs i),Or.inl hk⟩⟩

theorem coherence_two (hk : p.κ = 0) {t : ℝ} (ht : 0 ≤ t)
    {O : Mat (Config A B)} (ho : Bound O 1) :
    Bound (T p t O - T p t (survive p O)) (2*Fintype.card A*exp (-(1/D)*t)) := by
  have hc : (checkedSites A B).card = Fintype.card A := by
    rw [checkedSites,card_image_of_injective _ Sum.inl_injective,card_univ]
  rw [← map_sub,← hc]
  apply hit_bound (jumps p) (checkedSites A B) (agrees p) (by simp [agrees]) (agree_step p)
    (O - survive p O) _ _ ht
  · exact (ho.minus (ho.pinched (sector p))).mono (by norm_num)
  · intro s x y h hr
    simp [survive,pinch,blocks,visited_agree p hk s x y h hr]
  · intro k h x
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact p.floor i x

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## Comparison in the density-matrix trace norm -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

theorem flag_comparison (hk : p.κ = 0) {t : ℝ} (ht : 0 ≤ t) :
    2*Davies.classical p t ≤ distance p t ∧
    distance p t ≤ 2*Fintype.card A*exp (-(1/D)*t) + 2*Davies.classical p t := by
  have ub (ρ : Density (Config A B)) : atState p t ρ ≤
      2*Fintype.card A*exp (-(1/D)*t) + 2*Davies.classical p t := by
    apply trace_le
    intro O ho
    have h := (coherence_two p hk ht ho).plus (classical_remainder p O ho t)
    rw [surviving_evolution p O ht,sub_add_sub_cancel] at h
    simpa only [Pi.sub_apply,schrodinger,Xi,map_sub] using ρ.test h
  have hu : ∀ z ∈ Set.range (atState p t),
      z ≤ 2*Fintype.card A*exp (-(1/D)*t) + 2*Davies.classical p t := by
    rintro _ ⟨ρ,rfl⟩; exact ub ρ
  constructor
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply sup'_le
    intro τ _
    apply sup'_le
    intro x _
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,← twice_tv p ht]
    exact le_csSup ⟨_,hu⟩ (Set.mem_range_self _)
  · exact csSup_le ⟨_,pureAt (⊤,⊤),rfl⟩ hu

/-- Use eigenvalues of the Hermitian difference, with no factor one half. -/
def spectralSup (t : ℝ) (ht : 0 ≤ t) :=
  sSup (Set.range (fun R : DensityMatrix (Config A B) =>
    ∑ i, |((Tmatrix p t ht R).property.1.isHermitian.sub
      (Ximatrix p R).property.1.isHermitian).eigenvalues i|))

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

theorem comparison_two {t : ℝ} (ht : 0 ≤ t) :
    let q := ballBath m hL o r 0 le_rfl
    let δ := 2 * classicalMax m hL o r t
    δ ≤ spectralSup q t ht ∧
    spectralSup q t ht ≤
      2*Fintype.card (Site o r)*exp (-(1/(1+exp (2*m.β*(4*m.J+|m.h|))))*t) + δ := by
  have h := flag_comparison (ballBath m hL o r 0 le_rfl) rfl ht
  rw [max_classical,matrix_supremum _ ht] at h
  exact h

theorem recover_four_and_thirteen {t : ℝ} (ht : 0 ≤ t) :
    let d := 2*classicalMax m hL o r t
    let b := (Fintype.card (Site o r):ℝ)*exp (-(1/Dynamics.cost m)*t)
    ballDistance m hL o r 0 le_rfl t ≤ 4*b + d ∧ 4*b + d ≤ 13*b + d := by
  have h := (flag_comparison (ballBath m hL o r 0 le_rfl) rfl ht).2
  rw [max_classical,mul_assoc] at h
  dsimp only
  unfold ballDistance
  constructor
  · apply h.trans
    gcongr
    norm_num
  · gcongr
    norm_num

theorem uniform_four (κ : ℝ) (hk : 0 ≤ κ) (hr : Rapid m) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n) (a : Torus n) (k : ℕ)
      (t : ℝ), 0 ≤ t → ballDistance m hn a k κ hk t ≤ 4 * ballSize a k * exp (-γ*t) := by
  obtain ⟨c,hc,h⟩ := hr
  let γ := min (damp m κ) c
  refine ⟨γ,lt_min (damp_pos m κ hk) hc,?_⟩
  intro n _ hn a k t ht
  have hs : (Fintype.card (Site a k):ℝ) ≤ ballSize a k := by
    rw [← count_ball,Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he (u : ℝ) (hu : γ ≤ u) : exp (-u*t) ≤ exp (-γ*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) ht)
  have hcl : classicalMax m hn a k t ≤ (ballSize a k:ℝ) * exp (-γ*t) := by
    apply sup'_le
    intro τ _
    exact (h n hn a k (freeze τ) t ht).trans
      (mul_le_mul hs (he c (min_le_right _ _)) (exp_pos _).le (Nat.cast_nonneg _))
  have hq : ballDistance m hn a k κ hk t ≤
      2*ballSize a k*exp (-damp m κ*t) + 2*classicalMax m hn a k t := by
    rcases hk.eq_or_lt with e | e
    · subst κ
      have f := (flag_comparison (ballBath m hn a k 0 le_rfl) rfl ht).2
      rw [max_classical] at f
      apply f.trans
      rw [damp,ite_eq_left rfl]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2)) (exp_pos _).le) _
    · rw [damp,ite_eq_right e.ne']
      exact with_dephasing m hn a k κ e ht
  have hm := mul_le_mul_of_nonneg_left (he _ (min_le_left _ _))
    (by positivity : 0 ≤ 2*(ballSize a k:ℝ))
  linarith only [hq,hm,hcl]

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## Semantics of the quantum comparison -/
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

open Matrix
open scoped Matrix

/-- The Schrödinger map is dual under the full complex trace pairing. -/
theorem trace_duality {t : ℝ} (ht : 0 ≤ t) (R : DensityMatrix (Config A B))
    (O : Mat (Config A B)) :
    ((Tmatrix p t ht R).val * Matrix.of O).trace =
    (R.val * Matrix.of (T p t O)).trace := by
  have h (H : Mat (Config A B)) : pairing (Tmatrix p t ht R).val H =
      pairing R.val (T p t H) :=
    reconstruct (atTime p t ht (functional R)) H
  apply Complex.ext
  · exact h O
  · have hz := h (Complex.I • O)
    have hs : T p t (Complex.I • O) = Complex.I • T p t O :=
      complex_linear (jumps p) O Complex.I ht
    rw [hs] at hz
    have sm (H : Mat (Config A B)) :
        Matrix.of (Complex.I • H) = Complex.I • Matrix.of H := rfl
    simp only [pairing,sm,Matrix.mul_smul,trace_smul,smul_eq_mul,
      Complex.I_mul_re,neg_inj] at hz
    exact hz

/-- The retained block of the limit contains the full boundary partial trace. -/
theorem xi_entries (R : DensityMatrix (Config A B)) (u v : State A) (τ υ : State B) :
    (Ximatrix p R).val (u,τ) (v,υ) =
      if v = u ∧ memory p υ = memory p τ then
        ((p.q υ).π v : ℂ) * ∑ x, R.val (x,τ) (x,υ) else 0 := by
  let f := fun z : ℂ => unitEntry (v,υ) (u,τ) z
  let b := if v = u ∧ memory p υ = memory p τ then
        ((p.q υ).π v : ℂ) * ∑ x, R.val (x,τ) (x,υ) else 0
  have ht (z : ℂ) : (limitState p (functional R)).read (f z) = (b*z).re := by
    change pairing R.val (limitMap p (f z)) = _
    rw [pairing_entries]
    have key (x y : State A) (α δ : State B) :
        limitMap p (f z) (x,α) (y,δ) =
        if τ = δ then if x = y then if υ = α then
          (if v = u ∧ memory p υ = memory p τ then ((p.q υ).π v:ℂ) * z else 0)
          else 0 else 0 else 0 := by
      by_cases h : υ = α
      · subst α
        by_cases k : τ = δ
        · subst δ
          by_cases e : x = y
          · subst y
            by_cases l : memory p υ = memory p τ
            · simp [limitMap,liftWeights,sector,l,equilibrium,f,unitEntry,
                Complex.real_smul]
              simp only [show u = v ↔ v = u from eq_comm]
            · simp [limitMap,liftWeights,sector,l]
          · simp [limitMap,liftWeights,sector,e]
        · simp [limitMap,liftWeights,f,unitEntry,k]
      · simp [limitMap,liftWeights,f,unitEntry,h]
    simp only [Config,Fintype.sum_prod_type]
    simp only [key, mul_ite, mul_zero,apply_ite Complex.re,Complex.zero_re,
      sum_ite_eq,mem_univ,ite_true]
    unfold b
    by_cases he : v = u ∧ memory p υ = memory p τ
    · rw [ite_eq_left he]
      simp only [ite_eq_left he,mul_sum,sum_mul,Complex.re_sum]
      apply sum_congr rfl
      intro i _
      congr 1
      ring
    · simp [he]
  change (⟨(limitState p (functional R)).read (f 1),
    -(limitState p (functional R)).read (f Complex.I)⟩ : ℂ) = b
  rw [ht,ht,mul_one,Complex.mul_I_re,neg_neg]

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## Tests written in the variables of the manuscript -/
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

omit [NeZero L] in
theorem geometry_v4 (z : Torus L) {ℓ : ℕ} (hl : 8*(ℓ+1) < L) :
    ∃ H : Finset Line, H.card ≤ 8 ∧
      ∀ y, Exterior Neighbors (Lift o z r ℓ) y → ∃ l ∈ H, l.On y := by
  obtain ⟨h,hh⟩ := eight_lines o z r ℓ (by omega)
  refine ⟨univ.image h, card_image_le.trans ?_,?_⟩
  · simp [Slot]
  · intro y hy
    obtain ⟨i,hi⟩ := hh y hy
    exact ⟨h i,mem_image_of_mem _ (mem_univ i),hi⟩

/-- (2) with n ≥ 1 suffices for (3) and both conclusions of Lemma 3. -/
theorem statics_v4 {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (sq : ∀ n : ℕ, 1 ≤ n → magnetization m (square 0 n) topSpin 0 -
      magnetization m (square 0 n) bottomSpin 0 ≤ C * exp (-a*n)) :
    (∀ (s F : Finset Point), F ⊆ s → ∀ η ζ : Env,
      (∑ f, |projected m s η F f - projected m s ζ F f|)/2 ≤
        (max C 2/2 * exp a) * ∑ x ∈ F, exp (-a*(edgeDist (fun v => v ∈ s) x:ℝ))) ∧
    ∃ C₂ a₂ M : ℝ, 0 < C₂ ∧ 0 < a₂ ∧ 0 < M ∧
      ∀ (n : ℕ) (u z : Torus n) (R ℓ : ℕ), 1 ≤ ℓ → 8*(ℓ+1) < n →
      let U := volume u z R ℓ
      ∀ y, Rim U y → ∀ η ζ, (∀ v, Rim U v → v ≠ y → η v = ζ v) →
        (∀ x ∈ U, let d : ℝ := supNorm (x-y)
                  |plus m U η x - plus m U ζ x| ≤ C₂ * exp (-a₂*d/log (d+2))) ∧
        (∑ x ∈ U, |plus m U η x - plus m U ζ x|) ≤ M := by
  have e := include_radius_zero sq
  have g := eq2_implies_eq3 e
  have hc : 0 < max C 2/2 * exp a := by positivity
  obtain ⟨B,b,M,hB,hb,hm,h⟩ := lemma3 m ⟨a,_,ha,hc,g⟩
  exact ⟨g,B,b,M,hB,hb,hm,fun n u z R ℓ _ hw => h n u z R ℓ (by omega)⟩

/-- The lazy auxiliary step disappears from the continuous-time generator. -/
theorem clock_v4 (τ : State (Boundary o r)) (f : Obs (Site o r)) (x : State (Site o r)) :
    let q := ising m hL o r (freeze τ)
    clock (Site o r) * (q.scan f x - f x) =
      ∑ i : Site o r, (let u := m.β*m.h + m.β*m.J *
                           ∑ b ∈ near i.val, physical (extend (freeze τ) x b)
                       let p := (1 + Real.tanh u)/2
                       p*f (setAt i true x) + (1-p)*f (setAt i false x) - f x) := by
  dsimp only
  rw [Chain.generator]
  simp only [Chain.bath,heat_rule]

def dTV (τ : State (Boundary o r)) (t : ℝ) :=
  univ.sup' univ_nonempty (fun x : State (Site o r) =>
    (∑ y, |(ising m hL o r (freeze τ)).kernel t x y - torusLaw m (freeze τ) y|) / 2)

theorem fast_v4 (sq : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ SquareEstimate m a C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n)
      (z : Torus n) (R : ℕ) (τ : State (Boundary z R)) (t : ℝ), 0 ≤ t →
      dTV m hn z R τ t ≤ Fintype.card (Site z R)*exp (-c*t) := by
  obtain ⟨c,hc,h⟩ := rapid_of_eq2 m sq
  exact ⟨c,hc,fun _ _ hn z R τ _ ht => h _ hn z R (freeze τ) _ ht⟩

theorem slow_v4 {βc : ℝ} (h : m.h = 0) (hc : IsLUB {b : ℝ | 0 ≤ b ∧
    ∃ s : Finset Point, 0 ∈ s ∧
      (∑ e ∈ outgoing s, Real.tanh (b*m.J) *
        ∑ σ : FiniteShell.Spins s, freeLaw (b*m.J) σ * (valAt σ 0 * valAt σ e.1)) < 1} βc)
    (hb : βc ≤ m.β) {R : ℕ} (hr : 1 ≤ R) (hw : 2*R+5 ≤ L) :
    max (log (4/3)) ((log 2 / 448)*R/log ((R:ℝ)+2)) ≤
      sInf {t : ℝ | 0 ≤ t ∧ dTV m hL o (R+1) (fun _ => false) t ≤ 1/4} :=
  explicit_lower m h (phi_ge_one m hc hb) hr hL hw o

/-- Literal boundary field. Active neighbours contribute zero. -/
def fieldOnRim {z : Torus L} {R : ℕ} (i : Site z R) (τ : State (Boundary z R)) :=
  ∑ a ∈ near i.val, if ha : Ball z R a ∧ ¬ Active z R a then physical (τ ⟨a,ha⟩) else 0

omit [NeZero L] in
theorem fields_v4 (i : Site o r) (τ υ : State (Boundary o r)) :
    boundarySum i τ = boundarySum i υ ↔ fieldOnRim i τ = fieldOnRim i υ := by
  rw [← sub_eq_zero,← sub_eq_zero (a := fieldOnRim i τ)]
  suffices h : boundarySum i τ - boundarySum i υ = fieldOnRim i τ - fieldOnRim i υ by rw [h]
  simp only [boundarySum,nbrSum,fieldOnRim,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases e : Ball o r a ∧ ¬ Active o r a <;> simp [freeze,e]

theorem memory_v4 (κ : ℝ) (hk : 0 ≤ κ) (τ υ : State (Boundary o r)) :
    memory (ballBath m hL o r κ hk) τ = memory (ballBath m hL o r κ hk) υ ↔
    (∀ i, fieldOnRim i τ = fieldOnRim i υ) ∧ (κ = 0 ∨ τ = υ) := by
  rw [memory_iff]
  change (∀ i, boundarySum i τ = boundarySum i υ) ∧ (κ = 0 ∨ τ = υ) ↔ _
  simp only [fields_v4]

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-! ## Thresholds, including any fixed lower cutoff on the radii -/

theorem large_radius (m : Model) {βc : ℝ} (h : m.h = 0)
    (hc : FiniteSetCriterion m.J βc) (hb : βc ≤ m.β)
    (p C : ℝ) (hC : 0 < C) (R₀ : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ R₀ ≤ R ∧
      let L := 2*R+5
      letI : NeZero L := ⟨by unfold L; omega⟩
      ∀ o : Torus L,
      let hL : 3 ≤ L := by unfold L; omega
      let b := C*log ((ballSize o (R+1):ℝ)+2)^p
      b < sInf {t : ℝ | 0 ≤ t ∧ dTV m hL o (R+1) (fun _ => false) t ≤ 1/4} ∧
      ∀ (κ : ℝ) (hk : 0 ≤ κ),
        b < sInf {t : ℝ | 0 ≤ t ∧ ballDistance m hL o (R+1) κ hk t ≤ 1/2} := by
  obtain ⟨k,hk⟩ := exists_nat_gt p
  let C' := C + slowRate*R₀
  have hs := slowRate_pos
  have hcc : C ≤ C' := le_add_of_nonneg_right (by positivity)
  have hc' := hC.trans_le hcc
  obtain ⟨R,hR,hr⟩ := beats_log_power k C'
  let L := 2*R+5
  let : NeZero L := ⟨by unfold L; omega⟩
  have hh : 1 ≤ log ((R:ℝ)+2) := by
    rw [le_log_iff_exp_le (by positivity)]
    have e : exp 1 ≤ 3 := by
      have h₈ : exp (1/8) ≤ 8/7 :=
        (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
      rw [show (1:ℝ) = (8:ℕ)*(1/8) by norm_num,exp_natCast_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le h₈ 8).trans (by norm_num)
    have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hl : 1 ≤ (6*log ((R:ℝ)+2))^k := one_le_pow₀ (by linarith)
  have hbig : slowRate*(R₀:ℝ) < slowRate*(R:ℝ) := by
    calc
      _ ≤ C' := le_add_of_nonneg_left hC.le
      _ ≤ C'*(6*log ((R:ℝ)+2))^k := le_mul_of_one_le_right hc'.le hl
      _ < _ := hr.trans_le (div_le_self (by positivity) hh)
  have hlt := (mul_lt_mul_iff_right₀ hs).mp hbig
  refine ⟨R,hR,by exact_mod_cast hlt.le,?_⟩
  intro n o hn b
  have ht := rpow_le_rpow_of_exponent_le (log_ball_ge_one o (R+1)) hk.le
  rw [rpow_natCast] at ht
  have hw := ht.trans (pow_le_pow_left₀ (log_pos_radius _).le (log_ball_le o rfl) k)
  have bound : b < slowRate*R/log ((R:ℝ)+2) :=
    lt_of_le_of_lt (mul_le_mul hcc hw
      (Real.rpow_nonneg (zero_le_one.trans (log_ball_ge_one o (R+1))) p) hc'.le) hr
  have cl : b < mixTime (minusBall m hn o R) (1/4) :=
    bound.trans_le ((le_max_right _ _).trans
      (explicit_lower m h (phi_ge_one m hc hb) hR hn le_rfl o))
  exact ⟨cl,fun κ hκ => cl.trans_le (fixed_boundary m hn o (R+1) κ hκ ⊥)⟩

end
end IsingGraphBalls.Audit

namespace IsingGraphBalls.Audit
open Finset Real Gibbs Dynamics Slow Davies
open scoped Classical ComplexOrder
noncomputable section

/-! ## Which full-torus jumps are supported on the ball?
A local matrix tensored with the exterior identity has an exterior Kronecker
delta. Rows are outputs, columns are inputs. The amplitude may include any
nonzero common normalization and the input phase of X or Y. -/
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L) (r : ℕ)

def readBall (x : Outside L) : Config (Site o r) (Boundary o r) :=
  (fun i => x i.val, fun j => x j.val)

def sameOutside (x y : Outside L) : Prop := ∀ a, ¬ Ball o r a → x a = y a

def supported (M : Mat (Outside L)) : Prop :=
  ∃ N : Mat (Config (Site o r) (Boundary o r)), ∀ y x,
    M y x = if sameOutside o r y x then N (readBall o r y) (readBall o r x) else 0

def fullFreq (i : Torus L) (x : Outside L) :=
  -2 * physical (x i) * (m.h + m.J * nbrSum x i)

def fullXY (i : Torus L) (ω : ℝ) (a : Bool → ℂ) : Mat (Outside L) :=
  fun y x => if y = Chain.flipAt i x ∧ fullFreq m i x = ω then a (x i) else 0

def localXY (i : Site o r) (ω : ℝ) (a : Bool → ℂ) :
    Mat (Config (Site o r) (Boundary o r)) :=
  fun y x => if y = turn i x ∧ frequency m i x = ω then a (x.1 i) else 0

omit [NeZero L] in
theorem flip_other {i j : Torus L} (x : Outside L) (h : j ≠ i) :
    Chain.flipAt i x j = x j := at_ne _ _ h

theorem changed_sum (j : Torus L) (x : Outside L) (f : Torus L → ℝ) :
    (∑ a, physical (Chain.flipAt j x a) * f a) - (∑ a, physical (x a) * f a) =
    -2 * physical (x j) * f j := by
  rw [← sum_sub_distrib,sum_eq_single j]
  · cases h : x j <;> simp [Chain.flipAt,h,physical] <;> ring
  · intro a _ hn
    rw [flip_other x hn,sub_self]
  · simp

include hL in
theorem full_energy (i : Torus L) (x : Outside L) :
    -energyLog (bare m) x - (-energyLog (bare m) (Chain.flipAt i x)) =
      fullFreq m i x := by
  let y := Chain.flipAt i x
  have h (z : Outside L) : cross y z - cross x z =
      -2 * physical (x i) * nbrSum z i := changed_sum i x (nbrSum z)
  have h1 := h y
  have h2 := h x
  have hn : nbrSum y i = nbrSum x i := sum_congr rfl fun b hb =>
    congrArg physical (flip_other x (show b ≠ i from fun he => no_loop hL i (he ▸ hb)))
  rw [cross_symm x y,hn] at h1
  have h3 : (∑ a, physical (y a)) - (∑ a, physical (x a)) = -2*physical (x i) := by
    simpa using changed_sum i x (fun _ => 1)
  change -energyLog (bare m) x - (-energyLog (bare m) y) = _
  simp only [energyLog,bare,one_mul,fullFreq]
  linear_combination m.J/2 * h1 + m.J/2 * h2 + m.h * h3

omit [NeZero L] in
theorem read_eq {x y : Outside L} :
    readBall o r x = readBall o r y ↔ ∀ a, Ball o r a → x a = y a := by
  constructor
  · intro h a ha
    by_cases g : Active o r a
    · exact congrFun (congrArg Prod.fst h) ⟨a,g⟩
    · exact congrFun (congrArg Prod.snd h) ⟨a,ha,g⟩
  · intro h
    exact Prod.ext (funext fun i => h i.val i.property.1) (funext fun b => h b.val b.property.1)

omit [NeZero L] in
theorem read_turn (i : Site o r) (x : Outside L) :
    readBall o r (Chain.flipAt i.val x) = turn i (readBall o r x) := by
  apply Prod.ext
  · change (fun j : Site o r => Chain.flipAt i.val x j.val) =
      Chain.flipAt i (fun j => x j.val)
    funext j
    by_cases e : j = i
    · subst j; simp [Chain.flipAt]
    · rw [flip_other x (show j.val ≠ i.val from fun he => e (Subtype.ext he))]
      exact (at_ne (!(x i.val)) (fun j : Site o r => x j.val) e).symm
  · exact funext fun j => flip_other x (show j.val ≠ i.val from
      fun he => j.property.2 (he.symm ▸ i.property))

include hL in
theorem read_freq (i : Site o r) (x : Outside L) :
    frequency m i (readBall o r x) = fullFreq m i.val x := by
  let a := readBall o r x
  change frequency m i (a.1,a.2) = _
  rw [freq_formula m hL]
  suffices nbrSum (extend (freeze a.2) a.1) i.val = nbrSum x i.val by rw [this]; rfl
  apply sum_congr rfl
  intro j hj
  apply congrArg physical
  have hj' := i.property.2 j (mem_near.mp hj)
  by_cases g : Active o r j
  · exact extend_val (freeze a.2) a.1 ⟨j,g⟩
  · simp only [extend,dite_eq_right g,freeze,dite_eq_left (And.intro hj' g)]
    rfl

include hL in
theorem tensor_XY (i : Site o r) (ω : ℝ) (a : Bool → ℂ) (y x : Outside L) :
    fullXY m i.val ω a y x =
    if sameOutside o r y x then localXY m o r i ω a (readBall o r y) (readBall o r x) else 0 := by
  have he : sameOutside o r (Chain.flipAt i.val x) x := fun b hb =>
    flip_other x (fun h => hb (h.symm ▸ i.property.1))
  by_cases hy : sameOutside o r y x
  · have eq : readBall o r y = turn i (readBall o r x) ↔ y = Chain.flipAt i.val x := by
      rw [← read_turn,read_eq]
      constructor
      · intro h
        exact funext fun b => if hb : Ball o r b then h b hb else (hy b hb).trans (he b hb).symm
      · exact fun h b _ => congrFun h b
    simp only [hy,ite_true,fullXY,localXY,eq,read_freq m hL]
    rfl
  · have h : y ≠ Chain.flipAt i.val x := fun e => hy (e.symm ▸ he)
    simp [hy,fullXY,h]

omit [NeZero L] in
theorem free_flip {M : Mat (Outside L)} (h : supported o r M)
    {j : Torus L} (hj : ¬ Ball o r j) (y x : Outside L) :
    M (Chain.flipAt j y) (Chain.flipAt j x) = M y x := by
  obtain ⟨N,hn⟩ := h
  have rd (u : Outside L) : readBall o r (Chain.flipAt j u) = readBall o r u :=
    (read_eq _ _).mpr fun b hb => flip_other u (fun e => hj (e ▸ hb))
  have ex : sameOutside o r (Chain.flipAt j y) (Chain.flipAt j x) ↔ sameOutside o r y x := by
    have k (b : Torus L) : Chain.flipAt j y b = Chain.flipAt j x b ↔ y b = x b := by
      by_cases e : b = j
      · subst b; simp [Chain.flipAt]
      · rw [flip_other y e,flip_other x e]
    exact ⟨fun u b hb => (k b).mp (u b hb),fun u b hb => (k b).mpr (u b hb)⟩
  rw [hn,hn,rd,rd,if_congr ex rfl rfl]

omit [NeZero L] in
theorem outside_freq_change {i j : Torus L} (hj : j ∈ near i) (hne : j ≠ i) (x : Outside L) :
    fullFreq m i (Chain.flipAt j x) ≠ fullFreq m i x := by
  have hd : nbrSum (Chain.flipAt j x) i - nbrSum x i = -2 * physical (x j) := by
    rw [nbrSum,nbrSum,← sum_sub_distrib,sum_eq_single_of_mem j hj]
    · cases e : x j <;> simp [physical,Chain.flipAt,e] <;> norm_num
    · intro b _ hb
      rw [flip_other x hb,sub_self]
  have hn (b : Bool) : physical b ≠ 0 := by cases b <;> norm_num [physical]
  intro eq
  rw [fullFreq,fullFreq,flip_other x hne.symm] at eq
  have eh := mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) (hn (x i))) eq
  have e := mul_left_cancel₀ m.ferromagnetic.ne' (add_left_cancel eh)
  exact mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) (hn (x j)) (hd.symm.trans (sub_eq_zero.mpr e))

/- An attained frequency is essential. A zero jump is supported everywhere. -/
include hL in
theorem support_XY (i : Torus L) (ω : ℝ) (a : Bool → ℂ) (ha : ∀ b, a b ≠ 0)
    (hω : ∃ x, fullFreq m i x = ω) :
    supported o r (fullXY m i ω a) ↔ Active o r i := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hω
    have nz : fullXY m i ω a (Chain.flipAt i x) x ≠ 0 := by simp [fullXY,hx,ha]
    have hi : Ball o r i := by
      by_contra g
      obtain ⟨N,hn⟩ := h
      have he : ¬sameOutside o r (Chain.flipAt i x) x := by
        intro ex
        have k := ex i g
        cases e : x i <;> simp [Chain.flipAt,e] at k
      exact nz ((hn _ _).trans (ite_eq_right he))
    refine ⟨hi,?_⟩
    intro j hj
    by_contra g
    have hne : j ≠ i := fun e => g (e.symm ▸ hi)
    have ne : fullFreq m i (Chain.flipAt j x) ≠ ω :=
      hx ▸ outside_freq_change m (mem_near.mpr hj) hne x
    apply nz
    rw [← free_flip o r h g]
    simp [fullXY,ne]
  · intro hi
    exact ⟨localXY m o r ⟨i,hi⟩ ω a,tensor_XY m hL o r ⟨i,hi⟩ ω a⟩

def fullZ (i : Torus L) : Mat (Outside L) :=
  fun y x => if y = x then (physical (x i) : ℂ) else 0

theorem support_Z (i : Torus L) : supported o r (fullZ i) ↔ Ball o r i := by
  constructor
  · intro h
    by_contra g
    have eq := free_flip o r h g (fun _ => false) (fun _ => false)
    norm_num [fullZ,Chain.flipAt,physical] at eq
  · intro hi
    let get (x : Config (Site o r) (Boundary o r)) : Bool :=
      if g : Active o r i then x.1 ⟨i,g⟩ else x.2 ⟨i,hi,g⟩
    have val (x : Outside L) : get (readBall o r x) = x i := by
      unfold get
      split <;> rfl
    refine ⟨fun y x => if y = x then (physical (get x) : ℂ) else 0,?_⟩
    intro y x
    by_cases h : sameOutside o r y x
    · have e : readBall o r y = readBall o r x ↔ y = x :=
        ⟨fun he => funext fun b => if hb : Ball o r b then
          (read_eq o r).mp he b hb else h b hb,congrArg _⟩
      simp [fullZ,h,e,val]
    · have hn : y ≠ x := by rintro rfl; exact h fun _ _ => rfl
      simp [fullZ,h,hn]

omit [NeZero L] in
theorem read_extend (w : Config (Site o r) (Boundary o r)) :
    readBall o r (extend (freeze w.2) w.1) = w := by
  apply Prod.ext
  · exact funext fun i => extend_val _ _ i
  · funext b
    change extend (freeze w.2) w.1 b.val = _
    simp only [extend,dite_eq_right b.property.2]
    exact freeze_val w.2 b

include hL in
theorem modes (i : Site o r) :
    Set.range (fullFreq m i.val) = Set.range (frequency m i) := by
  ext ω
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,read_freq m hL o r i x⟩
  · rintro ⟨w,rfl⟩
    refine ⟨extend (freeze w.2) w.1,?_⟩
    rw [← read_freq m hL o r i,read_extend]

include hL in
theorem pauli_support (i : Torus L) (ω : ℝ) (hω : ω ∈ Set.range (fullFreq m i))
    (c : ℂ) (hc : c ≠ 0) :
    (supported o r (fullXY m i ω (fun _ => c)) ↔ Active o r i) ∧
    (supported o r (fullXY m i ω (fun b => c * Complex.I * (physical b : ℂ))) ↔
      Active o r i) := by
  refine ⟨support_XY m hL o r i ω _ (fun _ => hc) hω,
    support_XY m hL o r i ω _ ?_ hω⟩
  intro b
  apply mul_ne_zero (mul_ne_zero hc Complex.I_ne_zero)
  cases b <;> norm_num [physical]

end
end IsingGraphBalls.Audit

#print axioms IsingGraphBalls.Audit.full_energy
#print axioms IsingGraphBalls.Audit.tensor_XY
#print axioms IsingGraphBalls.Audit.modes
#print axioms IsingGraphBalls.Audit.pauli_support
#print axioms IsingGraphBalls.Audit.support_Z
#print axioms IsingGraphBalls.Audit.geometry_v4
#print axioms IsingGraphBalls.Audit.statics_v4
#print axioms IsingGraphBalls.Audit.clock_v4
#print axioms IsingGraphBalls.Audit.fast_v4
#print axioms IsingGraphBalls.Audit.slow_v4
#print axioms IsingGraphBalls.Audit.trace_duality
#print axioms IsingGraphBalls.Audit.xi_entries
#print axioms IsingGraphBalls.Audit.memory_v4
#print axioms IsingGraphBalls.Audit.comparison_two
#print axioms IsingGraphBalls.Audit.recover_four_and_thirteen
#print axioms IsingGraphBalls.Audit.uniform_four
#print axioms IsingGraphBalls.Audit.large_radius

namespace IsingGraphBalls.Audit
open Lean Gibbs Dynamics Slow Davies

/-- No iteration cutoff. Traverse local type and proof dependencies.
The helper is only used during elaboration of the checks. -/
private partial def closure07 (env : Environment) (todo : List Name) (seen : NameSet) :
    NameSet := Id.run do
  match todo with
  | [] => return seen
  | n :: ns =>
    if seen.contains n then return closure07 env ns seen
    let some v := env.find? n | return closure07 env ns (seen.insert n)
    let localNames := v.getUsedConstantsAsSet.toList.filter fun k =>
      (`IsingGraphBalls).isPrefixOf (privateToUserName k)
    return closure07 env (localNames ++ ns) (seen.insert n)

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let check := fun (root : Name) (yes no : List Name) => do
    let s := closure07 env [root] {}
    for k in yes do
      unless s.contains k do throwError "missing dependency {k} in {root}"
    for k in no do
      if s.contains k then throwError "unexpected dependency {k} in {root}"
  let old := [``no_dephasing, ``coherence_zero, ``coherence_pos, ``comparison_test,
    ``comparison, ``distance_upper, ``sector_decay, ``Davies.discard, ``interior_decay, ``killed_bound]
  let both := [``SquareEstimate, ``FiniteSetCriterion]
  check ``comparison_two [``flagged_pos, ``no_hit, ``hit_zero, ``agree_step, ``classical_remainder,
    ``twice_tv, ``matrix_supremum, ``trace_spectrum, ``rate_floor] (old ++ both)
  check ``no_dephasing [``coherence_zero, ``sector_decay, ``classical_remainder] both
  check ``with_dephasing [``coherence_pos, ``sector_decay] both
  check ``factor_two [``twice_tv] both
  check ``rapid_from_square [``SquareEstimate, ``graph_speed, ``lemma3_of_eq2] [``FiniteSetCriterion]
  check ``rapid_by_censoring [``SquareEstimate, ``equation_four, ``full_to_average] [``FiniteSetCriterion]
  check ``large_radius [``FiniteSetCriterion, ``phi_ge_one, ``explicit_lower] [``SquareEstimate]
  check ``pauli_support [``tensor_XY, ``support_XY, ``outside_freq_change, ``freq_formula] both
  check ``section_five both []
  logInfo "Batch 07 dependency checks passed."
end IsingGraphBalls.Audit

/- Inspect imported theorem constants, including generated helpers. The audit
only inspects the environment and does not add a theorem or an axiom. -/
namespace IsingGraphBalls.Audit
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  let targets := [`IsingGraphBalls_B01, `IsingGraphBalls_B02, `IsingGraphBalls_B03,
    `IsingGraphBalls_B04, `IsingGraphBalls_B05, `IsingGraphBalls_B06]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for (n,info) in e.constants do
    let some idx := e.getModuleIdxFor? n | continue
    unless targets.contains e.header.moduleNames[idx.toNat]! do continue
    total := total + 1
    if info.isAxiom then throwError "Local axiom {n}"
    if info.isTheorem then
      proofs := proofs + 1
      let ax ← collectAxioms n
      unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
        throwError "Unexpected axiom in {n} {ax}"
  unless proofs == 1439 && total == 1901 do
    throwError "Imported inventory differs from audited versions ({proofs}/{total})"
  logInfo m!"B01-B06 passed the axiom check ({proofs} theorem constants in {total} declarations)."
end IsingGraphBalls.Audit
