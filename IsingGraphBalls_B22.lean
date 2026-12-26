import IsingGraphBalls_B21

/-!
# Batch 22. The radius-one ball at every inverse temperature

Rapid mixing on graph balls of the two-dimensional Ising torus, v6, Appendix B.
Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* geometry, field_count and wholeEquiv identify the ten spaces of the
  original ball, including periods three and four.
* frequency_label and jump_label identify the physical frequency and the
  exact balanced jump condition, even when different labels have equal rates.
* kernel_one, extremal_input and classical_exact give the exact TV distance.
* generator_one, test_same and test_off solve the dual dynamics. The two
  matrix-unit tests recover both parts of every complex matrix entry.
* radius_one gives the channel and the limiting density on these blocks.
  Y_off and Y_same hold for arbitrary inputs. pure_off and pure_same are
  the formulas used at the start of the proof of Proposition 7.

All quantum statements use κ = 0. No optimization over inputs is assumed.
-/

set_option autoImplicit false
namespace IsingGraphBalls.RadiusOne
open Finset Real Gibbs Dynamics Davies Audit BallLayers LayerBound Filter Topology
open scoped Classical ComplexOrder ComplexConjugate Matrix
noncomputable section

local instance boundaryDec {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

section

/-! ## Geometry and the true frozen boundary -/

abbrev Rim {L : ℕ} (o : Torus L) := Boundary o 1
abbrev Spin {L : ℕ} (o : Torus L) := Site o 1
abbrev Cfg {L : ℕ} (o : Torus L) := BallConfig o 1

variable {L : ℕ} [NeZero L] (o : Torus L)

def center : Spin o := ⟨o, center_active o le_rfl⟩

theorem active_iff (hL : 3 ≤ L) (a : Torus L) : Active o 1 a ↔ a = o := by
  rw [active_radius, ← radius_zero o a]
  unfold diam
  omega

theorem only_center (hL : 3 ≤ L) : Subsingleton (Spin o) :=
  ⟨fun i j => Subtype.ext (((active_iff o hL _).mp i.property).trans
    ((active_iff o hL _).mp j.property).symm)⟩

theorem on_rim (hL : 3 ≤ L) (a : Torus L) :
    Ball o 1 a ∧ ¬ Active o 1 a ↔ a ∈ near o := by
  rw [active_iff o hL]
  constructor
  · rintro ⟨h,hne⟩
    rcases h with e | ⟨u,hu,ha⟩
    · exact (hne e).elim
    · change u = o at hu
      subst u
      exact mem_near.mpr ha
  · intro ha
    exact ⟨(center o).property.2 _ (mem_near.mp ha), fun e => no_loop hL o (e ▸ ha)⟩

theorem frozen_center (hL : 3 ≤ L) : frozenNear (center o) = near o := by
  ext a
  rw [frozenNear, mem_filter, on_rim o hL]
  exact and_self_iff

def rimEquiv (hL : 3 ≤ L) : Rim o ≃ ↥(near o) where
  toFun a := ⟨a.val,(on_rim o hL _).mp a.property⟩
  invFun a := ⟨a.val,(on_rim o hL _).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rim_card (hL : 3 ≤ L) : Fintype.card (Rim o) = 4 := by
  rw [Fintype.card_congr (rimEquiv o hL), Fintype.card_coe, four_neighbors hL]

theorem geometry (hL : 3 ≤ L) :
    Fintype.card (Spin o) = 1 ∧ (near o).card = 4 ∧ Fintype.card (Rim o) = 4 ∧
    Slow.ballSize o 1 = 5 := by
  let _ := only_center o hL
  have hc := Review.single_card (center o)
  exact ⟨hc, four_neighbors hL o, rim_card o hL, by
    rw [← count_ball]
    change Fintype.card (Spin o) + Fintype.card (Rim o) = _
    rw [hc, rim_card o hL]⟩

end

section

/-! ## Five fields and their multiplicities -/
variable {L : ℕ} [NeZero L] {o : Torus L}

def bucket (τ : State (Rim o)) : Fin 5 := Review.fieldCode o 1 (center o) τ

def field (k : Fin 5) : ℝ := 2 * (k.val : ℝ) - 4

theorem field_inj : Function.Injective field := by
  intro i j h
  unfold field at h
  apply Fin.ext
  have he : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact_mod_cast he

theorem frozen_sum (hL : 3 ≤ L) (τ : State (Rim o)) :
    fieldOnRim (center o) τ = field (bucket τ) := by
  rw [field_sum, frozen_center o hL]
  change boundarySum (center o) τ = _
  rw [Review.code_value, four_neighbors hL]
  simp only [field,bucket,Nat.cast_ofNat]

theorem total_sum (hL : 3 ≤ L) (x : Cfg o) :
    totalAt (center o) x = field (bucket x.2) := by
  rw [← frozen_sum hL, field_sum, frozen_center o hL]
  change (∑ a ∈ near o, physical (extend (freeze x.2) x.1 a)) = _
  apply sum_congr rfl
  intro a ha
  have hn := ((on_rim o hL _).mpr ha).2
  rw [extend,dite_eq_right hn]

def plusEquiv (B : Type) [Fintype B] [DecidableEq B] : State B ≃ Finset B where
  toFun τ := univ.filter fun a => τ a = true
  invFun s a := decide (a ∈ s)
  left_inv τ := by funext a; simp
  right_inv s := by ext a; simp

theorem bucket_count (hL : 3 ≤ L) (τ : State (Rim o)) :
    (bucket τ).val = (plusEquiv (Rim o) τ).card := by
  change ((near o).filter (fun a => freeze τ a = true)).card =
    (univ.filter (fun a => τ a = true)).card
  symm
  apply card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨(on_rim o hL _).mp a.property,
      (freeze_val τ a).trans (mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro a ha
    let b : Rim o := ⟨a,(on_rim o hL a).mpr (mem_filter.mp ha).1⟩
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,(freeze_val τ b).symm.trans (mem_filter.mp ha).2⟩,rfl⟩

abbrev Fibre (o : Torus L) (k : Fin 5) := {τ : State (Rim o) // bucket τ = k}

def fibreEquiv (o : Torus L) (hL : 3 ≤ L) (k : Fin 5) :
    Fibre o k ≃ {s : Finset (Rim o) // s.card = k.val} :=
  (plusEquiv (Rim o)).subtypeEquiv fun τ => by rw [Fin.ext_iff, bucket_count hL]

theorem choose_count (o : Torus L) (hL : 3 ≤ L) (k : Fin 5) :
    Fintype.card (Fibre o k) = Nat.choose 4 k.val := by
  rw [Fintype.card_congr (fibreEquiv o hL k), Fintype.card_finset_len, rim_card o hL]

def mult : Fin 5 → ℕ := ![1,4,6,4,1]

theorem multiplicity (o : Torus L) (hL : 3 ≤ L) (k : Fin 5) :
    Fintype.card (Fibre o k) = mult k := by
  rw [choose_count o hL]
  fin_cases k <;> decide

theorem field_count (o : Torus L) (hL : 3 ≤ L) (k : Fin 5) :
    Fintype.card {τ : State (Rim o) // fieldOnRim (center o) τ = field k} = mult k := by
  rw [← multiplicity o hL]
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv fun τ => by rw [frozen_sum hL, field_inj.eq_iff]; rfl

theorem fields :
    field = ![-4,-2,0,2,4] := by
  funext k
  fin_cases k <;> norm_num [field]

theorem all_buckets (o : Torus L) (hL : 3 ≤ L) :
    Function.Surjective (bucket (o := o)) := by
  intro k
  have hp : 0 < Fintype.card (Fibre o k) := by
    rw [multiplicity o hL]; fin_cases k <;> decide
  obtain ⟨τ,he⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨τ,he⟩

end

section

/-! ## Actual configurations, labels and reversal of the centre -/
variable {L : ℕ} [NeZero L] {o : Torus L}

abbrev Label := Bool × Fin 5

def label (x : Cfg o) : Label := (x.1 (center o), bucket x.2)
abbrev opp (i : Label) : Label := (!i.1,i.2)
def rev (x : Cfg o) : Cfg o := turn (center o) x
def point (s : Bool) (τ : State (Rim o)) : Cfg o := (fun _ => s,τ)
def place (i : Label) (τ : Fibre o i.2) : Cfg o := point i.1 τ.val

theorem ten : Fintype.card Label = 10 := by simp [Label]

theorem label_place (i : Label) (τ : Fibre o i.2) :
    label (place i τ) = i := Prod.ext rfl τ.property

theorem label_onto (o : Torus L) (hL : 3 ≤ L) : Function.Surjective (label (o := o)) := by
  intro i
  obtain ⟨τ,h⟩ := all_buckets o hL i.2
  exact ⟨place i (o := o) ⟨τ,h⟩, label_place i _⟩

theorem rebuild (hL : 3 ≤ L) (x : Cfg o) : point (label x).1 x.2 = x := by
  let _ := only_center o hL
  exact Prod.ext (funext fun j => congrArg x.1 (Subsingleton.elim (center o) j)) rfl

def labelEquiv (o : Torus L) (hL : 3 ≤ L) (i : Label) :
    Fibre o i.2 ≃ {x : Cfg o // label x = i} where
  toFun τ := ⟨place i τ,label_place i τ⟩
  invFun x := ⟨x.val.2,congrArg Prod.snd x.property⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    change point i.1 x.val.2 = x.val
    exact (congrArg (fun j : Label => point j.1 x.val.2) x.property.symm).trans (rebuild hL _)

theorem label_count (o : Torus L) (hL : 3 ≤ L) (i : Label) :
    Fintype.card {x : Cfg o // label x = i} = mult i.2 := by
  rw [← Fintype.card_congr (labelEquiv o hL i), multiplicity o hL]

@[simp] theorem opp_opp (i : Label) : opp (opp i) = i := by simp [opp]
@[simp] theorem rev_rev (x : Cfg o) : rev (rev x) = x :=
  Prod.ext (Chain.inv_flip (center o) x.1) rfl

@[simp] theorem label_rev (x : Cfg o) : label (rev x) = opp (label x) :=
  Prod.ext (at_same _ _ _) rfl

theorem rev_place (hL : 3 ≤ L) (i : Label) (τ : Fibre o i.2) :
    rev (place i τ) = place (opp i) τ := by
  rw [← rebuild hL (rev _), label_rev, label_place]
  rfl

theorem label_iff_parts (hL : 3 ≤ L) (x y : Cfg o) :
    label x = label y ↔ x.1 = y.1 ∧ bucket x.2 = bucket y.2 := by
  let _ := only_center o hL
  rw [label,label,Prod.mk.injEq]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => funext fun j => by rw [Subsingleton.elim j (center o),h],
    fun h => congrFun h _⟩

end

section

/-! ## One-site resampling for an arbitrary bias -/

section Single
variable {A : Type} [Fintype A] [DecidableEq A] [Subsingleton A] (i : A)
variable {D : ℝ} (q : Chain A D)

theorem sum_pair {M : Type} [AddCommMonoid M] (x : State A) (f : State A → M) :
    ∑ y, f y = f x + f (Chain.flipAt i x) := by
  rw [Review.pair_sum i x, Chain.flipAt]
  cases he : x i
  · rw [at_self he, Bool.not_false, add_comm]
  · rw [at_self he, Bool.not_true]

theorem pi_plus (x : State A) : q.p i x = q.π (setAt i true x) := by
  have h := q.mass
  rw [Review.pair_sum i x] at h
  rw [q.ratio,h,div_one]

theorem pi_pair (x : State A) : q.π x + q.π (Chain.flipAt i x) = 1 :=
  (sum_pair i x q.π).symm.trans q.mass

include i in
theorem kernel_one (x y : State A) {t : ℝ} (ht : 0 ≤ t) :
    q.kernel t x y - q.π y = exp (-t) * ((if x = y then 1 else 0) - q.π y) := by
  have der (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun u => exp u * (q.kernel u x y - q.π y)) 0 s := by
    have h := q.backward x y hs
    have u := q.stationary hs y
    have v := q.mass
    rw [Review.pair_sum i x] at u v
    rw [Review.sum_unique_spin i,Chain.bath,pi_plus i q x,
      show 1 - q.π (setAt i true x) = q.π (setAt i false x) by linarith only [v]] at h
    apply ((hasDerivAt_exp s).mul (h.sub_const (q.π y))).congr_deriv
    rw [u]
    ring
  have c := const_of_zero _ der ht
  rw [exp_zero,one_mul,q.initial] at c
  rw [exp_neg,← c,inv_mul_cancel_left₀ (exp_pos _).ne']

theorem tv_one (x : State A) {t : ℝ} (ht : 0 ≤ t) :
    q.tv t x = exp (-t) * q.π (Chain.flipAt i x) := by
  have hn : x ≠ Chain.flipAt i x := by
    intro h
    have he := congrFun h i
    simp [Chain.flipAt] at he
  have hπ : 1 - q.π x = q.π (Chain.flipAt i x) := by linarith only [pi_pair i q x]
  rw [Chain.tv, sum_pair i x, kernel_one i q x x ht, kernel_one i q x _ ht,
    ite_eq_left rfl, ite_eq_right hn, hπ, zero_sub, mul_neg, abs_neg,
    abs_of_pos (mul_pos (exp_pos _) (q.pos _))]
  ring

end Single

end

section

/-! ## Frequencies, rates and Gibbs weights -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

def omegaAt (i : Label) : ℝ := -2 * physical i.1 * (m.h + m.J * field i.2)
def c (i : Label) : ℝ := gBeta m.β (omegaAt m i)

include hL in
theorem frequency_label (x : Cfg o) :
    frequency m (center o) x = omegaAt m (label x) := by
  rw [show x = (x.1,x.2) from rfl, freq_formula m hL]
  change -2 * physical (x.1 (center o)) * (m.h + m.J * totalAt (center o) x) = _
  rw [total_sum hL]
  rfl

theorem jump_rate (x : Cfg o) :
    (jumpXY (BallLayers.bath m hL o 1) (center o)).rate x = c m (label x) :=
  congrArg (gBeta m.β) (frequency_label m hL x)

/-- The centre-spin test precedes any comparison of rates. This includes
cross-spin coincidences of Bohr frequencies and the case β = 0. -/
theorem jump_label (x y : Cfg o) :
    (jumpXY (BallLayers.bath m hL o 1) (center o)).label x =
    (jumpXY (BallLayers.bath m hL o 1) (center o)).label y ↔ label x = label y := by
  have h := BallLayers.label_iff m hL o 1 (center o) x y
  rw [total_sum hL, total_sum hL, field_inj.eq_iff] at h
  conv_rhs => rw [label,label,Prod.mk.injEq]
  exact h

theorem c_pair (i : Label) : c m i + c m (opp i) = 1 := by
  have h : omegaAt m (opp i) = -omegaAt m i := by
    rcases i with ⟨s,k⟩
    cases s <;> simp [omegaAt,physical]
  unfold c gBeta
  rw [h, mul_neg, exp_neg]
  have hp := exp_pos (-m.β * omegaAt m i)
  field_simp
  ring

theorem c_zero (hb : m.β = 0) (i : Label) : c m i = 1/2 := by
  norm_num [c,gBeta,hb]

theorem flip_probability (x : Cfg o) :
    (BallLayers.bath m hL o 1 |>.q x.2).π (Chain.flipAt (center o) x.1) = c m (label x) := by
  let _ := only_center o hL
  let p := BallLayers.bath m hL o 1
  have hr := p.rule (center o) x.1 x.2
  change (jumpXY p (center o)).rate x = _ at hr
  rw [← jump_rate m hL, hr, pi_plus (center o) (p.q x.2)]
  have hm := (p.q x.2).mass
  rw [Review.pair_sum (center o) x.1] at hm
  unfold Chain.flipAt
  cases he : x.1 (center o)
  · rfl
  · simp only [ite_true,Bool.not_true]
    exact eq_sub_of_add_eq' hm

theorem stationary (x : Cfg o) :
    (BallLayers.bath m hL o 1 |>.q x.2).π x.1 = c m (opp (label x)) := by
  let _ := only_center o hL
  have h := pi_pair (center o) ((BallLayers.bath m hL o 1).q x.2) x.1
  rw [flip_probability m hL x] at h
  linarith only [h,c_pair m (label x)]

end

section

/-! ## Sharp extremal rates and exact classical distance -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

theorem c_lower (i : Label) : cStar m ≤ c m i := by
  have hb : |field i.2| ≤ 4 := by
    generalize i.2 = k
    fin_cases k <;> norm_num [field]
  have ha : physical i.1 * (m.h + m.J * field i.2) ≤ |m.h| + m.J * 4 := by
    apply (le_abs_self _).trans
    rw [abs_mul, physical_abs, one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos m.ferromagnetic]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb m.ferromagnetic.le)
  rw [cStar_formula, c, gBeta, omegaAt]
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add le_rfl
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ha m.beta_nonneg]

theorem c_upper (i : Label) : c m i ≤ 1 - cStar m := by
  linarith only [c_lower m (opp i), c_pair m i]

/-- Both signs of the external field, including h = 0. -/
theorem c_extremes : ∃ i : Label, c m i = cStar m ∧ c m (opp i) = 1 - cStar m := by
  suffices ∃ i : Label, c m i = cStar m by
    obtain ⟨i,h⟩ := this
    exact ⟨i,h,by linarith only [h,c_pair m i]⟩
  rcases le_or_gt 0 m.h with h|h
  · refine ⟨(true,4),?_⟩
    rw [c,gBeta,omegaAt,cStar_formula,abs_of_nonneg h]
    congr 3
    norm_num [physical, field]
    ring
  · refine ⟨(false,0),?_⟩
    rw [c,gBeta,omegaAt,cStar_formula,abs_of_neg h]
    congr 3
    norm_num [physical, field]
    ring

theorem tv_label (x : Cfg o) {t : ℝ} (ht : 0 ≤ t) :
    (ising m hL o 1 (freeze x.2)).tv t x.1 = exp (-t) * c m (label x) := by
  let _ := only_center o hL
  rw [tv_one (center o) _ _ ht, ← flip_probability m hL x]
  rfl

/-- The maximizing frozen boundary and centre can be chosen for all times. -/
theorem extremal_input (o : Torus L) :
    ∃ x : Cfg o, ∀ t : ℝ, 0 ≤ t →
      (ising m hL o 1 (freeze x.2)).tv t x.1 = (1 - cStar m) * exp (-t) := by
  obtain ⟨i,_,h⟩ := c_extremes m
  obtain ⟨x,hx⟩ := label_onto o hL (opp i)
  exact ⟨x,fun _ ht => by rw [tv_label m hL x ht,hx,h,mul_comm]⟩

theorem classical_exact (o : Torus L) {t : ℝ} (ht : 0 ≤ t) :
    classicalMax m hL o 1 t = (1 - cStar m) * exp (-t) := by
  apply le_antisymm
  · apply sup'_le
    intro τ _
    apply sup'_le
    intro x _
    rw [tv_label m hL (x,τ) ht, mul_comm]
    exact mul_le_mul_of_nonneg_right (c_upper m _) (exp_pos _).le
  · obtain ⟨x,hx⟩ := extremal_input m hL o
    rw [← hx t ht]
    exact (le_sup' (fun z => (ising m hL o 1 (freeze x.2)).tv t z) (mem_univ x.1)).trans
      ((le_classical (BallLayers.bath m hL o 1) t x.2).trans_eq
        (max_classical m hL o 1 0 le_rfl t))

end

section

/-! ## Generator on matrix-unit tests in the Heisenberg picture -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

theorem generator_one (O : Mat (Cfg o)) (u v : Cfg o) :
    generator (BallLayers.bath m hL o 1) O u v =
      (if label u = label v then c m (label u) • O (rev u) (rev v) else 0) -
      ((c m (label u) + c m (label v))/2) • O u v := by
  let _ := only_center o hL
  let p := BallLayers.bath m hL o 1
  rw [generator_entries p O u v,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Review.sum_unique_spin (center o)]
  have hz (l : Cfg o → Bool) : term (jumpZ p l) O u v = 0 :=
    z_vanish p _ _ _ _ (.inl rfl)
  simp only [jumps,hz,sum_const_zero,add_zero]
  simp only [term,gain,p,jump_label m hL,jump_rate m hL]
  rfl

theorem rev_eq (x u : Cfg o) : rev x = u ↔ x = rev u :=
  ⟨fun h => by rw [← h,rev_rev],fun h => by rw [h,rev_rev]⟩

theorem opp_inj : Function.Injective opp := Function.Involutive.injective opp_opp

theorem gain_unit (x y u v : Cfg o) (z : ℂ) :
    (if label u = label v then c m (label u) • unitEntry x y z (rev u) (rev v) else 0) =
    (if label x = label y then c m (opp (label x)) • unitEntry (rev x) (rev y) z u v
     else 0) := by
  simp only [unitEntry,rev_eq]
  by_cases hx : x = rev u
  · by_cases hy : y = rev v
    · simp [hx,hy,opp_inj.eq_iff]
    · simp [hy]
  · simp [hx]

theorem loss_unit (x y u v : Cfg o) (z : ℂ) :
    ((c m (label u) + c m (label v))/2) • unitEntry x y z u v =
    ((c m (label x) + c m (label y))/2) • unitEntry x y z u v := by
  by_cases hx : x = u
  · by_cases hy : y = v
    · rw [hx,hy]
    · simp [unitEntry,hy]
  · simp [unitEntry,hx]

theorem gen_off {x y : Cfg o} (hne : label x ≠ label y) (z : ℂ) :
    generator (BallLayers.bath m hL o 1) (unitEntry x y z) =
      (-((c m (label x) + c m (label y))/2)) • unitEntry x y z := by
  funext u v
  rw [generator_one,gain_unit,loss_unit,ite_eq_right hne,zero_sub,neg_smul]
  rfl

theorem gen_same {x y : Cfg o} (he : label x = label y) (z : ℂ) :
    generator (BallLayers.bath m hL o 1) (unitEntry x y z) =
      c m (opp (label x)) • unitEntry (rev x) (rev y) z -
      c m (label x) • unitEntry x y z := by
  funext u v
  rw [generator_one,gain_unit,loss_unit,ite_eq_left he,← he,add_self_div_two]
  rfl

end

/-- Solve the two coupled tests by separating a stationary vector
and a vector with eigenvalue -1. -/
theorem evolve_pair {W : Type} [Fintype W] (G : Op W) (X Y : Mat W)
    {a b : ℝ} (hab : a + b = 1)
    (hX : G X = b • Y - a • X) (hY : G Y = a • X - b • Y)
    {t : ℝ} (ht : 0 ≤ t) :
    evolve G t X = X + (1 - exp (-t)) • (b • Y - a • X) := by
  let V := b • Y - a • X
  have hx : G X = V := hX
  have hy : G Y = -V := hY.trans (neg_sub _ _).symm
  have hv : G V = (-1 : ℝ) • V := by
    change G (b • Y - a • X) = _
    rw [map_sub, map_smul, map_smul, hy, hx, smul_neg, sub_eq_add_neg,
      ← neg_add, add_comm (b • V), ← add_smul, hab, neg_one_smul, one_smul]
  have hz : G (X + V) = (0 : ℝ) • (X + V) := by
    rw [map_add,hx,hv,neg_one_smul,add_neg_cancel,zero_smul]
  have ht' := Review.evolve_eigen G (X+V) 0 hz ht
  rw [map_add,Review.evolve_eigen G V (-1) hv ht,mul_zero,exp_zero,one_smul,mul_neg_one] at ht'
  rw [sub_smul,one_smul,← add_sub_assoc]
  exact eq_sub_of_add_eq ht'

section

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

theorem test_off {x y : Cfg o} (hne : label x ≠ label y) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    T (BallLayers.bath m hL o 1) t (unitEntry x y z) =
      exp (-((c m (label x) + c m (label y))/2)*t) • unitEntry x y z := by
  rw [T,Review.evolve_eigen _ _ _ (gen_off m hL hne z) ht,mul_comm t]

theorem test_same {x y : Cfg o} (he : label x = label y) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    T (BallLayers.bath m hL o 1) t (unitEntry x y z) = unitEntry x y z +
      (1 - exp (-t)) • (c m (opp (label x)) • unitEntry (rev x) (rev y) z -
        c m (label x) • unitEntry x y z) := by
  have h := gen_same m hL (x := rev x) (y := rev y) (by rw [label_rev,label_rev,he]) z
  rw [label_rev,opp_opp,rev_rev,rev_rev] at h
  exact evolve_pair _ _ _ (c_pair m (label x)) (gen_same m hL he z) h ht

/-! ## Recover complex entries by duality with transposed matrix units -/

section Reading
variable {W : Type} [Fintype W] [DecidableEq W]

theorem read_unit (R : DensityMatrix W) (x y : W) (z : ℂ) :
    (functional R).read (unitEntry y x z) = (R.val x y * z).re := by
  rw [← entry_pair]
  have he : matrixOf (functional R) = R.val :=
    congrArg Subtype.val (matrix_functional R)
  rw [he]

theorem read_eq (ρ : Density W) (x y : W) (w : ℂ)
    (h : ∀ z : ℂ, ρ.read (unitEntry y x z) = (w*z).re) :
    (asMatrix ρ).val x y = w := by
  change (⟨ρ.read (unitEntry y x 1),-ρ.read (unitEntry y x Complex.I)⟩ : ℂ) = w
  rw [h,h,mul_one,Complex.mul_I_re,neg_neg]
end Reading

end

section

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

theorem real_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

theorem matrix_off (R : DensityMatrix (Cfg o)) {x y : Cfg o} (hne : label x ≠ label y)
    {t : ℝ} (ht : 0 ≤ t) :
    (Tmatrix (BallLayers.bath m hL o 1) t ht R).val x y =
      (exp (-((c m (label x) + c m (label y))/2)*t) : ℂ) * R.val x y := by
  apply read_eq (atTime (BallLayers.bath m hL o 1) t ht (functional R))
  intro z
  change (functional R).read (T (BallLayers.bath m hL o 1) t (unitEntry y x z)) = _
  rw [test_off m hL hne.symm z ht, map_smul, read_unit, smul_eq_mul,
    add_comm (c m (label y)), mul_assoc, real_mul_re]

theorem matrix_same (R : DensityMatrix (Cfg o)) {x y : Cfg o} (he : label x = label y)
    {t : ℝ} (ht : 0 ≤ t) :
    (Tmatrix (BallLayers.bath m hL o 1) t ht R).val x y = R.val x y +
      ((1 - exp (-t) : ℝ) : ℂ) *
        ((c m (opp (label x)) : ℂ) * R.val (rev x) (rev y) -
          (c m (label x) : ℂ) * R.val x y) := by
  apply read_eq (atTime (BallLayers.bath m hL o 1) t ht (functional R))
  intro z
  change (functional R).read (T (BallLayers.bath m hL o 1) t (unitEntry y x z)) = _
  rw [test_same m hL he.symm z ht,← he]
  simp only [map_add,map_smul,map_sub,read_unit,smul_eq_mul,add_mul,sub_mul,
    mul_assoc,Complex.add_re,real_mul_re,Complex.sub_re]

end

section

/-! ## The limit keeps all coherences inside a fixed field space -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

theorem label_fields (hL : 3 ≤ L) (x y : Cfg o) :
    (y.1 = x.1 ∧ ∀ j : Spin o, fieldOnRim j y.2 = fieldOnRim j x.2) ↔
    label x = label y := by
  let _ := only_center o hL
  rw [eq_comm (a := label x), label_iff_parts hL]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h j => ?_⟩
  · have e := h (center o)
    rwa [frozen_sum hL,frozen_sum hL,field_inj.eq_iff] at e
  · rw [Subsingleton.elim j (center o),frozen_sum hL,frozen_sum hL,h]

theorem matrix_limit (R : DensityMatrix (Cfg o)) (x y : Cfg o) :
    (Ximatrix (BallLayers.bath m hL o 1) R).val x y =
    if label x = label y then
      (c m (opp (label x)) : ℂ) * (R.val x y + R.val (rev x) (rev y))
    else 0 := by
  let _ := only_center o hL
  have e := PropositionFive.limit_entries m hL o 1 R x.1 y.1 x.2 y.2
  refine e.trans ?_
  by_cases he : label x = label y
  · rw [ite_eq_left ((label_fields hL x y).mpr he), ite_eq_left he,
      stationary m hL y, ← he, sum_pair (center o) x.1]
    have hx := ((label_iff_parts hL x y).mp he).1
    change _ = _ * (R.val (x.1,x.2) (y.1,y.2) +
      R.val (Chain.flipAt (center o) x.1,x.2) (Chain.flipAt (center o) y.1,y.2))
    rw [← hx]
  · rw [ite_eq_right (mt (label_fields hL x y).mp he), ite_eq_right he]

theorem convergence (R : DensityMatrix (Cfg o)) :
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      spectralDistance (Tmatrix (BallLayers.bath m hL o 1) s.val s.property R)
        (Ximatrix (BallLayers.bath m hL o 1) R)) atTop (𝓝 0) :=
  PropositionFive.limit_matrix m hL o 1 R

end

section

/-! ## Rectangular blocks of the channel, its limit and their difference -/
variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L)

abbrev Sq (o : Torus L) := Matrix (Cfg o) (Cfg o) ℂ

/-- Labels i and opp i have definitionally the same boundary index type. -/
def block (i j : Label) (M : Sq o) :
    Matrix (Fibre o i.2) (Fibre o j.2) ℂ :=
  M.submatrix (place i) (place j)

/-- Rewriting the label alone would also change the dependent row and
column types. Double reversal acts literally as the identity here. -/
@[simp] theorem block_twice (i : Label) (M : Sq o) :
    block (opp (opp i)) (opp (opp i)) M = block i i M := by
  rcases i with ⟨s,k⟩
  cases s <;> rfl

theorem block_sub (i j : Label) (M N : Sq o) :
    block i j (M-N) = block i j M - block i j N := rfl

def Y (t : ℝ) (ht : 0 ≤ t) (R : DensityMatrix (Cfg o)) : Sq o :=
  (Tmatrix (BallLayers.bath m hL o 1) t ht R).val -
    (Ximatrix (BallLayers.bath m hL o 1) R).val

variable {t : ℝ} (ht : 0 ≤ t) (R : DensityMatrix (Cfg o))

theorem block_off {i j : Label} (hne : i ≠ j) :
    block i j (Tmatrix (BallLayers.bath m hL o 1) t ht R).val =
      exp (-((c m i + c m j)/2)*t) • block i j R.val := by
  apply Matrix.ext
  intro τ υ
  have h : label (place i τ) ≠ label (place j υ) := by simpa only [label_place] using hne
  simp only [block,Matrix.submatrix_apply,matrix_off m hL R h ht,
    label_place,Matrix.smul_apply,Complex.real_smul]

theorem block_same (i : Label) :
    block i i (Tmatrix (BallLayers.bath m hL o 1) t ht R).val =
      block i i R.val + (1 - exp (-t)) •
        (c m (opp i) • block (opp i) (opp i) R.val - c m i • block i i R.val) := by
  apply Matrix.ext
  intro τ υ
  have h : label (place i τ) = label (place i υ) := by rw [label_place,label_place]
  simp only [block,Matrix.submatrix_apply,matrix_same m hL R h ht,
    label_place,rev_place hL,Matrix.smul_apply,Complex.real_smul,Matrix.add_apply,Matrix.sub_apply]

theorem limit_off {i j : Label} (hne : i ≠ j) :
    block i j (Ximatrix (BallLayers.bath m hL o 1) R).val = 0 := by
  apply Matrix.ext
  intro τ υ
  simp [block,matrix_limit,label_place,hne]

theorem limit_same (i : Label) :
    block i i (Ximatrix (BallLayers.bath m hL o 1) R).val =
      c m (opp i) • (block i i R.val + block (opp i) (opp i) R.val) := by
  apply Matrix.ext
  intro τ υ
  simp [block,matrix_limit,label_place,rev_place hL,Complex.real_smul,mul_add]

theorem Y_off {i j : Label} (hne : i ≠ j) :
    block i j (Y m hL t ht R) = exp (-((c m i + c m j)/2)*t) • block i j R.val := by
  rw [Y, block_sub, block_off m hL ht R hne, limit_off m hL R hne, sub_zero]

theorem Y_same (i : Label) :
    block i i (Y m hL t ht R) =
      exp (-t) • (c m i • block i i R.val -
        c m (opp i) • block (opp i) (opp i) R.val) := by
  rw [Y, block_sub, block_same m hL ht R i, limit_same m hL R i]
  have h : c m (opp i) = 1 - c m i := by linarith only [c_pair m i]
  rw [h]
  module

end

/-! ## The pure-input form used at the start of Appendix B -/
section Pure
variable {W U : Type}

/-- Rectangular outer product u v*. -/
def dyad (u : W → ℂ) (v : U → ℂ) : Matrix W U ℂ := Matrix.vecMulVec u (star v)

theorem dyad_apply (u : W → ℂ) (v : U → ℂ) (i : W) (j : U) :
    dyad u v i j = u i * conj (v j) := rfl

variable [Fintype W]
theorem dyad_trace (v : W → ℂ) : (dyad v v).trace = (mass v : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, dyad_apply, Complex.mul_conj,
    mass, Complex.ofReal_sum]

def pureInput (v : W → ℂ) (hv : mass v = 1) : DensityMatrix W :=
  ⟨dyad v v, Matrix.posSemidef_vecMulVec_self_star v,
    by rw [dyad_trace,hv,Complex.ofReal_one]⟩
end Pure

section

/-! ## Completeness of the ten-block coordinates -/
variable {L : ℕ} [NeZero L] {o : Torus L}

def wholeEquiv (o : Torus L) (hL : 3 ≤ L) :
    (Σ i : Label, Fibre o i.2) ≃ Cfg o :=
  (Equiv.sigmaCongrRight (labelEquiv o hL)).trans (Equiv.sigmaFiberEquiv label)

theorem whole_place (hL : 3 ≤ L) (i : Label) (τ : Fibre o i.2) :
    wholeEquiv o hL ⟨i,τ⟩ = place i τ := rfl

theorem sum_blocks (hL : 3 ≤ L) {M : Type} [AddCommMonoid M] (f : Cfg o → M) :
    ∑ x, f x = ∑ i : Label, ∑ τ : Fibre o i.2, f (place i τ) := by
  rw [← Equiv.sum_comp (wholeEquiv o hL) f, Fintype.sum_sigma]
  rfl

theorem block_ext (hL : 3 ≤ L) {M N : Sq o}
    (h : ∀ i j, block i j M = block i j N) : M = N := by
  apply Matrix.ext
  intro x y
  obtain ⟨⟨i,τ⟩,rfl⟩ := (wholeEquiv o hL).surjective x
  obtain ⟨⟨j,υ⟩,rfl⟩ := (wholeEquiv o hL).surjective y
  exact congrArg (fun H => H τ υ) (h i j)

def component (i : Label) (v : Cfg o → ℂ) (τ : Fibre o i.2) := v (place i τ)

@[simp] theorem component_twice (i : Label) (v : Cfg o → ℂ) :
    component (opp (opp i)) v = component i v := by
  rcases i with ⟨s,k⟩
  cases s <;> rfl

theorem mass_blocks (hL : 3 ≤ L) (v : Cfg o → ℂ) :
    mass v = ∑ i : Label, mass (component i v) :=
  sum_blocks hL (fun x => Complex.normSq (v x))

variable (m : Model) (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t)
variable (v : Cfg o → ℂ) (hv : mass v = 1)

theorem pure_block (i j : Label) :
    block i j (pureInput v hv).val = dyad (component i v) (component j v) := rfl

/-- Appendix B, first display in the proof of Proposition 7, off the label diagonal. -/
theorem pure_off {i j : Label} (hne : i ≠ j) :
    block i j (Y m hL t ht (pureInput v hv)) =
      exp (-((c m i + c m j)/2)*t) • dyad (component i v) (component j v) := by
  rw [Y_off m hL ht _ hne, pure_block]

/-- The other component is evaluated in the very same field space. -/
theorem pure_same (i : Label) :
    block i i (Y m hL t ht (pureInput v hv)) =
      exp (-t) • (c m i • dyad (component i v) (component i v) -
        c m (opp i) • dyad (component (opp i) v) (component (opp i) v)) := by
  rw [Y_same, pure_block, pure_block]

end

section

/-! ## Combined statement on the original ball -/
variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)

/-- The one-site model of Appendix B, for all periods starting at three.
The off-diagonal condition refers to labels. Distinct boundary vectors
of the same field may belong to the same diagonal block. -/
theorem radius_one {t : ℝ} (ht : 0 ≤ t) (R : DensityMatrix (Cfg o)) :
    let p := BallLayers.bath m hL o 1
    let X := (Ximatrix p R).val
    let M := (Tmatrix p t ht R).val
    (Fintype.card (Spin o) = 1 ∧ (near o).card = 4 ∧ Fintype.card (Rim o) = 4 ∧
      Slow.ballSize o 1 = 5) ∧
    (∀ k : Fin 5, Fintype.card (Fibre o k) = mult k) ∧
    (∀ i : Label, c m i + c m (opp i) = 1) ∧
    classicalMax m hL o 1 t = (1 - cStar m) * exp (-t) ∧
    Tendsto (fun s : Set.Ici (0 : ℝ) =>
      spectralDistance (Tmatrix p s.val s.property R) (Ximatrix p R)) atTop (𝓝 0) ∧
    (∀ i j : Label, i ≠ j →
      block i j X = 0 ∧
      block i j M = exp (-((c m i + c m j)/2)*t) • block i j R.val) ∧
    (∀ i : Label,
      block i i X = c m (opp i) • (block i i R.val + block (opp i) (opp i) R.val) ∧
      block i i M = block i i X + exp (-t) • (c m i • block i i R.val -
        c m (opp i) • block (opp i) (opp i) R.val)) := by
  refine ⟨geometry o hL, multiplicity o hL, c_pair m, classical_exact m hL o ht,
    convergence m hL R, fun _ _ hn => ⟨limit_off m hL R hn, block_off m hL ht R hn⟩,
    fun i => ⟨limit_same m hL R i, ?_⟩⟩
  apply eq_add_of_sub_eq'
  exact Y_same m hL ht R i

end

end
end IsingGraphBalls.RadiusOne
