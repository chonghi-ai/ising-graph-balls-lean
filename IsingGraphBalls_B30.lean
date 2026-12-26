import IsingGraphBalls_B07
import IsingGraphBalls_B29

/-!
# Ising graph balls. Batch 30. Diagonal transfer for higher-dimensional Davies dynamics

The higher-dimensional statement at the end of the proof of Corollary 4
in the v6 candidate, with the same constant as Batch 29.

* `energy_drop`, `supported_modes`, `component_tensor`, `support_Z` and `z_components`
  identify the jumps retained by tensor support, including coincident frequencies.
* `bath` uses exactly the frozen heat-bath family of Batch 29. `generator_eq`
  identifies its generator with the sum of the concrete Kraus contributions.
* `diagonal_transfer`, `basis_transfer`, `diagonal_comparison` work with matrices,
  the full trace norm and no reference system. `limit_entries` and `limit_uniform`
  handle possible surviving coherences and existence of the limit.
* `before_bound`, `explicit_lower`, `section_five` give the witness and both
  versions of the lower bound. The critical input is HighDim.FiniteSetCriterion.
* `no_polylog`, `no_polynomial` record two corollaries on the embedded subfamily.

Lean 4.37.1. Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false

namespace IsingGraphBalls.HighDim.Quantum
open Finset Real Gibbs Dynamics Davies Filter Topology
open scoped Classical ComplexOrder
noncomputable section
variable {d L R : ℕ}

/-! ## Full torus, nearest neighbours and single-spin energy differences -/

abbrev Full (d L : ℕ) := State (Tor d L)
abbrev SpinsOn (o : Tor d L) (R : ℕ) := Config (Core o R) (Rim o R)

theorem tor_symm (i j : Tor d L) : j ∈ torNbr i ↔ i ∈ torNbr j := by
  have h {a b : Tor d L} (hb : b ∈ torNbr a) : a ∈ torNbr b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [torNbr_proj]
    exact mem_image.mpr ⟨0,nbr_symm hx,proj_zero a⟩
  exact ⟨h,h⟩

theorem unit_radius {x : Pt d} (hx : x ∈ nbr 0) : length₁ x ≤ 1 := by
  simpa using nbr_le hx

theorem tor_degree (hl : 3 ≤ L) (i : Tor d L) : (torNbr i).card = 2*d := by
  rw [torNbr,card_image_of_injOn,nbr_card]
  exact fun _ hx _ hy he =>
    proj_inj i (by omega : 2*1 < L) (unit_radius hx) (unit_radius hy) he

theorem tor_no_loop (hl : 3 ≤ L) (i : Tor d L) : i ∉ torNbr i := by
  intro hi
  obtain ⟨x,hx,he⟩ := mem_image.mp hi
  have h := proj_inj i (by omega : 2*1 < L) (unit_radius hx)
    (by simp : length₁ (0 : Pt d) ≤ 1) (he.trans (proj_zero i).symm)
  exact not_self (0 : Pt d) (h ▸ hx)

def torSum (x : Full d L) (i : Tor d L) : ℝ := ∑ j ∈ torNbr i, physical (x j)

def crossSum [NeZero L] (x y : Full d L) := ∑ i, physical (x i) * torSum y i

theorem cross_swap [NeZero L] (x y : Full d L) : crossSum x y = crossSum y x := by
  have h (i : Tor d L) (z : Full d L) : torSum z i =
      ∑ j, if j ∈ torNbr i then physical (z j) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  simp only [crossSum,h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [tor_symm i j]
  split <;> ring

theorem flip_other {i j : Tor d L} (x : Full d L) (h : j ≠ i) :
    Chain.flipAt i x j = x j := at_ne _ _ h

theorem changed_sum [NeZero L] (j : Tor d L) (x : Full d L) (f : Tor d L → ℝ) :
    (∑ i, physical (Chain.flipAt j x i) * f i) - (∑ i, physical (x i) * f i) =
    -2 * physical (x j) * f j := by
  rw [← sum_sub_distrib,sum_eq_single j]
  · cases h : x j <;> simp [Chain.flipAt,h,physical] <;> ring
  · intro i _ hn
    rw [flip_other x hn,sub_self]
  · simp

/-- The double sum counts every unoriented nearest-neighbour bond twice. -/
def hamiltonian [NeZero L] (m : Model) (x : Full d L) :=
  -m.J/2 * crossSum x x - m.h * (∑ i, physical (x i))

def fullFreq (m : Model) (i : Tor d L) (x : Full d L) :=
  -2 * physical (x i) * (m.h + m.J * torSum x i)

theorem full_energy [NeZero L] (m : Model) (hl : 3 ≤ L) (i : Tor d L) (x : Full d L) :
    hamiltonian m x - hamiltonian m (Chain.flipAt i x) = fullFreq m i x := by
  let y := Chain.flipAt i x
  have h (z : Full d L) : crossSum y z - crossSum x z =
      -2 * physical (x i) * torSum z i := changed_sum i x (torSum z)
  have h1 := h y
  have h2 := h x
  have hn : torSum y i = torSum x i := sum_congr rfl fun b hb =>
    congrArg physical (flip_other x (show b ≠ i from fun he => tor_no_loop hl i (he ▸ hb)))
  rw [cross_swap x y,hn] at h1
  have h3 : (∑ a, physical (y a)) - (∑ a, physical (x a)) = -2*physical (x i) := by
    simpa using changed_sum i x (fun _ => 1)
  change hamiltonian m x - hamiltonian m y = _
  unfold hamiltonian fullFreq
  linear_combination m.J/2 * h1 + m.J/2 * h2 + m.h * h3

/-! ## Restriction to the graph ball and actual tensor support -/

/-- Only active spins are updated. The remaining coordinates of the ball are frozen. -/
def frequency {o : Tor d L} (m : Model) (i : Core o R) (x : SpinsOn o R) : ℝ :=
  -2 * physical (x.1 i) *
    (m.h + m.J * ∑ j ∈ torNbr i.val, torSpin (HighDim.freeze x.2) x.1 j)

/-- The field label is the sum over frozen neighbours alone. -/
def rimField {o : Tor d L} (i : Core o R) (τ : State (Rim o R)) : ℝ :=
  ∑ j ∈ torNbr i.val, if h : frozen o (R+1) j then physical (τ ⟨j,h⟩) else 0

def fillBall {o : Tor d L} (x : SpinsOn o R) (j : Tor d L) : Bool :=
  if h : active o (R+1) j then x.1 ⟨j,h⟩ else HighDim.freeze x.2 j

section Restriction
variable (m : Model) (o : Tor d L) (R : ℕ)

def readBall (x : Full d L) : SpinsOn o R :=
  (fun i => x i.val, fun j => x j.val)

def sameOutside (x y : Full d L) : Prop := ∀ a, ¬ graphBall o (R+1) a → x a = y a

def supported (M : Mat (Full d L)) : Prop :=
  ∃ N : Mat (SpinsOn o R), ∀ y x,
    M y x = if sameOutside o R y x then N (readBall o R y) (readBall o R x) else 0

def fullXY (i : Tor d L) (ω : ℝ) (a : Bool → ℂ) : Mat (Full d L) :=
  fun y x => if y = Chain.flipAt i x ∧ fullFreq m i x = ω then a (x i) else 0

def localXY (i : Core o R) (ω : ℝ) (a : Bool → ℂ) :
    Mat (SpinsOn o R) :=
  fun y x => if y = turn i x ∧ frequency m i x = ω then a (x.1 i) else 0

theorem read_eq {x y : Full d L} :
    readBall o R x = readBall o R y ↔ ∀ a, graphBall o (R+1) a → x a = y a := by
  constructor
  · intro h a ha
    by_cases g : active o (R+1) a
    · exact congrFun (congrArg Prod.fst h) ⟨a,g⟩
    · exact congrFun (congrArg Prod.snd h) ⟨a,ha,g⟩
  · intro h
    exact Prod.ext (funext fun i => h i.val i.property.1) (funext fun b => h b.val b.property.1)

theorem read_turn (i : Core o R) (x : Full d L) :
    readBall o R (Chain.flipAt i.val x) = turn i (readBall o R x) := by
  apply Prod.ext
  · change (fun j : Core o R => Chain.flipAt i.val x j.val) =
      Chain.flipAt i (fun j => x j.val)
    funext j
    by_cases e : j = i
    · subst j; simp [Chain.flipAt]
    · rw [flip_other x (show j.val ≠ i.val from fun he => e (Subtype.ext he))]
      exact (at_ne (!(x i.val)) (fun j : Core o R => x j.val) e).symm
  · exact funext fun j => flip_other x (show j.val ≠ i.val from
      fun he => j.property.2 (he.symm ▸ i.property))

theorem read_fill (x : SpinsOn o R) : readBall o R (fillBall x) = x := by
  apply Prod.ext
  · funext i
    change fillBall x i.val = _
    rw [fillBall,dite_eq_left i.property]
  · funext b
    change fillBall x b.val = _
    rw [fillBall,dite_eq_right b.property.2,HighDim.freeze,dite_eq_left b.property]

theorem read_freq (i : Core o R) (x : Full d L) :
    frequency m i (readBall o R x) = fullFreq m i.val x := by
  unfold frequency fullFreq
  let w := readBall o R x
  have h : ∑ j ∈ torNbr i.val, torSpin (HighDim.freeze w.2) w.1 j = torSum x i.val := by
    refine sum_congr rfl fun j hj => ?_
    by_cases g : active o (R+1) j
    · rw [torSpin,dite_eq_left g]
      rfl
    · have hb : frozen o (R+1) j := ⟨i.property.2 j hj,g⟩
      rw [torSpin,dite_eq_right g,HighDim.freeze,dite_eq_left hb]
      rfl
  change -2 * physical (x i.val) * (m.h + m.J * (∑ j ∈ torNbr i.val,
    torSpin (HighDim.freeze w.2) w.1 j)) = _
  rw [h]

/-- Any full configuration restricting to the specified local input gives
the very same Bohr frequency. No genericity of the field is needed. -/
theorem energy_drop [NeZero L] (hl : 3 ≤ L) (i : Core o R) (x : Full d L) :
    hamiltonian m x - hamiltonian m (Chain.flipAt i.val x) =
      frequency m i (readBall o R x) := by
  rw [full_energy m hl,read_freq]

theorem tensor_XY (i : Core o R) (ω : ℝ) (a : Bool → ℂ) (y x : Full d L) :
    fullXY m i.val ω a y x =
    if sameOutside o R y x then localXY m o R i ω a (readBall o R y) (readBall o R x) else 0 := by
  have he : sameOutside o R (Chain.flipAt i.val x) x := fun b hb =>
    flip_other x (fun h => hb (h.symm ▸ i.property.1))
  by_cases hy : sameOutside o R y x
  · have eq : readBall o R y = turn i (readBall o R x) ↔ y = Chain.flipAt i.val x := by
      rw [← read_turn,read_eq]
      constructor
      · intro h
        exact funext fun b => if hb : graphBall o (R+1) b then h b hb else (hy b hb).trans (he b hb).symm
      · exact fun h b _ => congrFun h b
    simp only [hy,ite_true,fullXY,localXY,eq,read_freq m]
    rfl
  · have h : y ≠ Chain.flipAt i.val x := fun e => hy (e.symm ▸ he)
    simp [hy,fullXY,h]

theorem free_flip {M : Mat (Full d L)} (h : supported o R M)
    {j : Tor d L} (hj : ¬ graphBall o (R+1) j) (y x : Full d L) :
    M (Chain.flipAt j y) (Chain.flipAt j x) = M y x := by
  obtain ⟨N,hn⟩ := h
  have rd (u : Full d L) : readBall o R (Chain.flipAt j u) = readBall o R u :=
    (read_eq _ _).mpr fun b hb => flip_other u (fun e => hj (e ▸ hb))
  have ex : sameOutside o R (Chain.flipAt j y) (Chain.flipAt j x) ↔ sameOutside o R y x := by
    have k (b : Tor d L) : Chain.flipAt j y b = Chain.flipAt j x b ↔ y b = x b := by
      by_cases e : b = j
      · subst b; simp [Chain.flipAt]
      · rw [flip_other y e,flip_other x e]
    exact ⟨fun u b hb => (k b).mp (u b hb),fun u b hb => (k b).mpr (u b hb)⟩
  rw [hn,hn,rd,rd,if_congr ex rfl rfl]

theorem outside_freq_change {i j : Tor d L} (hj : j ∈ torNbr i) (hne : j ≠ i) (x : Full d L) :
    fullFreq m i (Chain.flipAt j x) ≠ fullFreq m i x := by
  have hd : torSum (Chain.flipAt j x) i - torSum x i = -2 * physical (x j) := by
    rw [torSum,torSum,← sum_sub_distrib,sum_eq_single_of_mem j hj]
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
theorem support_XY (i : Tor d L) (ω : ℝ) (a : Bool → ℂ) (ha : ∀ b, a b ≠ 0)
    (hω : ∃ x, fullFreq m i x = ω) :
    supported o R (fullXY m i ω a) ↔ active o (R+1) i := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hω
    have nz : fullXY m i ω a (Chain.flipAt i x) x ≠ 0 := by simp [fullXY,hx,ha]
    have hi : graphBall o (R+1) i := by
      by_contra g
      obtain ⟨N,hn⟩ := h
      have he : ¬sameOutside o R (Chain.flipAt i x) x := by
        intro ex
        have k := ex i g
        cases e : x i <;> simp [Chain.flipAt,e] at k
      exact nz ((hn _ _).trans (ite_eq_right he))
    refine ⟨hi,?_⟩
    intro j hj
    by_contra g
    have hne : j ≠ i := fun e => g (e.symm ▸ hi)
    have ne : fullFreq m i (Chain.flipAt j x) ≠ ω :=
      hx ▸ outside_freq_change m (hj) hne x
    apply nz
    rw [← free_flip o R h g]
    simp [fullXY,ne]
  · intro hi
    exact ⟨localXY m o R ⟨i,hi⟩ ω a,tensor_XY m o R ⟨i,hi⟩ ω a⟩

def fullZ (i : Tor d L) : Mat (Full d L) :=
  fun y x => if y = x then (physical (x i) : ℂ) else 0

theorem support_Z (i : Tor d L) : supported o R (fullZ i) ↔ graphBall o (R+1) i := by
  constructor
  · intro h
    by_contra g
    have eq := free_flip o R h g (fun _ => false) (fun _ => false)
    norm_num [fullZ,Chain.flipAt,physical] at eq
  · intro hi
    let get (x : SpinsOn o R) : Bool :=
      if g : active o (R+1) i then x.1 ⟨i,g⟩ else x.2 ⟨i,hi,g⟩
    have val (x : Full d L) : get (readBall o R x) = x i := by
      unfold get
      split <;> rfl
    refine ⟨fun y x => if y = x then (physical (get x) : ℂ) else 0,?_⟩
    intro y x
    by_cases h : sameOutside o R y x
    · have e : readBall o R y = readBall o R x ↔ y = x :=
        ⟨fun he => funext fun b => if hb : graphBall o (R+1) b then
          (read_eq o R).mp he b hb else h b hb,congrArg _⟩
      simp [fullZ,h,e,val]
    · have hn : y ≠ x := by rintro rfl; exact h fun _ _ => rfl
      simp [fullZ,h,hn]

theorem modes (i : Core o R) :
    Set.range (fullFreq m i.val) = Set.range (frequency m i) := by
  ext ω
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,read_freq m o R i x⟩
  · rintro ⟨w,rfl⟩
    refine ⟨fillBall w,?_⟩
    rw [← read_freq m o R i,read_fill]

theorem pauli_support (i : Tor d L) (ω : ℝ) (hω : ω ∈ Set.range (fullFreq m i))
    (c : ℂ) (hc : c ≠ 0) :
    (supported o R (fullXY m i ω (fun _ => c)) ↔ active o (R+1) i) ∧
    (supported o R (fullXY m i ω (fun b => c * Complex.I * (physical b : ℂ))) ↔
      active o (R+1) i) := by
  refine ⟨support_XY m o R i ω _ (fun _ => hc) hω,
    support_XY m o R i ω _ ?_ hω⟩
  intro b
  apply mul_ne_zero (mul_ne_zero hc Complex.I_ne_zero)
  cases b <;> norm_num [physical]

end Restriction

section TensorZ
variable (o : Tor d L) (R : ℕ)

/-- A Z on either kind of site is the corresponding local diagonal
matrix tensored with the identity on the exterior. -/
theorem tensor_Z (i : Tor d L) (l : SpinsOn o R → Bool)
    (hl : ∀ x : Full d L, l (readBall o R x) = x i) (y x : Full d L) :
    fullZ i y x =
      if sameOutside o R y x then Z l (readBall o R y) (readBall o R x) else 0 := by
  by_cases h : sameOutside o R y x
  · have he : readBall o R y = readBall o R x ↔ y = x :=
      ⟨fun e => funext fun b => if hb : graphBall o (R+1) b then
        (read_eq o R).mp e b hb else h b hb,congrArg _⟩
    by_cases hy : y = x
    · subst y
      simp [fullZ,h,Z,signedMove,hl]
    · simp [fullZ,h,Z,signedMove,hy,Ne.symm (mt he.mp hy)]
  · have hn : y ≠ x := by rintro rfl; exact h fun _ _ => rfl
    simp [fullZ,h,hn]

theorem z_components (y x : Full d L) :
    (∀ i : Core o R, fullZ i.val y x =
      if sameOutside o R y x then
        Z (fun v : SpinsOn o R => v.1 i) (readBall o R y) (readBall o R x) else 0) ∧
    (∀ j : Rim o R, fullZ j.val y x =
      if sameOutside o R y x then
        Z (fun v : SpinsOn o R => v.2 j) (readBall o R y) (readBall o R x) else 0) :=
  ⟨fun i => tensor_Z o R i.val _ (fun _ => rfl) y x,
   fun j => tensor_Z o R j.val _ (fun _ => rfl) y x⟩

end TensorZ

/-! ## Local rates and the balanced bath on an embedded ball -/

section Rates
variable {o : Tor d L}

theorem rim_difference (i : Core o R) (x : State (Core o R)) (τ υ : State (Rim o R)) :
    (∑ j ∈ torNbr i.val, torSpin (HighDim.freeze τ) x j) -
    (∑ j ∈ torNbr i.val, torSpin (HighDim.freeze υ) x j) =
    rimField i τ - rimField i υ := by
  simp only [rimField,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  by_cases g : active o (R+1) j
  · have h : ¬ frozen o (R+1) j := fun e => e.2 g
    simp only [torSpin,dite_eq_left g,dite_eq_right h,sub_self]
  · have h : frozen o (R+1) j := ⟨i.property.2 j hj,g⟩
    simp only [torSpin,dite_eq_right g,HighDim.freeze,dite_eq_left h]

theorem mode_iff (m : Model) (i : Core o R) (x : State (Core o R)) (τ υ : State (Rim o R)) :
    frequency m i (x,τ) = frequency m i (x,υ) ↔ rimField i τ = rimField i υ := by
  have hn : -2 * physical (x i) ≠ 0 := by cases e : x i <;> norm_num [physical]
  simp only [frequency]
  rw [mul_right_inj' hn,add_right_inj,mul_right_inj' m.ferromagnetic.ne',
    ← sub_eq_zero,rim_difference,sub_eq_zero]

theorem sum_abs (hl : 3 ≤ L) (i : Core o R) (x : SpinsOn o R) :
    |∑ j ∈ torNbr i.val, torSpin (HighDim.freeze x.2) x.1 j| ≤ 2*(d:ℝ) := by
  have he (j : Tor d L) : |torSpin (HighDim.freeze x.2) x.1 j| = 1 := by
    unfold torSpin
    split <;> exact Davies.physical_abs _
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [he,sum_const,nsmul_eq_mul,mul_one,tor_degree hl]
  exact_mod_cast le_refl (2*d)

theorem rate_floor (m : Model) (hl : 3 ≤ L) (i : Core o R) (x : SpinsOn o R) :
    1 / cap d m ≤ gBeta m.β (frequency m i x) := by
  rw [cap,gBeta,frequency]
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add le_rfl
  apply exp_le_exp.mpr
  let s := ∑ j ∈ torNbr i.val, torSpin (HighDim.freeze x.2) x.1 j
  have hu : |m.h + m.J*s| ≤ |m.h| + m.J*(2*(d:ℝ)) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos m.ferromagnetic]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_abs hl i x) m.ferromagnetic.le)
  have hh : physical (x.1 i) * (m.h + m.J*s) ≤ |m.h| + m.J*(2*(d:ℝ)) := by
    apply (le_abs_self _).trans
    rw [abs_mul,Davies.physical_abs,one_mul]
    exact hu
  unfold s at hh
  linarith only [mul_le_mul_of_nonneg_left hh m.beta_nonneg]

variable [NeZero L]

/-- A flip rate is the probability of redrawing the opposite spin. -/
theorem rate_matches (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L)
    (i : Core o R) (x : State (Core o R)) (τ : State (Rim o R)) :
    gBeta m.β (frequency m i (x,τ)) = if x i then
      1 - (frozenChain m hd hL o τ).p i x else (frozenChain m hd hL o τ).p i x := by
  let u := m.β*m.h + m.β*m.J * ∑ j ∈ torNbr i.val, torSpin (HighDim.freeze τ) x j
  have he : -m.β * frequency m i (x,τ) = physical (x i) * (2*u) := by
    unfold frequency u
    ring
  rw [frozenChain,torus_heat,← logistic_tanh]
  change gBeta _ _ = if x i then 1-logistic u else logistic u
  rw [gBeta,he,logistic]
  cases e : x i
  · rw [show physical false = -1 from rfl,neg_one_mul,exp_neg]
    simp only [Bool.false_eq_true,ite_false]
    have hp := exp_pos (2*u)
    field_simp
    ring
  · simp [physical]

/-- All data are constructed from the torus. No comparison hypothesis is supplied. -/
def bath (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (κ : ℝ) (hk : 0 ≤ κ) : Bath (Core o R) (Rim o R) (cap d m) where
  q := frozenChain m hd hL o
  β := m.β
  κ := κ
  hk := hk
  hd := cap_ge d m
  freq := frequency m
  field := rimField
  same := mode_iff m
  rule := rate_matches m hd hL
  floor := rate_floor m (by omega)

end Rates

/- Match the classical equality instance used in the abstract Bath lemmas
for the frozen index type. The active site instance is unchanged. -/
abbrev rimDecEq {o : Tor d L} : DecidableEq (Rim o R) :=
  fun u v => Classical.propDecidable (u = v)

attribute [local instance high] rimDecEq

/-! ## A concrete Lindblad formula using the attained full-torus frequencies

We keep the X and Y matrices unscaled and place gβ(ω)/2 in front of
each quadratic term. Rows are output configurations, columns are inputs. -/

section Kraus
open scoped Matrix ComplexConjugate
variable [NeZero L] (m : Model) {o : Tor d L}

/-- Distinct energy differences, even when multiple rates coincide. -/
def bohr (i : Tor d L) : Finset ℝ :=
  univ.image (fun x : Full d L => hamiltonian m x - hamiltonian m (Chain.flipAt i x))

theorem bohr_mem (hl : 3 ≤ L) (i : Tor d L) (ω : ℝ) :
    ω ∈ bohr m i ↔ ω ∈ Set.range (fullFreq m i) := by
  simp only [bohr,mem_image,mem_univ,true_and,Set.mem_range,full_energy m hl]

theorem local_modes (hl : 3 ≤ L) (i : Core o R) :
    bohr m i.val = univ.image (frequency m i) := by
  ext ω
  rw [bohr_mem m hl,modes m o R i]
  simp [Set.mem_range]

theorem supported_modes (hl : 3 ≤ L) (o : Tor d L) (R : ℕ) (i : Tor d L)
    {ω : ℝ} (hw : ω ∈ bohr m i) :
    (supported o R (fullXY m i ω (fun _ => 1)) ↔ active o (R+1) i) ∧
    (supported o R (fullXY m i ω (fun b => Complex.I * (physical b : ℂ))) ↔
      active o (R+1) i) := by
  simpa only [one_mul] using
    pauli_support m o R i ω ((bohr_mem m hl i ω).mp hw) 1 one_ne_zero

def component (i : Core o R) (ω : ℝ) (a : Bool → ℂ) :=
  Matrix.of (localXY m o R i ω a)

omit [NeZero L] in
/-- The exterior Kronecker delta identifies the actual restricted jump. -/
theorem component_tensor (i : Core o R) (ω : ℝ) (a : Bool → ℂ) (y x : Full d L) :
    fullXY m i.val ω a y x =
    if sameOutside o R y x then component m i ω a (readBall o R y) (readBall o R x) else 0 :=
  tensor_XY m o R i ω a y x

def quadratic (K H : Matrix (SpinsOn o R) (SpinsOn o R) ℂ) := Kᴴ * H * K

theorem component_entry (i : Core o R) (ω : ℝ) (a : Bool → ℂ) (O : Mat (SpinsOn o R))
    (x y : SpinsOn o R) :
    quadratic (component m i ω a) (Matrix.of O) x y =
      if frequency m i x = ω ∧ frequency m i y = ω then
        conj (a (x.1 i)) * O (turn i x) (turn i y) * a (y.1 i) else 0 := by
  simp only [quadratic,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    component,Matrix.of_apply,localXY]
  by_cases hx : frequency m i x = ω <;> by_cases hy : frequency m i y = ω <;>
    simp [hx,hy,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

def jumpGain (i : Core o R) (H : Matrix (SpinsOn o R) (SpinsOn o R) ℂ) :=
  ∑ ω ∈ bohr m i.val, (gBeta m.β ω / 2) •
    (quadratic (component m i ω (fun _ => 1)) H +
     quadratic (component m i ω (fun b => Complex.I * (physical b : ℂ))) H)

theorem gain_eq (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (κ : ℝ) (hk : 0 ≤ κ)
    (i : Core o R) (O : Mat (SpinsOn o R)) (x y : SpinsOn o R) :
    jumpGain m i (Matrix.of O) x y = spectralGain (bath m hd hL o κ hk) i O x y := by
  rw [jumpGain,local_modes m (by omega),Matrix.sum_apply,spectralGain]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Matrix.smul_apply,Matrix.add_apply,component_entry,bath]
  by_cases h : frequency m i x = ω ∧ frequency m i y = ω
  · simp only [ite_eq_left h,map_one,one_mul,mul_one,map_mul,Complex.conj_I,
      Complex.conj_ofReal,pauliX,pauliY,perm,Complex.real_smul,Complex.ofReal_mul]
    congr 1
    linear_combination -(↑(physical (x.1 i)) * ↑(physical (y.1 i)) *
      O (turn i x) (turn i y)) * Complex.I_sq
  · simp [h]
end Kraus

section Concrete
open scoped Matrix
variable [NeZero L] (m : Model) {o : Tor d L}

theorem gain_unit (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (i : Core o R) :
    jumpGain m i 1 = Matrix.diagonal (fun x => (gBeta m.β (frequency m i x) : ℂ)) := by
  ext x y
  rw [← eye_matrix,gain_eq m hd hL 0 le_rfl,balanced_gain]
  by_cases h : x = y
  · subst y
    simp [gain,eye,jumpXY,bath,Complex.real_smul]
  · simp [gain,eye,jumpXY,bath,h]

/-- Both anticommutator contributions are computed from the same gain. -/
def flipPart (i : Core o R) (H : Matrix (SpinsOn o R) (SpinsOn o R) ℂ) :=
  jumpGain m i H - (1/2:ℝ) • (jumpGain m i 1 * H + H * jumpGain m i 1)

def zPart (κ : ℝ) (l : SpinsOn o R → Bool) (H : Matrix (SpinsOn o R) (SpinsOn o R) ℂ) :=
  κ • (Z l * H * (Z l)ᴴ - H)

/-- Restricted dissipative generator on observables. The two dephasing sums
cover the active sites and the frozen sites exactly once. -/
def dissipator (κ : ℝ) (H : Matrix (SpinsOn o R) (SpinsOn o R) ℂ) :=
  (∑ i : Core o R, flipPart m i H) +
  ((∑ i : Core o R, zPart κ (fun x => x.1 i) H) +
   (∑ j : Rim o R, zPart κ (fun x => x.2 j) H))

theorem flip_entry (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (κ : ℝ) (hk : 0 ≤ κ)
    (i : Core o R) (O : Mat (SpinsOn o R)) (x y : SpinsOn o R) :
    flipPart m i (Matrix.of O) x y =
      spectralGain (bath m hd hL o κ hk) i O x y -
      ((gBeta m.β (frequency m i x) + gBeta m.β (frequency m i y))/2) • O x y := by
  rw [flipPart,gain_unit m hd hL,Matrix.sub_apply,gain_eq m hd hL κ hk,
    Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_add]
  ring

theorem z_entry (κ : ℝ) (l : SpinsOn o R → Bool) (O : Mat (SpinsOn o R)) (x y : SpinsOn o R) :
    zPart κ l (Matrix.of O) x y =
      κ • ((physical (l x)*physical (l y)) • O x y - O x y) := by
  rw [zPart,Matrix.smul_apply,Matrix.sub_apply]
  exact congrArg (fun a : ℂ => κ • (a - O x y)) (pauli_Z l O x y)

theorem generator_eq (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (κ : ℝ) (hk : 0 ≤ κ)
    (O : Mat (SpinsOn o R)) :
    Matrix.of (generator (bath m hd hL o κ hk) O) = dissipator m κ (Matrix.of O) := by
  apply Matrix.ext
  intro x y
  apply (restricted_generator (bath m hd hL o κ hk) O x y).trans
  unfold lindbladEntry dissipator
  simp only [Matrix.add_apply,Matrix.sum_apply,flip_entry m hd hL κ hk,z_entry]
  rfl

theorem generator_ode (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (κ : ℝ) (hk : 0 ≤ κ)
    (O : Mat (SpinsOn o R)) (t : ℝ) (x y : SpinsOn o R) :
    let p := bath m hd hL o κ hk
    HasDerivAt (fun s => T p s O x y)
      (dissipator m κ (Matrix.of (T p t O)) x y) t := by
  dsimp only
  rw [← generator_eq m hd hL κ hk]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (left_deriv (generator (bath m hd hL o κ hk)) O t) x) y

/-- Complex trace pairing, for all matrix observables. -/
theorem duality (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (κ : ℝ) (hk : 0 ≤ κ)
    {t : ℝ} (ht : 0 ≤ t) (ρ : DensityMatrix (SpinsOn o R)) (O : Mat (SpinsOn o R)) :
    let p := bath m hd hL o κ hk
    ((Tmatrix p t ht ρ).val * Matrix.of O).trace = (ρ.val * Matrix.of (T p t O)).trace :=
  Audit.trace_duality _ ht ρ O

end Concrete

/-! ## From diagonal density matrices to conditional heat-bath kernels -/

section DiagonalLaw
variable {W : Type} [Fintype W]

/-- Matrix entries, with no assumption of a product distribution. -/
def HasLaw (ρ : DensityMatrix W) (μ : W → ℝ) : Prop :=
  ∀ i j, ρ.val i j = if i = j then (μ i : ℂ) else 0

theorem law_read [DecidableEq W] {ρ : DensityMatrix W} {μ : W → ℝ} (h : HasLaw ρ μ) (O : Mat W) :
    (functional ρ).read O = ∑ i, μ i * (O i i).re := by
  change pairing ρ.val O = _
  rw [pairing_entries]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp [h i i]
  · intro j _ hj
    rw [h j i,ite_eq_right hj,zero_mul,Complex.zero_re]
  · simp

theorem read_law (ρ : Density W) (μ : W → ℝ)
    (h : ∀ O : Mat W, ρ.read O = ∑ i, μ i * (O i i).re) : HasLaw (asMatrix ρ) μ := by
  intro i j
  change (⟨ρ.read (unitEntry j i 1),-ρ.read (unitEntry j i Complex.I)⟩ : ℂ) = _
  rw [h,h]
  simp only [unitEntry,apply_ite Complex.re,Complex.zero_re,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  by_cases e : i = j <;> apply Complex.ext <;> simp [e]

theorem basis_law (x : W) :
    HasLaw (asMatrix (pureAt x)) (fun y => if y = x then 1 else 0) := by
  apply read_law
  intro O
  simp [pure_read]

end DiagonalLaw

section Transfer
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}

/-- The frozen marginal does not move. Each initial interior is propagated
with the chain indexed by its own boundary. -/
def transport (w : Weights A B) (μ : Config A B → ℝ) (u : Config A B) :=
  ∑ x, μ (x,u.2) * w u.2 x u.1

theorem transport_read {ρ : DensityMatrix (Config A B)} {μ : Config A B → ℝ}
    (hρ : HasLaw ρ μ) (w : Weights A B) (F : Mat (Config A B) → Mat (Config A B))
    (hf : ∀ O x τ, F O (x,τ) (x,τ) = ∑ z, w τ x z • O (z,τ) (z,τ))
    (O : Mat (Config A B)) :
    (functional ρ).read (F O) = ∑ u, transport w μ u * (O u u).re := by
  apply (law_read hρ (F O)).trans
  simp only [Config,Fintype.sum_prod_type,transport,hf,Complex.re_sum,Complex.smul_re,
    smul_eq_mul,mul_sum,sum_mul]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

variable (p : Bath A B D)

theorem diagonal_evolution {ρ : DensityMatrix (Config A B)} {μ : Config A B → ℝ}
    (hρ : HasLaw ρ μ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (Tmatrix p t ht ρ) (transport (transition p t) μ) := by
  apply read_law
  intro O
  exact transport_read hρ _ (T p t) (fun H x τ => Davies.diagonal p H ht x τ) O

theorem diagonal_equilibrium {ρ : DensityMatrix (Config A B)} {μ : Config A B → ℝ}
    (hρ : HasLaw ρ μ) :
    HasLaw (Ximatrix p ρ) (fun u => (∑ x, μ (x,u.2)) * (p.q u.2).π u.1) := by
  apply read_law
  intro O
  have h := transport_read hρ (equilibrium p) (limitMap p)
    (fun H x τ => Davies.diagonal_limit p H x τ) O
  simpa only [transport,equilibrium,sum_mul] using! h

/-- This is the full trace norm of the Hermitian difference, without a factor 1/2. -/
theorem basis_error {t : ℝ} (ht : 0 ≤ t) (x : State A) (τ : State B) :
    let ρ := asMatrix (pureAt (x,τ))
    spectralDistance (Tmatrix p t ht ρ) (Ximatrix p ρ) = 2 * (p.q τ).tv t x := by
  dsimp only
  rw [← spectral_error p ht,functional_matrix,twice_tv p ht]

end Transfer

/-! ## Sharp diagonal comparison, taking the supremum over actual density matrices -/

section DiagonalOptimum
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {D : ℝ}
variable (p : Bath A B D)

/-- Full trace norm on the system, with no external reference system. -/
def error (t : ℝ) (ht : 0 ≤ t) (ρ : DensityMatrix (Config A B)) :=
  spectralDistance (Tmatrix p t ht ρ) (Ximatrix p ρ)

def matrixDistance (t : ℝ) (ht : 0 ≤ t) := sSup (Set.range (error p t ht))

def diagonalErrors (t : ℝ) (ht : 0 ≤ t) : Set ℝ :=
  {a | ∃ (ρ : DensityMatrix (Config A B)) (μ : Config A B → ℝ),
    HasLaw ρ μ ∧ error p t ht ρ = a}

theorem matrix_eq {t : ℝ} (ht : 0 ≤ t) : matrixDistance p t ht = distance p t :=
  (matrix_supremum p ht).symm

theorem error_le {t : ℝ} (ht : 0 ≤ t) (ρ : DensityMatrix (Config A B)) :
    error p t ht ρ ≤ matrixDistance p t ht := by
  rw [matrix_eq,error,← spectral_error p ht]
  exact state_le_distance p ht _

theorem diagonal_upper {t : ℝ} (ht : 0 ≤ t) {ρ : DensityMatrix (Config A B)}
    {μ : Config A B → ℝ} (hρ : HasLaw ρ μ) :
    error p t ht ρ ≤ 2 * classical p t := by
  rw [error,← spectral_error p ht]
  apply trace_le
  intro O ho
  have he : (functional ρ).read (T p t O) = (functional ρ).read (cq p t O) := by
    rw [law_read hρ,law_read hρ]
    apply sum_congr rfl
    rintro ⟨x,τ⟩ _
    simp only [Davies.diagonal p O ht,cq,liftWeights,transition,ite_true]
  have hh := (functional ρ).test (classical_remainder p O ho t)
  rw [map_sub] at hh
  change |(functional ρ).read (T p t O) - (functional ρ).read (limitMap p O)| ≤ _
  rw [he]
  exact hh

theorem basis_max {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : State A, ∃ τ : State B,
      error p t ht (asMatrix (pureAt (x,τ))) = 2 * classical p t := by
  obtain ⟨τ,_,hτ⟩ := exists_mem_eq_sup' univ_nonempty (fun τ => (p.q τ).distance t)
  obtain ⟨x,_,hx⟩ := exists_mem_eq_sup' univ_nonempty ((p.q τ).tv t)
  refine ⟨x,τ,?_⟩
  rw [classical,hτ,Chain.distance,hx]
  exact basis_error p ht x τ

/-- Maximizing over all diagonal mixed states gives exactly twice the
worst frozen-boundary TV distance. One basis projection suffices. -/
theorem diagonal_maximum {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest (diagonalErrors p t ht) (2 * classical p t) := by
  obtain ⟨x,τ,h⟩ := basis_max p ht
  refine ⟨⟨_,_,basis_law (x,τ),h⟩,?_⟩
  rintro a ⟨ρ,μ,hρ,rfl⟩
  exact diagonal_upper p ht hρ

theorem full_lower {t : ℝ} (ht : 0 ≤ t) :
    2 * classical p t ≤ matrixDistance p t ht := by
  obtain ⟨x,τ,h⟩ := basis_max p ht
  exact h.symm.trans_le (error_le p ht (asMatrix (pureAt (x,τ))))

/-- The half-time is defined using the matrix supremum at nonnegative times. -/
def halfTimes : Set ℝ := {t | ∃ ht : 0 ≤ t, matrixDistance p t ht ≤ 1/2}
def quantumTime := sInf (halfTimes p)

theorem halfTimes_eq : halfTimes p = halfSet p := by
  ext t
  simp only [halfTimes,halfSet,Set.mem_ofPred_eq,matrix_eq,exists_prop]

theorem time_eq : quantumTime p = halfTime p := by
  rw [quantumTime,halfTimes_eq,halfTime]

theorem times_nonempty : (halfTimes p).Nonempty :=
  (halfTimes_eq p).symm ▸ halfSet_nonempty p

theorem time_transfer (τ : State B) : Slow.mixTime (p.q τ) (1/4) ≤ quantumTime p := by
  refine le_csInf (times_nonempty p) ?_
  rintro t ⟨ht,hd⟩
  refine csInf_le (s:=Slow.mixSet (p.q τ) (1/4)) ⟨0,fun _ h => h.1⟩ ⟨ht,?_⟩
  apply (le_classical p t τ).trans
  linarith only [full_lower p ht,hd]

end DiagonalOptimum

/-! ## The diagonal comparison and the limit for the high-dimensional ball -/

section Embedded
variable [NeZero L] (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L)
variable (o : Tor d L) (κ : ℝ) (hk : 0 ≤ κ)

/-- The cap and the clock convention are exactly those of Batch 29. -/
def classicalMax (t : ℝ) := univ.sup' univ_nonempty
  (fun τ => (frozenChain m hd hL o τ).distance t)

def quantumDistance (t : ℝ) (ht : 0 ≤ t) := matrixDistance (bath m hd hL o κ hk) t ht

def ballTime := quantumTime (bath m hd hL o κ hk)

theorem diagonal_transfer {t : ℝ} (ht : 0 ≤ t) {ρ : DensityMatrix (SpinsOn o R)}
    {μ : SpinsOn o R → ℝ} (hρ : HasLaw ρ μ) :
    let p := bath m hd hL o κ hk
    HasLaw (Tmatrix p t ht ρ)
      (fun u => ∑ x, μ (x,u.2) * (frozenChain m hd hL o u.2).kernel t x u.1) ∧
    HasLaw (Ximatrix p ρ)
      (fun u => (∑ x, μ (x,u.2)) * (frozenChain m hd hL o u.2).π u.1) :=
  ⟨diagonal_evolution _ hρ ht,diagonal_equilibrium _ hρ⟩

theorem basis_transfer {t : ℝ} (ht : 0 ≤ t) (x : State (Core o R)) (τ : State (Rim o R)) :
    let p := bath m hd hL o κ hk
    let ρ := asMatrix (pureAt (x,τ))
    spectralDistance (Tmatrix p t ht ρ) (Ximatrix p ρ) =
      2 * (frozenChain m hd hL o τ).tv t x := basis_error _ ht x τ

theorem diagonal_comparison {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest (diagonalErrors (bath m hd hL o κ hk) t ht)
      (2 * classicalMax m hd hL o t) ∧
    2 * classicalMax m hd hL o t ≤ quantumDistance m hd hL o κ hk t ht :=
  by
    have he : classical (bath m hd hL o κ hk) t = classicalMax m hd hL o t := by
      unfold classical classicalMax
      exact congrArg (univ.sup' univ_nonempty)
        (show (fun τ => ((bath m hd hL o κ hk).q τ).distance t) =
          (fun τ => (frozenChain m hd hL o τ).distance t) from rfl)
    rw [← he]
    exact ⟨diagonal_maximum _ ht,full_lower _ ht⟩

/-- At zero dephasing the limit may keep coherences within a boundary-field
class. At positive dephasing the two boundary configurations must agree. -/
theorem limit_entries (ρ : DensityMatrix (SpinsOn o R)) (u v : State (Core o R))
    (τ υ : State (Rim o R)) :
    (Ximatrix (bath m hd hL o κ hk) ρ).val (u,τ) (v,υ) =
      if v = u ∧ (∀ i : Core o R, rimField i υ = rimField i τ) ∧ (κ = 0 ∨ υ = τ) then
        ((frozenChain m hd hL o υ).π v : ℂ) * ∑ x, ρ.val (x,τ) (x,υ) else 0 := by
  rw [Audit.xi_entries]
  exact if_congr (and_congr_right fun _ => memory_iff (bath m hd hL o κ hk) υ τ) rfl rfl

/-- Uniform convergence implies convergence for each input. Negative times
are not used in the matrix supremum. -/
theorem limit_uniform :
    Tendsto (fun t => if h : 0 ≤ t then quantumDistance m hd hL o κ hk t h else 0)
      atTop (𝓝 0) := by
  apply (convergence (bath m hd hL o κ hk)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dite_eq_left ht,quantumDistance,matrix_eq]

theorem time_exists : ∃ t : ℝ, ∃ ht : 0 ≤ t, quantumDistance m hd hL o κ hk t ht ≤ 1/2 :=
  times_nonempty (bath m hd hL o κ hk)

theorem time_formula : ballTime m hd hL o κ hk =
    sInf {t : ℝ | ∃ ht : 0 ≤ t, quantumDistance m hd hL o κ hk t ht ≤ 1/2} := rfl

theorem fixed_boundary (τ : State (Rim o R)) :
    Slow.mixTime (frozenChain m hd hL o τ) (1/4) ≤ ballTime m hd hL o κ hk :=
  time_transfer (bath m hd hL o κ hk) τ

end Embedded

/-! ## The higher-dimensional conclusion of Section 5 -/

section SlowMixing

/-- At the paper's test time the classical center witness transfers with factor two. -/
theorem test_lower [NeZero L] (hd : 2 ≤ d) (m : Model) (h : m.h = 0)
    (hL : 2*R+5 ≤ L) (o : Tor d L) (κ : ℝ) (hk : 0 ≤ κ) :
    2 * (mag d m R - 1/4^(R+1)) ≤
      quantumDistance m (by omega) hL o κ hk (testTime d R) (testTime_pos (by omega) R).le := by
  let p := bath m (by omega) hL o κ hk
  have hh : mag d m R - 1/4^(R+1) ≤ (p.q ⊥).distance (testTime d R) :=
    embedded_witness hd m h hL o
  exact (mul_le_mul_of_nonneg_left (hh.trans (le_classical p _ ⊥)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (full_lower p (testTime_pos (by omega) R).le)

/-- Pointwise certificate. At any time strictly below the stated bound some
basis projection with the all-minus boundary has trace-norm error above 1/2. -/
theorem before_bound [NeZero L] (hd : 2 ≤ d) (m : Model) {βc : ℝ} (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J βc) (hb : βc ≤ m.β)
    (hL : 2*R+5 ≤ L) (o : Tor d L) (κ : ℝ) (hk : 0 ≤ κ) {t : ℝ} (ht : 0 ≤ t)
    (hu : t < max (log (4/3)) (HighDim.rate d * R / log ((R:ℝ)+2))) :
    ∃ x : State (Core o R), 1/2 <
      error (bath m (by omega) hL o κ hk) t ht (asMatrix (pureAt (x,⊥))) := by
  let q := frozenChain m (by omega) hL o ⊥
  have hq : t < Slow.mixTime q (1/4) :=
    hu.trans_le (HighDim.explicit_lower hd m h fc hb hL o)
  have hf : 1/4 < q.distance t := by
    by_contra! ht'
    exact hq.not_ge (csInf_le (s:=Slow.mixSet q (1/4)) ⟨0,fun _ he => he.1⟩ ⟨ht,ht'⟩)
  obtain ⟨x,_,hx⟩ := exists_mem_eq_sup' univ_nonempty (q.tv t)
  rw [Chain.distance,hx] at hf
  refine ⟨x,?_⟩
  rw [error,basis_error _ ht]
  change 1/2 < 2 * q.tv t x
  linarith only [hf]

/-- No change to the classical constant. This also covers R = 0, as well
as the endpoints β = βc, L = 2R+5 and κ = 0. -/
theorem explicit_lower [NeZero L] (hd : 2 ≤ d) (m : Model) {βc : ℝ} (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J βc) (hb : βc ≤ m.β)
    (hL : 2*R+5 ≤ L) (o : Tor d L) (κ : ℝ) (hk : 0 ≤ κ) :
    max (log (4/3)) (HighDim.rate d * R / log ((R:ℝ)+2)) ≤
      ballTime m (by omega) hL o κ hk :=
  (HighDim.explicit_lower hd m h fc hb hL o).trans
    (fixed_boundary m (by omega) hL o κ hk ⊥)

/-- The constant is chosen before the model, the embedded ball and the
nonnegative dephasing rate. All quantifiers in the higher-dimensional statement of §5. -/
theorem section_five (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (m : Model) (βc : ℝ), m.h = 0 → FiniteSetCriterion d m.J βc → βc ≤ m.β →
    ∀ R : ℕ, 1 ≤ R → ∀ L : ℕ, ∀ hL : 2*R+5 ≤ L,
      letI : NeZero L := ⟨by omega⟩
      ∀ (o : Tor d L) (κ : ℝ) (hk : 0 ≤ κ),
        c * R / log ((R:ℝ)+2) ≤ ballTime m (by omega) hL o κ hk := by
  refine ⟨HighDim.rate d,HighDim.rate_pos (by omega),?_⟩
  intro m βc h fc hb R _ L hL
  let : NeZero L := ⟨by omega⟩
  intro o κ hk
  exact (le_max_right _ _).trans (explicit_lower hd m h fc hb hL o κ hk)

end SlowMixing

/-! ## Consequences on the embedded subfamily alone -/

section Volume
variable [NeZero L]

def volume (o : Tor d L) (R : ℕ) := (univ.filter (graphBall o (R+1))).card

theorem volume_pos (o : Tor d L) (R : ℕ) : 0 < volume o R :=
  card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,(origin o R).property.1⟩⟩

theorem volume_le (o : Tor d L) (R : ℕ) : volume o R ≤ L^d := by
  apply (card_filter_le _ _).trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem log_volume (o : Tor d L) (R : ℕ) : 1 ≤ log ((volume o R:ℝ)+2) := by
  have he : exp 1 ≤ 3 := by
    have h : exp (1/8) ≤ 8/7 :=
      (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).trans
        (by norm_num)
    rw [show (1:ℝ) = (8:ℕ)*(1/8) by norm_num,exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le h 8).trans (by norm_num)
  apply (le_log_iff_exp_le (by positivity)).mpr
  have h : 1 ≤ volume o R := volume_pos o R
  exact he.trans (by linarith [show (1:ℝ) ≤ volume o R by exact_mod_cast h])

/-- It is enough to consider the smallest allowed side length. -/
theorem log_volume_le (o : Tor d L) (h : L = 2*R+5) :
    log ((volume o R:ℝ)+2) ≤ (3*(d:ℝ)+2)*log ((R:ℝ)+2) := by
  have hv : (volume o R:ℝ) ≤ (L:ℝ)^d := by exact_mod_cast volume_le o R
  have hr : (0:ℝ) ≤ R := by positivity
  have hl : (L:ℝ) ≤ ((R:ℝ)+2)^3 := by
    rw [h]
    push_cast
    nlinarith [sq_nonneg (R:ℝ),show 0 ≤ (R:ℝ)^3 by positivity]
  have hp : 1 ≤ ((R:ℝ)+2)^(3*d) := one_le_pow₀ (by linarith)
  have hh := hv.trans (pow_le_pow_left₀ (by positivity) hl d)
  rw [← pow_mul] at hh
  have hw : (volume o R:ℝ)+2 ≤ ((R:ℝ)+2)^(3*d+2) := by
    rw [pow_add]
    have hz : (3:ℝ) ≤ ((R:ℝ)+2)^2 := by nlinarith
    linarith only [hh,hp,mul_le_mul_of_nonneg_left hz (show 0 ≤ ((R:ℝ)+2)^(3*d) by positivity)]
  apply (log_le_log (by positivity) hw).trans
  rw [log_pow]
  push_cast
  exact le_rfl

end Volume

theorem beats_power (hd : 1 ≤ d) (k : ℕ) (C : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ C*((3*(d:ℝ)+2)*log ((R:ℝ)+2))^k <
      HighDim.rate d * R / log ((R:ℝ)+2) := by
  have hp := HighDim.rate_pos hd
  have hs := Slow.slowRate_pos
  obtain ⟨R,hR,h⟩ := Slow.beats_log_power k
    (C*(3*(d:ℝ)+2)^k*Slow.slowRate / (HighDim.rate d * 6^k))
  refine ⟨R,hR,?_⟩
  have he := mul_lt_mul_of_pos_left h (div_pos hp hs)
  convert he using 1
  · simp only [mul_pow]
    field_simp
  · field_simp

section Obstructions
variable (d : ℕ) (hd : 2 ≤ d) (m : Model) (κ : ℝ) (hk : 0 ≤ κ)

def Polylog : Prop :=
  ∃ (p C : ℝ), 0 ≤ p ∧ 0 < C ∧
    ∀ (R : ℕ), 1 ≤ R → ∀ (L : ℕ) [NeZero L] (hL : 2*R+5 ≤ L) (o : Tor d L),
      ballTime m (by omega) hL o κ hk ≤ C * log ((volume o R:ℝ)+2)^p

def PolynomialBound : Prop :=
  ∃ (C p γ : ℝ), 0 < C ∧ 0 ≤ p ∧ 0 < γ ∧
    ∀ (R : ℕ), 1 ≤ R → ∀ (L : ℕ) [NeZero L] (hL : 2*R+5 ≤ L) (o : Tor d L)
      (t : ℝ) (ht : 0 ≤ t), quantumDistance m (by omega) hL o κ hk t ht ≤
        C * (volume o R:ℝ)^p * exp (-γ*t)

theorem no_polylog {βc : ℝ} (h : m.h = 0) (fc : FiniteSetCriterion d m.J βc)
    (hb : βc ≤ m.β) : ¬ Polylog d hd m κ hk := by
  rintro ⟨p,C,_,hC,hu⟩
  obtain ⟨k,hk'⟩ := exists_nat_gt p
  obtain ⟨R,hR,hr⟩ := beats_power (d:=d) (by omega) k C
  let L := 2*R+5
  let : NeZero L := ⟨by unfold L; omega⟩
  let o : Tor d L := 0
  have hl := (le_max_right _ _).trans (explicit_lower hd m h fc hb
    (show 2*R+5 ≤ L from le_rfl) o κ hk)
  have ht := rpow_le_rpow_of_exponent_le (log_volume o R) hk'.le
  rw [rpow_natCast] at ht
  have hw := ht.trans (pow_le_pow_left₀ (zero_le_one.trans (log_volume o R))
    (log_volume_le o rfl) k)
  exact (not_le.mpr hr) (hl.trans ((hu R hR L le_rfl o).trans (mul_le_mul_of_nonneg_left hw hC.le)))

theorem polynomial_to_log (hr : PolynomialBound d hd m κ hk) : Polylog d hd m κ hk := by
  obtain ⟨C,p,γ,hC,hp,hγ,hu⟩ := hr
  let a := |log (2*C)| + p + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨1,a/γ,zero_le_one,div_pos ha hγ,?_⟩
  intro R hR L _ hL o
  rw [rpow_one]
  let b : ℝ := volume o R
  let t := a/γ * log (b+2)
  have hb : 0 < b := Nat.cast_pos.mpr (volume_pos o R)
  have hl : 1 ≤ log (b+2) := log_volume o R
  have ht : 0 ≤ t := mul_nonneg (div_pos ha hγ).le (zero_le_one.trans hl)
  rw [ballTime,time_eq]
  apply half_le _ ht
  rw [← matrix_eq _ ht]
  apply (hu R hR L hL o t ht).trans
  change C * b^p * exp (-γ*t) ≤ _
  have he : -γ*t = -(a*log (b+2)) := by unfold t; field_simp
  have h1 := mul_le_mul_of_nonneg_right (log_le_log hb (by linarith : b ≤ b+2)) hp
  have h2 := mul_le_mul_of_nonneg_left hl (abs_nonneg (log (2*C)))
  have h3 : log (2*C) + log b*p + -γ*t ≤ 0 := by
    rw [he]; unfold a
    linarith only [h1,h2,le_abs_self (log (2*C)),hl]
  have h4 := exp_le_one_iff.mpr h3
  rw [exp_add,exp_add,exp_log (by positivity),← rpow_def_of_pos hb] at h4
  linarith only [h4]

theorem no_polynomial {βc : ℝ} (h : m.h = 0) (fc : FiniteSetCriterion d m.J βc)
    (hb : βc ≤ m.β) : ¬ PolynomialBound d hd m κ hk :=
  fun hr => no_polylog d hd m κ hk h fc hb (polynomial_to_log d hd m κ hk hr)

end Obstructions

end
end IsingGraphBalls.HighDim.Quantum
