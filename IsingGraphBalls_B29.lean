import IsingGraphBalls_B05
import Mathlib.Data.Sym.Card

/-!
# Ising graph balls. Batch 29. Zero-field slow mixing in arbitrary dimension

Final paragraph of Section 4 of the v6 candidate. For d ≥ 2 the only
critical-point input is the explicit supremum property `FiniteSetCriterion`.
The magnetization and time constants are uniform in J, β, R, o and L.

* `active_iff`, `frozen_iff`, `identifyEdges`: actual graph balls, including L = 2R+5.
* `sphere_bound`, `edge_count`, `edge_power`: two counts with the same exponent.
* `phi_ge_one`, `mag_edge`: critical endpoint, single-edge tilt and Holley comparison.
* `path_count`, `path_tail`: unrestricted walks and the numerical tail.
* `rate_one`, `torus_propagation`, `embedded_witness`: the heat bath on the actual sites.
* `explicit_lower`: a single lower bound for all R, even R = 0.
* `section_four`: positive dimension-only constants with all quantifiers.

The scan recursion, Poisson summation, TV iteration and relabelling lemmas
are the dimension-independent results of Batch 05.
Lean 4.37.1. Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

set_option autoImplicit false
namespace IsingGraphBalls.HighDim
open Finset Real Gibbs Dynamics Filter Topology
noncomputable section
variable {d L R : ℕ}

section LatticeGeometry

/-! ## Lattice steps, taxicab balls and counting -/

abbrev Pt (d : ℕ) := Fin d → ℤ
abbrev Tor (d L : ℕ) := Fin d → ZMod L
abbrev Dir (d : ℕ) := Fin d × Bool

def length₁ (x : Pt d) := ∑ i, (x i).natAbs

def step (x : Pt d) (j : Dir d) : Pt d :=
  fun i => if i = j.1 then x i + (if j.2 then 1 else -1) else x i

def nbr (x : Pt d) := univ.image (step x)

variable {x y : Pt d}

theorem step_inj (x : Pt d) : Function.Injective (step x) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have h := congrFun he i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [step] at h ⊢
  · cases b <;> simp [step,hij] at h

theorem nbr_card (x : Pt d) : (nbr x).card = 2*d := by
  rw [nbr,card_image_of_injective _ (step_inj x)]
  simp [Nat.mul_comm]

theorem step_ne (x : Pt d) (j : Dir d) : step x j ≠ x := by
  intro h
  have he := congrFun h j.1
  cases b : j.2 <;> simp [step,b] at he

theorem not_self (x : Pt d) : x ∉ nbr x := by
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  exact step_ne x j e

theorem step_back (x : Pt d) (j : Dir d) : step (step x j) (j.1,!j.2) = x := by
  funext i
  by_cases e : i = j.1 <;> cases b : j.2 <;> simp [step,e,b]

theorem nbr_symm (h : y ∈ nbr x) : x ∈ nbr y := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨_,mem_univ _,step_back x j⟩

@[simp] theorem length_zero : length₁ (0 : Pt d) = 0 := by simp [length₁]

theorem coord_le (x : Pt d) (i : Fin d) : (x i).natAbs ≤ length₁ x :=
  single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem length_zero_iff : length₁ x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,by rintro rfl; exact length_zero⟩
  funext i
  have hh := coord_le x i
  change x i = 0
  omega

theorem step_length (x : Pt d) (i : Fin d) (b : Bool) :
    length₁ (step x (i,b)) + (x i).natAbs =
      length₁ x + (x i + (if b then 1 else -1)).natAbs := by
  unfold length₁
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => (x j).natAbs) (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, (step x (i,b) j).natAbs =
      ∑ j ∈ univ.erase i, (x j).natAbs :=
    sum_congr rfl fun j hj => by simp [step,(mem_erase.mp hj).1]
  rw [h]
  simp only [step,ite_true]
  omega

theorem nbr_le (h : y ∈ nbr x) : length₁ y ≤ length₁ x + 1 := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h
  have hh := step_length x i b
  split at hh <;> omega

theorem inward (hx : x ≠ 0) : ∃ y ∈ nbr x, length₁ y + 1 = length₁ x := by
  obtain ⟨i,h⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hx (funext H)
  let b := decide (x i < 0)
  refine ⟨_,mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩,?_⟩
  have hh := step_length x i b
  simp only [b,decide_eq_true_eq] at hh ⊢
  split at hh <;> omega

theorem outward (hd : 1 ≤ d) (x : Pt d) : ∃ y ∈ nbr x, length₁ y = length₁ x + 1 := by
  let i : Fin d := ⟨0,hd⟩
  let b := decide (0 ≤ x i)
  refine ⟨_,mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩,?_⟩
  have hh := step_length x i b
  simp only [b,decide_eq_true_eq] at hh ⊢
  split at hh <;> omega

def diamond (d R : ℕ) : Finset (Pt d) :=
  (Fintype.piFinset (fun _ : Fin d => Icc (-(R:ℤ)) (R:ℤ))).filter (fun x => length₁ x ≤ R)

@[simp] theorem mem_diamond : x ∈ diamond d R ↔ length₁ x ≤ R := by
  rw [diamond,mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩
  intro i
  have := coord_le x i
  rw [mem_Icc]
  omega

theorem origin_in (d R : ℕ) : (0 : Pt d) ∈ diamond d R := by simp

def sphere (d R : ℕ) := (diamond d R).filter (fun x => length₁ x = R)

@[simp] theorem mem_sphere : x ∈ sphere d R ↔ length₁ x = R := by
  rw [sphere,mem_filter,mem_diamond]
  omega

/-- A sign vector together with the multiset of coordinate occurrences. -/
def parts (x : Pt d) : Multiset (Fin d) :=
  ∑ i, Multiset.replicate (x i).natAbs i

theorem parts_count (x : Pt d) (i : Fin d) :
    (parts x).count i = (x i).natAbs := by
  let C : Multiset (Fin d) →+ ℕ :=
    { toFun := Multiset.count i
      map_zero' := by simp
      map_add' := fun _ _ => Multiset.count_add _ _ _ }
  change C (∑ j, Multiset.replicate (x j).natAbs j) = _
  rw [map_sum]
  simp [C,Multiset.count_replicate]

def encode (x : ↥(sphere d R)) : (Fin d → Bool) × Sym (Fin d) R :=
  (fun i => decide (x.val i < 0), ⟨parts x.val,by
    rw [parts,Multiset.card_sum]
    simp only [Multiset.card_replicate]
    exact mem_sphere.mp x.property⟩)

theorem encode_inj : Function.Injective (encode (d:=d) (R:=R)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hb := congrFun (congrArg Prod.fst h) i
  have he : parts x.val = parts y.val := congrArg (fun t => t.2.val) h
  have hn := congrArg (Multiset.count i) he
  rw [parts_count,parts_count] at hn
  simp only [encode,decide_eq_decide] at hb
  omega

theorem sphere_bound (hd : 1 ≤ d) (R : ℕ) :
    (sphere d R).card ≤ 2^d * Nat.choose (R+d-1) (d-1) := by
  have h := Fintype.card_le_of_injective (encode (d:=d) (R:=R)) encode_inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Sym.card_sym_eq_choose,Fintype.card_fin] at h
  rw [Nat.add_comm d R,Nat.choose_symm_of_eq_add (b:=d-1) (by omega : R+d-1 = R+(d-1))] at h
  exact h

def links (s : Finset (Pt d)) := s.biUnion (fun x => (nbr x).image (fun y => (x,y)))
def innerBonds (s : Finset (Pt d)) := (links s).filter (fun e => e.2 ∈ s)
def outgoing (s : Finset (Pt d)) := (links s).filter (fun e => e.2 ∉ s)

variable {s : Finset (Pt d)} {e : Pt d × Pt d}

theorem mem_links : e ∈ links s ↔ e.1 ∈ s ∧ e.2 ∈ nbr e.1 := by
  rcases e with ⟨a,b⟩
  simp [links]

theorem mem_inner : e ∈ innerBonds s ↔ e.1 ∈ s ∧ e.2 ∈ s ∧ e.2 ∈ nbr e.1 := by
  simp only [innerBonds,mem_filter,mem_links]
  tauto

theorem mem_outgoing : e ∈ outgoing s ↔ e.1 ∈ s ∧ e.2 ∉ s ∧ e.2 ∈ nbr e.1 := by
  simp only [outgoing,mem_filter,mem_links]
  tauto

theorem outgoing_levels (he : e ∈ outgoing (diamond d R)) :
    length₁ e.1 = R ∧ length₁ e.2 = R+1 := by
  obtain ⟨h,k,hk⟩ := mem_outgoing.mp he
  have := nbr_le hk
  rw [mem_diamond] at h k
  omega

theorem links_bound (s : Finset (Pt d)) : (links s).card ≤ 2*d*s.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ s, 2*d := sum_le_sum fun x _ => card_image_le.trans (nbr_card x).le
    _ = _ := by simp [Nat.mul_comm]

theorem edge_count (hd : 1 ≤ d) (R : ℕ) :
    (outgoing (diamond d R)).card ≤ 2*d*(sphere d R).card ∧
    2*d*(sphere d R).card ≤ 2*d*(2^d * Nat.choose (R+d-1) (d-1)) := by
  refine ⟨?_,Nat.mul_le_mul_left _ (sphere_bound hd R)⟩
  apply le_trans _ (links_bound (sphere d R))
  apply card_le_card
  intro e he
  exact mem_links.mpr ⟨mem_sphere.mpr (outgoing_levels he).1,(mem_outgoing.mp he).2.2⟩


/-- Once one absolute coordinate is omitted, it is forced by the radius.
This second encoding gives a smaller polynomial bound uniform in R. -/
theorem sphere_power (hd : 1 ≤ d) (R : ℕ) :
    (sphere d R).card ≤ 2^d * (R+1)^(d-1) := by
  let i : Fin d := ⟨0,hd⟩
  let t := univ.erase i
  let f : ↥(sphere d R) → (Fin d → Bool) × (↥t → Fin (R+1)) :=
    fun a => (fun j => decide (a.val j < 0), fun j =>
      ⟨(a.val j.val).natAbs, Nat.lt_succ_of_le ((coord_le a.val j.val).trans
        (mem_sphere.mp a.property).le)⟩)
  have hf : Function.Injective f := by
    intro a b e
    have hn (j : Fin d) (hj : j ∈ t) : (a.val j).natAbs = (b.val j).natAbs :=
      congrArg Fin.val (congrFun (congrArg Prod.snd e) ⟨j,hj⟩)
    have he : ∑ j ∈ t, (a.val j).natAbs = ∑ j ∈ t, (b.val j).natAbs :=
      sum_congr rfl hn
    have ha : (∑ j ∈ t, (a.val j).natAbs) + (a.val i).natAbs = R :=
      (sum_erase_add _ _ (mem_univ i)).trans (mem_sphere.mp a.property)
    have hb : (∑ j ∈ t, (b.val j).natAbs) + (b.val i).natAbs = R :=
      (sum_erase_add _ _ (mem_univ i)).trans (mem_sphere.mp b.property)
    apply Subtype.ext
    funext j
    have hsign := congrFun (congrArg Prod.fst e) j
    simp only [f,decide_eq_decide] at hsign
    have hh : (a.val j).natAbs = (b.val j).natAbs := by
      by_cases hj : j = i
      · subst j; omega
      · exact hn j (mem_erase.mpr ⟨hj,mem_univ _⟩)
    omega
  have he := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,t,card_erase_of_mem (mem_univ i),card_univ] using he

def edgeFactor (d : ℕ) := 2*d*2^d

theorem edgeFactor_pos (hd : 1 ≤ d) : 0 < edgeFactor d := by
  have : 0 < d := hd
  unfold edgeFactor
  positivity

theorem edge_power (hd : 1 ≤ d) (R : ℕ) :
    (outgoing (diamond d R)).card ≤ edgeFactor d * (R+1)^(d-1) := by
  apply (edge_count hd R).1.trans
  rw [edgeFactor,mul_assoc (2*d)]
  exact Nat.mul_le_mul_left _ (sphere_power hd R)

theorem edgeFactor_le (d : ℕ) : edgeFactor d ≤ 2^(2*d) := by
  have ht : 2*d ≤ 2^d := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [pow_succ]
      by_cases h : d = 0
      · subst d; decide
      · omega
  rw [edgeFactor,two_mul d,pow_add]
  rw [two_mul] at ht
  exact Nat.mul_le_mul_right _ ht

/-! ## Graph balls on the torus and the exact embedded chart -/

section Chart
variable (o : Tor d L)

def proj (x : Pt d) : Tor d L := fun i => o i + (x i : ZMod L)

def torNbr (z : Tor d L) := (nbr (0 : Pt d)).image (proj z)

theorem step_add (x : Pt d) (j : Dir d) :
    step x j = x + step 0 j := by
  funext i
  by_cases h : i = j.1 <;> simp [step,h]

theorem torNbr_proj (x : Pt d) : torNbr (proj o x) = (nbr x).image (proj o) := by
  unfold torNbr nbr
  rw [image_image,image_image]
  apply image_congr
  intro j _
  funext i
  simp only [Function.comp_apply,proj,step_add x j,Pi.add_apply,Int.cast_add,add_assoc]

@[simp] theorem proj_zero : proj o 0 = o := by ext i; simp [proj]

def graphBall : ℕ → Tor d L → Prop
  | 0, z => z = o
  | n+1, z => graphBall n z ∨ ∃ w, graphBall n w ∧ z ∈ torNbr w

theorem ball_iff (z : Tor d L) (r : ℕ) :
    graphBall o r z ↔ ∃ x : Pt d, length₁ x ≤ r ∧ proj o x = z := by
  induction r generalizing z with
  | zero =>
    rw [graphBall]
    simp only [Nat.le_zero,length_zero_iff,exists_eq_left,proj_zero]
    exact eq_comm
  | succ r ih =>
    rw [graphBall]
    constructor
    · rintro (h | ⟨w,hw,hz⟩)
      · obtain ⟨x,hx,he⟩ := (ih _).mp h
        exact ⟨x,hx.trans (Nat.le_succ _),he⟩
      · obtain ⟨x,hx,rfl⟩ := (ih _).mp hw
        rw [torNbr_proj] at hz
        obtain ⟨y,hy,he⟩ := mem_image.mp hz
        exact ⟨y,(nbr_le hy).trans (Nat.succ_le_succ hx),he⟩
    · rintro ⟨x,hx,rfl⟩
      by_cases h : length₁ x ≤ r
      · exact Or.inl ((ih _).mpr ⟨x,h,rfl⟩)
      have hn : x ≠ 0 := by rintro rfl; simp at h
      obtain ⟨y,hy,e⟩ := inward hn
      refine Or.inr ⟨proj o y,(ih _).mpr ⟨y,by omega,rfl⟩,?_⟩
      rw [torNbr_proj]
      exact mem_image.mpr ⟨x,nbr_symm hy,rfl⟩

theorem proj_inj {k : ℕ} (hL : 2*k < L) (hx : length₁ x ≤ k) (hy : length₁ y ≤ k)
    (he : proj o x = proj o y) : x = y := by
  funext i
  have hi : (x i : ZMod L) = (y i : ZMod L) :=
    add_left_cancel (congrFun he i : o i + (x i : ZMod L) = o i + (y i : ZMod L))
  have hv := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ L).mp hi)
  have h₁ := (coord_le x i).trans hx
  have h₂ := (coord_le y i).trans hy
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega)
  omega

theorem edge_chart (hL : 2*R+5 ≤ L) (hx : length₁ x ≤ R+1) (hy : length₁ y ≤ R+2) :
    proj o y ∈ torNbr (proj o x) ↔ y ∈ nbr x := by
  rw [torNbr_proj]
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  have hh := nbr_le hz
  exact proj_inj o (k:=R+2) (by omega) (by omega) hy he ▸ hz

theorem proj_mem (hL : 2*R+5 ≤ L) (hx : length₁ x ≤ R+2) :
    graphBall o (R+1) (proj o x) ↔ length₁ x ≤ R+1 := by
  rw [ball_iff]
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨z,hz,e⟩
  exact (proj_inj o (k:=R+2) (by omega) (by omega) hx e) ▸ hz

def active (r : ℕ) (z : Tor d L) := graphBall o r z ∧ ∀ w ∈ torNbr z, graphBall o r w
def frozen (r : ℕ) (z : Tor d L) := graphBall o r z ∧ ¬ active o r z

theorem active_proj (hx : length₁ x ≤ R) : active o (R+1) (proj o x) := by
  refine ⟨(ball_iff o _ _).mpr ⟨x,by omega,rfl⟩,?_⟩
  intro w hw
  rw [torNbr_proj] at hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact (ball_iff o _ _).mpr ⟨y,(nbr_le hy).trans (Nat.succ_le_succ hx),rfl⟩

theorem active_iff (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (z : Tor d L) :
    active o (R+1) z ↔ graphBall o R z := by
  constructor
  · rintro ⟨hz,hw⟩
    obtain ⟨x,hx,rfl⟩ := (ball_iff o _ _).mp hz
    obtain ⟨y,hy,e⟩ := outward hd x
    have he : proj o y ∈ torNbr (proj o x) := by
      rw [torNbr_proj]
      exact mem_image_of_mem _ hy
    have := (proj_mem o hL (x:=y) (by omega)).mp (hw _ he)
    exact (ball_iff o _ _).mpr ⟨x,by omega,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := (ball_iff o _ _).mp h
    exact active_proj o hx

theorem active_local (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (hx : length₁ x ≤ R+1) :
    active o (R+1) (proj o x) ↔ x ∈ diamond d R := by
  rw [active_iff o hd hL,ball_iff,mem_diamond]
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨z,hz,he⟩
  exact (proj_inj o (k:=R+1) (by omega) (by omega) hx he) ▸ hz

theorem frozen_iff (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (z : Tor d L) :
    frozen o (R+1) z ↔ ∃ x ∈ sphere d (R+1), proj o x = z := by
  constructor
  · rintro ⟨hz,hn⟩
    obtain ⟨x,hx,rfl⟩ := (ball_iff o _ _).mp hz
    have hh : ¬ length₁ x ≤ R := fun h => hn (active_proj o h)
    exact ⟨x,mem_sphere.mpr (by omega),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hh := mem_sphere.mp hx
    refine ⟨(ball_iff o _ _).mpr ⟨x,hh.le,rfl⟩,?_⟩
    rw [active_local o hd hL hh.le,mem_diamond]
    omega

abbrev Core (R : ℕ) := {z : Tor d L // active o (R+1) z}
abbrev Rim (R : ℕ) := {z : Tor d L // frozen o (R+1) z}

instance [NeZero L] : Fintype (Core o R) := by classical exact Subtype.fintype _
instance [NeZero L] : Fintype (Rim o R) := by classical exact Subtype.fintype _

def identify (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) : ↥(diamond d R) ≃ Core o R :=
  Equiv.ofBijective (fun x => ⟨proj o x.val,active_proj o (mem_diamond.mp x.property)⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (proj_inj o (by omega : 2*R < L) (mem_diamond.mp x.property)
        (mem_diamond.mp y.property) (congrArg Subtype.val h))
    · intro z
      obtain ⟨x,hx,he⟩ := (ball_iff o _ _).mp ((active_iff o hd hL z.val).mp z.property)
      exact ⟨⟨x,mem_diamond.mpr hx⟩,Subtype.ext he⟩)

theorem project_rim (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (he : e ∈ outgoing (diamond d R)) :
    frozen o (R+1) (proj o e.2) :=
  (frozen_iff o hd hL _).mpr ⟨_,mem_sphere.mpr (outgoing_levels he).2,rfl⟩

end Chart

end LatticeGeometry

/-! ## Projected outgoing edges and boundary sites -/

section ProjectedEdges
variable (o : Tor d L)

/-- Edges have one specified orientation, from the active region to its complement. -/
abbrev TorEdge (R : ℕ) := {e : Tor d L × Tor d L //
    active o (R+1) e.1 ∧ ¬ active o (R+1) e.2 ∧ e.2 ∈ torNbr e.1}

def identifyEdges (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) :
    ↥(outgoing (diamond d R)) ≃ TorEdge o R := by
  let f : ↥(outgoing (diamond d R)) → TorEdge o R := fun e =>
    ⟨(proj o e.val.1,proj o e.val.2),active_proj o (outgoing_levels e.property).1.le,
      (project_rim o hd hL e.property).2,by
        rw [torNbr_proj]
        exact mem_image_of_mem _ (mem_outgoing.mp e.property).2.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have he : (proj o a.val.1,proj o a.val.2) = (proj o b.val.1,proj o b.val.2) :=
      congrArg Subtype.val h
    have ha := outgoing_levels a.property
    have hb := outgoing_levels b.property
    exact Subtype.ext (Prod.ext
      (proj_inj o (by omega : 2*R < L) ha.1.le hb.1.le (congrArg Prod.fst he))
      (proj_inj o (by omega : 2*(R+1) < L) ha.2.le hb.2.le (congrArg Prod.snd he)))
  · rintro ⟨⟨a,b⟩,ha,hb,hab⟩
    change active o (R+1) a at ha
    change ¬ active o (R+1) b at hb
    change b ∈ torNbr a at hab
    obtain ⟨x,hx,rfl⟩ := (ball_iff o _ _).mp ((active_iff o hd hL a).mp ha)
    rw [torNbr_proj] at hab
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hab
    have h : (x,y) ∈ outgoing (diamond d R) :=
      mem_outgoing.mpr ⟨mem_diamond.mpr hx,fun he => hb (active_proj o (mem_diamond.mp he)),hy⟩
    exact ⟨⟨(x,y),h⟩,rfl⟩

theorem torEdge_card (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) :
    Nat.card (TorEdge o R) = (outgoing (diamond d R)).card := by
  rw [Nat.card_congr (identifyEdges o hd hL).symm,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem rim_iff_edge (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (z : Tor d L) :
    frozen o (R+1) z ↔ ∃ e ∈ outgoing (diamond d R), proj o e.2 = z := by
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := (frozen_iff o hd hL z).mp hz
    have he := mem_sphere.mp hy
    obtain ⟨x,hxy,hx⟩ := inward (x:=y) (fun h => by rw [h,length_zero] at he; omega)
    exact ⟨(x,y),mem_outgoing.mpr ⟨mem_diamond.mpr (by change length₁ x ≤ R; omega),
      fun h => by have : length₁ y ≤ R := mem_diamond.mp h; omega,nbr_symm hxy⟩,rfl⟩
  · rintro ⟨e,he,rfl⟩
    exact project_rim o hd hL he

end ProjectedEdges

/-! ## Counting all nearest-neighbour walks, including backtracking

A walk of length n is extended constantly after time n. The extension
makes the direction-word parametrization a literal bijection. -/

abbrev Walk (x : Pt d) (n : ℕ) := {w : ℕ → Pt d // w 0 = x ∧
    (∀ k, k < n → w (k+1) ∈ nbr (w k)) ∧ ∀ k, n ≤ k → w (k+1) = w k}

section WalkCount
variable {n : ℕ}

def traceWalk (x : Pt d) (u : Fin n → Dir d) : ℕ → Pt d
  | 0 => x
  | k+1 => if hk : k < n then step (traceWalk x u k) (u ⟨k,hk⟩) else traceWalk x u k

def realize (x : Pt d) (u : Fin n → Dir d) : Walk x n :=
  ⟨traceWalk x u,rfl,by
    intro k hk
    rw [traceWalk,dite_eq_left hk]
    exact mem_image_of_mem _ (mem_univ _),by
    intro k hk
    rw [traceWalk,dite_eq_right (not_lt.mpr hk)]⟩

theorem walk_bijective (x : Pt d) (n : ℕ) :
    Function.Bijective (realize x (n:=n)) := by
  constructor
  · intro u v he
    have hw : traceWalk x u = traceWalk x v := congrArg Subtype.val he
    funext i
    have hi := congrFun hw (i.val+1)
    rw [traceWalk,traceWalk,dite_eq_left i.isLt,dite_eq_left i.isLt,hw] at hi
    exact step_inj _ hi
  · intro w
    have hh (i : Fin n) : ∃ j : Dir d, step (w.val i.val) j = w.val (i.val+1) := by
      obtain ⟨j,_,hj⟩ := mem_image.mp (w.property.2.1 i.val i.isLt)
      exact ⟨j,hj⟩
    choose u hu using hh
    refine ⟨u,Subtype.ext ?_⟩
    change traceWalk x u = w.val
    funext k
    induction k with
    | zero => exact w.property.1.symm
    | succ k ih =>
      rw [traceWalk,ih]
      split
      · next hk => exact hu ⟨k,hk⟩
      · next hk => exact (w.property.2.2 k (le_of_not_gt hk)).symm

theorem path_count (x : Pt d) (n : ℕ) : Nat.card (Walk x n) = (2*d)^n := by
  rw [Nat.card_congr (Equiv.ofBijective _ (walk_bijective x n)).symm,
    Nat.card_eq_fintype_card,Fintype.card_fun]
  simp [Dir,Nat.mul_comm]

end WalkCount

section Static

/-! ## Free Gibbs states and the finite-set criterion in dimension d -/

abbrev Spins (s : Finset (Pt d)) := State ↥s
abbrev OutsideD (d : ℕ) := Pt d → Bool
def fixed (d : ℕ) (b : Bool) : OutsideD d := fun _ => b

variable {s : Finset (Pt d)} {x : Pt d} {e : Pt d × Pt d}

def siteBool (σ : Spins s) (x : Pt d) : Bool := if hx : x ∈ s then σ ⟨x,hx⟩ else false
def valAt (σ : Spins s) (x : Pt d) : ℝ := physical (siteBool σ x)

theorem val_in (σ : Spins s) (hx : x ∈ s) :
    valAt σ x = physical (σ ⟨x,hx⟩) := by simp [valAt,siteBool,hx]

/-- The factor 1/2 accounts for the two orientations of internal bonds. -/
def freeLog (b : ℝ) (σ : Spins s) :=
  b/2 * ∑ e ∈ innerBonds s, valAt σ e.1 * valAt σ e.2

def freeZ (b : ℝ) (s : Finset (Pt d)) := ∑ σ : Spins s, exp (freeLog b σ)

def freeLaw (b : ℝ) (σ : Spins s) := exp (freeLog b σ) / freeZ b s

def corr (b : ℝ) (s : Finset (Pt d)) (x : Pt d) :=
  ∑ σ : Spins s, freeLaw b σ * (valAt σ 0 * valAt σ x)

def phi (J β : ℝ) (s : Finset (Pt d)) : ℝ :=
  ∑ e ∈ outgoing s, Real.tanh (β*J) * corr (β*J) s e.1

theorem freeZ_pos (b : ℝ) (s : Finset (Pt d)) : 0 < freeZ b s :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem freeLaw_pos (b : ℝ) (σ : Spins s) : 0 < freeLaw b σ :=
  div_pos (exp_pos _) (freeZ_pos _ _)

theorem free_total (b : ℝ) (s : Finset (Pt d)) : ∑ σ : Spins s, freeLaw b σ = 1 := by
  simp only [freeLaw,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (freeZ_pos b s).ne'

theorem continuous_phi (J : ℝ) (s : Finset (Pt d)) : Continuous fun β => phi J β s := by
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
def FiniteSetCriterion (d : ℕ) (J βc : ℝ) : Prop :=
  IsLUB {b : ℝ | 0 ≤ b ∧ ∃ s : Finset (Pt d), 0 ∈ s ∧ phi J b s < 1} βc

def AtOrAbove (d : ℕ) (m : Model) : Prop := ∀ s : Finset (Pt d), 0 ∈ s → 1 ≤ phi m.J m.β s

/-- The endpoint is included by finite-volume continuity. -/
theorem phi_ge_one (m : Model) {βc : ℝ} (crit : FiniteSetCriterion d m.J βc)
    (hβ : βc ≤ m.β) : AtOrAbove d m := by
  intro s h0
  by_contra! h
  have ho : IsOpen {b : ℝ | phi m.J b s < 1} := isOpen_lt (continuous_phi _ _) continuous_const
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp ho m.β h
  have hm : m.β + ε/2 ∈ Metric.ball m.β ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have he : m.β + ε/2 ≤ βc :=
    crit.1 (show m.β + ε/2 ∈ {b : ℝ | 0 ≤ b ∧ ∃ s : Finset (Pt d), 0 ∈ s ∧ phi m.J b s < 1}
      from ⟨by linarith [m.beta_nonneg],s,h0,hb hm⟩)
  linarith

/-! ## A one-edge tilt -/

def reverseSpin (σ : Spins s) : Spins s := fun i => !(σ i)

theorem rev_twice (s : Finset (Pt d)) : Function.Involutive (reverseSpin (s:=s)) := by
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
  obtain ⟨h₁,h₂,_⟩ := mem_inner.mp he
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

def tilt (b : ℝ) (x : Pt d) (σ : Spins s) : ℝ :=
  freeLaw b σ * (1 + Real.tanh b * valAt σ x)

def tiltZ (b : ℝ) (s : Finset (Pt d)) : ℝ := freeZ b s * ((exp b + exp (-b))/2)

theorem tiltZ_pos (b : ℝ) (s : Finset (Pt d)) : 0 < tiltZ b s :=
  mul_pos (freeZ_pos b s) (by positivity)

theorem tilt_exp (b : ℝ) (x : Pt d) (σ : Spins s) :
    tilt b x σ = exp (freeLog b σ + b * valAt σ x) / tiltZ b s := by
  have hz := freeZ_pos b s
  have he := add_pos (exp_pos b) (exp_pos (-b))
  rw [tilt,freeLaw,tiltZ,Real.tanh_eq,exp_add]
  unfold valAt physical
  split
  · rw [mul_one]
    field_simp
    ring
  · rw [mul_neg_one]
    field_simp
    ring

theorem tilt_pos (b : ℝ) (x : Pt d) (σ : Spins s) : 0 < tilt b x σ := by
  rw [tilt_exp]
  exact div_pos (exp_pos _) (tiltZ_pos _ _)

theorem tilt_total (b : ℝ) (hx : x ∈ s) : ∑ σ : Spins s, tilt b x σ = 1 := by
  have eq (σ : Spins s) :
      tilt b x σ = freeLaw b σ + Real.tanh b * (freeLaw b σ * valAt σ x) := by
    unfold tilt; ring
  simp only [eq,sum_add_distrib,← mul_sum,free_total,free_zero b hx,mul_zero,add_zero]

/-- The magnetization obtained by tilting a single outgoing edge is
exactly the corresponding term of the finite-set function. -/
theorem tilt_identity (b : ℝ) (h0 : (0:Pt d) ∈ s) (x : Pt d) :
    ∑ σ : Spins s, tilt b x σ * valAt σ 0 = Real.tanh b * corr b s x := by
  have eq (σ : Spins s) :
      tilt b x σ * valAt σ 0 = freeLaw b σ * valAt σ 0 +
        Real.tanh b * (freeLaw b σ * (valAt σ 0 * valAt σ x)) := by unfold tilt; ring
  simp only [eq,sum_add_distrib,← mul_sum,free_zero b h0,zero_add,corr]

/-! ## Arbitrary exterior spins, and comparison with the plus boundary -/

def score (m : Model) (η : OutsideD d) (σ : Spins s) :=
  freeLog (m.β*m.J) σ + m.β*m.h * ∑ x ∈ s, valAt σ x +
    m.β*m.J * ∑ e ∈ outgoing s, valAt σ e.1 * physical (η e.2)

def weight (m : Model) (η : OutsideD d) (σ : Spins s) := exp (score m η σ)
def partition (m : Model) (s : Finset (Pt d)) (η : OutsideD d) := ∑ σ : Spins s, weight m η σ
def law (m : Model) (η : OutsideD d) (σ : Spins s) := weight m η σ / partition m s η
def magnetization (m : Model) (s : Finset (Pt d)) (η : OutsideD d) :=
  ∑ σ : Spins s, law m η σ * valAt σ 0

theorem partition_pos (m : Model) (s : Finset (Pt d)) (η : OutsideD d) :
    0 < partition m s η := sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem law_pos (m : Model) (η : OutsideD d) (σ : Spins s) :
    0 < law m η σ := div_pos (exp_pos _) (partition_pos _ _ _)

theorem law_total (m : Model) (s : Finset (Pt d)) (η : OutsideD d) :
    ∑ σ : Spins s, law m η σ = 1 := by
  simp only [law,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (partition_pos _ _ _).ne'

theorem score_plus (m : Model) (h : m.h = 0) (σ : Spins s) :
    score m (fixed d true) σ =
      freeLog (m.β*m.J) σ + m.β*m.J * ∑ e ∈ outgoing s, valAt σ e.1 := by
  simp [score,h,fixed,physical]

theorem weight_flip (m : Model) (h : m.h = 0) (σ : Spins s) :
    weight m (fixed d false) (reverseSpin σ) = weight m (fixed d true) σ := by
  rw [weight,weight,score_plus m h,score,h,mul_zero,zero_mul,add_zero,freeLog_reverse]
  congr 2
  apply congrArg (fun a : ℝ => m.β*m.J * a)
  apply sum_congr rfl
  intro a ha
  rw [val_reverse σ (mem_outgoing.mp ha).1]
  simp [fixed,physical]

theorem magnetization_flip (m : Model) (h : m.h = 0) (h₀ : (0:Pt d) ∈ s) :
    magnetization m s (fixed d false) = -magnetization m s (fixed d true) := by
  have he : partition m s (fixed d false) = partition m s (fixed d true) :=
    (Fintype.sum_equiv ((rev_twice s).toPerm _) (weight m (fixed d true)) (weight m (fixed d false))
      (fun σ => (weight_flip m h σ).symm)).symm
  unfold magnetization
  rw [← sum_neg_distrib]
  symm
  refine Fintype.sum_equiv ((rev_twice s).toPerm _) _ _ ?_
  intro σ
  change -(law m (fixed d true) σ * valAt σ 0) =
    law m (fixed d false) (reverseSpin σ) * valAt (reverseSpin σ) 0
  rw [law,law,he,weight_flip m h,val_reverse σ h₀,mul_neg]

theorem phys_mono : Monotone physical := by
  intro a b h
  cases a <;> cases b <;> norm_num [physical] at *
  exact Bool.noConfusion (Bool.le_iff_imp.mp h rfl)

theorem val_mono (x : Pt d) : Monotone (fun σ : Spins s => valAt σ x) := by
  intro σ τ h
  apply phys_mono
  by_cases hx : x ∈ s
  · simpa only [siteBool,dite_eq_left hx] using h ⟨x,hx⟩
  · simp [siteBool,hx]

theorem modular (σ τ : Spins s) (hx : x ∈ s) :
    valAt σ x + valAt τ x = valAt (σ ⊓ τ) x + valAt (σ ⊔ τ) x := by
  simp only [val_in _ hx,Pi.inf_apply,Pi.sup_apply]
  cases σ ⟨x,hx⟩ <;> cases τ ⟨x,hx⟩ <;> norm_num [physical]

theorem super_bond (σ τ : Spins s) (hx : x ∈ s) {y : Pt d} (hy : y ∈ s) :
    valAt σ x * valAt σ y + valAt τ x * valAt τ y ≤
      valAt (σ ⊓ τ) x * valAt (σ ⊓ τ) y + valAt (σ ⊔ τ) x * valAt (σ ⊔ τ) y := by
  simp only [val_in _ hx,val_in _ hy,Pi.inf_apply,Pi.sup_apply]
  cases σ ⟨x,hx⟩ <;> cases τ ⟨x,hx⟩ <;> cases σ ⟨y,hy⟩ <;> cases τ ⟨y,hy⟩ <;>
    norm_num [physical]

theorem score_super (m : Model) (h : m.h = 0) (σ τ : Spins s) :
    score m (fixed d true) σ + score m (fixed d true) τ ≤
      score m (fixed d true) (σ ⊓ τ) + score m (fixed d true) (σ ⊔ τ) := by
  have hh := sum_congr (s₁:=outgoing s) rfl fun _ he => modular σ τ (mem_outgoing.mp he).1
  have hb := sum_le_sum (s:=innerBonds s) fun _ he =>
    super_bond σ τ (mem_inner.mp he).1 (mem_inner.mp he).2.1
  simp only [sum_add_distrib] at hh hb
  have hn : 0 ≤ m.β*m.J := mul_nonneg m.beta_nonneg m.ferromagnetic.le
  simp only [score_plus m h,freeLog]
  linarith only [congrArg (fun a => m.β*m.J*a) hh,
    mul_le_mul_of_nonneg_left hb (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2))]

theorem score_rest (m : Model) (h : m.h = 0) (he : e ∈ outgoing s) (σ : Spins s) :
    freeLog (m.β*m.J) σ + m.β*m.J * valAt σ e.1 =
      score m (fixed d true) σ -
        m.β*m.J * ∑ a ∈ (outgoing s).erase e, valAt σ a.1 := by
  rw [score_plus m h,sum_erase_eq_sub he]
  ring

theorem tilt_holley (m : Model) (h : m.h = 0) (he : e ∈ outgoing s) (σ τ : Spins s) :
    tilt (m.β*m.J) e.1 σ * law m (fixed d true) τ ≤
    tilt (m.β*m.J) e.1 (σ ⊓ τ) * law m (fixed d true) (σ ⊔ τ) := by
  have h₁ := score_super m h σ τ
  have h₂ : (∑ a ∈ (outgoing s).erase e, valAt (σ ⊓ τ) a.1) ≤
      ∑ a ∈ (outgoing s).erase e, valAt σ a.1 :=
    sum_le_sum fun a _ => val_mono a.1 inf_le_left
  rw [tilt_exp,tilt_exp,score_rest m h he,score_rest m h he,law,law,weight,weight,
    div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (tiltZ_pos _ _).le (partition_pos _ _ _).le)
  apply exp_le_exp.mpr
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)]

theorem single_le_plus (m : Model) (h : m.h = 0) (h0 : (0:Pt d) ∈ s) (he : e ∈ outgoing s) :
    Real.tanh (m.β*m.J) * corr (m.β*m.J) s e.1 ≤ magnetization m s (fixed d true) := by
  let g := fun σ : Spins s => valAt σ 0 + 1
  have hg : 0 ≤ g := by
    intro σ
    change 0 ≤ valAt σ 0 + 1
    unfold valAt physical
    split <;> norm_num
  have hm : Monotone g := fun _ _ hu => add_le_add (val_mono 0 hu) le_rfl
  have ht := tilt_total (m.β*m.J) (mem_outgoing.mp he).1
  have H := holley (tilt (m.β*m.J) e.1) (law m (fixed d true)) g hg
    (fun σ => (tilt_pos _ _ _).le) (fun σ => (law_pos _ _ _).le) hm
    (ht.trans (law_total _ _ _).symm) (tilt_holley m h he)
  have et (f : Spins s → ℝ) :
      (∑ σ, g σ * f σ) = (∑ σ, f σ * valAt σ 0) + ∑ σ, f σ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by unfold g; ring
  rw [et,et,ht,law_total,tilt_identity _ h0] at H
  exact le_of_add_le_add_right H

theorem boundary_lower (m : Model) (h : m.h = 0) (h0 : (0:Pt d) ∈ s)
    (hs : 1 ≤ phi m.J m.β s) :
    1 ≤ (outgoing s).card * magnetization m s (fixed d true) := by
  have ht := sum_le_sum (s := outgoing s) fun _ he => single_le_plus m h h0 he
  rw [sum_const,nsmul_eq_mul] at ht
  exact hs.trans ht

def mag (d : ℕ) (m : Model) (R : ℕ) := magnetization m (diamond d R) (fixed d true)

theorem level_exists (hd : 1 ≤ d) (R : ℕ) : ∃ x : Pt d, length₁ x = R := by
  induction R with
  | zero => exact ⟨0,length_zero⟩
  | succ R ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,_,hy⟩ := outward hd x
    exact ⟨y,by omega⟩

theorem edge_pos (hd : 1 ≤ d) (R : ℕ) : 0 < (outgoing (diamond d R)).card := by
  obtain ⟨x,hx⟩ := level_exists hd R
  obtain ⟨y,hy,he⟩ := outward hd x
  exact card_pos.mpr ⟨(x,y),mem_outgoing.mpr
    ⟨mem_diamond.mpr hx.le,fun h => by have hw : length₁ y ≤ R := mem_diamond.mp h; omega,hy⟩⟩

theorem mag_edge (hd : 1 ≤ d) (m : Model) (h : m.h = 0) (hc : AtOrAbove d m) (R : ℕ) :
    1 / ((outgoing (diamond d R)).card : ℝ) ≤ mag d m R := by
  have hp : (0:ℝ) < (outgoing (diamond d R)).card := by exact_mod_cast edge_pos hd R
  rw [div_le_iff₀ hp,mul_comm]
  exact boundary_lower m h (origin_in d R) (hc _ (origin_in d R))

theorem mag_lower (hd : 1 ≤ d) (m : Model) (h : m.h = 0) (hc : AtOrAbove d m) (R : ℕ) :
    1 / ((edgeFactor d : ℝ) * ((R:ℝ)+1)^(d-1)) ≤ mag d m R := by
  refine le_trans (one_div_le_one_div_of_le ?_ ?_) (mag_edge hd m h hc R)
  · exact_mod_cast edge_pos hd R
  · exact_mod_cast edge_power hd R

end Static

section DynamicsOnSets

/-! ## From the Gibbs weight to the continuous-time heat bath -/

variable {s : Finset (Pt d)} {e : Pt d × Pt d} {x : Pt d}

def filled (η : OutsideD d) (σ : Spins s) (x : Pt d) :=
  if x ∈ s then valAt σ x else physical (η x)

def field (m : Model) (η : OutsideD d) (i : ↥s) (σ : Spins s) :=
  m.β*m.h + m.β*m.J * ∑ y ∈ nbr i.val, filled η σ y

theorem val_set (i : ↥s) (σ : Spins s) (b : Bool) (hx : x ∈ s) :
    valAt (setAt i b σ) x = if x = i.val then physical b else valAt σ x := by
  rw [val_in _ hx,val_in _ hx]
  by_cases h : x = i.val
  · rw [ite_eq_left h,show (⟨x,hx⟩ : ↥s) = i from Subtype.ext h,at_same]
  · rw [ite_eq_right h,at_ne _ _ (fun e => h (congrArg Subtype.val e))]

theorem row_links (i : ↥s) (P : Pt d → Prop) [DecidablePred P] (f : Pt d → ℝ) :
    (∑ a ∈ (links s).filter (fun a => P a.2), if a.1 = i.val then f a.2 else 0) =
      ∑ y ∈ (nbr i.val).filter P, f y := by
  rw [← sum_filter]
  refine sum_bij (fun a _ => a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hh,he⟩ := mem_filter.mp ha
    obtain ⟨h,hp⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨he ▸ (mem_links.mp h).2,hp⟩
  · intro a ha b hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  · intro y hy
    obtain ⟨hn,hp⟩ := mem_filter.mp hy
    exact ⟨(i.val,y),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_links.mpr ⟨i.property,hn⟩,hp⟩,rfl⟩,rfl⟩

theorem inner_swap (f : Pt d × Pt d → ℝ) (s : Finset (Pt d)) :
    ∑ a ∈ innerBonds s, f a.swap = ∑ a ∈ innerBonds s, f a := by
  have hh : ∀ a ∈ innerBonds s, a.swap ∈ innerBonds s := by
    intro a ha
    obtain ⟨h,k,e⟩ := mem_inner.mp ha
    exact mem_inner.mpr ⟨k,h,nbr_symm e⟩
  exact sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) hh hh
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem inner_diff (i : ↥s) (σ : Spins s) (he : e ∈ innerBonds s) :
    valAt (setAt i true σ) e.1 * valAt (setAt i true σ) e.2 -
    valAt (setAt i false σ) e.1 * valAt (setAt i false σ) e.2 =
      (if e.1 = i.val then 2 * valAt σ e.2 else 0) +
      (if e.2 = i.val then 2 * valAt σ e.1 else 0) := by
  obtain ⟨h₁,h₂,hn⟩ := mem_inner.mp he
  have ne : e.2 ≠ e.1 := fun heq => not_self e.1 (heq ▸ hn)
  simp only [val_set i σ _ h₁,val_set i σ _ h₂]
  by_cases h : e.1 = i.val
  · have hh := ne.trans_eq h
    simp only [ite_eq_left h,ite_eq_right hh,physical,ite_true,Bool.false_eq_true,ite_false]
    ring
  · by_cases k : e.2 = i.val <;> simp [h,k,physical]
    ring

theorem free_diff (b : ℝ) (i : ↥s) (σ : Spins s) :
    freeLog b (setAt i true σ) - freeLog b (setAt i false σ) =
      2*b * ∑ y ∈ nbr i.val with y ∈ s, valAt σ y := by
  let f := fun a : Pt d × Pt d => if a.1 = i.val then 2 * valAt σ a.2 else 0
  unfold freeLog
  rw [← mul_sub,← sum_sub_distrib]
  have ha : ∑ a ∈ innerBonds s, f a = 2 * ∑ y ∈ nbr i.val with y ∈ s, valAt σ y := by
    rw [mul_sum]
    exact row_links i (· ∈ s) (fun y => 2 * valAt σ y)
  have he := sum_congr (s₁:=innerBonds s) rfl fun _ h => inner_diff i σ h
  rw [he,sum_add_distrib]
  change b/2 * ((∑ a ∈ innerBonds s, f a) + ∑ a ∈ innerBonds s, f a.swap) = _
  rw [inner_swap f,ha]
  ring

theorem sum_diff (i : ↥s) (σ : Spins s) :
    (∑ x ∈ s, valAt (setAt i true σ) x) - (∑ x ∈ s, valAt (setAt i false σ) x) = 2 := by
  rw [← sum_sub_distrib,sum_eq_single_of_mem i.val i.property]
  · rw [val_in _ i.property,val_in _ i.property,at_same,at_same]
    norm_num [physical]
  · intro x hx hn
    rw [val_set i _ _ hx,val_set i _ _ hx,ite_eq_right hn,ite_eq_right hn,sub_self]

theorem out_diff (η : OutsideD d) (i : ↥s) (σ : Spins s) :
    (∑ a ∈ outgoing s, valAt (setAt i true σ) a.1 * physical (η a.2)) -
    (∑ a ∈ outgoing s, valAt (setAt i false σ) a.1 * physical (η a.2)) =
    2 * ∑ y ∈ nbr i.val with y ∉ s, physical (η y) := by
  rw [← sum_sub_distrib,mul_sum,← row_links i (· ∉ s) (fun y => 2 * physical (η y))]
  apply sum_congr rfl
  intro a ha
  have he := (mem_outgoing.mp ha).1
  rw [val_set i _ _ he,val_set i _ _ he]
  split
  · change (1:ℝ) * _ - (-1) * _ = _
    ring
  · ring

theorem field_change (m : Model) (η : OutsideD d) (i : ↥s) (σ : Spins s) :
    score m η (setAt i true σ) - score m η (setAt i false σ) = 2 * field m η i σ := by
  have h := free_diff (m.β*m.J) i σ
  have h₁ := sum_diff i σ
  have h₂ := out_diff η i σ
  have he : (∑ y ∈ nbr i.val, filled η σ y) =
      (∑ y ∈ nbr i.val with y ∈ s, valAt σ y) +
        ∑ y ∈ nbr i.val with y ∉ s, physical (η y) := by
    rw [← sum_filter_add_sum_filter_not (nbr i.val) (· ∈ s) (filled η σ)]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun y hy => ite_eq_left (mem_filter.mp hy).2)
      (sum_congr rfl fun y hy => ite_eq_right (mem_filter.mp hy).2)
  unfold score field
  rw [he]
  linear_combination h + m.β*m.h*h₁ + m.β*m.J*h₂

def cap (d : ℕ) (m : Model) := 1 + exp (2*(m.β*|m.h| + m.β*m.J*(2*(d:ℝ))))

theorem cap_ge (d : ℕ) (m : Model) : 1 ≤ cap d m := by
  exact le_add_of_nonneg_right (exp_pos _).le

theorem field_bound (m : Model) (η : OutsideD d) (i : ↥s) (σ : Spins s) :
    field m η i σ ≤ m.β*|m.h| + m.β*m.J*(2*(d:ℝ)) := by
  apply add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) m.beta_nonneg)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
  calc
    _ ≤ ∑ _y ∈ nbr i.val, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      unfold filled valAt physical
      split_ifs <;> norm_num
    _ = _ := by simp [nbr_card]

theorem heat_ratio (m : Model) (η : OutsideD d) (i : ↥s) (σ : Spins s) :
    logistic (field m η i σ) = law m η (setAt i true σ) /
      (law m η (setAt i true σ) + law m η (setAt i false σ)) := by
  have hu : 0 < weight m η (setAt i true σ) := exp_pos _
  have hv : 0 < weight m η (setAt i false σ) := exp_pos _
  have h := partition_pos m s η
  rw [logistic,← field_change,exp_sub]
  change 1 - 1 / (1 + weight m η (setAt i true σ) / weight m η (setAt i false σ)) = _
  unfold law
  field_simp
  ring

def lattice (m : Model) (s : Finset (Pt d)) (η : OutsideD d) : Chain (↥s) (cap d m) where
  «π» := law m η
  pos := law_pos m η
  mass := law_total m s η
  p i σ := logistic (field m η i σ)
  ratio := heat_ratio m η
  inc := by
    intro i σ τ he
    apply logistic_mono
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
    refine sum_le_sum fun x _ => ?_
    unfold filled
    split
    · exact val_mono _ he
    · exact le_rfl
  floor := by
    intro i σ
    rw [logistic,sub_sub_cancel,cap,← div_eq_mul_one_div]
    apply (one_le_div (by positivity)).mpr
    exact add_le_add le_rfl (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (field_bound m η i σ) (by norm_num)))

theorem heat_rule (m : Model) (η : OutsideD d) (i : ↥s) (σ : Spins s) :
    (lattice m s η).p i σ = (1 + Real.tanh (field m η i σ))/2 :=
  logistic_tanh _

/-! ## At most 2d neighbours at every step of the influence recursion -/

def upper (d : ℕ) (m : Model) (R : ℕ) := lattice m (diamond d R) (fixed d true)
def lower (d : ℕ) (m : Model) (R : ℕ) := lattice m (diamond d R) (fixed d false)
def center (d R : ℕ) : ↥(diamond d R) := ⟨0,origin_in d R⟩

def deep (d R n : ℕ) (i : ↥(diamond d R)) : Prop := length₁ i.val + n ≤ R+1

def adjacent (i : ↥(diamond d R)) : Finset (↥(diamond d R)) :=
  univ.filter fun j => j.val ∈ nbr i.val

theorem degree (i : ↥(diamond d R)) : (adjacent i).card ≤ 2*d :=
  (card_le_card_of_injOn (s:=adjacent i) (t:=nbr i.val) Subtype.val
    (fun _ hj => (mem_filter.mp hj).2) Subtype.val_injective.injOn).trans (nbr_card i.val).le

theorem ordered_rules (m : Model) (i : ↥(diamond d R)) (σ : Spins (diamond d R)) :
    (lower d m R).p i σ ≤ (upper d m R).p i σ := by
  apply logistic_mono
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg m.beta_nonneg m.ferromagnetic.le)
  apply sum_le_sum
  intro v _
  unfold filled
  split
  · exact le_rfl
  · norm_num [fixed,physical]

theorem inner_rule (m : Model) {n : ℕ} (i : ↥(diamond d R)) (hi : deep d R (n+2) i)
    (η ζ : OutsideD d) (σ τ : Spins (diamond d R)) (he : ∀ j ∈ adjacent i, σ j = τ j) :
    (lattice m (diamond d R) η).p i σ = (lattice m (diamond d R) ζ).p i τ := by
  change logistic (field m η i σ) = logistic (field m ζ i τ)
  unfold field
  have ee (v : Pt d) (hv : v ∈ nbr i.val) : filled η σ v = filled ζ τ v := by
    have hn := nbr_le hv
    have h : v ∈ diamond d R := mem_diamond.mpr (by unfold deep at hi; omega)
    rw [filled,filled,ite_eq_left h,ite_eq_left h,val_in _ h,val_in _ h,
      he ⟨v,h⟩ (mem_filter.mpr ⟨mem_univ _,hv⟩)]
  rw [sum_congr rfl ee]

theorem diamond_rules (m : Model) (d R : ℕ) :
    Slow.InteriorRules (upper d m R) (lower d m R) (2*d) (deep d R) := by
  intro n i hi
  refine ⟨funext (fun σ => inner_rule m i hi _ _ σ σ (fun _ _ => rfl)),
    adjacent i,degree i,?_,fun σ τ he => inner_rule m i hi _ _ σ τ he⟩
  intro j hj
  have h := nbr_le (mem_filter.mp hj).2
  unfold deep at *
  omega

def testTime (d R : ℕ) : ℝ := ((R:ℝ)+1)/(32*d)

theorem testTime_pos (hd : 1 ≤ d) (R : ℕ) : 0 < testTime d R := by
  have : 0 < d := hd
  unfold testTime
  positivity

theorem center_bound (hd : 1 ≤ d) (m : Model) (R : ℕ) :
    (upper d m R).flow (testTime d R) (bit (center d R)) ⊤ -
    (lower d m R).flow (testTime d R) (bit (center d R)) ⊤ ≤ 1/4^(R+1) := by
  apply Slow.spread_at_depth _ _ (2*d) (deep d R) (by omega) (ordered_rules m)
    (diamond_rules m d R) _ _ _ (testTime_pos hd R).le
  · have : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold testTime
    push_cast
    apply le_of_eq
    field_simp
    ring
  · simp [deep,center]

open Slow (mean bit_incr bit_test top_start persist_time mixTime mixTime_mem)

/-- The center test has range [0,1], so no extraneous factor of two occurs. -/
theorem center_mean (d : ℕ) (m : Model) (R : ℕ) (η : OutsideD d) :
    magnetization m (diamond d R) η =
      2 * mean (lattice m (diamond d R) η) (bit (center d R)) - 1 := by
  unfold magnetization mean
  change _ = 2 * (∑ σ : Spins (diamond d R), law m η σ * bit (center d R) σ) - 1
  rw [← law_total m (diamond d R) η,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  rw [val_in _ (origin_in d R)]
  unfold bit center physical
  split <;> ring

theorem mean_gap (d : ℕ) (m : Model) (h : m.h = 0) (R : ℕ) :
    mean (upper d m R) (bit (center d R)) - mean (lower d m R) (bit (center d R)) =
      mag d m R := by
  have hf := magnetization_flip m h (origin_in d R)
  rw [center_mean,center_mean] at hf
  rw [mag,center_mean]
  unfold upper lower
  linarith

theorem witness (hd : 1 ≤ d) (m : Model) (h : m.h = 0) (R : ℕ) :
    mag d m R - 1/4^(R+1) ≤ (lower d m R).distance (testTime d R) := by
  have hf := top_start (upper d m R) (testTime_pos hd R).le (bit_incr (center d R))
  have hu := bit_test (lower d m R) (testTime_pos hd R).le (center d R)
  linarith only [hf,hu,mean_gap d m h R,center_bound hd m R]

theorem persistence_witness (hd : 1 ≤ d) (m : Model) (h : m.h = 0) (hc : AtOrAbove d m)
    (R : ℕ) {t : ℝ} (ht : 0 ≤ t) : exp (-t) - 1/2 ≤ (lower d m R).distance t := by
  have hf := magnetization_flip m h (origin_in d R)
  rw [center_mean,center_mean] at hf
  have ha : 0 ≤ mag d m R := (by positivity : (0:ℝ) ≤
    1 / ((outgoing (diamond d R)).card:ℝ)).trans (mag_edge hd m h hc R)
  have hu := bit_test (lower d m R) ht (center d R)
  have hp := persist_time (lower d m R) (center d R) ht
  rw [mag,center_mean] at ha
  unfold lower at *
  linarith only [hf,ha,hu,hp]

theorem delay_quarter (hd : 1 ≤ d) (m : Model) (h : m.h = 0) (hc : AtOrAbove d m) (R : ℕ) :
    log (4/3) ≤ mixTime (lower d m R) (1/4) := by
  have hm := mixTime_mem (lower d m R) (cap_ge d m) (by norm_num : (0:ℝ) < 1/4)
  have hp := persistence_witness hd m h hc R hm.1
  let t := mixTime (lower d m R) (1/4)
  have he : exp (-t) ≤ 3/4 := by unfold t; linarith only [hp,hm.2]
  rw [exp_neg] at he
  rw [← exp_le_exp,exp_log (by norm_num)]
  exact (div_le_iff₀ (by norm_num)).mpr (by
    have he' := (inv_le_iff_one_le_mul₀ (exp_pos t)).mp he
    change 4 ≤ exp t * 3
    linarith)

end DynamicsOnSets

/-! ## The numerical path tail and the dynamical influence bound

The two estimates use the same exponential weight. The dynamical proof
uses uniformization directly and does not assume a path-event identity. -/

/-- A term of the path sum, with repeated visits allowed. -/
def pathTerm (d k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if k ≤ n then (Nat.card (Walk (0 : Pt d) n) : ℝ) * t^n / (n.factorial : ℝ) else 0

theorem path_series (d k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (pathTerm d k t) ∧
      ∑' n, pathTerm d k t n ≤ exp (16*(2*(d:ℝ))*t)/16^k := by
  let u := 16*(2*(d:ℝ))*t
  have hs : HasSum (fun n : ℕ => (u^n / (n.factorial : ℝ))/16^k) (exp u /16^k) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp u).div_const _
  have hp (n : ℕ) : 0 ≤ pathTerm d k t n := by
    unfold pathTerm
    split <;> positivity
  have he (n : ℕ) : pathTerm d k t n ≤ (u^n / (n.factorial : ℝ))/16^k := by
    unfold pathTerm u
    rw [path_count]
    push_cast
    split
    · next h =>
      rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      conv_rhs => rw [mul_pow,mul_pow]
      calc
        _ ≤ (2*(d:ℝ))^n*t^n*16^n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
        _ = _ := by ring
    · positivity
  have hm := Summable.of_nonneg_of_le hp he hs.summable
  exact ⟨hm,hasSum_le he hm.hasSum hs⟩

theorem path_tail (hd : 1 ≤ d) (R : ℕ) :
    ∑' n, pathTerm d (R+1) (testTime d R) n ≤ (1:ℝ)/4^(R+1) := by
  apply (path_series d (R+1) (testTime_pos hd R).le).2.trans
  have he : 16*(2*(d:ℝ))*testTime d R = ((R+1:ℕ):ℝ)*1 := by
    have : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold testTime
    push_cast
    field_simp
    ring
  rw [he,exp_natCast_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Slow.exp_one_small]

theorem influence (hd : 1 ≤ d) (m : Model) (R : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let Δ := (upper d m R).flow t (bit (center d R)) ⊤ -
             (lower d m R).flow t (bit (center d R)) ⊤
    0 ≤ Δ ∧ Δ ≤ exp (16*(2*d:ℝ)*t) / 16^(R+1) := by
  constructor
  · apply sub_nonneg.mpr
    apply hasSum_le _ ((lower d m R).series_test ht (bit (center d R)) ⊤)
      ((upper d m R).series_test ht (bit (center d R)) ⊤)
    intro n
    exact mul_le_mul_of_nonneg_left
      (Slow.iter_compare _ _ (ordered_rules m) (Slow.bit_incr (center d R)) n ⊤)
      (poisson_nonneg (mul_nonneg (clock_pos _).le ht) _)
  · have he := Slow.spread_time _ _ (2*d) (deep d R) (by omega) (ordered_rules m)
      (diamond_rules m d R) (R+1) (center d R) (by simp [deep,center]) ht
    push_cast at he
    exact he

/-! ## One explicit constant for all radii

At the actual mixing time τ the integer n = floor(t_R/τ) does not exceed
R+1, since the no-ring bound gives τ ≥ 1/4. Thus the propagation error
is at most 2^(-n), the same term as in the TV iteration. -/

def rate (d : ℕ) : ℝ := log 2 / (32*(d:ℝ)*(3*d+1))

theorem rate_pos (hd : 1 ≤ d) : 0 < rate d := by
  have : 0 < d := hd
  unfold rate
  exact div_pos (log_pos (by norm_num)) (by positivity)

theorem rate_two : rate 2 = Slow.slowRate := by norm_num [rate,Slow.slowRate]

theorem floor_le_radius (hd : 1 ≤ d) {τ : ℝ} (hτ : log (4/3) ≤ τ) (R : ℕ) :
    ⌊testTime d R / τ⌋₊ ≤ R+1 := by
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
  have hh : (1:ℝ)/4 ≤ τ := by linarith
  have hp : 0 < τ := by linarith
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hp,testTime,div_le_iff₀ (by positivity)]
  push_cast
  calc
    _ ≤ ((R:ℝ)+1)*τ*32 := by
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (R:ℝ)+1 by positivity),
        show 0 ≤ (R:ℝ) by positivity]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) he

theorem propagation_absorbed {n : ℕ} (hn : n ≤ R+1) :
    (1:ℝ)/4^(R+1) ≤ (1/2)^n := by
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem iteration_lower (hd : 1 ≤ d) (m : Model) (h : m.h = 0)
    (hc : AtOrAbove d m) (R : ℕ) :
    1 / (2*((edgeFactor d : ℝ) * ((R:ℝ)+1)^(d-1))) ≤
      (1/2 : ℝ)^⌊testTime d R / Slow.mixTime (lower d m R) (1/4)⌋₊ := by
  have ha := delay_quarter hd m h hc R
  have ht := (log_pos (by norm_num : (1:ℝ) < 4/3)).trans_le ha
  have hf := Slow.quarter_time (lower d m R) (cap_ge d m) ht (testTime_pos hd R).le
  have hw := (witness hd m h R).trans hf
  have he := propagation_absorbed (floor_le_radius hd ha R)
  have hb := mag_lower hd m h hc R
  rw [mul_comm (2:ℝ),← div_div]
  linarith only [hw,he,hb]

theorem iteration_log (hd : 1 ≤ d) {n R : ℕ}
    (he : 1 / (2*((edgeFactor d : ℝ) * ((R:ℝ)+1)^(d-1))) ≤ (1/2 : ℝ)^n) :
    ((n:ℝ)+1) * log 2 ≤ (3*(d:ℝ)+1) * log ((R:ℝ)+2) := by
  have hp := edgeFactor_pos hd
  have h := log_le_log (by positivity) he
  rw [log_div one_ne_zero (by positivity),log_one,zero_sub,log_pow,log_div one_ne_zero
    (by norm_num),log_one,zero_sub] at h
  have hb : log (2*((edgeFactor d : ℝ) * ((R:ℝ)+1)^(d-1))) ≤
      log (2*((2:ℝ)^(2*d) * ((R:ℝ)+2)^(d-1))) := by
    apply log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast edgeFactor_le d
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  conv_rhs at hb =>
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub hd]
  push_cast at hb
  have hh := log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ R))
  linarith only [h,hb,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(d:ℝ)+2)]

theorem rate_arith (hd : 1 ≤ d) {τ : ℝ} (ht : 0 < τ)
    (he : 1 / (2*((edgeFactor d : ℝ) * ((R:ℝ)+1)^(d-1))) ≤ (1/2 : ℝ)^⌊testTime d R/τ⌋₊) :
    rate d * R / log ((R:ℝ)+2) ≤ τ := by
  have hf := iteration_log hd he
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hu := (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (testTime d R/τ)) h2).trans_le hf
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div,div_lt_iff₀ ht,testTime,div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)] at hu
  rw [rate,div_le_iff₀ (Slow.log_pos_radius R),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hu,h2]

theorem lattice_lower (hd : 1 ≤ d) (m : Model) (h : m.h = 0)
    (hc : AtOrAbove d m) (R : ℕ) :
    max (log (4/3)) (rate d * R / log ((R:ℝ)+2)) ≤ Slow.mixTime (lower d m R) (1/4) := by
  have hp := delay_quarter hd m h hc R
  exact max_le hp (rate_arith hd ((log_pos (by norm_num : (1:ℝ) < 4/3)).trans_le hp)
    (iteration_lower hd m h hc R))

/-! ## Relabelling the Gibbs chain on the actual sites of the torus -/

section Relabelling
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {D : ℝ}

omit [Fintype A] [Fintype B] in
theorem read_set (j : A ≃ B) (i : B) (b : Bool) (x : State B) :
    Slow.readEquiv j (setAt i b x) = setAt (j.symm i) b (Slow.readEquiv j x) := by
  funext a
  change setAt i b x (j a) = _
  simp only [setAt,Equiv.eq_symm_apply]
  rfl

def relabel (p : Chain A D) (j : A ≃ B) : Chain B D where
  «π» x := p.π (Slow.readEquiv j x)
  pos x := p.pos _
  mass := ((Slow.readEquiv j).sum_comp p.π).trans p.mass
  p i x := p.p (j.symm i) (Slow.readEquiv j x)
  ratio := by intro i x; rw [p.ratio,read_set,read_set]
  inc := fun i _ _ h => p.inc (j.symm i) (fun a => h (j a))
  floor := fun _ _ => p.floor _ _

theorem same_relabel (p : Chain A D) (j : A ≃ B) : Slow.SameUpdates p (relabel p j) j := by
  intro i x
  change p.p (j.symm (j i)) _ = _
  rw [j.symm_apply_apply]

end Relabelling

section TorusChain
open scoped Classical
variable [NeZero L]

def torChain (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (τ : Tor d L → Bool) : Chain (Core o R) (cap d m) :=
  relabel (lattice m (diamond d R) (fun y => τ (proj o y))) (identify o hd hL)

def torSpin {o : Tor d L} (τ : Tor d L → Bool) (σ : State (Core o R)) (z : Tor d L) :=
  if hz : active o (R+1) z then physical (σ ⟨z,hz⟩) else physical (τ z)

omit [NeZero L] in
theorem filled_proj (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L) (τ : Tor d L → Bool)
    (σ : State (Core o R)) {y : Pt d} (hy : length₁ y ≤ R+1) :
    filled (fun a => τ (proj o a)) (Slow.readEquiv (identify o hd hL) σ) y =
      torSpin τ σ (proj o y) := by
  by_cases h : y ∈ diamond d R
  · rw [filled,ite_eq_left h,val_in _ h,torSpin,dite_eq_left ((active_local o hd hL hy).mpr h)]
    rfl
  · rw [filled,ite_eq_right h,torSpin,dite_eq_right (mt (active_local o hd hL hy).mp h)]

omit [NeZero L] in
theorem tor_field (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (τ : Tor d L → Bool) (σ : State (Core o R)) (i : ↥(diamond d R)) :
    field m (fun a => τ (proj o a)) i (Slow.readEquiv (identify o hd hL) σ) =
      m.β*m.h + m.β*m.J * ∑ z ∈ torNbr (proj o i.val), torSpin τ σ z := by
  have hk {y : Pt d} (hy : y ∈ nbr i.val) : length₁ y ≤ R+1 :=
    (nbr_le hy).trans (Nat.add_le_add_right (mem_diamond.mp i.property) 1)
  have hinj : Set.InjOn (proj o) (nbr i.val) :=
    fun _ hy _ hz he => proj_inj o (by omega : 2*(R+1) < L) (hk hy) (hk hz) he
  rw [field,torNbr_proj,sum_image hinj]
  exact congrArg (fun v => m.β*m.h + m.β*m.J*v)
    (sum_congr rfl (fun _ hy => filled_proj hd hL o τ σ (hk hy)))

theorem torus_heat (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (τ : Tor d L → Bool) (i : Core o R) (σ : State (Core o R)) :
    (torChain m hd hL o τ).p i σ =
      (1 + Real.tanh (m.β*m.h + m.β*m.J * ∑ z ∈ torNbr i.val, torSpin τ σ z))/2 := by
  obtain ⟨y,rfl⟩ := (identify o hd hL).surjective i
  rw [torChain,same_relabel _ _ y σ,heat_rule,tor_field]
  rfl

/-- The continuous-time normalization is one clock of rate one per active site. -/
theorem rate_one (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (τ : Tor d L → Bool) (f : Obs (Core o R)) (x : State (Core o R)) :
    let q := torChain m hd hL o τ
    clock (Core o R) * (q.scan f x - f x) =
      ∑ i : Core o R, (let u := m.β*m.h + m.β*m.J * ∑ z ∈ torNbr i.val, torSpin τ x z
                       let p := (1 + Real.tanh u)/2
                       p*f (setAt i true x) + (1-p)*f (setAt i false x) - f x) := by
  dsimp only
  rw [Chain.generator]
  simp only [Chain.bath,torus_heat]

def minusBall (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L) :=
  torChain m hd hL o (fun _ => false)

theorem minus_distance (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (t : ℝ) : (minusBall m hd hL o).distance t = (lower d m R).distance t :=
  Slow.same_distance (lower d m R) _ (identify o hd hL) (same_relabel _ _) t

theorem minus_mixTime (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (a : ℝ) : Slow.mixTime (minusBall m hd hL o) a = Slow.mixTime (lower d m R) a := by
  unfold Slow.mixTime Slow.mixSet
  simp_rw [minus_distance]

end TorusChain

/-! ## Observations on the embedded ball -/

section Observations
variable [NeZero L]
open scoped Classical

/-- Only actual frozen spins can influence the update. -/
theorem boundary_only (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    {τ τ' : Tor d L → Bool} (he : ∀ z, frozen o (R+1) z → τ z = τ' z)
    (i : Core o R) (x : State (Core o R)) :
    (torChain m hd hL o τ).p i x = (torChain m hd hL o τ').p i x := by
  have h : ∑ z ∈ torNbr i.val, torSpin τ x z = ∑ z ∈ torNbr i.val, torSpin τ' x z := by
    refine sum_congr rfl fun z hz => ?_
    by_cases ha : active o (R+1) z
    · simp only [torSpin,dite_eq_left ha]
    · simp only [torSpin,dite_eq_right ha,he z ⟨i.property.2 z hz,ha⟩]
  rw [torus_heat,torus_heat,h]

def freeze {o : Tor d L} (τ : State (Rim o R)) (z : Tor d L) :=
  if h : frozen o (R+1) z then τ ⟨z,h⟩ else false

def frozenChain (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (τ : State (Rim o R)) := torChain m hd hL o (freeze τ)

theorem frozen_minus (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L) :
    frozenChain m hd hL o ⊥ = minusBall m hd hL o := by
  have h : freeze (⊥ : State (Rim o R)) = (fun _ => false) := by
    funext z
    unfold freeze
    split <;> rfl
  rw [frozenChain,h,minusBall]

def origin (o : Tor d L) (R : ℕ) : Core o R :=
  ⟨o,by
    have h := active_proj o (x:=0) (R:=R) (by simp)
    simpa [proj,show proj o 0 = o by funext i; simp [proj]] using h⟩

omit [NeZero L] in
theorem center_eq (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L) :
    identify o hd hL (center d R) = origin o R := by
  apply Subtype.ext
  change proj o 0 = o
  funext i
  simp [proj]

theorem torus_flow (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L)
    (b : Bool) (t : ℝ) :
    (torChain m hd hL o (fun _ => b)).flow t (bit (origin o R)) ⊤ =
      (lattice m (diamond d R) (fixed d b)).flow t (bit (center d R)) ⊤ := by
  let p := lattice m (diamond d R) (fixed d b)
  let j := identify o hd hL
  have hb (y : State (Core o R)) : bit (origin o R) y = bit (center d R) (Slow.readEquiv j y) := by
    rw [← center_eq hd hL]
    rfl
  change (relabel p j).flow _ _ _ = p.flow _ _ _
  unfold Chain.flow
  rw [← (Slow.readEquiv j).sum_comp (fun y => p.kernel t ⊤ y * bit (center d R) y)]
  apply sum_congr rfl
  intro y _
  rw [Slow.same_kernel p _ j (same_relabel p j),hb]
  rfl

theorem torus_propagation (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L) :
    (torChain m hd hL o (fun _ => true)).flow (testTime d R) (bit (origin o R)) ⊤ -
    (minusBall m hd hL o).flow (testTime d R) (bit (origin o R)) ⊤ ≤ 1/4^(R+1) := by
  rw [minusBall,torus_flow,torus_flow]
  exact center_bound hd m R

theorem torus_mag (m : Model) (hd : 1 ≤ d) (hL : 2*R+5 ≤ L) (o : Tor d L) :
    mag d m R =
      2 * Slow.mean (torChain m hd hL o (fun _ => true)) (bit (origin o R)) - 1 := by
  rw [mag,center_mean]
  let p := upper d m R
  let j := identify o hd hL
  have he : Slow.mean (torChain m hd hL o (fun _ => true)) (bit (origin o R)) =
      Slow.mean p (bit (center d R)) := by
    rw [← center_eq hd hL]
    exact (Slow.readEquiv j).sum_comp (fun y => p.π y * bit (center d R) y)
  rw [he]
  rfl

end Observations

/-! ## Section 4, last paragraph of v6 -/

/-- Static constant in the power bound, depending only on the dimension. -/
def magRate (d : ℕ) : ℝ := 1 / (edgeFactor d : ℝ)

theorem magRate_pos (hd : 1 ≤ d) : 0 < magRate d := by
  have := edgeFactor_pos hd
  unfold magRate
  positivity

theorem static_bounds (hd : 2 ≤ d) (m : Model) {βc : ℝ} (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J βc) (hb : βc ≤ m.β) (R : ℕ) :
    magRate d / ((R:ℝ)+1)^(d-1) ≤ 1 / ((outgoing (diamond d R)).card : ℝ) ∧
    1 / ((outgoing (diamond d R)).card : ℝ) ≤ mag d m R := by
  have hd' : 1 ≤ d := by omega
  refine ⟨?_,mag_edge hd' m h (phi_ge_one m fc hb) R⟩
  rw [magRate,div_div]
  apply one_div_le_one_div_of_le
  · exact_mod_cast edge_pos hd' R
  · exact_mod_cast edge_power hd' R

theorem embedded_witness [NeZero L] (hd : 2 ≤ d) (m : Model) (h : m.h = 0)
    (hL : 2*R+5 ≤ L) (o : Tor d L) :
    mag d m R - 1/4^(R+1) ≤ (frozenChain m (by omega) hL o ⊥).distance (testTime d R) := by
  rw [frozen_minus,minus_distance]
  exact witness (by omega) m h R

/-- The all-minus boundary on the graph ball of radius R+1. Includes R=0. -/
theorem explicit_lower [NeZero L] (hd : 2 ≤ d) (m : Model) {βc : ℝ} (h : m.h = 0)
    (fc : FiniteSetCriterion d m.J βc) (hb : βc ≤ m.β) (hL : 2*R+5 ≤ L) (o : Tor d L) :
    max (log (4/3)) (rate d * R / log ((R:ℝ)+2)) ≤
      Slow.mixTime (frozenChain m (by omega) hL o ⊥) (1/4) := by
  rw [frozen_minus,minus_mixTime]
  exact lattice_lower (by omega) m h (phi_ge_one m fc hb) R

/-- Uniform over the model and the embedded balls at each fixed dimension.
The typeclass on L is constructed from the embedding inequality. -/
theorem section_four (hd : 2 ≤ d) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
    ∀ (m : Model) (βc : ℝ), m.h = 0 → FiniteSetCriterion d m.J βc → βc ≤ m.β →
    ∀ R : ℕ, 1 ≤ R →
      (c / ((R:ℝ)+1)^(d-1) ≤ mag d m R) ∧
      ∀ L : ℕ, ∀ hL : 2*R+5 ≤ L,
        letI : NeZero L := ⟨by omega⟩
        ∀ o : Tor d L, c' * R / log ((R:ℝ)+2) ≤
          Slow.mixTime (frozenChain m (by omega) hL o ⊥) (1/4) := by
  refine ⟨magRate d,rate d,magRate_pos (by omega),rate_pos (by omega),?_⟩
  intro m βc h fc hb R _
  have hstat := static_bounds hd m h fc hb R
  refine ⟨hstat.1.trans hstat.2,?_⟩
  intro L hL
  let : NeZero L := ⟨by omega⟩
  intro o
  exact (le_max_right _ _).trans (explicit_lower hd m h fc hb hL o)

end
end IsingGraphBalls.HighDim
