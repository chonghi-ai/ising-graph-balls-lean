import IsingGraphBalls_B01

/-!
# Ising graph balls. Batch 02. Lemma 3 from the set estimate (3)

A finite-volume Gibbs law on the lifted square lattice, proved to satisfy
the finite response recursion of Batch 01. The main theorem is
`IsingGraphBalls.Gibbs.lemma3`. The last section checks the heat-bath formula
and a zero-inverse-temperature instance of (3). Only the estimate on marginal
total variation in (3) is a model-specific hypothesis of the main theorem.

Lean 4.37.1. Import the unchanged Batch 01 module from the same project.
-/

set_option autoImplicit false

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

structure Model where
  β : ℝ
  J : ℝ
  h : ℝ
  beta_nonneg : 0 ≤ β
  ferromagnetic : 0 < J

abbrev Env := Point → Bool

def put (s : Finset Point) (σ : Spins s) (η : Env) : Env :=
  fun u => if hu : u ∈ s then σ ⟨u,hu⟩ else η u

def readOn (s : Finset Point) (η : Env) : Spins s := fun u => η u

variable {s t : Finset Point} {x y u v : Point}

theorem put_in (σ : Spins s) (η : Env) (hu : u ∈ s) :
    put s σ η u = σ ⟨u,hu⟩ := dite_eq_left hu

theorem put_out (σ : Spins s) (η : Env) (hu : u ∉ s) :
    put s σ η u = η u := dite_eq_right hu

theorem neighbor_symm (h : Neighbors u v) : Neighbors v u := by
  simp only [Neighbors, l1, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg] at h ⊢
  omega

def nbrs (u : Point) : Finset Point :=
  {(u.1+1,u.2), (u.1-1,u.2), (u.1,u.2+1), (u.1,u.2-1)}

theorem mem_nbrs : v ∈ nbrs u ↔ Neighbors u v := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq, Neighbors, l1,
    Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg]
  omega

/-- Both orientations of every edge touching the volume, with duplicates removed. -/
def links (s : Finset Point) : Finset (Point × Point) :=
  s.biUnion fun u => (nbrs u).image (fun v => (u,v)) ∪ (nbrs u).image (fun v => (v,u))

theorem mem_links {e : Point × Point} :
    e ∈ links s ↔ Neighbors e.1 e.2 ∧ (e.1 ∈ s ∨ e.2 ∈ s) := by
  obtain ⟨u,v⟩ := e
  simp only [links, mem_biUnion, mem_union, mem_image, Prod.mk.injEq, mem_nbrs]
  constructor
  · rintro ⟨w,hw,⟨p,hp,rfl,rfl⟩|⟨p,hp,rfl,rfl⟩⟩
    · exact ⟨hp, Or.inl hw⟩
    · exact ⟨neighbor_symm hp, Or.inr hw⟩
  · rintro ⟨h,hu|hv⟩
    · exact ⟨u,hu,Or.inl ⟨v,h,rfl,rfl⟩⟩
    · exact ⟨v,hv,Or.inr ⟨u,neighbor_symm h,rfl,rfl⟩⟩

theorem links_mono (hst : t ⊆ s) : links t ⊆ links s := by
  intro e he
  obtain ⟨hn,hu⟩ := mem_links.mp he
  exact mem_links.mpr ⟨hn,hu.imp (fun h => hst h) (fun h => hst h)⟩

theorem links_singleton (x : Point) : (links {x}).card ≤ 8 := by
  have hn : (nbrs x).card ≤ 4 := by
    unfold nbrs
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    simp
  rw [links, singleton_biUnion]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hn) (card_image_le.trans hn))

def spin (ξ : Env) (u : Point) : ℝ := if ξ u then 1 else -1

def bond (ξ : Env) (e : Point × Point) : ℝ := spin ξ e.1 * spin ξ e.2

/-- Log Boltzmann weight. The factor 1/2 compensates for the two orientations,
also for a bond with just one endpoint in the volume. -/
def score (m : Model) (s : Finset Point) (ξ : Env) : ℝ :=
  m.β * m.h * (∑ u ∈ s, spin ξ u) + m.β * m.J / 2 * (∑ e ∈ links s, bond ξ e)

def Rim (s : Finset Point) (v : Point) : Prop :=
  Exterior Neighbors (fun w => w ∈ s) v

theorem score_local (m : Model) {ξ ζ : Env}
    (h : ∀ u, u ∈ s ∨ Rim s u → ξ u = ζ u) : score m s ξ = score m s ζ := by
  have hv : ∑ u ∈ s, spin ξ u = ∑ u ∈ s, spin ζ u := by
    refine sum_congr rfl ?_
    intro u hu
    simp only [spin, h u (Or.inl hu)]
  have he : ∑ e ∈ links s, bond ξ e = ∑ e ∈ links s, bond ζ e := by
    refine sum_congr rfl ?_
    rintro ⟨u,v⟩ huv
    obtain ⟨hn,hm⟩ := mem_links.mp huv
    have hu : ξ u = ζ u := by
      apply h
      by_cases ha : u ∈ s
      · exact Or.inl ha
      · exact Or.inr ⟨ha,v,hm.resolve_left ha,neighbor_symm hn⟩
    have hw : ξ v = ζ v := by
      apply h
      by_cases ha : v ∈ s
      · exact Or.inl ha
      · exact Or.inr ⟨ha,u,hm.resolve_right ha,hn⟩
    simp only [bond, spin, hu, hw]
  rw [score, score, hv, he]

/-- When a change is confined to t, every term outside the interaction
neighborhood of t cancels from the log likelihood ratio. -/
theorem score_difference (m : Model) (ht : t ⊆ s) {ξ ζ : Env}
    (h : ∀ u, u ∉ t → ξ u = ζ u) :
    score m s ξ - score m s ζ = score m t ξ - score m t ζ := by
  have hv : ∑ u ∈ t, (spin ξ u - spin ζ u) = ∑ u ∈ s, (spin ξ u - spin ζ u) := by
    exact sum_subset ht fun u _ hu => by simp [spin,h u hu]
  have he : ∑ e ∈ links t, (bond ξ e - bond ζ e) =
      ∑ e ∈ links s, (bond ξ e - bond ζ e) := by
    refine sum_subset (links_mono ht) ?_
    intro e he hn
    have hn' : ¬ (e.1 ∈ t ∨ e.2 ∈ t) :=
      fun h' => hn (mem_links.mpr ⟨(mem_links.mp he).1,h'⟩)
    simp [bond, spin, h e.1 (fun a => hn' (.inl a)),h e.2 (fun a => hn' (.inr a))]
  simp only [sum_sub_distrib] at hv he
  unfold score
  rw [add_sub_add_comm, add_sub_add_comm (m.β*m.h*∑ u ∈ t, spin ξ u)]
  simp only [← mul_sub, hv, he]

def budget (m : Model) : ℝ := 2*m.β*(4*m.J + |m.h|)

def floorProb (m : Model) : ℝ := 1 / (1 + exp (budget m))

theorem floorProb_range (m : Model) : 0 < floorProb m ∧ floorProb m ≤ 1 := by
  unfold floorProb
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [exp_pos (budget m)])⟩

theorem single_score_le (m : Model) (x : Point) (ξ ζ : Env) :
    score m {x} ξ - score m {x} ζ ≤ budget m := by
  have hs (ξ : Env) (u : Point) : |spin ξ u| = 1 := by
    unfold spin
    split <;> simp
  have hb (ξ : Env) (e : Point × Point) : |bond ξ e| = 1 := by
    rw [bond, abs_mul, hs, hs, one_mul]
  have hspin : |spin ξ x - spin ζ x| ≤ 2 :=
    (abs_sub _ _).trans (by rw [hs,hs]; norm_num)
  have hbond : (∑ e ∈ links {x}, (bond ξ e - bond ζ e)) ≤ 16 := by
    calc
      _ ≤ ∑ _e ∈ links {x}, (2:ℝ) := by
        refine sum_le_sum fun e _ => (le_abs_self _).trans ((abs_sub _ _).trans ?_)
        rw [hb,hb]
        norm_num
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have : ((links {x}).card : ℝ) ≤ 8 := by exact_mod_cast links_singleton x
        linarith
  have hf : m.h*(spin ξ x-spin ζ x) ≤ |m.h| * 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hspin (abs_nonneg _)
  have hβ := m.beta_nonneg
  have hJ := m.ferromagnetic
  have hf' := mul_le_mul_of_nonneg_left hf hβ
  have hb' := mul_le_mul_of_nonneg_left hbond (show 0 ≤ m.β*m.J/2 by positivity)
  rw [sum_sub_distrib] at hb'
  simp only [score, sum_singleton, budget]
  linarith

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Gibbs probabilities and their projections -/

def weight (m : Model) (s : Finset Point) (η : Env) (σ : Spins s) : ℝ :=
  exp (score m s (put s σ η))

def partition (m : Model) (s : Finset Point) (η : Env) : ℝ := ∑ σ, weight m s η σ

def law (m : Model) (s : Finset Point) (η : Env) (σ : Spins s) : ℝ :=
  weight m s η σ / partition m s η

def plusBit (x : Point) (ξ : Env) : ℝ := if ξ x then 1 else 0

def plus (m : Model) (s : Finset Point) (η : Env) (x : Point) : ℝ :=
  ∑ σ, law m s η σ * plusBit x (put s σ η)

def projected (m : Model) (s : Finset Point) (η : Env)
    (F : Finset Point) (f : Spins F) : ℝ :=
  ∑ σ, if readOn F (put s σ η) = f then law m s η σ else 0

def joint (m : Model) (s : Finset Point) (η : Env)
    (F E : Finset Point) (f : Spins F) (e : Spins E) : ℝ :=
  ∑ σ, if readOn F (put s σ η) = f then
    (if readOn E (put s σ η) = e then law m s η σ else 0) else 0

/-- Equation (3). The two exterior assignments may differ everywhere.
The left side is total variation of the two F-marginals. -/
def SetEstimate (m : Model) (a C : ℝ) : Prop :=
  ∀ (s F : Finset Point), F ⊆ s → ∀ η ζ : Env,
    (∑ f, |projected m s η F f - projected m s ζ F f|) / 2 ≤
    C * ∑ u ∈ F, exp (-a * (edgeDist (fun v => v ∈ s) u : ℝ))

variable (m : Model) (s : Finset Point) (η : Env)

theorem partition_pos : 0 < partition m s η :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem law_pos (σ : Spins s) : 0 < law m s η σ :=
  div_pos (exp_pos _) (partition_pos m s η)

theorem law_total : ∑ σ, law m s η σ = 1 := by
  simp only [law, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (partition_pos m s η).ne'

theorem plus_range (x : Point) : 0 ≤ plus m s η x ∧ plus m s η x ≤ 1 := by
  unfold plus
  constructor
  · refine sum_nonneg fun σ _ => mul_nonneg (law_pos m s η σ).le ?_
    unfold plusBit
    split <;> norm_num
  · rw [← law_total m s η]
    refine sum_le_sum fun σ _ => mul_le_of_le_one_right (law_pos m s η σ).le ?_
    unfold plusBit
    split <;> norm_num

theorem marginal_joint (F E : Finset Point) (f : Spins F) :
    marginal (joint m s η F E) f = projected m s η F f := by
  unfold marginal joint projected
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  by_cases h : readOn F (put s σ η) = f
  · simp [h]
  · simp [h]

theorem joint_law (F E : Finset Point) : IsLaw (joint m s η F E) := by
  constructor
  · intro f e
    refine sum_nonneg fun σ _ => ?_
    split_ifs <;> first | exact (law_pos _ _ _ _).le | exact le_rfl
  · unfold mass
    simp_rw [marginal_joint, projected]
    rw [sum_comm]
    simpa using law_total m s η

theorem joint_avg (F E : Finset Point) (g : Spins F → Spins E → ℝ) :
    avg (joint m s η F E) g =
    ∑ σ, law m s η σ * g (readOn F (put s σ η)) (readOn E (put s σ η)) := by
  unfold avg joint
  simp only [sum_mul]
  rw [sum_comm (s := univ (α := Spins F)) (t := univ (α := Spins E))]
  simp_rw [sum_comm (s := univ (α := Spins F)) (t := univ (α := Spins s))]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  simp [ite_mul]

theorem joint_TV {a C : ℝ} (h : SetEstimate m a C) (ζ : Env)
    {F : Finset Point} (hF : F ⊆ s) (E : Finset Point) :
    farTV (joint m s η F E) (joint m s ζ F E) ≤
      C * cost a (fun v => v ∈ s) F := by
  unfold farTV
  simp_rw [marginal_joint]
  exact h s F hF η ζ

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Finite energy under partial conditioning -/

variable {s : Finset Point} {x u : Point}

def toggle (x : Point) (σ : Spins s) : Spins s :=
  fun v => if v.val = x then !(σ v) else σ v

theorem toggle_twice (s : Finset Point) (x : Point) :
    Function.Involutive (toggle (s := s) x) := by
  intro σ
  funext v
  by_cases h : v.val = x <;> simp [toggle, h]

theorem toggle_away (σ : Spins s) (η : Env) (hu : u ≠ x) :
    put s (toggle x σ) η u = put s σ η u := by
  by_cases h : u ∈ s
  · simp [put_in _ _ h,toggle,hu]
  · rw [put_out _ _ h,put_out _ _ h]

theorem toggle_at (σ : Spins s) (η : Env) (hx : x ∈ s) :
    put s (toggle x σ) η x = !(put s σ η x) := by
  simp [put_in _ _ hx,toggle]

theorem law_toggle_le (m : Model) (η : Env) (σ : Spins s) (hx : x ∈ s) :
    law m s η σ ≤ exp (budget m) * law m s η (toggle x σ) := by
  have h := score_difference m (singleton_subset_iff.mpr hx)
    (ξ := put s σ η) (ζ := put s (toggle x σ) η)
    (fun _ hu => (toggle_away σ η (by simpa using hu)).symm)
  have hb := single_score_le m x (put s σ η) (put s (toggle x σ) η)
  unfold law weight
  rw [← mul_div_assoc, ← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (partition_pos _ _ _).le

open scoped Classical in
/-- The event A may fix arbitrary spins away from x. Pairing the two possible
values at x avoids division by the mass of the conditioning event. -/
theorem insert_plus (m : Model) (η : Env) (hx : x ∈ s) (A : Spins s → Prop)
    (stable : ∀ σ, A σ → A (toggle x σ)) :
    floorProb m * (∑ σ, if A σ then law m s η σ else 0) ≤
      ∑ σ, if A σ ∧ put s σ η x = true then law m s η σ else 0 := by
  let p := law m s η
  let Q (σ : Spins s) := if A σ ∧ put s σ η x = true then p σ else 0
  have hq (σ) : 0 ≤ Q σ := by unfold Q; split; exact (law_pos _ _ _ _).le; exact le_rfl
  have hp (σ : Spins s) : (if A σ then p σ else 0) ≤
      Q σ + exp (budget m) * Q (toggle x σ) := by
    by_cases ha : A σ
    · rw [ite_eq_left ha]
      cases ht : put s σ η x with
      | true =>
        have h' : Q σ = p σ := ite_eq_left ⟨ha,ht⟩
        rw [h']
        exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (hq _))
      | false =>
        have h' : Q (toggle x σ) = p (toggle x σ) :=
          ite_eq_left ⟨stable σ ha, by rw [toggle_at _ _ hx,ht]; rfl⟩
        rw [h']
        exact le_add_of_nonneg_of_le (hq _) (law_toggle_le m η σ hx)
    · rw [ite_eq_right ha]
      exact add_nonneg (hq _) (mul_nonneg (exp_pos _).le (hq _))
  have ht : ∑ σ, Q (toggle x σ) = ∑ σ, Q σ :=
    Equiv.sum_comp ((toggle_twice s x).toPerm _) Q
  have hb := sum_le_sum (s := univ) (fun σ _ => hp σ)
  rw [sum_add_distrib, ← mul_sum, ht] at hb
  change (1 / (1+exp (budget m))) * (∑ σ, if A σ then p σ else 0) ≤ ∑ σ, Q σ
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

def fixes (F E : Finset Point) (f : Spins F) (ξ : Env) : Prop :=
  readOn F ξ = f ∧ ∀ u ∈ E, ξ u = true

open scoped Classical in
theorem atom_event (m : Model) (s : Finset Point) (η : Env)
    (F E : Finset Point) (f : Spins F) :
    joint m s η F E f (allPlus E) =
      ∑ σ, if fixes F E f (put s σ η) then law m s η σ else 0 := by
  unfold joint
  refine sum_congr rfl ?_
  intro σ _
  have he : readOn E (put s σ η) = allPlus E ↔ ∀ u ∈ E, put s σ η u = true := by
    constructor
    · exact fun h u hu => congrFun h ⟨u,hu⟩
    · exact fun h => funext (fun u => h u.val u.property)
  simp only [fixes, he]
  split_ifs <;> simp_all

/-- The atom estimate needed in every step of the Response recursion. -/
theorem joint_atom (m : Model) (s : Finset Point) (η : Env)
    (F E : Finset Point) (he : E ⊆ s) (hd : Disjoint F E) (f : Spins F) :
    floorProb m ^ E.card * marginal (joint m s η F E) f ≤ joint m s η F E f (allPlus E) := by
  classical
  rw [marginal_joint]
  induction E using Finset.induction_on with
  | empty =>
    simp [atom_event, fixes, projected]
  | @insert x E hx ih =>
    have hxs : x ∈ s := he (mem_insert_self _ _)
    have hxf : x ∉ F := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have ih' := ih (fun _ h => he (mem_insert_of_mem h)) (hd.mono_right (subset_insert _ _))
    rw [card_insert_of_notMem hx, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih' (floorProb_range m).1.le).trans ?_
    rw [atom_event, atom_event]
    let A := fun σ => fixes F E f (put s σ η)
    have stable (σ) (h : A σ) : A (toggle x σ) := by
      refine ⟨?_,?_⟩
      · apply Eq.trans _ h.1
        funext u
        exact toggle_away σ η (fun e => hxf (e ▸ u.property))
      · intro u hu
        rw [toggle_away σ η (show u ≠ x from fun e => hx (e ▸ hu))]
        exact h.2 u hu
    refine (insert_plus m η hxs A stable).trans_eq ?_
    refine sum_congr rfl ?_
    intro σ _
    have hiff : A σ ∧ put s σ η x = true ↔ fixes F (insert x E) f (put s σ η) := by
      simp only [A, fixes, forall_mem_insert]
      exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
    simp only [hiff]

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Spatial Markov property by swapping two copies of the smaller volume -/

variable {s t : Finset Point} {x : Point}

def exchange (s t : Finset Point) (η : Env) (z : Spins s × Spins t) :
    Spins s × Spins t :=
  (readOn s (put t z.2 (put s z.1 η)), readOn t (put s z.1 η))

theorem exchange_full (ht : t ⊆ s) (η : Env) (z : Spins s × Spins t) :
    put s (exchange s t η z).1 η = put t z.2 (put s z.1 η) := by
  funext u
  by_cases hu : u ∈ s
  · rw [put_in _ _ hu]
    rfl
  · rw [put_out _ _ hu, put_out z.2 _ (show u ∉ t from fun h => hu (ht h)),put_out _ _ hu]

theorem exchange_out (ht : t ⊆ s) (η : Env) (z : Spins s × Spins t) (u : Point)
    (hu : u ∉ t) : put s (exchange s t η z).1 η u = put s z.1 η u := by
  rw [exchange_full ht,put_out _ _ hu]

theorem exchange_involutive (ht : t ⊆ s) (η : Env) :
    Function.Involutive (exchange s t η) := by
  intro z
  apply Prod.ext
  · funext u
    change put t (exchange s t η z).2 (put s (exchange s t η z).1 η) u.val = z.1 u
    by_cases hu : u.val ∈ t
    · rw [put_in _ _ hu]
      exact put_in _ _ u.property
    · rw [put_out _ _ hu,exchange_out ht _ _ _ hu,put_in _ _ u.property]
  · funext u
    change put s (exchange s t η z).1 η u.val = z.2 u
    rw [exchange_full ht, put_in _ _ u.property]

/-- A boundary kernel supplies the spins on the rim of t and reads nothing from t. -/
structure BoundaryRule (s t : Finset Point) (η : Env) (κ : Spins s → Env) : Prop where
  rim : ∀ σ u, Rim t u → κ σ u = put s σ η u
  outside : ∀ σ τ, (∀ u, u ∉ t → put s σ η u = put s τ η u) → κ σ = κ τ

theorem exchange_score (m : Model) (ht : t ⊆ s) (η : Env)
    (κ : Spins s → Env) (hk : BoundaryRule s t η κ) (z : Spins s × Spins t) :
    score m s (put s z.1 η) + score m t (put t z.2 (κ z.1)) =
    score m s (put s (exchange s t η z).1 η) +
    score m t (put t (exchange s t η z).2 (κ z.1)) := by
  have hd := score_difference m ht (exchange_out ht η z)
  have hnew : score m t (put s (exchange s t η z).1 η) =
      score m t (put t z.2 (κ z.1)) := by
    rw [exchange_full ht]
    apply score_local
    intro u hu
    rcases hu with h|h
    · rw [put_in _ _ h,put_in _ _ h]
    · rw [put_out _ _ h.1,put_out _ _ h.1, hk.rim z.1 u h]
  have hold : score m t (put s z.1 η) =
      score m t (put t (exchange s t η z).2 (κ z.1)) := by
    apply score_local
    intro u hu
    rcases hu with h|h
    · rw [put_in _ _ h]
      rfl
    · rw [put_out _ _ h.1, hk.rim z.1 u h]
  linarith

def pairLaw (m : Model) (η : Env) (κ : Spins s → Env) (z : Spins s × Spins t) : ℝ :=
  law m s η z.1 * law m t (κ z.1) z.2

theorem exchange_balance (m : Model) (ht : t ⊆ s) (η : Env)
    (κ : Spins s → Env) (hk : BoundaryRule s t η κ) (z : Spins s × Spins t) :
    pairLaw m η κ z = pairLaw m η κ (exchange s t η z) := by
  have hκ := hk.outside _ _ (exchange_out ht η z)
  unfold pairLaw law weight
  rw [hκ, div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add,exchange_score m ht η κ hk z]

/-- Finite-volume conditional resampling. The smaller volume may be disconnected. -/
theorem resample_plus (m : Model) (ht : t ⊆ s) (hx : x ∈ t) (η : Env)
    (κ : Spins s → Env) (hk : BoundaryRule s t η κ) :
    plus m s η x = ∑ σ, law m s η σ * plus m t (κ σ) x := by
  let g (z : Spins s × Spins t) := pairLaw m η κ z * plusBit x (put s z.1 η)
  let f (z : Spins s × Spins t) := pairLaw m η κ z * plusBit x (put t z.2 (κ z.1))
  have hg : ∑ z, g z = plus m s η x := by
    rw [Fintype.sum_prod_type]
    unfold plus
    refine sum_congr rfl ?_
    intro σ _
    simp only [g,pairLaw,← sum_mul, ← mul_sum, law_total,mul_one]
  have hf : ∑ z, f z = ∑ σ, law m s η σ * plus m t (κ σ) x := by
    rw [Fintype.sum_prod_type]
    simp only [f,pairLaw,plus,mul_assoc,mul_sum]
  have hfg : ∀ z, f z = g (exchange s t η z) := by
    intro z
    unfold f g
    rw [← exchange_balance m ht η κ hk,exchange_full ht]
    simp only [plusBit,put_in _ _ hx]
  rw [← hg,← hf]
  exact (Fintype.sum_equiv ((exchange_involutive ht η).toPerm _) f g hfg).symm

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## From separated regions to the finite response recursion -/

/-- Only the exterior spins are prescribed. In particular, two extensions
inside the volume or far from it need not agree. -/
def AgreeOff (U : Finset Point) (y : Point) (η ζ : Env) : Prop :=
  ∀ u, Rim U u → u ≠ y → η u = ζ u

/-- s is the current volume and t is the region beyond this shell. -/
structure Cut (U s t F E : Finset Point) (x y : Point) : Prop where
  within : s ⊆ U
  nested : t ⊆ s
  target : x ∈ t
  far : F ⊆ s \ t
  near : E ⊆ s \ t
  separate : Disjoint F E
  cover : ∀ u, Rim t u → u ∈ F ∨ u ∈ E ∨ (Rim U u ∧ u ≠ y)

variable {U s t F E : Finset Point} {x y : Point}

def paste (η : Env) (f : Spins F) (e : Spins E) : Env := put E e (put F f η)

theorem paste_agrees (h : Cut U s t F E x y) (η : Env) (f : Spins F) (e : Spins E) :
    AgreeOff U y (paste η f e) η := by
  intro u hr _
  have hn : u ∉ s := fun hu => hr.1 (h.within hu)
  have hF : u ∉ F := fun hu => hn (mem_sdiff.mp (h.far hu)).1
  have hE : u ∉ E := fun hu => hn (mem_sdiff.mp (h.near hu)).1
  rw [paste, put_out _ _ hE, put_out _ _ hF]

theorem cut_rule (h : Cut U s t F E x y) {η ζ : Env} (ha : AgreeOff U y η ζ) :
    BoundaryRule s t η (fun σ =>
      paste ζ (readOn F (put s σ η)) (readOn E (put s σ η))) := by
  constructor
  · intro σ u hr
    unfold paste
    by_cases he : u ∈ E
    · rw [put_in _ _ he]
      rfl
    rw [put_out _ _ he]
    by_cases hf : u ∈ F
    · rw [put_in _ _ hf]
      rfl
    rw [put_out _ _ hf]
    obtain ⟨hu,hy⟩ := ((h.cover u hr).resolve_left hf).resolve_left he
    rw [put_out _ _ (show u ∉ s from fun h' => hu.1 (h.within h'))]
    exact (ha u hu hy).symm
  · intro σ τ heq
    have hF : readOn F (put s σ η) = readOn F (put s τ η) :=
      funext fun v => heq v.val (mem_sdiff.mp (h.far v.property)).2
    have hE : readOn E (put s σ η) = readOn E (put s τ η) :=
      funext fun v => heq v.val (mem_sdiff.mp (h.near v.property)).2
    rw [hF,hE]

theorem cut_identity (m : Model) (h : Cut U s t F E x y) {η ζ : Env} (ha : AgreeOff U y η ζ) :
    plus m s η x =
      avg (joint m s η F E) (fun f e => plus m t (paste ζ f e) x) := by
  rw [joint_avg]
  exact resample_plus m h.nested h.target η _ (cut_rule h ha)

theorem build_response {m : Model} {a C : ℝ} (mix : SetEstimate m a C)
    (S E F : ℕ → Finset Point) {i n : ℕ}
    (cut : ∀ j, i ≤ j → j < i+n → Cut U (S j) (S (j+1)) (F j) (E j) x y)
    (ζ : Env) {X : Type} (B : X → Env) (hb : ∀ b, AgreeOff U y (B b) ζ) :
    Response a C (floorProb m) (fun j u => u ∈ S j) E F i n X
      (fun b => plus m (S i) (B b) x) := by
  induction n generalizing i X with
  | zero => exact .stop (fun _ => plus_range _ _ _ _)
  | succ n ih =>
    have h := cut i le_rfl (by omega)
    have hf : F i ⊆ S i := fun _ hu => (mem_sdiff.mp (h.far hu)).1
    have he : E i ⊆ S i := fun _ hu => (mem_sdiff.mp (h.near hu)).1
    let p := fun b => joint m (S i) (B b) (F i) (E i)
    let g := fun (f : Spins (F i)) (e : Spins (E i)) => plus m (S (i+1)) (paste ζ f e) x
    have repr : (fun b => plus m (S i) (B b) x) = (fun b => avg (p b) g) :=
      funext (fun b => cut_identity m h (hb b))
    rw [repr]
    refine Response.step p g (fun b => joint_law _ _ _ _ _)
      (fun b b' => joint_TV m (S i) (B b) mix (B b') hf (E i))
      (fun b f => joint_atom m (S i) (B b) (F i) (E i) he h.separate f) ?_
    exact ih (i := i+1) (fun j hj hj' => cut j (by omega) (by omega))
      (X := Spins (F i) × Spins (E i)) (fun z => paste ζ z.1 z.2)
      (fun z => paste_agrees h ζ z.1 z.2)

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## The deterministic cuts for the lifted blocks of Lemma 2 -/

variable {L : ℕ} {o z : Torus L} {r ℓ : ℕ} {x y u : Point} {k : ℤ} {i : ℕ}

def volume (o z : Torus L) (r ℓ : ℕ) : Finset Point :=
  inBox ℓ (Lift o z r ℓ)

def stage (o z : Torus L) (r ℓ : ℕ) (y : Point) (k : ℤ) (i : ℕ) : Finset Point :=
  inBox ℓ (Trial (Lift o z r ℓ) y (i*k) k)

theorem mem_volume : u ∈ volume o z r ℓ ↔ Lift o z r ℓ u := by
  rw [volume, mem_inBox]
  exact ⟨And.right, fun h => ⟨h.2,h⟩⟩

theorem rim_volume : Rim (volume o z r ℓ) u ↔ Exterior Neighbors (Lift o z r ℓ) u := by
  have he : (fun v => v ∈ volume o z r ℓ) = Lift o z r ℓ :=
    funext fun _ => propext mem_volume
  rw [Rim,he]

theorem mem_stage : u ∈ stage o z r ℓ y k i ↔ Trial (Lift o z r ℓ) y (i*k) k u := by
  rw [stage,mem_inBox]
  exact ⟨And.right,fun h => ⟨(trial_subset h).2,h⟩⟩

theorem stage_one (o z : Torus L) (r ℓ : ℕ) (y : Point) (k : ℤ) :
    stage o z r ℓ y k 1 = volume o z r ℓ := by
  ext u
  rw [mem_stage,mem_volume]
  simp [Trial]

theorem mem_stage_next (hi : 1 ≤ i) (hk : 2 ≤ k) :
    u ∈ stage o z r ℓ y k (i+1) ↔ Outer (Lift o z r ℓ) y (i*k) u := by
  have hmul := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (i:ℤ) by omega) (show 0 ≤ k by omega)
  have hne : ((i+1 : ℕ) : ℤ)*k ≠ k := by rw [Nat.cast_add, Nat.cast_one, add_mul]; omega
  rw [mem_stage,Trial,ite_eq_right hne]
  simp [add_mul]

theorem shell_cut (hx : Lift o z r ℓ x) (H : Family) (j₀ : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hd : (i : ℤ) ≤ supNorm (x-y)/(2*k)) :
    Cut (volume o z r ℓ) (stage o z r ℓ y k i) (stage o z r ℓ y k (i+1))
      (farSites o z r ℓ H y (i*k) j₀) (nearSites o z r ℓ H y (i*k) j₀) x y := by
  have ht : 2*((i : ℤ)*k) ≤ supNorm (x-y) := by
    rw [show 2*((i : ℤ)*k) = (i : ℤ)*(2*k) by ring]
    exact Int.mul_le_of_le_ediv (by omega) hd
  have ht' : 1 ≤ (i : ℤ)*k := by
    have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (i:ℤ) by omega) (show 0 ≤ k by omega)
    omega
  have hs : ∀ u, Shell (Lift o z r ℓ) y (i*k) u →
      u ∈ stage o z r ℓ y k i \ stage o z r ℓ y k (i+1) := by
    intro u h
    rw [mem_sdiff,mem_stage,mem_stage_next hi hk]
    exact ⟨shell_in_trial h hk, fun ho => (not_lt.mpr h.2.2) ho.2⟩
  refine ⟨fun _ hu => mem_volume.mpr (trial_subset (mem_stage.mp hu)), ?_, ?_,
    fun _ hu => hs _ (mem_farSites.mp hu).1, fun _ hu => hs _ (mem_nearSites.mp hu).1,
    disjoint_left.mpr fun _ hf he => (mem_farSites.mp hf).2 (mem_nearSites.mp he).2, ?_⟩
  · intro v hv
    rw [mem_stage_next hi hk] at hv
    rw [mem_stage, Trial]
    split
    · exact hv.1
    · exact ⟨hv.1,by have := hv.2; omega⟩
  · rw [mem_stage_next hi hk]
    exact target_outside hx (by omega) ht
  · intro v hv
    have heq : (fun u => u ∈ stage o z r ℓ y k (i+1)) = Outer (Lift o z r ℓ) y (i*k) :=
      funext fun _ => propext (mem_stage_next hi hk)
    rw [Rim,heq] at hv
    rcases outer_exterior hv with he|hsh
    · exact Or.inr (Or.inr ⟨rim_volume.mpr he,fun h => center_not_exterior _ y ht' (h ▸ hv)⟩)
    · by_cases hn : Near H j₀ v
      · exact Or.inr (Or.inl (mem_nearSites.mpr ⟨hsh,hn⟩))
      · exact Or.inl (mem_farSites.mpr ⟨hsh,hn⟩)

/-- No abstract probability hypothesis beyond the marginal estimate (3). -/
theorem block_response {m : Model} {a C : ℝ} (mix : SetEstimate m a C)
    (hx : Lift o z r ℓ x) (H : Family) (j₀ : ℕ) (hk : 2 ≤ k) (ζ : Env)
    {X : Type} (B : X → Env) (hb : ∀ b, AgreeOff (volume o z r ℓ) y (B b) ζ) :
    Response a C (floorProb m)
      (fun j : ℕ => Trial (Lift o z r ℓ) y (j*k) k)
      (fun j : ℕ => nearSites o z r ℓ H y (j*k) j₀)
      (fun j : ℕ => farSites o z r ℓ H y (j*k) j₀)
      1 (supNorm (x-y)/(2*k)).toNat X
      (fun b => plus m (volume o z r ℓ) (B b) x) := by
  have eq : (fun j u => u ∈ stage o z r ℓ y k j) =
      (fun j : ℕ => Trial (Lift o z r ℓ) y (j*k) k) :=
    funext fun _ => funext fun _ => propext mem_stage
  rw [← eq,← stage_one o z r ℓ y k]
  refine build_response mix _ _ _ ?_ ζ B hb
  intro j hj hd
  exact shell_cut hx H j₀ hk hj (by omega)

set_option maxRecDepth 4096 in
/-- Uniform, integer-exponent decay for a genuine one-boundary-spin flip. -/
theorem integer_decay {m : Model} {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (mix : SetEstimate m a C) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 4*(ℓ+1) < L →
    ∀ x y : Point, x ∈ volume o z r ℓ → Rim (volume o z r ℓ) y →
    ∀ η ζ : Env, AgreeOff (volume o z r ℓ) y η ζ →
      let D := supNorm (x-y)
      let k := ⌈K * log ((D : ℝ)+2)⌉
      2 ≤ k ∧ |plus m (volume o z r ℓ) η x - plus m (volume o z r ℓ) ζ x| ≤
        ρ ^ (D/(2*k)).toNat := by
  obtain ⟨hc,hc'⟩ := floorProb_range m
  obtain ⟨j₀,K,hK,hr,hr',hgeom⟩ := conditional_graph_ball_decay ha hC hc hc'
  refine ⟨K,_,hK,hr,hr',?_⟩
  intro L o z r ℓ hL x y hx hy η ζ hη D k
  obtain ⟨H,_,hlocal⟩ := hgeom L o z r ℓ hL
  obtain ⟨hk,hdec⟩ := hlocal x y (mem_volume.mp hx) (rim_volume.mp hy)
  let B : Bool → Env := fun b => if b then η else ζ
  have hb : ∀ b, AgreeOff (volume o z r ℓ) y (B b) ζ := by
    intro b
    cases b
    · exact fun _ _ _ => rfl
    · exact hη
  have hresp := block_response mix (mem_volume.mp hx) H j₀ hk ζ B hb
  exact ⟨hk,hdec Bool _ hresp true false⟩

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Floor and ceiling in the decay estimate -/

def scale (K : ℝ) : ℝ := K + 1/log 2

def rate (K ρ : ℝ) : ℝ := -log ρ / (2*scale K)

def profile (a d : ℝ) : ℝ := exp (-a*d / log (d+2))

theorem scale_pos {K : ℝ} (hK : 0 < K) : 0 < scale K :=
  add_pos hK (div_pos one_pos (Real.log_pos (by norm_num)))

theorem rate_pos {K ρ : ℝ} (hK : 0 < K) (hr : 0 < ρ) (hr' : ρ < 1) :
    0 < rate K ρ :=
  div_pos (neg_pos.mpr (Real.log_neg hr hr')) (mul_pos (by norm_num) (scale_pos hK))

theorem rounded_bound {D k : ℤ} {K ρ : ℝ} (hd : 0 ≤ D) (hK : 0 < K)
    (hr : 0 < ρ) (hr' : ρ < 1) (hk : 2 ≤ k)
    (he : k = ⌈K * log ((D : ℝ)+2)⌉) :
    ρ ^ (D/(2*k)).toNat ≤ exp (-log ρ) * profile (rate K ρ) D := by
  let n := (D/(2*k)).toNat
  let d : ℝ := D
  have hd0 : 0 ≤ d := by unfold d; exact_mod_cast hd
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hl : log 2 ≤ log (d+2) := Real.log_le_log (by norm_num) (by linarith)
  have hpos : 0 < log (d+2) := h₂.trans_le hl
  have hlarge : (k : ℝ) ≤ scale K * log (d+2) := by
    have hb : 1 ≤ 1/log 2 * log (d+2) := by
      rw [one_div,inv_mul_eq_div]
      exact (le_div_iff₀ h₂).mpr (by linarith)
    have hceil : (k : ℝ) < K*log (d+2)+1 := by rw [he]; exact Int.ceil_lt_add_one _
    rw [scale, add_mul]
    linarith
  have hdv : d ≤ ((n : ℝ)+1)*(2*(k : ℝ)) := by
    have hraw := Int.lt_ediv_add_one_mul_self D (show 0 < 2*k by omega)
    have hn : (n : ℤ) = D/(2*k) := Int.toNat_of_nonneg (Int.ediv_nonneg hd (by omega))
    have hdv' : D ≤ ((n:ℤ)+1)*(2*k) := by rw [hn]; exact hraw.le
    unfold d
    exact_mod_cast hdv'
  have hscale := scale_pos hK
  have hfrac : d/(2*scale K*log (d+2)) ≤ (n : ℝ)+1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine hdv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hcoeff : -(rate K ρ)*d / log (d+2) = d/(2*scale K*log (d+2))*log ρ := by
    unfold rate
    field_simp
  have hneg := Real.log_neg hr hr'
  have hpow : ρ^n = exp ((n : ℝ)*log ρ) := by rw [exp_natCast_mul,exp_log hr]
  change ρ^n ≤ exp (-log ρ)*profile (rate K ρ) d
  rw [hpow, profile, ← exp_add, hcoeff, exp_le_exp]
  linarith [mul_le_mul_of_nonpos_right hfrac hneg.le]

theorem pointwise {m : Model} {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (mix : SetEstimate m a C) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 4*(ℓ+1) < L →
    ∀ x y : Point, x ∈ volume o z r ℓ → Rim (volume o z r ℓ) y →
    ∀ η ζ : Env, AgreeOff (volume o z r ℓ) y η ζ →
      |plus m (volume o z r ℓ) η x - plus m (volume o z r ℓ) ζ x| ≤
        B * profile b (supNorm (x-y)) := by
  obtain ⟨K,ρ,hK,hr,hr',hint⟩ := integer_decay ha hC mix
  refine ⟨exp (-log ρ),rate K ρ,exp_pos _,rate_pos hK hr hr',?_⟩
  intro L o z r ℓ hL x y hx hy η ζ he
  obtain ⟨hk,h⟩ := hint L o z r ℓ hL x y hx hy η ζ he
  have hd : 0 ≤ supNorm (x-y) := (abs_nonneg _).trans (le_max_left _ _)
  exact h.trans (rounded_bound hd hK hr hr' hk rfl)

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Summable radial profile by an elementary telescoping majorant -/

def tailFactor (b : ℝ) : ℝ := (Nat.factorial 6 : ℝ) * (6/b^2)^3

theorem tailFactor_pos {b : ℝ} (hb : 0 < b) : 0 < tailFactor b := by
  have h : 0 < Nat.factorial 6 := Nat.factorial_pos _
  unfold tailFactor
  positivity

theorem profile_cube {b d : ℝ} (hb : 0 < b) (hd : 1 ≤ d) :
    profile b d ≤ tailFactor b / d^3 := by
  have hd' : 0 < d := by linarith
  have hlog : 0 < log (d+2) := Real.log_pos (by linarith)
  have hl : log (d+2)^2 ≤ 6*d := by
    have ht := Real.pow_div_factorial_le_exp _ hlog.le 2
    rw [exp_log (by linarith)] at ht
    norm_num [Nat.factorial] at ht
    linarith
  let w := b*d / log (d+2)
  have hw : 0 < w := by unfold w; positivity
  have hid : w * log (d+2) = b*d := div_mul_cancel₀ _ hlog.ne'
  have hsq : d*b^2 ≤ 6*w^2 := by
    apply le_of_mul_le_mul_right _ hd'
    have hmul := mul_le_mul_of_nonneg_left hl (sq_nonneg w)
    have heq : (w*log (d+2))^2 = (b*d)^2 := congrArg (fun z : ℝ => z^2) hid
    linarith
  have hbase : d ≤ (6/b^2)*w^2 := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr hsq
  have hex : w^6 ≤ exp w * (Nat.factorial 6 : ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp w hw.le 6)
  have hcube : d^3 ≤ tailFactor b * exp w := by
    calc
      _ ≤ ((6/b^2)*w^2)^3 := pow_le_pow_left₀ hd'.le hbase 3
      _ = (6/b^2)^3 * w^6 := by ring
      _ ≤ (6/b^2)^3 * (exp w * (Nat.factorial 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hex (by positivity)
      _ = _ := by unfold tailFactor; ring
  have he : -b*d / log (d+2) = -w := by unfold w; ring
  rw [profile, he, exp_neg,← one_div]
  exact (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr (by rw [one_mul];exact hcube)

/-- The n-th term corresponds to distance n+1. -/
def radial (b : ℝ) (n : ℕ) : ℝ := 8*((n:ℝ)+1) * profile b ((n:ℝ)+1)

theorem radial_nonneg (b : ℝ) (n : ℕ) : 0 ≤ radial b n := by
  unfold radial profile
  positivity

theorem radial_term {b : ℝ} (hb : 0 < b) (n : ℕ) :
    radial b n ≤ 16*tailFactor b * (1/((n:ℝ)+1) - 1/(((n+1 : ℕ):ℝ)+1)) := by
  rw [Nat.cast_add, Nat.cast_one]
  let d : ℝ := (n:ℝ)+1
  have hd : 1 ≤ d := by unfold d; simp
  have hd' : 0 < d := by linarith
  have hdiff : 1/d^2 ≤ 2*(1/d-1/(d+1)) := by
    field_simp
    linarith
  calc
    _ ≤ 8*d * (tailFactor b / d^3) :=
      mul_le_mul_of_nonneg_left (profile_cube hb hd) (by positivity)
    _ = 8*tailFactor b * (1/d^2) := by field_simp
    _ ≤ 8*tailFactor b * (2*(1/d-1/(d+1))) :=
      mul_le_mul_of_nonneg_left hdiff (mul_nonneg (by norm_num) (tailFactor_pos hb).le)
    _ = 16*tailFactor b * (1/d - 1/(d+1)) := by ring

theorem radial_partial {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∑ n ∈ range N, radial b n ≤ 16*tailFactor b := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr : 0 ≤ r N := by unfold r; positivity
  have h0 : r 0 = 1 := by simp [r]
  calc
    _ ≤ ∑ n ∈ range N, 16*tailFactor b * (r n - r (n+1)) :=
      sum_le_sum fun n _ => radial_term hb n
    _ = 16*tailFactor b * (1-r N) := by rw [← mul_sum, sum_range_sub', h0]
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (tailFactor_pos hb).le) (by linarith)

theorem radial_summable {b : ℝ} (hb : 0 < b) : Summable (radial b) :=
  summable_of_sum_range_le (radial_nonneg b) (radial_partial hb)

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Counting sup-norm spheres and summing the actual influence -/

def square (y : Point) (n : ℕ) : Finset Point :=
  Icc (y.1-(n:ℤ)) (y.1+n) ×ˢ Icc (y.2-(n:ℤ)) (y.2+n)

theorem mem_square {x y : Point} {n : ℕ} :
    x ∈ square y n ↔ supNorm (x-y) ≤ (n:ℤ) := by
  simp only [square, mem_product, mem_Icc, supNorm, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg]
  omega

theorem square_card (y : Point) (n : ℕ) : (square y n).card = (2*n+1)^2 := by
  rw [square, card_product, Int.card_Icc, Int.card_Icc, pow_two]
  congr 1 <;> omega

theorem sphere_card (y : Point) (n : ℕ) :
    (square y (n+1) \ square y n).card = 8*(n+1) := by
  have h : square y n ⊆ square y (n+1) := by
    intro u hu
    rw [mem_square] at hu ⊢
    omega
  have hc := card_sdiff_add_card_eq_card h
  rw [square_card,square_card] at hc
  apply Nat.add_right_cancel (m := (2*n+1)^2)
  rw [hc]
  ring

def layer (y x : Point) : ℕ := (supNorm (x-y) - 1).toNat

theorem layer_spec {x y : Point} (hxy : x ≠ y) :
    supNorm (x-y) = (layer y x : ℤ)+1 := by
  have hd : 1 ≤ supNorm (x-y) := by
    by_contra h
    apply hxy
    simp only [supNorm,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h
    exact Prod.ext (by omega) (by omega)
  unfold layer
  omega

theorem layer_card {s : Finset Point} {y : Point} (hy : y ∉ s) (n : ℕ) :
    (s.filter (fun x => layer y x = n)).card ≤ 8*(n+1) := by
  rw [← sphere_card y n]
  apply card_le_card
  intro x hx
  obtain ⟨hx',h⟩ := mem_filter.mp hx
  have hl := layer_spec (show x ≠ y from fun he => hy (he ▸ hx'))
  rw [mem_sdiff, mem_square, mem_square]
  omega

theorem sum_profile {s : Finset Point} {y : Point} (hy : y ∉ s) {b : ℝ} (hb : 0 < b) :
    ∑ x ∈ s, profile b (supNorm (x-y)) ≤ 16*tailFactor b := by
  let N := s.sup (layer y)+1
  have hmap : ∀ x ∈ s, layer y x ∈ range N :=
    fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (le_sup hx))
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (radial_partial hb N)
  refine sum_le_sum ?_
  intro n _
  let S := s.filter (fun x => layer y x = n)
  calc
    _ = ∑ _x ∈ S, profile b ((n:ℝ)+1) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx',h⟩ := mem_filter.mp hx
      have hl := layer_spec (show x ≠ y from fun he => hy (he ▸ hx'))
      rw [hl,h,Int.cast_add,Int.cast_natCast,Int.cast_one]
    _ ≤ radial b n := by
      rw [sum_const, nsmul_eq_mul,radial]
      have h : S.card ≤ 8*(n+1) := layer_card hy n
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (exp_pos _).le

theorem influence_sum {s : Finset Point} {y : Point} (hy : y ∉ s)
    {B b : ℝ} (hB : 0 < B) (hb : 0 < b) {g : Point → ℝ}
    (hg : ∀ x ∈ s, g x ≤ B * profile b (supNorm (x-y))) :
    ∑ x ∈ s, g x ≤ B * (16*tailFactor b) := by
  refine (sum_le_sum hg).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_profile hy hb) hB.le

/-- Lemma 3 of revision 4, under equation (3). The constants are chosen
before the torus, center, radius, window, changed site, and exterior spins.
The conclusion is valid already for L > 4(ℓ+1), including ℓ = 0. -/
theorem lemma3 (m : Model) (eq3 : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ SetEstimate m a C) :
    ∃ C₂ a₂ M : ℝ, 0 < C₂ ∧ 0 < a₂ ∧ 0 < M ∧
    ∀ (L : ℕ) (o z : Torus L) (r ℓ : ℕ), 4*(ℓ+1) < L →
      let U := volume o z r ℓ
      ∀ y : Point, Rim U y → ∀ η ζ : Env, AgreeOff U y η ζ →
        (∀ x ∈ U, let D : ℝ := supNorm (x-y)
                  |plus m U η x - plus m U ζ x| ≤ C₂ * exp (-a₂*D / log (D+2))) ∧
        (∑ x ∈ U, |plus m U η x - plus m U ζ x|) ≤ M := by
  obtain ⟨a,C,ha,hC,mix⟩ := eq3
  obtain ⟨B,b,hB,hb,hpt⟩ := pointwise ha hC mix
  refine ⟨B,b,B*(16*tailFactor b),hB,hb,
    mul_pos hB (mul_pos (by norm_num) (tailFactor_pos hb)),?_⟩
  intro L o z r ℓ hL U y hy η ζ he
  have h (x : Point) (hx : x ∈ U) :
      |plus m U η x - plus m U ζ x| ≤ B * profile b (supNorm (x-y)) :=
    hpt L o z r ℓ hL x y hx hy η ζ he
  exact ⟨h, influence_sum hy.1 hB hb h⟩

end
end IsingGraphBalls.Gibbs

namespace IsingGraphBalls.Gibbs
open Finset Real FiniteShell
noncomputable section

/-! ## Checks on the model, independent of the proof of Lemma 3 -/

theorem not_own_neighbor (x : Point) : x ∉ nbrs x := by
  rw [mem_nbrs]
  simp [Neighbors,l1]

theorem singleton_score (m : Model) (x : Point) (ξ : Env) :
    score m {x} ξ =
      spin ξ x * (m.β*m.h + m.β*m.J * ∑ v ∈ nbrs x, spin ξ v) := by
  have hd : Disjoint ((nbrs x).image fun y => (x,y)) ((nbrs x).image fun y => (y,x)) := by
    apply disjoint_left.mpr
    rintro e h₁ h₂
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    obtain ⟨v,_,he⟩ := mem_image.mp h₂
    have hx : x = u := (Prod.mk.inj he).2
    exact not_own_neighbor x (hx.symm ▸ hu)
  rw [score, sum_singleton, links, singleton_biUnion, sum_union hd]
  rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  simp only [bond, ← mul_sum, ← sum_mul]
  ring

private theorem ratio_tanh {p q h : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : p * exp (-h) = q * exp h) :
    p / (p+q) = (1 + Real.tanh h)/2 := by
  rw [Real.tanh_eq]
  have hs : 0 < exp h + exp (-h) := add_pos (exp_pos _) (exp_pos _)
  field_simp
  linarith

/-- The conditional probability obtained by normalizing the two states with
a fixed complement is exactly the single-site heat-bath probability of §1. -/
theorem heat_bath (m : Model) (s : Finset Point) (η : Env) (σ : Spins s)
    {x : Point} (hx : x ∈ s) (hplus : put s σ η x = true) :
    law m s η σ / (law m s η σ + law m s η (toggle x σ)) =
      (1 + Real.tanh (m.β*m.h + m.β*m.J * ∑ v ∈ nbrs x, spin (put s σ η) v))/2 := by
  have h := score_difference m (singleton_subset_iff.mpr hx)
    (ξ := put s σ η) (ζ := put s (toggle x σ) η)
    (fun _ hu => (toggle_away σ η (by simpa using hu)).symm)
  have hn : ∑ v ∈ nbrs x, spin (put s (toggle x σ) η) v =
      ∑ v ∈ nbrs x, spin (put s σ η) v := by
    apply sum_congr rfl
    intro v hv
    have hne : v ≠ x := fun he => not_own_neighbor x (he ▸ hv)
    simp only [spin, toggle_away σ η hne]
  have hp : spin (put s σ η) x = 1 := by simp [spin,hplus]
  have hm : spin (put s (toggle x σ) η) x = -1 := by simp [spin,toggle_at σ η hx,hplus]
  rw [singleton_score,singleton_score,hp,hm,hn] at h
  refine ratio_tanh (law_pos _ _ _ _) (law_pos _ _ _ _) ?_
  unfold law weight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← exp_add,← exp_add]
  have heq : score m s (put s σ η) +
      -(m.β*m.h + m.β*m.J * ∑ v ∈ nbrs x, spin (put s σ η) v) =
      score m s (put s (toggle x σ) η) +
      (m.β*m.h + m.β*m.J * ∑ v ∈ nbrs x, spin (put s σ η) v) := by linarith
  rw [heq]

/-- A concrete check that the input estimate is satisfiable on *all* finite sets. -/
theorem zero_beta_estimate (m : Model) (hβ : m.β = 0) : SetEstimate m 1 1 := by
  intro s F hf η ζ
  have hw : weight m s η = weight m s ζ := by
    funext σ
    simp [weight,score,hβ]
  have hl (σ : Spins s) : law m s η σ = law m s ζ σ := by
    rw [law,law,partition,partition,hw]
  have hp (f : Spins F) : projected m s η F f = projected m s ζ F f := by
    unfold projected
    refine sum_congr rfl ?_
    intro σ _
    have hr : readOn F (put s σ η) = readOn F (put s σ ζ) := by
      funext u
      exact (put_in σ η (hf u.property)).trans (put_in σ ζ (hf u.property)).symm
    rw [hr,hl]
  simp only [hp, sub_self, abs_zero, sum_const_zero, zero_div, one_mul]
  exact sum_nonneg fun _ _ => (exp_pos _).le

end
end IsingGraphBalls.Gibbs


#print axioms IsingGraphBalls.Gibbs.joint_atom
#print axioms IsingGraphBalls.Gibbs.resample_plus
#print axioms IsingGraphBalls.Gibbs.block_response
#print axioms IsingGraphBalls.Gibbs.radial_summable
#print axioms IsingGraphBalls.Gibbs.lemma3
#print axioms IsingGraphBalls.Gibbs.heat_bath
#print axioms IsingGraphBalls.Gibbs.zero_beta_estimate
