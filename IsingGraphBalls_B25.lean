import IsingGraphBalls_B24

/-!
# Batch 25. Exact radius-one distances and the entanglement gap

Rapid mixing on graph balls of the two-dimensional Ising torus, v6,
Appendix B, Proposition 7, equations (13) and (14). Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

* proposition_seven combines the exact formulas of eq13 and the general
  bounds of OneBounds.eq14. The bath has balanced X,Y channels and κ = 0.
* quad_le_charges and quad_self retain both diagonal terms of Batch 24.
  paired_general and paired_aligned distinguish the two kinds of fields.
  weighted_cs completes squares at the field masses used by the optimizer.
* optimizer lives on the actual ball at every period L ≥ 3. optimal_mass,
  middle_orthogonal and extreme_equal specify the ten block components.
  optimal_attains and product_attains certify the two input states.
* gap, strict_gap and maximizer_entangled hold at all finite t ≥ 0 when
  β = 0. The cut is the centre versus the entire boundary.
-/

set_option autoImplicit false
namespace IsingGraphBalls.OneExact
open Finset Matrix Real Gibbs Dynamics Davies RadiusOne Rayleigh OneBounds LayerBound
open scoped Classical ComplexOrder ComplexConjugate Matrix
noncomputable section

local instance bd {L : ℕ} {o : Torus L} : DecidableEq (Boundary o 1) :=
  fun _ _ => Classical.propDecidable _

section

/-! ## Weights of the five fields -/

/-- k counts positive neighbours. The extreme fields are b = -4 and b = 4. -/
def Extreme (k : Fin 5) : Prop := k = 0 ∨ k = 4

def alpha (q : ℝ) (k : Fin 5) : ℝ := if Extreme k then 1/2 else (2-q)/4

def loss (q : ℝ) : ℝ := (2-q)/(20-4*q)

/-- The prescribed mass of a single label, before summing the two spins. -/
def share (q : ℝ) (k : Fin 5) : ℝ := if Extreme k then loss q else 1/(10-2*q)

def value (q : ℝ) : ℝ := q * ((18-3*q)/(10-2*q))

theorem q_range {t : ℝ} (ht : 0 ≤ t) : 0 < exp (-t/2) ∧ exp (-t/2) ≤ 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (by linarith only [ht])⟩

theorem q_square (t : ℝ) : exp (-t) = exp (-t/2)^2 := by
  rw [sq,← exp_add]
  congr 1
  ring

variable {q : ℝ} (hq : q ≤ 1)
include hq

theorem loss_range : 0 < loss q ∧ loss q ≤ 1 := by
  have hd : 0 < 20 - 4*q := by linarith
  rw [loss]
  exact ⟨div_pos (by linarith) hd,(div_le_one hd).mpr (by linarith)⟩

theorem share_pos (k : Fin 5) : 0 < share q k := by
  unfold share
  split
  · exact (loss_range hq).1
  · exact one_div_pos.mpr (by linarith)

theorem alpha_pos (k : Fin 5) : 0 < alpha q k := by
  unfold alpha
  split <;> linarith

theorem weighted_share (k : Fin 5) : alpha q k * (2 * share q k) = loss q := by
  have hd : 0 < 10-2*q := by linarith
  unfold alpha share
  split
  · ring
  · unfold loss
    rw [show 20-4*q = 2*(10-2*q) by ring]
    field_simp [hd.ne']
    ring

theorem share_total : ∑ k, 2 * share q k = 1 := by
  have hd : 0 < 10-2*q := by linarith
  norm_num [Fin.sum_univ_succ,share,Extreme,loss]
  rw [show 20-4*q = 2*(10-2*q) by ring]
  field_simp [hd.ne']
  ring

theorem value_eq : 2*q*(1-loss q) = value q := by
  have hd : 0 < 10-2*q := by linarith
  unfold value loss
  rw [show 20-4*q = 2*(10-2*q) by ring]
  field_simp [hd.ne']
  ring

theorem gap_eq : value q - 9/5 * q = 3*q^2/(50-10*q) := by
  have hd : 0 < 10-2*q := by linarith
  unfold value
  rw [eq_div_iff (by linarith only [hq] : (50-10*q) ≠ 0)]
  linear_combination 5*q * div_mul_cancel₀ (18-3*q) hd.ne'

end

section

/-! ## Weighted Cauchy--Schwarz with equality at the prescribed masses -/

variable {q : ℝ} (hq : q ≤ 1)

include hq in
/-- Completion of squares in the five field masses y.
The normalized minimizing vector has coordinates 2 * share q k. -/
theorem weighted_cs (y : Fin 5 → ℝ) :
    loss q * (∑ k, y k)^2 ≤ ∑ k, alpha q k * y k ^ 2 := by
  let S := ∑ k, y k
  have he (k : Fin 5) :
      2 * loss q * S * y k - loss q * S^2 * (2 * share q k) ≤ alpha q k * y k^2 := by
    rw [← weighted_share hq k]
    nlinarith only [mul_nonneg (alpha_pos hq k).le (sq_nonneg (y k - 2*share q k*S))]
  have h := sum_le_sum (s := univ) (fun k _ => he k)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,share_total hq] at h
  change 2 * loss q * S * S - loss q * S^2 * 1 ≤ _ at h
  change loss q * S^2 ≤ _
  linarith only [h]

include hq in
theorem weighted_optimum :
    ∑ k, alpha q k * (2 * share q k)^2 = loss q := by
  calc
    _ = ∑ k, loss q * (2 * share q k) := by
        apply sum_congr rfl
        intro k _
        rw [sq,← mul_assoc,weighted_share hq]
    _ = _ := by rw [← Finset.mul_sum,share_total hq,mul_one]

theorem equal_cs (y : Fin 5 → ℝ) :
    1/10 * (∑ k, y k)^2 ≤ ∑ k, 1/2 * y k^2 := by
  rw [← Finset.mul_sum]
  have h := squares_cs y
  rw [Fintype.card_fin] at h
  norm_num at h
  linarith only [h]

end

section

/-! ## Exact diagonal subtraction at zero inverse temperature -/

def penalty (q a r : ℝ) : ℝ := (1-q/2)*a^2 + q/2*r^2

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (v w : UnitVec (Cfg o))

def charge (q : ℝ) (i : Label) := penalty q (z v w i) (between v w i)

def estimate (q : ℝ) (i j : Label) : ℝ :=
  q * (z v w i * z v w j - if i = j then charge v w q i else 0)

theorem estimate_sum (q : ℝ) :
    (∑ i, ∑ j, estimate v w q i j) =
    q * ((∑ i, z v w i)^2 - ∑ i, charge v w q i) := by
  unfold estimate
  simp only [← Finset.mul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [sq,Finset.sum_mul]

theorem self_amp (i : Label) : amp v v i = (mass (component i v.val) : ℂ) :=
  overlap_self _

theorem self_z (i : Label) : z v v i = mass (component i v.val) := by
  rw [z,self_amp,Complex.norm_real,Real.norm_of_nonneg (mass_nn _)]

variable (m : Model) (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t) (hb : m.β = 0)

include hb

theorem decay_zero (t : ℝ) (i j : Label) : decay m t i j = exp (-t/2) := by
  rw [decay,meanRate,c_zero m hb,c_zero m hb]
  congr 1
  ring

theorem diag_exact (i : Label) :
    contribution m hL v w t ht i i = estimate v w (exp (-t/2)) i i := by
  rw [diag_contribution,c_zero m hb,c_zero m hb,q_square,estimate,ite_eq_left rfl,charge,penalty]
  ring

theorem term_le (i j : Label) :
    contribution m hL v w t ht i j ≤ estimate v w (exp (-t/2)) i j := by
  by_cases hn : i = j
  · subst j
    exact (diag_exact v w m hL ht hb i).le
  rw [estimate,ite_eq_right hn,sub_zero,← decay_zero m hb t i j]
  exact off_le m hL ht v w hn

theorem term_self (i j : Label) :
    contribution m hL v v t ht i j = estimate v v (exp (-t/2)) i j := by
  by_cases hn : i = j
  · subst j
    exact diag_exact v v m hL ht hb i
  rw [off_contribution m hL ht v v hn,decay_zero m hb,estimate,ite_eq_right hn,sub_zero,
    self_amp,self_amp,self_z,self_z,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]

theorem quad_le_charges :
    quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤
      exp (-t/2) * ((∑ i, z v w i)^2 - ∑ i, charge v w (exp (-t/2)) i) := by
  rw [sum_contributions,← estimate_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => term_le v w m hL ht hb i j

theorem quad_self :
    quad (RadiusOne.Y m hL t ht (projector v)) v.val =
      exp (-t/2) * (1 - ∑ i, charge v v (exp (-t/2)) i) := by
  have h : ∑ i, z v v i = 1 := by
    simp only [self_z,← mass_blocks hL,v.property]
  rw [sum_contributions]
  simp_rw [term_self v m hL ht hb]
  rw [estimate_sum,h,one_pow]

end

section

/-! ## Common directions, including zero components -/

variable {I : Type}

def SameLine (u v : I → ℂ) : Prop :=
  ∃ (a b : ℂ) (r : I → ℂ), u = a • r ∧ v = b • r

theorem sameLine_single [Fintype I] (h : Fintype.card I = 1) (u v : I → ℂ) :
    SameLine u v := by
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
  refine ⟨u x,v x,fun _ => 1,?_,?_⟩
  · funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,hx i]
  · funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,hx i]

theorem sameLine_cross [Fintype I] {u v : I → ℂ} (h : SameLine u v) (w z' : I → ℂ) :
    ‖overlap w u‖ * ‖overlap z' v‖ = ‖overlap w v‖ * ‖overlap z' u‖ := by
  obtain ⟨a,b,r,rfl,rfl⟩ := h
  simp only [overlap,dotProduct_smul,smul_eq_mul,norm_mul]
  ring

variable {L : ℕ} [NeZero L] {o : Torus L}

def aligned (v : UnitVec (Cfg o)) (k : Fin 5) : Prop :=
  SameLine (component (true,k) v.val) (component (false,k) v.val)

theorem extreme_dim (hL : 3 ≤ L) (k : Fin 5) (hk : Extreme k) :
    Fintype.card (Fibre o k) = 1 := by
  rw [RadiusOne.multiplicity o hL]
  rcases hk with rfl | rfl <;> decide

theorem middle_dim (hL : 3 ≤ L) (k : Fin 5) (hk : ¬ Extreme k) :
    1 < Fintype.card (Fibre o k) := by
  rw [RadiusOne.multiplicity o hL]
  fin_cases k <;> first | decide | exact (hk (by unfold Extreme; decide)).elim

theorem aligned_extreme (hL : 3 ≤ L) (v : UnitVec (Cfg o)) (k : Fin 5) (hk : Extreme k) :
    aligned v k :=
  sameLine_single (extreme_dim hL k hk) _ _

theorem aligned_product (a : UnitVec (State (Spin o))) (b : UnitVec (State (Rim o)))
    (k : Fin 5) : aligned (tensorVec a b) k := by
  unfold aligned
  rw [product_component,product_component]
  exact ⟨_,_,_,rfl,rfl⟩

theorem cross_eq (v w : UnitVec (Cfg o)) (k : Fin 5) (h : aligned v k) :
    z v w (true,k) * z v w (false,k) =
    between v w (true,k) * between v w (false,k) :=
  sameLine_cross h (component (true,k) w.val) (component (false,k) w.val)

end

section

/-! ## The cost of each pair of opposite spins -/

theorem pair_basic {q : ℝ} (hq : 0 < q ∧ q ≤ 1) (a b r s : ℝ) :
    (2-q)/4 * (a+b)^2 ≤ penalty q a r + penalty q b s := by
  unfold penalty
  have h₀ : 0 ≤ 2-q := by linarith only [hq.2]
  nlinarith only [mul_nonneg h₀ (sq_nonneg (a-b)),
    mul_nonneg hq.1.le (add_nonneg (sq_nonneg r) (sq_nonneg s))]

theorem pair_aligned {q : ℝ} (hq : 0 < q ∧ q ≤ 1) {a b r s : ℝ} (he : a*b = r*s) :
    1/2 * (a+b)^2 + (1-q)/2 * (a-b)^2 ≤ penalty q a r + penalty q b s := by
  unfold penalty
  nlinarith only [mul_nonneg hq.1.le (sq_nonneg (r-s)),congrArg (q * ·) he]

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (v w : UnitVec (Cfg o))

variable {q : ℝ} (hq : 0 < q ∧ q ≤ 1)
include hq

theorem paired_aligned (k : Fin 5) (h : aligned v k) :
    1/2 * grouped (z v w) k ^ 2 ≤ ∑ s : Bool, charge v w q (s,k) := by
  rw [grouped,Fintype.sum_bool,Fintype.sum_bool]
  apply le_trans _ (pair_aligned hq (cross_eq v w k h))
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hq.2)
    (by norm_num)) (sq_nonneg _))

theorem paired_general (hL : 3 ≤ L) (k : Fin 5) :
    alpha q k * grouped (z v w) k ^ 2 ≤ ∑ s : Bool, charge v w q (s,k) := by
  unfold alpha
  split
  · exact paired_aligned v w hq k (aligned_extreme hL v k ‹_›)
  · rw [grouped,Fintype.sum_bool,Fintype.sum_bool]
    exact pair_basic hq _ _ _ _

theorem charge_general (hL : 3 ≤ L) :
    loss q * (∑ i, z v w i)^2 ≤ ∑ i, charge v w q i := by
  have h := weighted_cs hq.2 (grouped (z v w))
  rw [grouped_total] at h
  rw [by_field (charge v w q)]
  exact h.trans (sum_le_sum fun k _ => paired_general v w hq hL k)

theorem charge_aligned (h : ∀ k, aligned v k) :
    1/10 * (∑ i, z v w i)^2 ≤ ∑ i, charge v w q i := by
  have he := equal_cs (grouped (z v w))
  rw [grouped_total] at he
  rw [by_field (charge v w q)]
  exact he.trans (sum_le_sum fun k _ => paired_aligned v w hq k (h k))

end

section

/-! ## The two upper bounds over the original input sets -/

variable {L : ℕ} [NeZero L] {o : Torus L}
variable (m : Model) (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t) (hb : m.β = 0)
variable (v w : UnitVec (Cfg o))

include hb

theorem quad_cap {r : ℝ} (hr : r ≤ 1)
    (he : r * (∑ i, z v w i)^2 ≤ ∑ i, charge v w (exp (-t/2)) i) :
    2 * quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤ 2 * exp (-t/2) * (1-r) := by
  have hs : (∑ i, z v w i)^2 ≤ 1 := by
    have hn : 0 ≤ ∑ i, z v w i := sum_nonneg fun i _ => z_nonneg v w i
    nlinarith only [hn,total_z hL v w]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (quad_le_charges v w m hL ht hb).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]

theorem quad_bound :
    2 * quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤ value (exp (-t/2)) := by
  rw [← value_eq (q_range ht).2]
  exact quad_cap m hL ht hb v w (loss_range (q_range ht).2).2
    (charge_general v w (q_range ht) hL)

theorem aligned_bound (h : ∀ k, aligned v k) :
    2 * quad (RadiusOne.Y m hL t ht (projector v)) w.val ≤ 9/5 * exp (-t/2) := by
  apply (quad_cap m hL ht hb v w (by norm_num : (1:ℝ)/10 ≤ 1)
    (charge_aligned v w (q_range ht) h)).trans
  exact le_of_eq (by ring)

theorem full_upper (o : Torus L) :
    Audit.spectralSup (BallLayers.bath m hL o 1) t ht ≤ value (exp (-t/2)) :=
  (all_rayleigh_iff m hL o ht _).mpr (quad_bound m hL ht hb)

theorem sep_upper (o : Torus L) :
    sepDistance (BallLayers.bath m hL o 1) t ht ≤ 9/5 * exp (-t/2) := by
  apply (sep_rayleigh_iff m hL o ht _).mpr
  intro p u
  exact aligned_bound m hL ht hb (tensorVec p.1 p.2) u (aligned_product p.1 p.2)

theorem sep_exact (o : Torus L) :
    sepDistance (BallLayers.bath m hL o 1) t ht = 9/5 * exp (-t/2) :=
  le_antisymm (sep_upper m hL ht hb o) (sep_lower o hL m ht)

end

section

/-! ## Two boundary directions per field and the maximizing vector -/

variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 3 ≤ L)

theorem alternate_exists (k : Fin 5) (hk : ¬ Extreme k) :
    ∃ τ : Fibre o k, τ ≠ sample o hL k := by
  let _ : Nontrivial (Fibre o k) :=
    Fintype.one_lt_card_iff_nontrivial.mp (middle_dim hL k hk)
  exact exists_ne _

/-- Extreme fields share their unique boundary direction. Middle fields use
two different basis configurations in the same fibre. -/
def second (k : Fin 5) : Fibre o k :=
  if hk : Extreme k then sample o hL k else (alternate_exists o hL k hk).choose

theorem second_eq_iff (k : Fin 5) : second o hL k = sample o hL k ↔ Extreme k := by
  by_cases hk : Extreme k
  · simp [second,hk]
  · rw [second,dite_eq_right hk]
    exact iff_of_false (alternate_exists o hL k hk).choose_spec hk

def pick (i : Label) : Fibre o i.2 :=
  if i.1 then sample o hL i.2 else second o hL i.2

theorem pick_match (i : Label) : pick o hL i = pick o hL (opp i) ↔ Extreme i.2 := by
  rcases i with ⟨s,k⟩
  cases s
  · exact second_eq_iff o hL k
  · exact eq_comm.trans (second_eq_iff o hL k)

def entries (q : ℝ) (x : Cfg o) : ℂ :=
  if x.2 = (pick o hL (label x)).val then (√(share q (label x).2) : ℂ) else 0

theorem entries_at (q : ℝ) (i : Label) (τ : Fibre o i.2) :
    component i (entries o hL q) τ =
      if τ = pick o hL i then (√(share q i.2) : ℂ) else 0 := by
  rw [component,entries,label_place]
  simp only [place,point,Subtype.ext_iff]
  split <;> simp_all

theorem entries_mass {q : ℝ} (hq : q ≤ 1) (i : Label) :
    mass (component i (entries o hL q)) = share q i.2 := by
  rw [mass,sum_eq_single (pick o hL i)]
  · rw [entries_at,ite_eq_left rfl,root_mass _ (share_pos hq i.2).le]
  · intro τ _ hn
    rw [entries_at,ite_eq_right hn,map_zero]
  · simp

theorem entries_normalized {q : ℝ} (hq : q ≤ 1) : mass (entries o hL q) = 1 := by
  rw [mass_blocks hL,by_field]
  simp only [entries_mass o hL hq,Fintype.sum_bool,← two_mul]
  exact share_total hq

def optimizer (t : ℝ) (ht : 0 ≤ t) : UnitVec (Cfg o) :=
  ⟨entries o hL (exp (-t/2)),entries_normalized o hL (q_range ht).2⟩

variable {t : ℝ} (ht : 0 ≤ t)

theorem optimal_mass (i : Label) :
    mass (component i (optimizer o hL t ht).val) = share (exp (-t/2)) i.2 :=
  entries_mass o hL (q_range ht).2 i

theorem middle_orthogonal (i : Label) (hi : ¬ Extreme i.2) :
    overlap (component i (optimizer o hL t ht).val)
      (component (opp i) (optimizer o hL t ht).val) = 0 := by
  have hn : pick o hL i ≠ pick o hL (opp i) := mt (pick_match o hL i).mp hi
  unfold overlap
  rw [dotProduct]
  apply sum_eq_zero
  intro τ _
  simp only [Pi.star_apply,optimizer,entries_at]
  by_cases h : τ = pick o hL i
  · rw [ite_eq_right (show τ ≠ pick o hL (opp i) from fun e => hn (h.symm.trans e)),mul_zero]
  · rw [ite_eq_right h,star_zero,zero_mul]

theorem extreme_equal (i : Label) (hi : Extreme i.2) :
    component (opp i) (optimizer o hL t ht).val =
    component i (optimizer o hL t ht).val := by
  funext τ
  simp only [optimizer,entries_at]
  rw [← (pick_match o hL i).mpr hi]

end

section

/-! ## Equality in the weighted bound for the pure optimizer -/

variable {L : ℕ} [NeZero L] (o : Torus L) (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t)

theorem optimal_between (i : Label) :
    between (optimizer o hL t ht) (optimizer o hL t ht) i =
      if Extreme i.2 then share (exp (-t/2)) i.2 else 0 := by
  unfold between
  split
  · rw [extreme_equal o hL ht i ‹_›,overlap_self,optimal_mass,Complex.norm_real,
      Real.norm_of_nonneg (share_pos (q_range ht).2 i.2).le]
  · rw [middle_orthogonal o hL ht i ‹_›,norm_zero]

theorem optimal_pair (k : Fin 5) :
    (∑ s : Bool, charge (optimizer o hL t ht) (optimizer o hL t ht) (exp (-t/2)) (s,k)) =
      alpha (exp (-t/2)) k * (2*share (exp (-t/2)) k)^2 := by
  simp only [charge,self_z,optimal_mass,optimal_between,Fintype.sum_bool,penalty,alpha]
  split <;> ring

theorem optimal_total :
    ∑ i, charge (optimizer o hL t ht) (optimizer o hL t ht) (exp (-t/2)) i =
      loss (exp (-t/2)) := by
  rw [by_field,← weighted_optimum (q_range ht).2]
  exact sum_congr rfl (fun k _ => optimal_pair o hL ht k)

variable (m : Model) (hb : m.β = 0)
include hb

theorem optimal_rayleigh :
    2 * quad (RadiusOne.Y m hL t ht (projector (optimizer o hL t ht)))
      (optimizer o hL t ht).val = value (exp (-t/2)) := by
  rw [quad_self _ m hL ht hb,optimal_total,← mul_assoc,value_eq (q_range ht).2]

theorem full_lower :
    value (exp (-t/2)) ≤ Audit.spectralSup (BallLayers.bath m hL o 1) t ht := by
  rw [← optimal_rayleigh o hL ht m hb]
  exact (all_rayleigh_iff m hL o ht _).mp le_rfl (optimizer o hL t ht) (optimizer o hL t ht)

theorem full_exact :
    Audit.spectralSup (BallLayers.bath m hL o 1) t ht = value (exp (-t/2)) :=
  le_antisymm (full_upper m hL ht hb o) (full_lower o hL ht m hb)

end

section

/-! ## Equation (13), input states attaining it and strict separation -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t) (hb : m.β = 0)

theorem separable_le {R : DensityMatrix (Cfg o)} (hr : Separable R) :
    atState (BallLayers.bath m hL o 1) t (functional R) ≤
      sepDistance (BallLayers.bath m hL o 1) t ht := by
  rw [spectral_error _ ht]
  unfold sepDistance
  refine le_csSup (err_bound _ ht (fun S : SepInput (Spin o) (Rim o) => S.val)) ?_
  exact ⟨⟨R,hr⟩,rfl⟩

include hb

include ht in
theorem all_exact :
    ballDistance m hL o 1 0 le_rfl t = exp (-t/2) * ((18 - 3*exp (-t/2))/(10 - 2*exp (-t/2))) :=
  (matrix_supremum (BallLayers.bath m hL o 1) ht).trans (full_exact o hL ht m hb)

theorem eq13 :
    let q := exp (-t/2)
    ballDistance m hL o 1 0 le_rfl t = q * ((18 - 3*q)/(10 - 2*q)) ∧
    sepDistance (BallLayers.bath m hL o 1) t ht = 9/5 * q :=
  ⟨all_exact m hL o ht hb,sep_exact m hL ht hb o⟩

theorem optimal_attains :
    atState (BallLayers.bath m hL o 1) t (functional (projector (optimizer o hL t ht))) =
      ballDistance m hL o 1 0 le_rfl t := by
  refine le_antisymm ?_ ?_
  · exact state_le_distance (BallLayers.bath m hL o 1) ht _
  rw [all_exact m hL o ht hb,spectral_error _ ht]
  exact (optimal_rayleigh o hL ht m hb).symm.trans_le
    ((pure_rayleigh m hL ht (optimizer o hL t ht)).2
      (Set.mem_range_self (optimizer o hL t ht)))

theorem product_attains :
    atState (BallLayers.bath m hL o 1) t (functional (projector (witness o hL))) =
      sepDistance (BallLayers.bath m hL o 1) t ht := by
  apply le_antisymm (separable_le m hL o ht (witness_separable o hL))
  rw [sep_exact m hL ht hb o]
  exact product_lower m hL o ht

theorem gap :
    let q := exp (-t/2)
    ballDistance m hL o 1 0 le_rfl t - sepDistance (BallLayers.bath m hL o 1) t ht =
      3*q^2/(50-10*q) := by
  dsimp only
  rw [all_exact m hL o ht hb,sep_exact m hL ht hb o]
  exact gap_eq (q_range ht).2

theorem strict_gap :
    sepDistance (BallLayers.bath m hL o 1) t ht < ballDistance m hL o 1 0 le_rfl t := by
  apply sub_pos.mp
  rw [gap m hL o ht hb]
  apply div_pos (by positivity)
  linarith only [(q_range ht).2]

include ht in
/-- No separable input, pure or mixed, attains the unrestricted distance
at a finite time. -/
theorem maximizer_entangled (R : DensityMatrix (Cfg o))
    (hr : atState (BallLayers.bath m hL o 1) t (functional R) =
      ballDistance m hL o 1 0 le_rfl t) : ¬ Separable R := by
  intro hs
  exact (strict_gap m hL o ht hb).not_ge (hr ▸ separable_le m hL o ht hs)

theorem optimal_entangled : ¬ Separable (projector (optimizer o hL t ht)) :=
  maximizer_entangled m hL o ht hb _ (optimal_attains m hL o ht hb)

theorem initial_values :
    ballDistance m hL o 1 0 le_rfl 0 = 15/8 ∧
    sepDistance (BallLayers.bath m hL o 1) 0 le_rfl = 9/5 ∧
    ballDistance m hL o 1 0 le_rfl 0 - sepDistance (BallLayers.bath m hL o 1) 0 le_rfl = 3/40 := by
  rw [all_exact m hL o le_rfl hb,sep_exact m hL le_rfl hb o]
  norm_num

end

section

/-! ## v6, Appendix B, Proposition 7 -/

variable {L : ℕ} [NeZero L] (m : Model) (hL : 3 ≤ L) (o : Torus L)
variable {t : ℝ} (ht : 0 ≤ t)

/-- The two exact distances at β = 0, followed by the general bounds.
The last conjunct has no zero inverse temperature hypothesis. -/
theorem proposition_seven :
    let q := exp (-t/2)
    let p := 1 - cStar m
    let D := ballDistance m hL o 1 0 le_rfl t
    let S := sepDistance (BallLayers.bath m hL o 1) t ht
    (m.β = 0 → D = q * ((18 - 3*q)/(10 - 2*q)) ∧ S = 9/5 * q) ∧
    (9/5 * q ≤ D ∧ D ≤ 8/5 * exp (-cStar m*t) + 1/5 * q + p/5 * exp (-t)) :=
  ⟨fun hb => eq13 m hL o ht hb,eq14 m hL o ht⟩

end

end
end IsingGraphBalls.OneExact
