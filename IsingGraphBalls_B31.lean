import IsingGraphBalls_B28
import IsingGraphBalls_B29
import IsingGraphBalls_B30

/-!
# Joint acceptance, revision 6. Sections 1–5 and Appendices A–B

Manuscript SHA-256
bc2a69cd6f74a03c23239f36b297936ac0dfba18a69b15a412b466b9c2432bf2

The two-dimensional and general-dimensional lattice types are kept distinct.
Every physics input occurs as a hypothesis. In particular neither the finite
comparison nor the diagonal transfer requires a critical parameter.
-/
set_option autoImplicit false
namespace IsingGraphBalls.Final
open Real Gibbs Dynamics Slow Davies V6
open scoped Classical
noncomputable section

section Plane
variable (m : Model) {βc : ℝ} (κ : ℝ) (hk : 0 ≤ κ)

/-- One square estimate gives both direct bounds for all balls. -/
theorem fast (hs : squareInput m) :
    equationOne m ∧ UniformPolylog m ∧ linearRate m κ hk ∧ QuantumRapid m κ hk :=
  ⟨(classical_fast m hs).1, (classical_fast m hs).2,
    quantum_linear m κ hk hs, quantum_fast m κ hk hs⟩

/-- Both thresholds on the very same ball. The frozen boundary is arbitrary
in the comparison and all minus in the lower bound below. -/
theorem transfer {L : ℕ} [NeZero L] (hL : 3 ≤ L) (o : Torus L) (r : ℕ)
    (τ : State (Boundary o r)) :
    sInf {t : ℝ | 0 ≤ t ∧ Audit.dTV m hL o r τ t ≤ 1/4} ≤
      ballTime m hL o r κ hk :=
  Davies.fixed_boundary m hL o r κ hk τ

theorem slow (fc : Slow.FiniteSetCriterion m.J βc) (hh : m.h = 0) (hb : βc ≤ m.β) :
    (∀ R : ℕ, 1/(8*(R:ℝ)+4) ≤ Slow.mag m R) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ L : ℕ, ∀ hw : 2*R+5 ≤ L,
      letI : NeZero L := ⟨by omega⟩
      ∀ o : Torus L,
        let τ : State (Boundary o (R+1)) := fun _ => false
        let T := sInf {t : ℝ | 0 ≤ t ∧ Audit.dTV m (by omega) o (R+1) τ t ≤ 1/4}
        delay R ≤ T ∧ T ≤ ballTime m (by omega) o (R+1) κ hk) ∧
    ¬ UniformPolylog m ∧ ¬ QuantumPolylog m κ hk ∧ ¬ QuantumRapid m κ hk := by
  obtain ⟨hmag,ht,hp⟩ := classical_slow m fc hh hb
  refine ⟨hmag,?_,hp,(quantum_slow m κ hk fc hh hb).2⟩
  intro R hr L hw
  let : NeZero L := ⟨by omega⟩
  intro o
  exact ⟨ht R hr L (by omega) hw o, transfer m κ hk (by omega) o (R+1) _⟩

/-- The same model and the same critical parameter in Theorem 1 and Corollary 4.
The rate may depend on the chosen nonnegative dephasing strength. -/
theorem phase (hs : fastRegion m βc → squareInput m) (fc : Slow.FiniteSetCriterion m.J βc) :
    (UniformPolylog m ↔ fastRegion m βc) ∧ (Rapid m ↔ fastRegion m βc) ∧
    ∀ k : ℝ, ∀ hk' : 0 ≤ k,
      (QuantumPolylog m k hk' ↔ fastRegion m βc) ∧
      (QuantumRapid m k hk' ↔ fastRegion m βc) ∧
      (fastRegion m βc → equationOne m ∧ linearRate m k hk') ∧
      (m.h = 0 → βc ≤ m.β → classicalDelay m ∧ quantumDelay m k hk') := by
  obtain ⟨_,_,hcl,hcr⟩ := theorem_one m hs fc
  refine ⟨hcl,hcr,?_⟩
  intro k hk'
  obtain ⟨_,_,hqr,hqp⟩ := corollary_four m k hk' hs fc
  exact ⟨hqp,hqr,(joint_phase m k hk' hs fc).2.2.2⟩

/-- Section 5 and Appendix B agree on the exact admissible half-line.
Its endpoint is never attained by normalized excess on a finite trial. -/
theorem coefficients {S : Set Model} (hS : S.Nonempty) :
    {C : ℝ | Sharpness.Admissible S C} = Set.Ici (Sharpness.optimal S) ∧
    (Sharpness.optimal S = 9/5 ↔ sInf (Sharpness.a '' S) = 0) ∧
    (Sharpness.optimal S = 9/5 → Sharpness.optimal S ∉ Sharpness.values S) ∧
    (0 < Sharpness.floorA S →
      Sharpness.optimal S ≤ (17 + exp (-2*Sharpness.floorA S))/10 ∧
      (17 + exp (-2*Sharpness.floorA S))/10 < 9/5) := by
  have ho := Sharpness.optimal_eq_iff hS
  refine ⟨?_,ho,fun h => Sharpness.endpoint_not_attained hS (ho.mp h),
    (family_criterion hS).2⟩
  ext C
  have hl := Sharpness.optimal_least hS
  exact ⟨fun h => hl.2 h, fun h => (Sharpness.admissible_iff S C).mpr
    (fun _ hx => ((Sharpness.admissible_iff S _).mp hl.1 hx).trans h)⟩

end Plane

section General
open HighDim
variable {d L R : ℕ}

/-- Exact agreement of the time constants, independent of any lattice identification. -/
theorem delay_two (r : ℕ) :
    max (log (4/3)) (HighDim.rate 2 * r / log ((r:ℝ)+2)) = delay r := by
  rw [HighDim.rate_two]
  rfl

/-- An unconditional comparison on embedded balls, including both time thresholds. -/
theorem diagonal [NeZero L] (hd : 2 ≤ d) (m : Model) (hL : 2*R+5 ≤ L)
    (o : Tor d L) (κ : ℝ) (hk : 0 ≤ κ) :
    (∀ (t : ℝ) (ht : 0 ≤ t), 2 * Quantum.classicalMax m (by omega) hL o t ≤
      Quantum.quantumDistance m (by omega) hL o κ hk t ht) ∧
    (∀ τ : State (Rim o R), Slow.mixTime (frozenChain m (by omega) hL o τ) (1/4) ≤
      Quantum.ballTime m (by omega) hL o κ hk) :=
  ⟨fun _ ht => (Quantum.diagonal_comparison m (by omega) hL o κ hk ht).2,
    Quantum.fixed_boundary m (by omega) hL o κ hk⟩

/-- Common constants are fixed before the model, radius, side length and κ.
The magnetization estimate and the time chain use a single criterion. -/
theorem sections_four_five (hd : 2 ≤ d) :
    0 < magRate d ∧ 0 < HighDim.rate d ∧
    ∀ (m : Model) (βc : ℝ), m.h = 0 → HighDim.FiniteSetCriterion d m.J βc → βc ≤ m.β →
    ∀ r : ℕ, magRate d / ((r:ℝ)+1)^(d-1) ≤ HighDim.mag d m r ∧
    ∀ n : ℕ, ∀ hw : 2*r+5 ≤ n,
      letI : NeZero n := ⟨by omega⟩
      ∀ (o : Tor d n) (κ : ℝ) (hk : 0 ≤ κ),
        let T := Slow.mixTime (frozenChain m (by omega) hw o ⊥) (1/4)
        max (log (4/3)) (HighDim.rate d * r / log ((r:ℝ)+2)) ≤ T ∧
          T ≤ Quantum.ballTime m (by omega) hw o κ hk := by
  refine ⟨magRate_pos (by omega),HighDim.rate_pos (by omega),?_⟩
  intro m βc h fc hb r
  have hs := static_bounds hd m h fc hb r
  refine ⟨hs.1.trans hs.2,?_⟩
  intro n hw
  let : NeZero n := ⟨by omega⟩
  intro o k hk
  exact ⟨HighDim.explicit_lower hd m h fc hb hw o,(diagonal hd m hw o k hk).2 ⊥⟩

/-- Already the all-minus subfamily would have to satisfy this estimate. -/
def minusPolylog (d : ℕ) (hd : 2 ≤ d) (m : Model) : Prop :=
  ∃ (p C : ℝ), 0 ≤ p ∧ 0 < C ∧
    ∀ (r : ℕ), 1 ≤ r → ∀ (n : ℕ) [NeZero n] (hw : 2*r+5 ≤ n) (o : Tor d n),
      Slow.mixTime (frozenChain m (by omega) hw o ⊥) (1/4) ≤
        C * log ((Quantum.volume o r:ℝ)+2)^p

theorem no_minus_polylog (hd : 2 ≤ d) (m : Model) {βc : ℝ} (h : m.h = 0)
    (fc : HighDim.FiniteSetCriterion d m.J βc) (hb : βc ≤ m.β) :
    ¬ minusPolylog d hd m := by
  rintro ⟨p,C,_,hC,hu⟩
  obtain ⟨k,hk⟩ := exists_nat_gt p
  obtain ⟨r,hr,ha⟩ := Quantum.beats_power (d:=d) (by omega) k C
  let n := 2*r+5
  let : NeZero n := ⟨by unfold n; omega⟩
  let o : Tor d n := 0
  have hl := (le_max_right _ _).trans (HighDim.explicit_lower hd m h fc hb
    (show 2*r+5 ≤ n from le_rfl) o)
  have ht := rpow_le_rpow_of_exponent_le (Quantum.log_volume o r) hk.le
  rw [rpow_natCast] at ht
  have hw := ht.trans (pow_le_pow_left₀ (zero_le_one.trans (Quantum.log_volume o r))
    (Quantum.log_volume_le o rfl) k)
  exact (not_le.mpr ha) (hl.trans ((hu r hr n le_rfl o).trans (mul_le_mul_of_nonneg_left hw hC.le)))

theorem obstructions (hd : 2 ≤ d) (m : Model) {βc : ℝ} (h : m.h = 0)
    (fc : HighDim.FiniteSetCriterion d m.J βc) (hb : βc ≤ m.β) :
    ¬ minusPolylog d hd m ∧ ∀ κ : ℝ, ∀ hk : 0 ≤ κ,
      ¬ Quantum.Polylog d hd m κ hk ∧ ¬ Quantum.PolynomialBound d hd m κ hk :=
  ⟨no_minus_polylog hd m h fc hb,fun κ hk => ⟨Quantum.no_polylog d hd m κ hk h fc hb,
    Quantum.no_polynomial d hd m κ hk h fc hb⟩⟩

end General
end
end IsingGraphBalls.Final
