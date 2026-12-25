import GelfondSarnak.Power.OriginalRationalSlopeTests
import GelfondSarnak.Transfer.PolynomialRows.Slopes.ActualTests

/-! # Simultaneous slopes for the complete original lower-test family

The signed lower-test family is used without deleting a test or
changing its near-height rule. The actual finite cardinality gives the
small-ball union budget. One real slope per genuine multiplier group
then supplies all original marginal and mixed tests everywhere.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer
open Transfer.PolynomialRows

/-- Paper: b:sp-marg, b:sp-mix. The literal signed test family
and the stronger common radius Q^(-40) have total Haar exclusion mass
strictly below one under the displayed original finite size budget. -/
theorem originalLowerSlope_radius_budget {Label : Type*} [Fintype Label]
    {H Q : ℕ} (hQ : 1 ≤ Q) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (hbudget : 24 * (Fintype.card Label : ℝ) * H < (Q : ℝ) ^ 10) :
    (∑ _test : ↥(lowerTestFamily H Q lowerHeight near),
      2 * ((Q : ℝ) ^ 40)⁻¹) < 1 := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hcard : (Fintype.card ↥(lowerTestFamily H Q lowerHeight near) : ℝ) ≤
      12 * (Fintype.card Label : ℝ) * H * (Q : ℝ) ^ 30 := by
    rw [Fintype.card_coe]
    exact_mod_cast lowerTestFamily_card hQ lowerHeight near
  calc
    _ = (Fintype.card ↥(lowerTestFamily H Q lowerHeight near) : ℝ) *
        (2 * ((Q : ℝ) ^ 40)⁻¹) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (12 * (Fintype.card Label : ℝ) * H * (Q : ℝ) ^ 30) *
        (2 * ((Q : ℝ) ^ 40)⁻¹) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (24 * (Fintype.card Label : ℝ) * H) / (Q : ℝ) ^ 10 := by
      field_simp [hQpos.ne']
      <;> ring
    _ < 1 := (div_lt_one (by positivity)).mpr hbudget

/-- Paper: b:sp-marg, b:sp-mix. The original actual signed
test family has a common slope choice. All group labels, denominator
divisibilities, near-height clauses, nonzero frequencies and the two
different target tolerances remain exactly those of OriginalLowerTests.
The only same-group condition is the original rational noncancellation,
which is arithmetic and independent of every selected real slope. -/
theorem exists_original_lower_slopes {Group Label : Type*}
    [Fintype Group] [Fintype Label] {H Q modulus target : ℕ}
    (hQ : 1 ≤ Q) (hmodulus : 0 < modulus) (htarget : 0 < target)
    (htargetDvd : target ∣ modulus)
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (hheight : ∀ label, lowerHeight label ≤ H)
    (group : Label → Group) (reference : Label) (denominator : Label → ℕ → ℕ)
    (hdenominator : ∀ label height, 0 < denominator label height)
    (hdenominatorDvd : ∀ label height, height ≤ lowerHeight label →
      denominator label height ∣ modulus)
    (hnoncancellation : ∀ test : ↥(lowerTestFamily H Q lowerHeight near),
      group test.val.label = group reference →
      (test.val.frequency : ℝ) / (denominator test.val.label test.val.height : ℝ) +
        (test.val.targetFrequency : ℝ) / (target : ℝ) ≠ 0)
    (hbudget : 24 * (Fintype.card Label : ℝ) * H < (Q : ℝ) ^ 10) :
    ∃ slope : Group → ℝ,
      (∀ index, slope index ∈ Set.Ico 0 (modulus : ℝ)) ∧
      OriginalLowerTests lowerHeight near Q (fun label => slope (group label))
        (fun label height => (denominator label height : ℝ)) reference (target : ℝ) := by
  let Test := ↥(lowerTestFamily H Q lowerHeight near)
  have hvalid (test : Test) : test.val.Valid lowerHeight near :=
    (Finset.mem_filter.mp test.property).2
  have hk (test : Test) : test.val.frequency ≠ 0 := by
    have hpositive := (hvalid test).2.1
    intro hzero
    simp only [hzero, abs_zero] at hpositive
    omega
  obtain ⟨slope, hbox, htests⟩ := exists_original_rational_slopes modulus hmodulus
    (fun test : Test => denominator test.val.label test.val.height) (fun _ : Test => target)
    (fun test => hdenominator _ _) (fun _ => htarget)
    (fun test => hdenominatorDvd _ _ (hvalid test).1) (fun _ => htargetDvd)
    (fun test => group test.val.label) (fun _ => group reference)
    (fun test => test.val.frequency) (fun test => test.val.targetFrequency) hk hnoncancellation
    (fun _ => ((Q : ℝ) ^ 40)⁻¹) (fun _ => by positivity)
    (originalLowerSlope_radius_budget hQ lowerHeight near hbudget)
  refine ⟨slope, hbox, ?_⟩
  have hgood := originalLowerTests_of_finite_family hQ lowerHeight near hheight
    (fun label => C (slope (group label)))
    (fun label height => (denominator label height : ℝ)) reference (target : ℝ) 0
    (fun test htest => by
      simpa only [lowerTestPolynomial_eval, Polynomial.eval_C] using (htests ⟨test, htest⟩).le)
  simpa only [Polynomial.eval_C] using hgood

end GelfondSarnak.PowerTransfer
