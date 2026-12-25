module

public import GelfondSarnak.Transfer.PolynomialRows.StoppingTests

@[expose] public section

/-! The exact finite-stage height and error invariants for the original row identities. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The product of all amplification factors used before the current stage. -/
def eliminationHeight (amplification : ℕ → ℝ) (stage : ℕ) : ℝ :=
  ∏ t ∈ Finset.range stage, 2 * amplification t

/-- Accumulated original errors, with the full common amplification paid once. -/
def eliminationError (amplification noise : ℕ → ℝ) (stage : ℕ) : ℝ :=
  eliminationHeight amplification stage * ∑ t ∈ Finset.range stage, noise t

/-- All quantitative invariants at one stage retain the same original rows. -/
structure RepresentationControl {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (Y H E : ℝ) : Prop where
  height : representation.HeightBound H
  integer_degree : ∀ a, (representation.integerPart a).natDegree ≤ degree
  error_degree : ∀ a, (representation.error a).natDegree ≤ degree
  coefficients : ∀ a i, i ≤ degree → |(representation.error a).coeff i| ≤ E / Y ^ i

/-- The initial identities satisfy the exact stage-zero bounds. -/
theorem initial_control {κ : Type*} [Fintype κ] (rows : κ → ℝ[X]) (order : κ → ℕ)
    (degree : ℕ) (Y : ℝ) (amplification noise : ℕ → ℝ) :
    RepresentationControl (RowRepresentation.initial rows order) degree Y
      (eliminationHeight amplification 0) (eliminationError amplification noise 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [eliminationHeight] using RowRepresentation.initial_height rows order
  · intro a; simp [RowRepresentation.initial]
  · intro a; simp [RowRepresentation.initial]
  · intro a i hi; simp [RowRepresentation.initial, eliminationError]

/-- The common height has the exact multiplicative update. -/
theorem eliminationHeight_succ (amplification : ℕ → ℝ) (stage : ℕ) :
    eliminationHeight amplification (stage + 1) =
      2 * amplification stage * eliminationHeight amplification stage := by
  rw [eliminationHeight, Finset.prod_range_succ]
  unfold eliminationHeight
  ring

/-- Positivity of stage factors preserves the original product height. -/
theorem eliminationHeight_nonneg (amplification : ℕ → ℝ) (stage : ℕ)
    (hA : ∀ t < stage, 0 ≤ amplification t) : 0 ≤ eliminationHeight amplification stage := by
  exact Finset.prod_nonneg (fun t ht => mul_nonneg (by norm_num) (hA t (Finset.mem_range.mp ht)))

/-- The exact one-step error recurrence is dominated by the common product
height times the sum of all original errors. -/
theorem elimination_error_step (amplification noise : ℕ → ℝ) (stage : ℕ)
    (hA : ∀ t ≤ stage, 1 ≤ amplification t) (hnoise : ∀ t ≤ stage, 0 ≤ noise t) :
    amplification stage * eliminationError amplification noise stage +
      eliminationHeight amplification stage * noise stage ≤
        eliminationError amplification noise (stage + 1) := by
  have hH := eliminationHeight_nonneg amplification stage (fun t ht => (by linarith [hA t (by omega)]))
  have hsum : 0 ≤ ∑ t ∈ Finset.range stage, noise t := Finset.sum_nonneg
    (fun t ht => hnoise t (by have := Finset.mem_range.mp ht; omega))
  have hs : amplification stage * (∑ t ∈ Finset.range stage, noise t) + noise stage ≤
      2 * amplification stage * ((∑ t ∈ Finset.range stage, noise t) + noise stage) := by
    have ht := hA stage le_rfl
    have hn := hnoise stage le_rfl
    nlinarith [mul_nonneg (by linarith : 0 ≤ amplification stage) hsum,
      mul_le_mul_of_nonneg_right ht hn]
  unfold eliminationError
  rw [eliminationHeight_succ, Finset.sum_range_succ]
  nlinarith [mul_le_mul_of_nonneg_left hs hH]

/-- Paper: b:sp-rows.
A real removal step preserves the full common-height and coefficient-error
invariant. Each fresh inverse error is charged at its original stage. -/
theorem removal_control {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed)
    (degree : ℕ) {Y : ℝ} (hY : 0 < Y) (amplification noise : ℕ → ℝ) (stage : ℕ)
    (hA : ∀ t ≤ stage, 1 ≤ amplification t) (hnoise : ∀ t ≤ stage, 0 ≤ noise t)
    (control : RepresentationControl representation degree Y
      (eliminationHeight amplification stage) (eliminationError amplification noise stage))
    (hrelation : relation.HeightBound (amplification stage))
    (hJ : relation.integerPart.natDegree ≤ degree) (hE : relation.error.natDegree ≤ degree)
    (hcoeff : ∀ i ≤ degree, |relation.error.coeff i| ≤ noise stage / Y ^ i) :
    RepresentationControl (representation.remove relation) degree Y
      (eliminationHeight amplification (stage + 1)) (eliminationError amplification noise (stage + 1)) := by
  have hH := eliminationHeight_nonneg amplification stage (fun t ht => (by linarith [hA t (by omega)]))
  have he : 0 ≤ eliminationError amplification noise stage := mul_nonneg hH
    (Finset.sum_nonneg (fun t ht => hnoise t (by have := Finset.mem_range.mp ht; omega)))
  refine ⟨?_, representation.remove_integer_degree relation control.integer_degree hJ,
    representation.remove_error_degree relation control.error_degree hE, ?_⟩
  · rw [eliminationHeight_succ]
    exact representation.remove_height relation control.height hrelation
  · intro a i hi
    have hh := representation.remove_error_coeff relation control.height hrelation
      (div_nonneg he (by positivity)) (div_nonneg (hnoise stage le_rfl) (by positivity)) a i
      (control.coefficients a i hi) (hcoeff i hi)
    apply hh.trans
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (elimination_error_step amplification noise stage hA hnoise) (by positivity)

end
end GelfondSarnak.Transfer.PolynomialRows
