module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.UniformJointTests

@[expose] public section

/-! Concrete marginal and mixed slope polynomials and the simultaneous
original test event, with all signed frequency and near-height clauses. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual polynomial tested at a finite lower-test index. The
marginal case has target frequency zero by its index definition. -/
def lowerTestPolynomial {Label : Type*} {H Q : ℕ}
    (slope : Label → ℝ[X]) (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ)
    (i : LowerTestIndex Label H Q) : ℝ[X] :=
  C ((i.frequency : ℝ) / modulus i.label i.height) * slope i.label +
    C ((i.targetFrequency : ℝ) / target) * slope reference

/-- The finite polynomial is exactly the original mixed slope expression. -/
theorem lowerTestPolynomial_eval {Label : Type*} {H Q : ℕ}
    (slope : Label → ℝ[X]) (modulus : Label → ℕ → ℝ) (reference : Label) (target x : ℝ)
    (i : LowerTestIndex Label H Q) :
    (lowerTestPolynomial slope modulus reference target i).eval x =
      (i.frequency : ℝ) * (slope i.label).eval x / modulus i.label i.height +
      (i.targetFrequency : ℝ) * (slope reference).eval x / target := by
  simp only [lowerTestPolynomial, eval_add, eval_mul, eval_C]
  ring

/-- The complete original marginal and mixed test family at a local point.
The two tolerances and the zero-free signed frequency ranges stay distinct. -/
def OriginalLowerTests {Label : Type*}
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop) (Q : ℕ)
    (slope : Label → ℝ) (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ) : Prop :=
  ∀ label height, 1 ≤ height → height ≤ lowerHeight label →
    (near label height → ∀ k : ℤ, 1 ≤ |k| → |k| ≤ (Q ^ 30 : ℕ) →
      ((Q : ℝ) ^ 40)⁻¹ ≤ circleNorm ((k : ℝ) * slope label / modulus label height)) ∧
    (¬ near label height → ∀ k l : ℤ,
      1 ≤ |k| → |k| ≤ (Q ^ 8 : ℕ) → 1 ≤ |l| → |l| ≤ (Q ^ 8 : ℕ) →
      ((Q : ℝ) ^ 50)⁻¹ ≤ circleNorm ((k : ℝ) * slope label / modulus label height +
        (l : ℝ) * slope reference / target))

/-- Paper: b:sp-marg, b:sp-mix.
Outside the single finite-family event every original lower test holds,
with the exact mixed threshold and all of the original near clauses. -/
theorem originalLowerTests_of_finite_family {Label : Type*} [Fintype Label] {H Q : ℕ}
    (hQ : 1 ≤ Q) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (hheight : ∀ label, lowerHeight label ≤ H)
    (slope : Label → ℝ[X]) (modulus : Label → ℕ → ℝ) (reference : Label) (target x : ℝ)
    (hgood : ∀ i ∈ lowerTestFamily H Q lowerHeight near,
      ((Q : ℝ) ^ 40)⁻¹ ≤ circleNorm ((lowerTestPolynomial slope modulus reference target i).eval x)) :
    OriginalLowerTests lowerHeight near Q (fun label => (slope label).eval x) modulus reference target := by
  intro label height hheightPos hheightLabel
  constructor
  · intro hnear k hk hkMax
    obtain ⟨i, hi, hlabel, hh, hf, htarget⟩ :=
      lowerTestFamily_marginal lowerHeight near label hheightPos hheightLabel (hheight label) hnear hk hkMax
    have h := hgood i hi
    rw [lowerTestPolynomial_eval, hlabel, hh, hf, htarget] at h
    simpa only [Int.cast_zero, zero_mul, zero_div, add_zero] using h
  · intro hfar k l hk hkMax hl hlMax
    obtain ⟨i, hi, hlabel, hh, hf, htarget⟩ :=
      lowerTestFamily_mixed lowerHeight near label hheightPos hheightLabel (hheight label) hfar hk hkMax hl hlMax
    have h := hgood i hi
    rw [lowerTestPolynomial_eval, hlabel, hh, hf, htarget] at h
    have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hthreshold : ((Q : ℝ) ^ 50)⁻¹ ≤ ((Q : ℝ) ^ 40)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ hQone (by omega)
    exact hthreshold.trans h

end
end GelfondSarnak.Transfer.PolynomialRows
