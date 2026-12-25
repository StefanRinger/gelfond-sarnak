module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarIndexCount
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.PhaseSizes

@[expose] public section

/-! Original scalar exclusions with actual integer numerators, the common
return denominator and every possible positive clearing factor. -/
set_option autoImplicit false
open scoped BigOperators
universe u v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The signed Fourier frequency represented by the finite original index. -/
def scalarIndexFrequency {F : ℕ} (i : Fin (2 * F + 1)) : ℤ := (i.val : ℤ) - F

/-- Every original signed Fourier frequency is present in the concrete
finite population, including both endpoints of the permitted range. -/
theorem exists_scalar_frequency_index {F : ℕ} (z : ℤ) (hz : |z| ≤ F) :
    ∃ i : Fin (2 * F + 1), scalarIndexFrequency i = z := by
  have hlo : -(F : ℤ) ≤ z := (abs_le.mp hz).1
  have hhi : z ≤ F := (abs_le.mp hz).2
  refine ⟨⟨(z + F).toNat, ?_⟩, ?_⟩
  · omega
  · simp only [scalarIndexFrequency]
    rw [Int.toNat_of_nonneg (by omega)]
    omega

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The genuine
nonzero rational numerator yields both ends of the scalar coefficient
range with the actual multibase parameters, uniformly in the denominator
and in every positive possible clearing factor. -/
theorem eventually_multibase_rational_scalar_coefficient {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation leading : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (hleading : 0 < leading) :
    ∀ᶠ N : ℝ in atTop, ∀ (z : ℤ) (R b : ℕ),
      z ≠ 0 → 1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      1 ≤ b → (b : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 3) →
      |(z : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2)) →
      N ^ (-1 : ℝ) ≤ |(z : ℝ) / R * b * leading| ∧
      |(z : ℝ) / R * b * leading| ≤ N ^ (-(2 * testAlpha degree lambda)) := by
  apply eventually_rational_scalar_coefficient hleading (by norm_num : (19 / 25 : ℝ) < 1)
  have ho := testOmega_bounds hdegree hlambda hlambda1 hsep
  have ht := multibaseOmega_degree_power_bound hdegree (by omega : 1 ≤ degree) hlambda hsep
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, one_mul] at ht
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have hcube : testOmega degree lambda separation ^ 3 ≤ testOmega degree lambda separation := by
    have hsquare := pow_le_one₀ ho.1.le ho.2.2.2.2 (n := 2)
    nlinarith [mul_le_mul_of_nonneg_right hsquare ho.1.le]
  linarith

/-- Paper: b:sp-scalar. True integer numerators and the actual common return denominator suffice
for the simultaneous original pair exclusion. Only zero numerators are omitted. The first marginal
remains arbitrary. -/
theorem eventually_original_rational_scalar_union {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation leading : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hleading : 0 < leading) :
    ∀ᶠ N : ℝ in atTop, ∀ (ι : Type u) [Fintype ι] (κ : Type v) [Fintype κ],
      ∀ (L : ℕ) (hL : 0 < L) (A : ℤ),
      N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      ∀ (outer : FiniteLaw ι) (order : κ → ℕ) (numerator : κ → ι → ℤ)
        (constant : κ → ι → ℝ) (clearing : κ → ℕ) (R : ℕ) (countConstant : ℝ),
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      (∀ j, 1 ≤ order j ∧ order j ≤ degree) →
      (∀ j, 1 ≤ clearing j ∧ (clearing j : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 3)) →
      (∀ j i, |(numerator j i : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2))) →
      (Fintype.card κ : ℝ) ≤ countConstant * N ^ (20 * testOmega degree lambda separation) →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun p => if ∃ j, numerator j p.1 ≠ 0 ∧
          circleNorm (((numerator j p.1 : ℝ) / R * clearing j * leading) *
            (((A + p.2.val : ℤ) : ℝ)) ^ order j + constant j p.1) < N ^ (-2 : ℝ)
            then 1 else 0) ≤
          7 * countConstant * N ^ (-(30 * testOmega degree lambda separation)) := by
  filter_upwards [eventually_multibase_scalar_union hdegree baseCount hlambda hlambda1 hsep,
    eventually_multibase_rational_scalar_coefficient hdegree hlambda hlambda1 hsep hleading]
    with N hunion hcoefficient
  intro ι _ κ _ L hL A hLheight outer order numerator constant clearing R countConstant
    hR hRheight horder hclearing hnumerator hcard
  letI : NeZero L := ⟨hL.ne'⟩
  have result := hunion ι κ L hL A hLheight outer order (fun j i => numerator j i ≠ 0)
    (fun j i => (numerator j i : ℝ) / R * clearing j * leading) constant countConstant
    horder (fun j i hn => hcoefficient (numerator j i) R (clearing j) hn hR hRheight
      (hclearing j).1 (hclearing j).2 (hnumerator j i)) hcard
  convert result using 1
  congr 1
  funext p
  split_ifs <;> rfl

/-- The original expanded family supplies its actual positive clearing
factor within the exact third-power frequency reserve. -/
theorem scalarExpandedIndex_clearing_bound {κ : Type*} {N omega : ℝ}
    (hN : 0 ≤ N) (i : ScalarExpandedIndex κ ⌊N ^ (omega ^ 3)⌋₊ ⌊N ^ (10 * omega)⌋₊) :
    1 ≤ i.2.1.val + 1 ∧ ((i.2.1.val + 1 : ℕ) : ℝ) ≤ N ^ (omega ^ 3) := by
  constructor
  · omega
  · have hb : i.2.1.val + 1 ≤ ⌊N ^ (omega ^ 3)⌋₊ := by omega
    exact (by exact_mod_cast hb : ((i.2.1.val + 1 : ℕ) : ℝ) ≤ ⌊N ^ (omega ^ 3)⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hN _))

end
end GelfondSarnak.Transfer.PolynomialRows
