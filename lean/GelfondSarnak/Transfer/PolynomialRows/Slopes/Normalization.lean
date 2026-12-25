module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ScaledPhase
public import GelfondSarnak.Drawing.Upper.Law
public import GelfondSarnak.Drawing.GeometricSamples

@[expose] public section

/-! The actual interval weight defines a probability law, and its original
twisted means give Fourier and arc bounds after exactly one normalization. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Drawing

/-- Restrict an original integer weight to its actual interval. -/
def intervalWeight (A : ℤ) (L : ℕ) (weight : ℤ → ℝ) (p : Fin L) : ℝ :=
  weight (A + p.val)

/-- The finite sample mean is exactly the original complex interval mean. -/
theorem intervalWeight_mean (A : ℤ) (L : ℕ) (weight : ℤ → ℝ) :
    (weightMean (intervalWeight A L weight) : ℂ) =
      intervalMean A L (fun u => (weight u : ℂ)) := by
  simp only [weightMean, intervalWeight, intervalMean, intervalSum,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [← Finset.sum_range (fun n : ℕ => (weight (A + (n : ℤ)) : ℂ))]

/-- A mean within one half of one is uniformly bounded below by one half. -/
theorem intervalWeight_mean_lower (A : ℤ) (L : ℕ) (weight : ℤ → ℝ)
    (hmean : ‖intervalMean A L (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2) :
    1 / 2 ≤ weightMean (intervalWeight A L weight) := by
  rw [← intervalWeight_mean, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hmean
  have h := (abs_le.mp hmean).1
  linarith

/-- The genuine interval weight has positive total mass once its mean is controlled. -/
theorem intervalWeight_mass_pos (A : ℤ) {L : ℕ} (hL : 0 < L) (weight : ℤ → ℝ)
    (hmean : ‖intervalMean A L (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2) :
    0 < ∑ p, intervalWeight A L weight p := by
  apply (weightMean_pos_iff hL _).mp
  exact lt_of_lt_of_le (by norm_num) (intervalWeight_mean_lower A L weight hmean)

/-- The finite weighted sum and the interval twist retain identical endpoints. -/
theorem intervalWeight_twist (A : ℤ) (L : ℕ) (weight : ℤ → ℝ) (twist : ℝ) :
    (L : ℂ)⁻¹ * ∑ p : Fin L,
        (intervalWeight A L weight p : ℂ) * e (twist * ((A + p.val : ℤ) : ℝ)) =
      intervalMean A L (fun u => (weight u : ℂ) * e (twist * (u : ℝ))) := by
  simp only [intervalWeight, intervalMean, intervalSum]
  rw [← Finset.sum_range (fun n : ℕ => (weight (A + (n : ℤ)) : ℂ) *
    e (twist * ((A + (n : ℤ) : ℤ) : ℝ)))]

/-- Paper: b:sp-lin, a:fejer.
The original twisted-mean estimate loses at most a factor two under the
normalization actually used by the polynomial transfer. -/
theorem intervalWeight_fourier_bound (A : ℤ) {L : ℕ} (hL : 0 < L)
    (weight : ℤ → ℝ) (hw : ∀ p : Fin L, 0 ≤ intervalWeight A L weight p)
    (hmean : ‖intervalMean A L (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2)
    (hpos : 0 < ∑ p, intervalWeight A L weight p) (beta : ℝ) (k : ℤ) {error : ℝ}
    (htwist : ‖intervalMean A L
      (fun u => (weight u : ℂ) * e (((k : ℝ) * beta) * (u : ℝ)))‖ ≤ error) :
    ‖(normalizedLaw (intervalWeight A L weight) hw hpos).complex
      (fun p => fourier k (((beta * ((A + p.val : ℤ) : ℝ)) : ℝ) : UnitAddCircle))‖ ≤
        2 * error := by
  have h := norm_normalizedLaw_complex_le (C := error) hL (intervalWeight A L weight) hw hpos
    (fun p => fourier k (((beta * ((A + p.val : ℤ) : ℝ)) : ℝ) : UnitAddCircle))
    (by norm_num : (0 : ℝ) < 1 / 2) (intervalWeight_mean_lower A L weight hmean) ?_
  · simpa only [one_div, inv_inv] using h
  · simp_rw [fourier_real_eq_e, ← mul_assoc]
    rw [intervalWeight_twist]
    exact htwist

/-- Paper: b:sp-lin, a:fejer.
The true normalized interval weight has an explicit discrepancy bound for
every arc, including all endpoint atoms. -/
theorem intervalWeight_arc_discrepancy (A : ℤ) {L H : ℕ} (hL : 0 < L) (hH : 0 < H)
    (weight : ℤ → ℝ) (hw : ∀ p : Fin L, 0 ≤ intervalWeight A L weight p)
    (hmean : ‖intervalMean A L (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2)
    (hpos : 0 < ∑ p, intervalWeight A L weight p) (beta : ℝ) {error : ℝ}
    (herror : 0 ≤ error)
    (htwist : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖intervalMean A L (fun u => (weight u : ℂ) * e (((k : ℝ) * beta) * (u : ℝ)))‖ ≤ error)
    (I : ArcSet) :
    |(normalizedLaw (intervalWeight A L weight) hw hpos).real
      (fun p => if (((beta * ((A + p.val : ℤ) : ℝ)) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0)
        - I.length| ≤ 2 / Real.sqrt H + (H : ℝ) * (2 * error) := by
  exact finiteLaw_arc_discrepancy (normalizedLaw (intervalWeight A L weight) hw hpos) _
    hH I (by positivity) (fun k hk hkH => intervalWeight_fourier_bound A hL weight hw hmean hpos
      beta k (htwist k hk hkH))

end
end GelfondSarnak.Transfer.PolynomialRows
