import GelfondSarnak.GRH.PerronTransfer
import GelfondSarnak.GRH.ContinuationBounds
import GelfondSarnak.GRH.LiouvilleContinuation
import GelfondSarnak.GRH.PowerUnsmoothing

/-!
# Uniform signed character estimates from Dirichlet GRH

The constants are absolute. The ambient scale is fixed before the prefix,
so short prefixes and later gcd reductions retain the original modulus
range. Every analytic input is supplied by the actual continued series.
-/

set_option autoImplicit false

open Complex Set
open scoped BigOperators LSeries.notation ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. The two signed growth constants are
nonnegative and the Liouville constant also dominates the Mobius one. -/
theorem signed_growth_constants : 0 ≤ moebiusGrowthConstant ∧
    0 ≤ liouvilleGrowthConstant ∧ moebiusGrowthConstant ≤ liouvilleGrowthConstant := by
  have hmu : 0 ≤ moebiusGrowthConstant := by unfold moebiusGrowthConstant; positivity
  have hseries := one_le_perronSeriesConstant
  unfold liouvilleGrowthConstant
  refine ⟨hmu, mul_nonneg (zero_le_one.trans hseries) hmu, ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hseries hmu

/-- Paper: a:grh-progression. Factoring the modulus out of the
sublinear strip estimate gives an absolute triangular constant. -/
theorem triangular_bound_from_continuation (coefficients : ℕ → ℂ) (f : ℂ → ℂ)
    (hzero : coefficients 0 = 0) {modulus N : ℕ} (hN : 0 < N)
    {growth : ℝ} (hgrowth : 0 ≤ growth)
    (hsummable : LSeriesSummable coefficients (2 : ℂ))
    (hidentification : ∀ s : ℂ, s.re = 2 → LSeries coefficients s = f s)
    (hdifferentiable : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ f s)
    (estimate : ∀ s : ℂ, (63 / 64 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ growth * (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ)) :
    ‖triangularPartialSum coefficients N‖ ≤
      (perronContourConstant * growth * (20 : ℝ) ^ (4 / 5 : ℝ)) *
        (modulus : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (127 / 64 : ℝ) := by
  have h := perron_triangular_bound coefficients f hzero hN
    (left := (63 / 64 : ℝ)) (bound := growth * (20 * (modulus : ℝ)) ^ (4 / 5 : ℝ))
    (by norm_num) (by norm_num) (by positivity) hsummable hidentification
    (fun s hs => hdifferentiable s (by linarith [hs.1])) (fun s hs => by
      calc
        _ ≤ growth * (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) :=
          estimate s hs.1 hs.2
        _ = _ := by
          rw [Real.mul_rpow (by positivity : 0 ≤ 20 * (modulus : ℝ)) (by positivity)]
          ring)
  rw [show (63 / 64 : ℝ) + 1 = 127 / 64 by norm_num,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20) (Nat.cast_nonneg modulus)] at h
  simpa only [mul_assoc] using h

/-- One absolute constant for the triangular sums of both signed weights. -/
def signedTriangularConstant : ℝ :=
  perronContourConstant * liouvilleGrowthConstant * (20 : ℝ) ^ (4 / 5 : ℝ)

/-- One absolute constant for all signed character prefixes. -/
def signedCharacterConstant : ℝ :=
  2 + 2 * signedTriangularConstant * (3 : ℝ) ^ (127 / 64 : ℝ)

/-- Paper: a:grh-progression. The absolute signed constants have the
positivity needed by the quantitative prefix estimate. -/
theorem signed_constants_positive : 0 ≤ signedTriangularConstant ∧ 0 < signedCharacterConstant := by
  have hheight := perronHeightIntegral_nonneg
  have hgrowth := signed_growth_constants.2.1
  have htriangular : 0 ≤ signedTriangularConstant := by
    unfold signedTriangularConstant perronContourConstant
    positivity
  exact ⟨htriangular, by unfold signedCharacterConstant; positivity⟩

/-- Paper: a:grh-progression. The actual Mobius-twisted triangular
sum has a uniform modulus factor and the shifted exponent `127/64`. -/
theorem moebius_character_triangular_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {N : ℕ} (hN : 0 < N) :
    ‖triangularPartialSum (fun n : ℕ => character (n : ZMod modulus) * (μ n : ℂ)) N‖ ≤
      signedTriangularConstant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (127 / 64 : ℝ) := by
  apply triangular_bound_from_continuation _ (moebiusContinuation character) (by simp) hN
    signed_growth_constants.2.1
    (character.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)))
    (fun s hs => (moebiusContinuation_eq_LSeries character (by rw [hs]; norm_num)).symm)
    (fun s hs => differentiableAt_moebiusContinuation hGRH character hs)
  intro s hlower hupper
  exact (norm_moebiusContinuation_sublinear_le hGRH character hlower hupper).trans
    (mul_le_mul_of_nonneg_right signed_growth_constants.2.2 (by positivity))

/-- Paper: a:grh-progression. The actual Liouville-twisted triangular
sum obeys the same bound as the Mobius sum. -/
theorem liouville_character_triangular_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {N : ℕ} (hN : 0 < N) :
    ‖triangularPartialSum (fun n : ℕ => character (n : ZMod modulus) *
      (ArithmeticFunction.liouville n : ℂ)) N‖ ≤
        signedTriangularConstant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (127 / 64 : ℝ) := by
  apply triangular_bound_from_continuation _ (liouvilleContinuation character) (by simp [liouvilleSequence]) hN
    signed_growth_constants.2.1
    (character.LSeriesSummable_mul (liouville_LSeriesSummable (by norm_num)))
    (fun s hs => (liouvilleContinuation_eq_LSeries character (by rw [hs]; norm_num)).symm)
    (fun s hs => differentiableAt_liouvilleContinuation hGRH character hs)
  exact fun s hlower hupper => norm_liouvilleContinuation_sublinear_le hGRH character hlower hupper

/-- Paper: a:grh-progression. Uniform Mobius character prefixes use
the ambient modulus bound even when the prefix itself is short. -/
theorem moebius_character_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖∑ n ∈ Finset.range N, character (n : ZMod modulus) * (μ n : ℂ)‖ ≤
      signedCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
  apply prefix_bound_of_triangular_bound _ _ signed_constants_positive.1 hscale hmodulus hN
    (fun M hM => moebius_character_triangular_bound hGRH character hM)
  intro n
  rw [norm_mul]
  exact (mul_le_mul (character.norm_le_one _) (norm_moebius_le_one n)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Paper: a:grh-progression. Uniform Liouville character prefixes
have the same absolute constant and the same ambient scale convention. -/
theorem liouville_character_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖∑ n ∈ Finset.range N, character (n : ZMod modulus) *
      (ArithmeticFunction.liouville n : ℂ)‖ ≤
        signedCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
  apply prefix_bound_of_triangular_bound _ _ signed_constants_positive.1 hscale hmodulus hN
    (fun M hM => liouville_character_triangular_bound hGRH character hM)
  intro n
  rw [norm_mul]
  exact (mul_le_mul (character.norm_le_one _) (liouvilleSequence_norm_le n)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end

end GelfondSarnak.GRH
