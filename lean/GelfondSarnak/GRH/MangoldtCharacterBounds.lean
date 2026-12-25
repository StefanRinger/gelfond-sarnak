import GelfondSarnak.GRH.PerronCentered
import GelfondSarnak.GRH.ContinuationBounds
import GelfondSarnak.GRH.PowerCenteredUnsmoothing

/-!
# Uniform centered Mangoldt character estimates from Dirichlet GRH

The principal residue is explicit. The genuine continued remainder,
its sublinear growth, and the actual initial series identity are inserted
into the proved contour and centered unsmoothing theorems.
-/

set_option autoImplicit false

open Complex Set
open scoped BigOperators Classical LSeries.notation

namespace GelfondSarnak.GRH

noncomputable section

/-- The residue of the principal pole of the Mangoldt-twisted series. -/
def principalResidue {modulus : ℕ} (character : DirichletCharacter ℂ modulus) : ℂ :=
  if character = 1 then 1 else 0

/-- The absolute constant for centered Mangoldt triangular sums. -/
def mangoldtTriangularConstant : ℝ :=
  perronContourConstant * mangoldtGrowthConstant * (20 : ℝ) ^ (4 / 5 : ℝ)

/-- The absolute constant for centered Mangoldt character prefixes. -/
def mangoldtCharacterConstant : ℝ :=
  8000 * (3 : ℝ) ^ (1 / 4000 : ℝ) + 2 +
    2 * mangoldtTriangularConstant * (3 : ℝ) ^ (127 / 64 : ℝ)

/-- Paper: a:grh-progression. The fixed Mangoldt constants have the
positivity needed in the centered quantitative transfer. -/
theorem mangoldt_constants_positive : 0 ≤ mangoldtGrowthConstant ∧
    0 ≤ mangoldtTriangularConstant ∧ 0 < mangoldtCharacterConstant := by
  have hcenter := perronLogCenterConstant_nonneg
  have hheight := perronHeightIntegral_nonneg
  have hgrowth : 0 ≤ mangoldtGrowthConstant := by unfold mangoldtGrowthConstant; positivity
  have htriangular : 0 ≤ mangoldtTriangularConstant := by
    unfold mangoldtTriangularConstant perronContourConstant
    positivity
  exact ⟨hgrowth, htriangular, by unfold mangoldtCharacterConstant; positivity⟩

/-- Paper: a:grh-progression. The actual Mangoldt-twisted triangular
sum has its exact principal-character quadratic main term. -/
theorem mangoldt_character_triangular_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {N : ℕ} (hN : 0 < N) :
    ‖triangularPartialSum (fun n : ℕ => character (n : ZMod modulus) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) N - triangularMainTerm (principalResidue character) N‖ ≤
        mangoldtTriangularConstant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (127 / 64 : ℝ) := by
  have hgrowth := mangoldt_constants_positive.1
  have h := perron_triangular_centered_bound
    (fun n : ℕ => character (n : ZMod modulus) * (ArithmeticFunction.vonMangoldt n : ℂ))
    (mangoldtRemainder character) (principalResidue character) (by simp) hN
    (left := (63 / 64 : ℝ))
    (bound := mangoldtGrowthConstant * (20 * (modulus : ℝ)) ^ (4 / 5 : ℝ))
    (by norm_num) (by norm_num) (by positivity)
    (character.LSeriesSummable_twist_vonMangoldt (by norm_num))
    (fun s hs => by
      rw [LSeries_twist_mangoldt_eq_remainder character (by rw [hs]; norm_num)]
      by_cases hcharacter : character = 1 <;> simp [principalResidue, hcharacter])
    (fun s hs => differentiableAt_mangoldtRemainder hGRH character (by linarith [hs.1]))
    (fun s hs => by
      calc
        _ ≤ mangoldtGrowthConstant *
            (20 * (modulus : ℝ) * (2 + |s.im|)) ^ (4 / 5 : ℝ) :=
          norm_mangoldtRemainder_sublinear_le hGRH character hs.1 hs.2
        _ = _ := by
          rw [Real.mul_rpow (by positivity : 0 ≤ 20 * (modulus : ℝ)) (by positivity)]
          ring)
  rw [show (63 / 64 : ℝ) + 1 = 127 / 64 by norm_num,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 20) (Nat.cast_nonneg modulus)] at h
  simpa only [mangoldtTriangularConstant, mul_assoc] using h

/-- Paper: a:grh-progression. Uniform centered Mangoldt character
prefixes retain the ambient scale even at very short endpoints. -/
theorem mangoldt_character_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖(∑ n ∈ Finset.range N, character (n : ZMod modulus) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) - principalResidue character * N‖ ≤
        mangoldtCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
  apply centered_prefix_bound_of_triangular_bound _ _ _
    mangoldt_constants_positive.2.1 hscale _ hmodulus hN
    (fun M hM => mangoldt_character_triangular_bound hGRH character hM)
  · unfold principalResidue
    split_ifs <;> norm_num
  · intro n hn
    by_cases hnzero : n = 0
    · subst n
      simpa using Real.log_nonneg (by linarith : 1 ≤ 3 * scale)
    calc
      _ = ‖character (n : ZMod modulus)‖ * ArithmeticFunction.vonMangoldt n := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ArithmeticFunction.vonMangoldt n :=
        mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (character.norm_le_one _)
      _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (3 * scale) := Real.log_le_log
        (by exact_mod_cast Nat.pos_of_ne_zero hnzero) hn

end

end GelfondSarnak.GRH
