import Mathlib.Tactic.NormNum.Prime
import GelfondSarnak.Arithmetic.Convolution
import GelfondSarnak.Arithmetic.DivisorMoments

/-! Coefficient bounds for the exact arithmetic decompositions. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- Mapping the values through a ring homomorphism preserves Dirichlet convolution. -/
def mapArithmeticFunction {R S : Type*} [CommRing R] [CommRing S]
    (hom : R →+* S) (f : ArithmeticFunction R) : ArithmeticFunction S where
  toFun n := hom (f n)
  map_zero' := by simp

@[simp] theorem mapArithmeticFunction_apply {R S : Type*} [CommRing R] [CommRing S]
    (hom : R →+* S) (f : ArithmeticFunction R) (n : ℕ) :
    mapArithmeticFunction hom f n = hom (f n) := rfl

@[simp] theorem mapArithmeticFunction_mul {R S : Type*} [CommRing R] [CommRing S]
    (hom : R →+* S) (f g : ArithmeticFunction R) :
    mapArithmeticFunction hom (f * g) = mapArithmeticFunction hom f * mapArithmeticFunction hom g := by
  ext n
  simp [ArithmeticFunction.mul_apply]

@[simp] theorem mapArithmeticFunction_zeta {R S : Type*} [CommRing R] [CommRing S]
    (hom : R →+* S) :
    mapArithmeticFunction hom (ArithmeticFunction.zeta : ArithmeticFunction R) =
      (ArithmeticFunction.zeta : ArithmeticFunction S) := by
  ext n
  simp only [mapArithmeticFunction_apply, ArithmeticFunction.natCoe_apply, map_natCast]

/-- Each sampling weight as an arithmetic function, with the convention of `Targets`. -/
def weightFunction (weight : Targets.ArithmeticWeight) : ArithmeticFunction ℝ where
  toFun := weight.value
  map_zero' := by cases weight <;> norm_num [Targets.ArithmeticWeight.value]

@[simp] theorem weightFunction_apply (weight : Targets.ArithmeticWeight) (n : ℕ) :
    weightFunction weight n = weight.value n := rfl

/-- Its complex-valued version used in all weighted sums. -/
def complexWeightFunction (weight : Targets.ArithmeticWeight) : ArithmeticFunction ℂ :=
  mapArithmeticFunction Complex.ofRealHom (weightFunction weight)

@[simp] theorem complexWeightFunction_apply (weight : Targets.ArithmeticWeight) (n : ℕ) :
    complexWeightFunction weight n = (weight.value n : ℂ) := rfl

@[simp] theorem complexWeightFunction_moebius :
    complexWeightFunction .moebius = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
  ext n
  simp [complexWeightFunction_apply, Targets.ArithmeticWeight.value]

@[simp] theorem complexWeightFunction_liouville :
    complexWeightFunction .liouville = (ArithmeticFunction.liouville : ArithmeticFunction ℂ) := by
  ext n
  simp [complexWeightFunction_apply, Targets.ArithmeticWeight.value]

/-- A complex-valued version of the exact square indicator identity. -/
theorem zeta_convolve_liouville_complex :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      (ArithmeticFunction.liouville : ArithmeticFunction ℂ) =
      (squareIndicator : ArithmeticFunction ℂ) := by
  rw [← ArithmeticFunction.coe_coe, ← ArithmeticFunction.intCoe_mul, zeta_convolve_liouville]

/-- The Mangoldt identity is compatible with complex weighted sums. -/
theorem zeta_convolve_mangoldt_complex :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * complexWeightFunction .vonMangoldt =
      mapArithmeticFunction Complex.ofRealHom ArithmeticFunction.log := by
  have h := congrArg (mapArithmeticFunction Complex.ofRealHom) zeta_convolve_vonMangoldt
  have hweight : complexWeightFunction .vonMangoldt =
      mapArithmeticFunction Complex.ofRealHom ArithmeticFunction.vonMangoldt := by
    ext n
    rfl
  rw [hweight]
  simpa only [mapArithmeticFunction_mul, mapArithmeticFunction_zeta] using h

/-- The number of ordered divisor pairs is the ordinary divisor count. -/
theorem divisorPairs_card (n : ℕ) : n.divisorsAntidiagonal.card = divisorCount 2 n := by
  rw [divisorCount_two, ← Nat.map_div_right_divisors]
  simp

/-- A uniform convolution bound with the exact ordinary divisor coefficient. -/
theorem norm_convolution_le (f g : ArithmeticFunction ℂ) (n : ℕ) (A B : ℝ)
    (A_nonneg : 0 ≤ A) (B_nonneg : 0 ≤ B)
    (f_bound : ∀ d ∈ n.divisors, ‖f d‖ ≤ A)
    (g_bound : ∀ d ∈ n.divisors, ‖g d‖ ≤ B) :
    ‖(f * g) n‖ ≤ (divisorCount 2 n : ℝ) * A * B := by
  rw [ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ pair ∈ n.divisorsAntidiagonal, ‖f pair.1 * g pair.2‖ := norm_sum_le _ _
    _ ≤ ∑ _pair ∈ n.divisorsAntidiagonal, A * B := by
      apply Finset.sum_le_sum
      intro pair hpair
      rw [norm_mul]
      exact mul_le_mul (f_bound pair.1 (Nat.fst_mem_divisors_of_mem_antidiagonal hpair))
        (g_bound pair.2 (Nat.snd_mem_divisors_of_mem_antidiagonal hpair)) (norm_nonneg _) A_nonneg
    _ = _ := by simp [divisorPairs_card, mul_assoc]

/-- Truncation does not increase a pointwise coefficient norm. -/
theorem norm_lowerPart_le (cutoff : ℝ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    ‖lowerPart cutoff f n‖ ≤ ‖f n‖ := by
  rw [lowerPart_apply]
  split_ifs <;> simp

/-- The high part has the same pointwise norm bound as the original coefficient. -/
theorem norm_upperPart_le (cutoff : ℝ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    ‖upperPart cutoff f n‖ ≤ ‖f n‖ := by
  rw [upperPart_apply]
  split_ifs <;> simp

/-- Uniform local coefficient bounds survive lower truncation. -/
theorem norm_lowerPart_le_of_bound (cutoff : ℝ) (f : ArithmeticFunction ℂ) (bound : ℝ)
    (bound_nonneg : 0 ≤ bound)
    (bounded : ∀ n : ℕ, (n : ℝ) ≤ cutoff → ‖f n‖ ≤ bound) (n : ℕ) :
    ‖lowerPart cutoff f n‖ ≤ bound := by
  rw [lowerPart_apply]
  split_ifs with hn
  · exact bounded n hn
  · simpa using bound_nonneg

/-- The constant positive-integer arithmetic function is bounded by one. -/
theorem norm_zeta_le_one (n : ℕ) :
    ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n; simp
  · simp [ArithmeticFunction.zeta_apply_ne hn]

/-- Paper: a:weight-transfer.
The high Mobius divisor coefficient has the exact `d_2(n)` majorant. -/
theorem highMobiusConvolution_norm_le (cutoff : ℝ) (n : ℕ) :
    ‖(upperPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n‖ ≤ (divisorCount 2 n : ℝ) := by
  have h := norm_convolution_le (upperPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction ℂ))
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n 1 1 zero_le_one zero_le_one
    (fun d _ => (norm_upperPart_le cutoff _ d).trans (norm_moebius_le_one d))
    (fun d _ => norm_zeta_le_one d)
  simpa only [mul_one] using h

/-- Paper: a:weight-transfer.
The Type-I coefficient has a divisor bound with the original weight size. -/
theorem lowMobiusConvolution_norm_le (cutoff bound : ℝ) (bound_nonneg : 0 ≤ bound)
    (h : ArithmeticFunction ℂ) (bounded : ∀ n : ℕ, (n : ℝ) ≤ cutoff → ‖h n‖ ≤ bound)
    (n : ℕ) :
    ‖(lowerPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      lowerPart cutoff h) n‖ ≤ (divisorCount 2 n : ℝ) * bound := by
  have hbound := norm_convolution_le
    (lowerPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction ℂ))
    (lowerPart cutoff h) n 1 bound zero_le_one bound_nonneg
    (fun d _ => (norm_lowerPart_le cutoff _ d).trans (norm_moebius_le_one d))
    (fun d _ => norm_lowerPart_le_of_bound cutoff h bound bound_nonneg bounded d)
  simpa only [mul_one] using hbound

end
end Arithmetic
end GelfondSarnak
