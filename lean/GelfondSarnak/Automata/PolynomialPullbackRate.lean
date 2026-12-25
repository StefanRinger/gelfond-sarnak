import GelfondSarnak.Automata.PolynomialDerivativeRate
import GelfondSarnak.Automata.PolynomialFibres
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform quantitative pullback of actual small residue sets

Every target predicate on the original residue ring is allowed. The
derivative cutoff depends only on the fixed polynomial, and the block
length only on its degree, the base and the target decay. Consequently
the result is uniform over target translations and over all target sets.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The actual density of a residue target in its original ring. -/
def residueTargetDensity (base length : ℕ) (target : ZMod (base ^ length) → Prop) : ℝ :=
  (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) / (base : ℝ) ^ length

/-- The actual polynomial pullback density in the original full period. -/
def polynomialPreimageDensity (polynomial : Polynomial ℤ) (base length : ℕ)
    (target : ZMod (base ^ length) → Prop) : ℝ :=
  (Fintype.card {input : Fin (base ^ length) //
    target (polynomialResidue polynomial (base ^ length) input)} : ℝ) / (base : ℝ) ^ length

/-- Paper: b:z1-pull. The exact finite fibre theorem controls
the actual normalized pullback by its bad derivatives and the original
target density, without changing either finite set. -/
theorem polynomial_preimage_density_le (polynomial : Polynomial ℤ)
    (base height length : ℕ) (hbase : 0 < base) (hheight : height ≤ length)
    (target : ZMod (base ^ length) → Prop) :
    polynomialPreimageDensity polynomial base length target ≤
      (Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base height (n.val : ℤ)} : ℝ) / (base : ℝ) ^ length +
        (base : ℝ) ^ (2 * height) * residueTargetDensity base length target := by
  have hcount := polynomial_preimage_card_le polynomial base height length hbase hheight target
  have hreal : (Fintype.card {input : Fin (base ^ length) //
      target (polynomialResidue polynomial (base ^ length) input)} : ℝ) ≤
      (Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base height (n.val : ℤ)} : ℝ) +
        (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) * (base : ℝ) ^ (2 * height) := by
    exact_mod_cast hcount
  unfold polynomialPreimageDensity residueTargetDensity
  exact (div_le_div_of_nonneg_right hreal (by positivity)).trans_eq (by ring)

/-- Paper: b:z1-pull. A fixed block length absorbs the actual
good-fibre multiplicity into any prescribed geometric target decay. -/
theorem exists_pullback_block (base degree : ℕ) (hbase : 0 < base)
    (decay : ℝ) (hdecay0 : 0 ≤ decay) (hdecay1 : decay < 1) :
    ∃ block : ℕ, 2 * degree + 2 ≤ block ∧
      (base : ℝ) ^ (2 * degree) * decay ^ block ≤ 1 / 2 := by
  have hb : (0 : ℝ) < base := by exact_mod_cast hbase
  obtain ⟨first, hfirst⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0 : ℝ) < (1 / 2) / (base : ℝ) ^ (2 * degree)) hdecay1
  refine ⟨max first (2 * degree + 2), le_max_right _ _, ?_⟩
  have hpower : decay ^ max first (2 * degree + 2) ≤ decay ^ first :=
    pow_le_pow_of_le_one hdecay0 hdecay1.le (le_max_left _ _)
  have hsmall := hpower.trans hfirst.le
  have h := (le_div_iff₀ (pow_pos hb (2 * degree))).mp hsmall
  simpa only [mul_comm] using h

/-- Paper: b:z1-pull. The original residue pullback has a
uniform geometric bound for every geometrically small target set.
All constants precede the target set, its size constant and its length. -/
theorem polynomial_preimage_geometric_rate (polynomial : Polynomial ℤ)
    (hderivative : polynomial.derivative ≠ 0) (base : ℕ) (hbase : 2 ≤ base)
    (decay : ℝ) (hdecay0 : 0 ≤ decay) (hdecay1 : decay < 1) :
    ∃ block cutoff constant : ℕ, 0 < block ∧ 0 < constant ∧
      ∀ length : ℕ, cutoff ≤ length → ∀ targetConstant : ℝ, 0 ≤ targetConstant →
        ∀ target : ZMod (base ^ length) → Prop,
          residueTargetDensity base length target ≤ targetConstant * decay ^ length →
          polynomialPreimageDensity polynomial base length target ≤
            (constant : ℝ) * (targetConstant + 1) * (1 / 2 : ℝ) ^ (length / block) := by
  obtain ⟨derivativeCutoff, hderivativeBound⟩ := bad_derivative_fraction_linear_rate
    polynomial base (by omega) hderivative
  obtain ⟨block, hblock, hdecayBlock⟩ := exists_pullback_block base
    polynomial.derivative.natDegree (by omega) decay hdecay0 hdecay1
  let degree : ℕ := polynomial.derivative.natDegree
  let constant : ℕ := degree * base.primeFactors.card + base ^ (2 * derivativeCutoff) + 1
  refine ⟨block, 2 * derivativeCutoff + 1, constant, by omega, by dsimp [constant]; omega, ?_⟩
  intro length hlength targetConstant htargetConstant target htarget
  let blocks : ℕ := length / block
  have hlengthPositive : 0 < length := by omega
  have hblockTwo : 2 ≤ block := by omega
  have hprecision : blocks + 1 ≤ length := by
    have h := Nat.div_lt_self hlengthPositive hblockTwo
    dsimp only [blocks]
    omega
  have hheight : derivativeCutoff + degree * blocks ≤ length := by
    have hprod := Nat.div_mul_le_self length block
    have hfactor := Nat.mul_le_mul_right blocks hblock
    dsimp only [blocks, degree] at hfactor ⊢
    nlinarith
  have hderivative := hderivativeBound (blocks + 1) length (Nat.succ_pos blocks) hprecision
  simp only [Nat.add_sub_cancel_right] at hderivative
  have hderivativeHalf :
      (Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base (derivativeCutoff + degree * blocks) (n.val : ℤ)} : ℝ) /
          (base : ℝ) ^ length ≤
        (degree : ℝ) * (base.primeFactors.card : ℝ) * (1 / 2 : ℝ) ^ blocks := by
    apply hderivative.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htargetBudget : (base : ℝ) ^ (2 * (derivativeCutoff + degree * blocks)) * decay ^ length ≤
      (base : ℝ) ^ (2 * derivativeCutoff) * (1 / 2 : ℝ) ^ blocks := by
    have hdecompose : decay ^ length = (decay ^ block) ^ blocks * decay ^ (length % block) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      exact (Nat.div_add_mod length block).symm
    have hbaseDecompose : (base : ℝ) ^ (2 * (derivativeCutoff + degree * blocks)) =
        (base : ℝ) ^ (2 * derivativeCutoff) * ((base : ℝ) ^ (2 * degree)) ^ blocks := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hdecompose, hbaseDecompose]
    calc
      _ = (base : ℝ) ^ (2 * derivativeCutoff) *
          ((base : ℝ) ^ (2 * degree) * decay ^ block) ^ blocks * decay ^ (length % block) := by
        rw [mul_pow]
        ring
      _ ≤ (base : ℝ) ^ (2 * derivativeCutoff) * (1 / 2 : ℝ) ^ blocks * 1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hdecayBlock blocks) (by positivity)
        · exact pow_le_one₀ hdecay0 hdecay1.le
        · exact pow_nonneg hdecay0 _
        · positivity
      _ = _ := mul_one _
  have hpull := polynomial_preimage_density_le polynomial base
    (derivativeCutoff + degree * blocks) length (by omega) hheight target
  have htargetTerm : (base : ℝ) ^ (2 * (derivativeCutoff + degree * blocks)) *
      residueTargetDensity base length target ≤
      targetConstant * (base : ℝ) ^ (2 * derivativeCutoff) * (1 / 2 : ℝ) ^ blocks := by
    calc
      _ ≤ (base : ℝ) ^ (2 * (derivativeCutoff + degree * blocks)) * (targetConstant * decay ^ length) :=
        mul_le_mul_of_nonneg_left htarget (by positivity)
      _ = targetConstant * ((base : ℝ) ^ (2 * (derivativeCutoff + degree * blocks)) * decay ^ length) := by ring
      _ ≤ targetConstant * ((base : ℝ) ^ (2 * derivativeCutoff) * (1 / 2 : ℝ) ^ blocks) :=
        mul_le_mul_of_nonneg_left htargetBudget htargetConstant
      _ = _ := by ring
  have hcoefficient : (degree : ℝ) * (base.primeFactors.card : ℝ) +
      targetConstant * (base : ℝ) ^ (2 * derivativeCutoff) ≤ (constant : ℝ) * (targetConstant + 1) := by
    dsimp only [constant]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hfirst : 0 ≤ (degree : ℝ) * (base.primeFactors.card : ℝ) := by positivity
    have hsecond : 0 ≤ (base : ℝ) ^ (2 * derivativeCutoff) := by positivity
    nlinarith
  calc
    _ ≤ (degree : ℝ) * (base.primeFactors.card : ℝ) * (1 / 2 : ℝ) ^ blocks +
        targetConstant * (base : ℝ) ^ (2 * derivativeCutoff) * (1 / 2 : ℝ) ^ blocks :=
      hpull.trans (add_le_add hderivativeHalf htargetTerm)
    _ = ((degree : ℝ) * (base.primeFactors.card : ℝ) +
        targetConstant * (base : ℝ) ^ (2 * derivativeCutoff)) * (1 / 2 : ℝ) ^ blocks := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoefficient (by positivity)

end
end GelfondSarnak.Automata
