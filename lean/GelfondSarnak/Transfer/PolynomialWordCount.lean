import GelfondSarnak.Transfer.PolynomialFloorPatterns
import GelfondSarnak.Targets.AffineSignPatternCount
import GelfondSarnak.Targets.PolynomialWordGrowth

/-! # The actual few-polynomial-words bound

Coefficient normalization, original integer-level signs and the proved
affine arrangement bound give the paper's explicit constant seven.
The resulting actual family is eventually smaller than the full word
alphabet.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:cons-few-words. The complete original family of real
polynomial residue words satisfies the actual affine-pattern count. -/
theorem polynomialResidueWordFinset_card_le_pattern_bound
    (modulus degree length : ℕ) [NeZero modulus] :
    (polynomialResidueWordFinset modulus degree length).card ≤
      (2 * (length * (polynomialWordValueCap modulus degree length + 2)) + 1) ^ (degree + 1) := by
  apply (polynomialResidueWordFinset_card_le_patterns modulus degree length).trans
  simpa only [PolynomialWordHyperplane, Fintype.card_prod, Fintype.card_fin] using
    affineSignPatterns_card_le (polynomialWordAffineForm modulus degree length)

/-- Paper: b:cons-few-words. The actual number of original
integer-level hyperplanes has the paper's stated constant-seven budget. -/
theorem polynomialWord_pattern_budget {modulus length : ℕ}
    (hmodulus : 2 ≤ modulus) (hlength : 1 ≤ length) (degree : ℕ) :
    2 * (length * (polynomialWordValueCap modulus degree length + 2)) + 1 ≤
      7 * modulus * length * (length + 1) ^ degree := by
  have hpower : 1 ≤ (length + 1) ^ degree := one_le_pow₀ (by omega)
  have hcap : 1 ≤ polynomialWordValueCap modulus degree length := by
    unfold polynomialWordValueCap
    exact Nat.mul_pos (by omega) (by omega)
  have hproduct : length ≤ length * polynomialWordValueCap modulus degree length := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left length hcap
  calc
    _ ≤ 7 * length * polynomialWordValueCap modulus degree length := by nlinarith
    _ = 7 * modulus * length * (length + 1) ^ degree := by
      unfold polynomialWordValueCap
      ring

/-- Paper: b:cons-few-words.
The actual family of all real-polynomial floor residue words has at most
`(7 * modulus * length * (length + 1)^degree)^(degree + 1)` members.
This is exactly the displayed bound in the paper; the proof also covers
degree zero. All coefficient, floor and position data remain literal. -/
theorem polynomialResidueWordFinset_card_le (modulus degree length : ℕ)
    [NeZero modulus] (hmodulus : 2 ≤ modulus) (hlength : 1 ≤ length) :
    (polynomialResidueWordFinset modulus degree length).card ≤
      (7 * modulus * length * (length + 1) ^ degree) ^ (degree + 1) := by
  exact (polynomialResidueWordFinset_card_le_pattern_bound modulus degree length).trans
    (pow_le_pow_left₀ (Nat.zero_le _) (polynomialWord_pattern_budget hmodulus hlength degree) _)

/-- Paper: b:cons-few-words. The displayed word bound has a
fixed monomial majorant before the original word length is chosen. -/
theorem polynomialWord_paper_bound_le_monomial (modulus degree length : ℕ) :
    (7 * modulus * length * (length + 1) ^ degree) ^ (degree + 1) ≤
      (7 * modulus) ^ (degree + 1) *
        (length + 1) ^ ((degree + 1) * (degree + 1)) := by
  have hbase : 7 * modulus * length * (length + 1) ^ degree ≤
      (7 * modulus) * (length + 1) ^ (degree + 1) := by
    calc
      _ ≤ 7 * modulus * (length + 1) * (length + 1) ^ degree :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ length))
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ((7 * modulus) * (length + 1) ^ (degree + 1)) ^ (degree + 1) :=
      pow_le_pow_left₀ (Nat.zero_le _) hbase _
    _ = _ := by rw [mul_pow, ← pow_mul]

/-- Paper: b:cons-few-words, b:cor-digit-normality. The true
polynomial residue-word family is strictly smaller than the complete
word alphabet at every sufficiently large fixed length. The counting
and numerical growth estimates are proved, rather than assumed. -/
theorem eventually_polynomialResidueWordFinset_card_lt
    (modulus degree : ℕ) [NeZero modulus] (hmodulus : 2 ≤ modulus) :
    ∀ᶠ length : ℕ in atTop,
      (polynomialResidueWordFinset modulus degree length).card < modulus ^ length := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_nat_shifted_monomial_lt_geometric
      ((7 * modulus) ^ (degree + 1)) ((degree + 1) * (degree + 1)) modulus hmodulus]
      with length hlength hgrowth
  exact ((polynomialResidueWordFinset_card_le modulus degree length hmodulus hlength).trans
    (polynomialWord_paper_bound_le_monomial modulus degree length)).trans_lt hgrowth

end GelfondSarnak.Transfer
