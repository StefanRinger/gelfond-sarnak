import GelfondSarnak.Transfer.PolynomialNormality
import GelfondSarnak.Transfer.PolynomialWordCount
import GelfondSarnak.Transfer.DigitCongruenceProjection

/-! # The polynomial digit-normality criterion in both directions

The sufficient direction uses the polynomial main theorem. The necessary direction uses the proved
full-polynomial word bound and the actual onto gcd projection. One missing projected word has a
missing lift, so no artificial equal-fiber or density assumption is needed. Prime words retain their
original starts p+j.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:cor-digit-normality.
If the original modulus and q-1 are not coprime, the actual polynomial
digit sequence is neither word-normal nor normal at prime starts. The
complete real-polynomial few-words bound and the original finite-prefix
omission are proved in the imported source chain. -/
theorem polynomial_digit_nonnormality_of_not_coprime
    (P : Polynomial ℝ) (hdegree : 2 ≤ P.natDegree) (hleading : 0 < P.leadingCoeff)
    (q modulus : ℕ) (hq : 2 ≤ q) (hmodulus : 2 ≤ modulus)
    (hcoprime : ¬ Nat.Coprime modulus (q - 1)) :
    letI : NeZero modulus := ⟨by omega⟩
    ¬ WordNormal (digitResidueSequence P.eval q modulus) ∧
      ¬ PrimeWordNormal (digitResidueSequence P.eval q modulus) := by
  letI : NeZero modulus := ⟨by omega⟩
  have hgcdPos : 0 < modulus.gcd (q - 1) :=
    Nat.gcd_pos_of_pos_left (q - 1) (by omega)
  have hgcd : 2 ≤ modulus.gcd (q - 1) := by
    by_contra hsmall
    apply hcoprime
    change modulus.gcd (q - 1) = 1
    omega
  letI : NeZero (modulus.gcd (q - 1)) := ⟨hgcdPos.ne'⟩
  obtain ⟨length, hlength, hcard⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and
      (eventually_polynomialResidueWordFinset_card_lt
        (modulus.gcd (q - 1)) P.natDegree hgcd)).exists
  apply not_normalities_of_small_projected_word_collection
    (digitResidueSequence P.eval q modulus) (reducedResidue modulus (q - 1))
    (reducedResidue_surjective modulus (q - 1)) hlength
    (polynomialResidueWordFinset (modulus.gcd (q - 1)) P.natDegree length)
  · simpa only [ZMod.card] using hcard
  · simpa only [digitResidueSequence] using
      eventually_projected_polynomial_digit_word_mem
        P hdegree hleading q modulus hq length

/-- Paper: b:cor-digit-normality (polynomial case, both directions). For the literal total digital
sequence of every real polynomial of degree at least two and positive
leading coefficient, ordinary word normality is equivalent to exactly the stated coprimality
condition. -/
theorem polynomial_digit_normality_iff
    (P : Polynomial ℝ) (hdegree : 2 ≤ P.natDegree) (hleading : 0 < P.leadingCoeff)
    (q modulus : ℕ) (hq : 2 ≤ q) (hmodulus : 2 ≤ modulus) :
    letI : NeZero modulus := ⟨by omega⟩
    WordNormal (digitResidueSequence P.eval q modulus) ↔ Nat.Coprime modulus (q - 1) := by
  letI : NeZero modulus := ⟨by omega⟩
  constructor
  · intro hnormal
    by_contra hcoprime
    exact (polynomial_digit_nonnormality_of_not_coprime
      P hdegree hleading q modulus hq hmodulus hcoprime).1 hnormal
  · intro hcoprime
    exact (polynomial_digit_normality P hdegree hleading q modulus hq hmodulus hcoprime).1

/-- Paper: b:cor-digit-normality (polynomial case, both directions, prime starts). Uniformity of
every literal word at starts p, with letters at p+j and denominator
primeCount, is equivalent to the same original coprimality condition.
No GRH statement or residue-class-density premise occurs. -/
theorem polynomial_prime_digit_normality_iff
    (P : Polynomial ℝ) (hdegree : 2 ≤ P.natDegree) (hleading : 0 < P.leadingCoeff)
    (q modulus : ℕ) (hq : 2 ≤ q) (hmodulus : 2 ≤ modulus) :
    letI : NeZero modulus := ⟨by omega⟩
    PrimeWordNormal (digitResidueSequence P.eval q modulus) ↔
      Nat.Coprime modulus (q - 1) := by
  letI : NeZero modulus := ⟨by omega⟩
  constructor
  · intro hnormal
    by_contra hcoprime
    exact (polynomial_digit_nonnormality_of_not_coprime
      P hdegree hleading q modulus hq hmodulus hcoprime).2 hnormal
  · intro hcoprime
    exact (polynomial_digit_normality P hdegree hleading q modulus hq hmodulus hcoprime).2

end GelfondSarnak.Transfer
