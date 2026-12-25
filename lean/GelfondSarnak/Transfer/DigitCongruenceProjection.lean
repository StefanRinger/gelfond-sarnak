import GelfondSarnak.Targets.InactiveFourier
import GelfondSarnak.Transfer.PolynomialResidueWords
import GelfondSarnak.Targets.MainFromGlobal

/-! # The actual digit-congruence projection of polynomial words

The target alphabet is exactly the gcd quotient of the original output
modulus and the digit-congruence modulus. Its projection is onto, and
outside the original finite negative-input prefix it is exactly the
integer-floor residue sequence. No residue-density hypothesis occurs.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:cons-digit-congruence, b:cor-digit-normality. The
literal gcd reduction is onto its actual residue alphabet. -/
theorem reducedResidue_surjective (modulus auxiliary : ℕ) [NeZero modulus] :
    Function.Surjective (reducedResidue modulus auxiliary) := by
  letI : NeZero (modulus.gcd auxiliary) :=
    ⟨(Nat.gcd_pos_of_pos_left auxiliary (NeZero.pos modulus)).ne'⟩
  intro residue
  refine ⟨(residue.val : ZMod modulus), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Paper: b:cons-digit-congruence, b:cor-digit-normality. For
every original nonnegative integer floor, the projected digit residue
is exactly that floor modulo the actual gcd. -/
theorem reduced_floorDigitSum_eq_floor (input : ℝ → ℝ) (q modulus : ℕ)
    (hq : 2 ≤ q) (n : ℕ) (hnonnegative : nonnegativeArgument input n) :
    reducedResidue modulus (q - 1) ((floorDigitSum q input n : ℕ) : ZMod modulus) =
      floorResidueSequence input (modulus.gcd (q - 1)) n := by
  change reducedResidue modulus (q - 1)
    ((digitSum q (Int.floor (input (n : ℝ))).toNat : ℕ) : ZMod modulus) = _
  rw [map_natCast]
  have hcongruence := (digitSum_modEq hq (Int.floor (input (n : ℝ))).toNat).of_dvd
    (Nat.gcd_dvd_right modulus (q - 1))
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongruence
  apply heq.trans
  have hcast := congrArg (fun z : ℤ => (z : ZMod (modulus.gcd (q - 1))))
    (Int.toNat_of_nonneg hnonnegative)
  simpa only [floorResidueSequence, Int.cast_natCast] using hcast

/-- Paper: b:cons-few-words, b:cor-digit-normality. For an actual
admissible polynomial, every sufficiently late projected digital word
belongs to the full real-polynomial floor-word family at the same
positions. The initial negative-input prefix is discharged explicitly. -/
theorem eventually_projected_polynomial_digit_word_mem
    (P : Polynomial ℝ) (hdegree : 2 ≤ P.natDegree) (hleading : 0 < P.leadingCoeff)
    (q modulus : ℕ) (hq : 2 ≤ q) [NeZero modulus] (length : ℕ) :
    letI : NeZero (modulus.gcd (q - 1)) :=
      ⟨(Nat.gcd_pos_of_pos_left (q - 1) (NeZero.pos modulus)).ne'⟩
    ∀ᶠ n : ℕ in atTop,
      sequenceWord (fun k => reducedResidue modulus (q - 1)
        ((floorDigitSum q P.eval k : ℕ) : ZMod modulus)) length n ∈
          polynomialResidueWordFinset (modulus.gcd (q - 1)) P.natDegree length := by
  letI : NeZero (modulus.gcd (q - 1)) :=
    ⟨(Nat.gcd_pos_of_pos_left (q - 1) (NeZero.pos modulus)).ne'⟩
  obtain ⟨start, hstart⟩ :=
    (AdmissibleInput.polynomial P hdegree hleading).eventually_nonnegative
  filter_upwards [eventually_ge_atTop start] with n hn
  have heq : sequenceWord (fun k => reducedResidue modulus (q - 1)
      ((floorDigitSum q P.eval k : ℕ) : ZMod modulus)) length n =
        sequenceWord (floorResidueSequence P.eval (modulus.gcd (q - 1))) length n := by
    ext j
    exact reduced_floorDigitSum_eq_floor P.eval q modulus hq (n + j.val)
      (hstart (n + j.val) (by omega))
  rw [heq]
  exact sequenceWord_floorResidue_mem_finset P P.natDegree le_rfl _ length n

end GelfondSarnak.Transfer
