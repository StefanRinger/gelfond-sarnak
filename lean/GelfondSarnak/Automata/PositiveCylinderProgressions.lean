import GelfondSarnak.Automata.ProgressionMeanSegments
import GelfondSarnak.Automata.ArithmeticTestCylinders

/-!
# Positive arithmetic progression segments inside literal high cylinders

The starting point and the length below are explicit natural numbers.
They realize every original residue class in a high cylinder, with a
uniform positive fraction of its scale once that cylinder is large.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- The first progression point of a high cylinder, chosen in its interior. -/
def cylinderProgressionStart (modulus residue base high : ℕ) : ℕ :=
  residue + modulus * (high * base / modulus + 1)

/-- The progression length leaving one extra modulus at either boundary. -/
def cylinderProgressionLength (modulus base : ℕ) : ℕ := base / modulus - 2

/-- Paper: b:aut-test-data, thm:automatic-prime. Every residue class has
an explicit progression inside the literal high cylinder. Its length
has at least the displayed fixed positive proportion of the cylinder. -/
theorem cylinderProgression_bounds (modulus residue base high : ℕ)
    (hmodulus : 0 < modulus) (hresidue : residue < modulus)
    (hbase : 6 * modulus ≤ base) :
    high * base ≤ cylinderProgressionStart modulus residue base high ∧
      cylinderProgressionStart modulus residue base high +
        modulus * cylinderProgressionLength modulus base ≤ (high + 1) * base ∧
      base ≤ 2 * modulus * cylinderProgressionLength modulus base := by
  have hfloorLower := Nat.div_mul_le_self (high * base) modulus
  have hfloorUpper := Nat.lt_mul_div_succ (high * base) hmodulus
  have hbaseFloor := Nat.div_mul_le_self base modulus
  have hbaseUpper := Nat.lt_mul_div_succ base hmodulus
  have hquotient : 6 ≤ base / modulus := (Nat.le_div_iff_mul_le hmodulus).mpr hbase
  have hlength : cylinderProgressionLength modulus base + 2 = base / modulus := by
    unfold cylinderProgressionLength
    omega
  have hstartLower : high * base ≤ cylinderProgressionStart modulus residue base high := by
    unfold cylinderProgressionStart
    nlinarith
  have hstartUpper : cylinderProgressionStart modulus residue base high < high * base + 2 * modulus := by
    unfold cylinderProgressionStart
    nlinarith
  refine ⟨hstartLower, ?_, ?_⟩
  · nlinarith
  · have hlengthLower : 4 ≤ cylinderProgressionLength modulus base := by omega
    nlinarith

/-- Paper: b:aut-test-data, thm:automatic-prime. Every actual point of
the explicit cylinder progression retains the original residue class. -/
theorem cylinderProgression_residue (modulus residue base high index : ℕ) :
    ((cylinderProgressionStart modulus residue base high + modulus * index : ℕ) :
        ZMod modulus) = (residue : ZMod modulus) := by
  simp only [cylinderProgressionStart, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]

/-- Paper: b:aut-test-data, thm:automatic-prime. Every point of the
explicit progression lies in the actual half-open high cylinder. -/
theorem cylinderProgression_inside (modulus residue base high index : ℕ)
    (hmodulus : 0 < modulus) (hresidue : residue < modulus)
    (hbase : 6 * modulus ≤ base)
    (hindex : index < cylinderProgressionLength modulus base) :
    high * base ≤ cylinderProgressionStart modulus residue base high + modulus * index ∧
      cylinderProgressionStart modulus residue base high + modulus * index < (high + 1) * base := by
  obtain ⟨hstart, hend, hlength⟩ :=
    cylinderProgression_bounds modulus residue base high hmodulus hresidue hbase
  refine ⟨hstart.trans (Nat.le_add_right _ _), ?_⟩
  have hi := Nat.mul_lt_mul_of_pos_left hindex hmodulus
  omega

/-- Paper: b:aut-test-data, thm:automatic-prime. The high readout on the
explicit progression is the literal high index, without modular aliasing. -/
theorem cylinderProgression_high_readout (modulus residue base high index : ℕ)
    (hmodulus : 0 < modulus) (hresidue : residue < modulus)
    (hbase : 6 * modulus ≤ base)
    (hindex : index < cylinderProgressionLength modulus base) :
    (cylinderProgressionStart modulus residue base high + modulus * index) / base = high := by
  obtain ⟨hlower, hupper⟩ :=
    cylinderProgression_inside modulus residue base high index hmodulus hresidue hbase hindex
  have hpositive : 0 < base := by omega
  apply Nat.le_antisymm
  · have h := (Nat.div_lt_iff_lt_mul hpositive).mpr hupper
    omega
  · exact (Nat.le_div_iff_mul_le hpositive).mpr hlower

end
end GelfondSarnak.Automata

