module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Finite residue characters and compatibility exports

The circle, digit-window, and arc declarations are re-exported from
`CharactersCore`. The finite residue-character identities remain here.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace GelfondSarnak

/-- Paper: `master:B`, finite Fourier-orthogonality input. -/
theorem residue_fourier_sum (m : ℕ) [NeZero m] (a b : ZMod m) :
    (∑ k : ZMod m, ZMod.stdAddChar (k * (a - b))) =
      if a = b then (m : ℂ) else 0 := by
  simpa only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    (AddChar.sum_mulShift (ψ := ZMod.stdAddChar) (a - b) (ZMod.isPrimitive_stdAddChar m))

/-- Paper: `master:B`, exact finite Fourier inversion of one residue condition. -/
theorem residue_indicator_eq_fourier (m : ℕ) [NeZero m] (a b : ZMod m) :
    (if a = b then (1 : ℂ) else 0) =
      (m : ℂ)⁻¹ * ∑ k : ZMod m, ZMod.stdAddChar (k * (a - b)) := by
  rw [residue_fourier_sum]
  split_ifs <;> simp [NeZero.ne m]

/-- Paper: `master:B`, the standard residue character as a real frequency. -/
theorem stdAddChar_eq_e (m : ℕ) [NeZero m] (k : ZMod m) :
    ZMod.stdAddChar k = e ((k.val : ℝ) / (m : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, e_eq_exp]
  congr 1
  push_cast
  ring

/-- Paper: `master:B`, rational Fourier phases of natural inputs. -/
theorem stdAddChar_mul_natCast_eq_e (m : ℕ) [NeZero m] (k : ZMod m) (n : ℕ) :
    ZMod.stdAddChar (k * (n : ZMod m)) =
      e ((k.val : ℝ) / (m : ℝ) * (n : ℝ)) := by
  rw [mul_comm k, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, stdAddChar_eq_e,
    ← e_nat_mul]
  congr 1
  ring

/-- Paper: `master:B`, coprime moduli leave no nonzero inactive frequency. -/
theorem circleNorm_coprime_frequency_pos {q m : ℕ} (hq : 2 ≤ q) [NeZero m]
    (hcop : m.Coprime (q - 1)) (k : ZMod m) (hk : k ≠ 0) :
    0 < circleNorm (((q : ℝ) - 1) * ((k.val : ℝ) / (m : ℝ))) := by
  by_contra hpos
  have hzero : circleNorm (((q : ℝ) - 1) * ((k.val : ℝ) / (m : ℝ))) = 0 :=
    le_antisymm (le_of_not_gt hpos) (circleNorm_nonneg _)
  have he := (e_eq_one_iff_circleNorm_eq_zero _).2 hzero
  have hph : ZMod.stdAddChar (k * ((q - 1 : ℕ) : ZMod m)) = 1 := by
    rw [stdAddChar_mul_natCast_eq_e]
    convert he using 1
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  have hz : k * ((q - 1 : ℕ) : ZMod m) = 0 :=
    ZMod.injective_stdAddChar (by simpa only [AddChar.map_zero_eq_one] using hph)
  have hu : IsUnit (((q - 1 : ℕ) : ZMod m)) :=
    (ZMod.isUnit_iff_coprime _ _).2 hcop.symm
  exact hk ((hu.mul_left_eq_zero).1 hz)

/-- Paper: `b:thm-all-moduli`, `allmod:formula`, inactive rational frequencies are exactly
the annihilator of `q-1`. -/
theorem circleNorm_inactive_frequency_iff {q m : ℕ} (hq : 2 ≤ q) [NeZero m]
    (k : ZMod m) :
    circleNorm (((q : ℝ) - 1) * ((k.val : ℝ) / (m : ℝ))) = 0 ↔
      ((q - 1 : ℕ) : ZMod m) * k = 0 := by
  have heq : ZMod.stdAddChar (((q - 1 : ℕ) : ZMod m) * k) =
      e (((q : ℝ) - 1) * ((k.val : ℝ) / (m : ℝ))) := by
    rw [mul_comm, stdAddChar_mul_natCast_eq_e]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  rw [← e_eq_one_iff_circleNorm_eq_zero, ← heq]
  constructor
  · intro h
    exact ZMod.injective_stdAddChar (by simpa only [AddChar.map_zero_eq_one] using h)
  · intro h
    simp only [h, AddChar.map_zero_eq_one]

/-- Paper: `b:thm-all-moduli`, `allmod:formula`, inactive modes read the input rather than
its digit sum. -/
theorem stdAddChar_digitSum_eq_of_inactive {q m : ℕ} (hq : 2 ≤ q) [NeZero m]
    (k : ZMod m) (hk : ((q - 1 : ℕ) : ZMod m) * k = 0) (n : ℕ) :
    ZMod.stdAddChar (k * (digitSum q n : ZMod m)) = ZMod.stdAddChar (k * (n : ZMod m)) := by
  have hkmul : k * ((q - 1 : ℕ) : ZMod m) = 0 := by simpa [mul_comm] using hk
  have hmod (r : ℕ) : k * (r : ZMod m) = k * ((r % (q - 1) : ℕ) : ZMod m) := by
    conv_lhs => rw [← Nat.mod_add_div r (q - 1)]
    push_cast
    rw [mul_add, ← mul_assoc, hkmul, zero_mul, add_zero]
  rw [hmod (digitSum q n), hmod n]
  exact congrArg (fun r : ℕ => ZMod.stdAddChar (k * (r : ZMod m))) (digitSum_modEq hq n)

end GelfondSarnak
