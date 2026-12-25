import GelfondSarnak.Automata.PolynomialPullbackIntervals

/-!
# Clearing a denominator in the original shifted residue target

Multiplication by the actual denominator maps a target to a set of no
larger cardinality, even when that denominator is not a unit modulo the
base power. The input sequence is related to one actual integer
polynomial by an exact arithmetic equality on the original positive
indices.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The actual image of a residue target under the fixed denominator. -/
def denominatorImageTarget (modulus denominator : ℕ)
    (target : ZMod modulus → Prop) (image : ZMod modulus) : Prop :=
  ∃ value : ZMod modulus, target value ∧ (denominator : ZMod modulus) * value = image

/-- Paper: b:z1-pull. Clearing the denominator never increases
the actual target cardinality, including nonunit denominators. -/
theorem denominatorImageTarget_card_le (modulus denominator : ℕ) [NeZero modulus]
    (target : ZMod modulus → Prop) :
    Nat.card {image : ZMod modulus // denominatorImageTarget modulus denominator target image} ≤
      Nat.card {value : ZMod modulus // target value} := by
  let mapping : {value : ZMod modulus // target value} →
      {image : ZMod modulus // denominatorImageTarget modulus denominator target image} :=
    fun value => ⟨(denominator : ZMod modulus) * value.val, ⟨value.val, value.property, rfl⟩⟩
  apply Nat.card_le_card_of_surjective mapping
  intro image
  obtain ⟨value, hvalue, hequal⟩ := image.property
  exact ⟨⟨value, hvalue⟩, Subtype.ext hequal⟩

/-- Paper: b:z1-pull. The original integer polynomial
evaluation and its residue polynomial agree at every natural input. -/
theorem polynomialResidueAt_eq_intCast (polynomial : Polynomial ℤ) (modulus n : ℕ) :
    polynomialResidueAt polynomial modulus n = ((polynomial.eval (n : ℤ) : ℤ) : ZMod modulus) := by
  simpa only [polynomialResidueAt, Int.coe_castRingHom, Int.cast_natCast] using
    Polynomial.eval_map_apply (p := polynomial) (f := Int.castRingHom (ZMod modulus)) (n : ℤ)

/-- Paper: b:z1-pull. Every original shifted exceptional
input maps to the actual denominator-image target of the scaled integer
polynomial, with no invertibility condition on the denominator. -/
theorem shifted_scaled_residue_mem_image (polynomial : Polynomial ℤ) (denominator modulus n : ℕ)
    (values : ℕ → ℤ) (shift : ℤ)
    (hscaled : (denominator : ℤ) * values n = polynomial.eval (n : ℤ))
    (target : ZMod modulus → Prop) (hmember : target ((values n + shift : ℤ) : ZMod modulus)) :
    denominatorImageTarget modulus denominator target
      (polynomialResidueAt polynomial modulus n +
        (((denominator : ℤ) * shift : ℤ) : ZMod modulus)) := by
  refine ⟨((values n + shift : ℤ) : ZMod modulus), hmember, ?_⟩
  rw [polynomialResidueAt_eq_intCast, ← hscaled, Int.cast_add, Int.cast_mul,
    Int.cast_mul, Int.cast_natCast]
  ring

/-- Paper: b:z1-pull. The original positive exceptional set
is contained in the exact integer-polynomial exceptional set after
clearing the denominator. -/
theorem shifted_scaled_positive_card_le (polynomial : Polynomial ℤ)
    (denominator modulus N : ℕ) (values : ℕ → ℤ) (shift : ℤ)
    (hscaled : ∀ n : ℕ, 1 ≤ n → (denominator : ℤ) * values n = polynomial.eval (n : ℤ))
    (target : ZMod modulus → Prop) :
    ((Finset.Icc 1 N).filter (fun n => target ((values n + shift : ℤ) : ZMod modulus))).card ≤
      ((Finset.Icc 1 N).filter (fun n => denominatorImageTarget modulus denominator target
        (polynomialResidueAt polynomial modulus n +
          (((denominator : ℤ) * shift : ℤ) : ZMod modulus)))).card := by
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hindex, htarget⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hindex,
    shifted_scaled_residue_mem_image polynomial denominator modulus n values shift
      (hscaled n (Finset.mem_Icc.mp hindex).1) target htarget⟩

/-- Paper: b:z1-pull. The quantitative original positive-prefix
bound survives any actual integer-valued denominator presentation. The
constants are uniform in the shift, target, prefix and denominator once
the scaled integer polynomial is fixed. -/
theorem scaled_polynomial_shifted_pullback_interval_power (polynomial : Polynomial ℤ)
    (hdegree : 1 ≤ polynomial.natDegree) (base : ℕ) (hbase : 2 ≤ base)
    (targetSaving : ℝ) (htargetSaving : 0 < targetSaving) :
    ∃ saving constant : ℝ, ∃ cutoff : ℕ, 0 < saving ∧ 0 < constant ∧
      ∀ (denominator : ℕ) (values : ℕ → ℤ),
        (∀ n : ℕ, 1 ≤ n → (denominator : ℤ) * values n = polynomial.eval (n : ℤ)) →
      ∀ length : ℕ, cutoff ≤ length → ∀ targetConstant : ℝ, 0 ≤ targetConstant →
        ∀ (shift : ℤ) (target : ZMod (base ^ length) → Prop),
          (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) ≤
            targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) →
          ∀ N : ℕ,
            (((Finset.Icc 1 N).filter (fun n =>
              target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
              constant * (targetConstant + 1) * (N : ℝ) * ((base : ℝ) ^ length) ^ (-saving) +
                2 * (base : ℝ) ^ length := by
  obtain ⟨saving, constant, cutoff, hsaving, hconstant, hbound⟩ :=
    polynomial_shifted_pullback_interval_power polynomial hdegree base hbase targetSaving htargetSaving
  refine ⟨saving, constant, cutoff, hsaving, hconstant, ?_⟩
  intro denominator values hscaled length hlength targetConstant htargetConstant shift target hcard N
  letI : NeZero (base ^ length) := ⟨pow_ne_zero _ (by omega)⟩
  have himageCard :
      (Nat.card {image : ZMod (base ^ length) //
        denominatorImageTarget (base ^ length) denominator target image} : ℝ) ≤
        targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) := by
    apply le_trans _ hcard
    exact_mod_cast denominatorImageTarget_card_le (base ^ length) denominator target
  have hcount : (((Finset.Icc 1 N).filter (fun n =>
      target ((values n + shift : ℤ) : ZMod (base ^ length)))).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => denominatorImageTarget (base ^ length) denominator target
        (polynomialResidueAt polynomial (base ^ length) n +
          (((denominator : ℤ) * shift : ℤ) : ZMod (base ^ length))))).card : ℝ) := by
    exact_mod_cast shifted_scaled_positive_card_le polynomial denominator (base ^ length) N values shift hscaled target
  exact hcount.trans (hbound length hlength targetConstant htargetConstant ((denominator : ℤ) * shift)
    (denominatorImageTarget (base ^ length) denominator target) himageCard N)

end
end GelfondSarnak.Automata
