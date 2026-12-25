import GelfondSarnak.Automata.ArithmeticTestLaw
import GelfondSarnak.Automata.FixedTwoEnds

/-!
# Literal realization of arithmetic test laws on high cylinders

The original full low residue, original total-length class and literal
high quotient determine the exact arithmetic test law at each natural
input in the cylinder. The high word chooses the real exiting image;
all digit words are the same fixed words used by the automatic outputs.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-test-data, thm:automatic-prime. Every natural point of
the original low-residue and high-cylinder test has exactly its displayed
structured law. -/
theorem naturalLaw_eq_arithmeticTest_of_cylinder (hq : 2 ≤ q)
    (output : S → A) (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (target : Image (M := M)) (high : List (Fin q))
    (hhighImage : M.image Finset.univ high = target.val)
    (lengthClass valueClass W n : ℕ) (hsize : low.length + high.length ≤ W)
    (hn : n < q ^ W)
    (hresidue : (n : ZMod (F.incrementOrder hq * q ^ low.length)) =
      ((lsdWordValue low + q ^ low.length * valueClass : ℕ) :
        ZMod (F.incrementOrder hq * q ^ low.length)))
    (hlength : Nat.ModEq (F.zeroOrder hq) (W - low.length) lengthClass)
    (hhighValue : n / q ^ (W - high.length) = lsdWordValue high) :
    F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq n) =
      F.arithmeticTestLaw hq output low hlow target lengthClass valueClass := by
  have hqpos : 0 < q := by omega
  have hlowValue : lsdWordValue low < q ^ low.length := lsdWordValue_lt hq low
  have hlowWord : fixedLSDWord hqpos low.length n = low := by
    have hsame := fixed_lowWord_eq_of_residue hqpos (F.incrementOrder hq)
      low.length n (lsdWordValue low + q ^ low.length * valueClass) hresidue
    rw [hsame]
    apply fixedLSDWord_eq_of_length_value hq
    · rfl
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlowValue]
  let tail := fixedLSDWord hqpos (W - low.length) (n / q ^ low.length)
  let middle := fixedLSDWord hqpos (W - low.length - high.length) (n / q ^ low.length)
  have htail : tail = middle ++ high := by
    have h := fixedLSDWord_split hq (W - low.length - high.length) high.length
      (n / q ^ low.length)
    rw [show W - low.length - high.length + high.length = W - low.length by omega,
      Nat.div_div_eq_div_mul, ← pow_add,
      show low.length + (W - low.length - high.length) = W - high.length by omega,
      hhighValue] at h
    rw [fixedLSDWord_eq_of_exact_value hq high.length (lsdWordValue high) high rfl rfl] at h
    exact h
  have hwhole : fixedLSDWord hqpos W n = low ++ tail := by
    have h := fixedLSDWord_split hq low.length (W - low.length) n
    rw [Nat.add_sub_of_le (show low.length ≤ W by omega), hlowWord] at h
    exact h
  have himage : F.act ⟨M.image Finset.univ low, hlow⟩ tail = target := by
    rw [htail, F.act_append]
    have hminimal : M.MinimalImage (M.image Finset.univ high) := by
      rw [hhighImage]
      exact target.property
    rw [F.act_eq_minimal_word_image _ high hminimal]
    exact Subtype.ext hhighImage
  have htailValue : Nat.ModEq (F.incrementOrder hq) (lsdWordValue tail) valueClass := by
    have h := upper_quotient_modEq_of_residue (F.incrementOrder hq) (q ^ low.length)
      n (lsdWordValue low + q ^ low.length * valueClass) hresidue
    rw [Nat.add_mul_div_left _ _ (pow_pos hqpos low.length),
      Nat.div_eq_of_lt hlowValue, Nat.zero_add] at h
    change Nat.ModEq _ (lsdWordValue (fixedLSDWord hqpos (W - low.length) (n / q ^ low.length))) _
    rw [fixedLSDWord_value_of_lt _ _ _
      (fixed_upper_quotient_lt hqpos W low.length n (by omega) hn)]
    exact h
  rw [← F.paddedWordLaw_fixedLSDWord hq output hzero W n hn, hwhole]
  apply F.paddedWordLaw_eq_arithmeticTestLaw hq _ output hzero low hlow tail target lengthClass valueClass
  · exact himage
  · simpa only [tail, fixedLSDWord_length] using hlength
  · exact htailValue

end
end GelfondSarnak.Automata.ResetFrame
