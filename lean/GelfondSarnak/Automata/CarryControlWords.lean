import GelfondSarnak.Automata.CarryWords
import GelfondSarnak.Automata.WordCylinders

/-!
# Actual control words for the carry relations

The words are [d]_2 z w_sigma. Adding the single geometric carry changes
only their two-digit front block. Their outgoing images are common, and
the quotient computation modulo the actual image kernel is exactly the
carry-comparison relation that generates the full kernel.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The actual two-digit control followed by reset and the chosen loop. -/
def carryControlWord (hq : 2 ≤ q) (d : ℕ) (loop : List (Fin q)) : List (Fin q) :=
  (twoDigitControlWord hq d ++ F.word) ++ loop

/-- Every carry control has the same exact word length. -/
theorem carryControlWord_length (hq : 2 ≤ q) (d : ℕ) (loop : List (Fin q)) :
    (F.carryControlWord hq d loop).length = 2 + F.word.length + loop.length := by
  simp only [carryControlWord, List.length_append, twoDigitControlWord_length]

/-- Paper: b:finite-window. The actual carry control has the displayed
integer value, including the endpoint d=q when a carry enters d=q-1. -/
theorem carryControlWord_value (hq : 2 ≤ q) (d : ℕ) (hd : d ≤ q) (loop : List (Fin q)) :
    lsdWordValue (F.carryControlWord hq d loop) =
      d + q ^ 2 * lsdWordValue F.word + q ^ (2 + F.word.length) * lsdWordValue loop := by
  simp only [carryControlWord, lsdWordValue_append, List.length_append, twoDigitControlWord_length]
  rw [show lsdWordValue (twoDigitControlWord hq d) = d from twoDigitControlWord_value hq d hd]

/-- Paper: b:finite-window. Adding the geometric carry stays inside
the first two control digits and does not change any higher input digit. -/
theorem carryControlWord_add_carry (hq : 2 ≤ q) (d carry : ℕ)
    (hbound : d + carry ≤ q) (loop : List (Fin q)) :
    lsdWordValue (F.carryControlWord hq (d + carry) loop) =
      lsdWordValue (F.carryControlWord hq d loop) + carry := by
  rw [F.carryControlWord_value hq (d + carry) hbound,
    F.carryControlWord_value hq d (by omega)]
  omega

/-- Every actual control ends at the distinguished reset image. -/
theorem carryControlWord_outgoing (hq : 2 ≤ q) (d : ℕ) (loop : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage) (U : Image (M := M)) :
    F.act U (F.carryControlWord hq d loop) = F.baseImage := by
  simp only [carryControlWord, F.act_append, F.act_reset, hloop]

/-- The actual control transition is its two-digit transition followed
by the prescribed loop group element. -/
theorem carryControlWord_transition (hq : 2 ≤ q) (d : ℕ) (loop : List (Fin q))
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U : Image (M := M)) :
    F.groupTransition U (F.carryControlWord hq d loop) =
      σ * F.groupTransition U (twoDigitControlWord hq d) := by
  simp only [carryControlWord, F.groupTransition_append, F.act_append,
    F.act_reset, F.groupTransition_reset, hσ, one_mul]

/-- Paper: b:finite-window. Modulo any normal kernel containing K₁,
the actual padded word is the canonical two-digit product with its
common left prefix from the loop and the high padding. -/
theorem quotient_carryControlWord (hq : 2 ≤ q)
    (N : Subgroup F.transitionGroup) [N.Normal] (hK₁ : F.imageKernel ≤ N)
    (d : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U : Image (M := M)) :
    QuotientGroup.mk' N (F.groupTransition U (F.carryControlWord hq d loop ++ padding)) =
      QuotientGroup.mk' N (F.groupTransition F.baseImage padding * σ) *
        QuotientGroup.mk' N (twoDigitControl hq F.baseDigit d) := by
  rw [F.groupTransition_append U (F.carryControlWord hq d loop) padding,
    F.carryControlWord_outgoing hq d loop hloop U,
    F.carryControlWord_transition hq d loop σ hσ U]
  simp only [map_mul, F.quotient_twoDigitControlWord hq N hK₁, mul_assoc]

/-- The actual left quotient of the two padded control words, with the
same incoming carry added to both of their two-digit fronts. -/
def carryControlRatio (hq : 2 ≤ q) (d carry : ℕ) (loop padding : List (Fin q))
    (U : Image (M := M)) : F.transitionGroup :=
  F.groupTransition U (F.carryControlWord hq (d + carry) loop ++ padding) *
    (F.groupTransition U (F.carryControlWord hq carry loop ++ padding))⁻¹

/-- Paper: b:finite-window. The actual lower transition cancels from
both carry-control words, leaving only their entering minimal image. -/
theorem carryControlRatio_prefix (hq : 2 ≤ q) (d carry : ℕ)
    (loop padding low : List (Fin q)) (U : Image (M := M)) :
    F.groupTransition U (low ++ (F.carryControlWord hq (d + carry) loop ++ padding)) *
      (F.groupTransition U (low ++ (F.carryControlWord hq carry loop ++ padding)))⁻¹ =
        F.carryControlRatio hq d carry loop padding (F.act U low) := by
  simp [carryControlRatio, F.groupTransition_append, mul_assoc]

/-- All complete carry-control words have the same actual outgoing
minimum image, independently of lower words, digits and carries. -/
theorem carryControl_full_outgoing (hq : 2 ≤ q) (d : ℕ)
    (loop padding low : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage) (U : Image (M := M)) :
    F.act U (low ++ (F.carryControlWord hq d loop ++ padding)) = F.act F.baseImage padding := by
  rw [F.act_append, F.act_append, F.carryControlWord_outgoing hq d loop hloop]

/-- Paper: b:finite-window. The actual carry-control quotient has the
claimed image-independent formula modulo K₁ and every normal overkernel. -/
theorem quotient_carryControlRatio (hq : 2 ≤ q)
    (N : Subgroup F.transitionGroup) [N.Normal] (hK₁ : F.imageKernel ≤ N)
    (d carry : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U : Image (M := M)) :
    QuotientGroup.mk' N (F.carryControlRatio hq d carry loop padding U) =
      QuotientGroup.mk' N (F.groupTransition F.baseImage padding * σ) *
        QuotientGroup.mk' N (twoDigitControl hq F.baseDigit (d + carry)) *
        (QuotientGroup.mk' N (twoDigitControl hq F.baseDigit carry))⁻¹ *
        (QuotientGroup.mk' N (F.groupTransition F.baseImage padding * σ))⁻¹ := by
  rw [carryControlRatio, map_mul, map_inv,
    F.quotient_carryControlWord hq N hK₁ (d + carry) loop padding hloop σ hσ U,
    F.quotient_carryControlWord hq N hK₁ carry loop padding hloop σ hσ U]
  simp only [mul_inv_rev, mul_assoc]

/-- Paper: b:finite-window. Comparisons at proper vertices, where
the carry is unchanged, lie in the actual image-dependence kernel K₁. -/
theorem carryControl_sameCarry_mem_imageKernel (hq : 2 ≤ q)
    (d carry : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U V : Image (M := M)) :
    F.carryControlRatio hq d carry loop padding U *
      (F.carryControlRatio hq d carry loop padding V)⁻¹ ∈ F.imageKernel := by
  apply QuotientGroup.eq_iff_div_mem.mp
  change QuotientGroup.mk' F.imageKernel (F.carryControlRatio hq d carry loop padding U) =
    QuotientGroup.mk' F.imageKernel (F.carryControlRatio hq d carry loop padding V)
  rw [F.quotient_carryControlRatio hq F.imageKernel le_rfl d carry loop padding hloop σ hσ U,
    F.quotient_carryControlRatio hq F.imageKernel le_rfl d carry loop padding hloop σ hσ V]

/-- Paper: b:finite-window. At the full vertex the actual one-carry
comparison divided by its flat zero-carry counterpart is exactly the
conjugated carry relation modulo the actual image kernel. -/
theorem quotient_carryControl_full_comparison (hq : 2 ≤ q)
    (N : Subgroup F.transitionGroup) [N.Normal] (hK₁ : F.imageKernel ≤ N)
    (d : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U V : Image (M := M)) :
    QuotientGroup.mk' N (F.carryControlRatio hq d 1 loop padding U *
      (F.carryControlRatio hq d 0 loop padding V)⁻¹) =
      QuotientGroup.mk' N
        ((F.groupTransition F.baseImage padding * σ) *
          carryComparisonRelation hq F.baseDigit d *
          (F.groupTransition F.baseImage padding * σ)⁻¹) := by
  rw [map_mul, map_inv,
    F.quotient_carryControlRatio hq N hK₁ d 1 loop padding hloop σ hσ U,
    F.quotient_carryControlRatio hq N hK₁ d 0 loop padding hloop σ hσ V]
  simp only [carryComparisonRelation, map_mul, map_inv, Nat.add_zero,
    mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

end
end ResetFrame
end GelfondSarnak.Automata
