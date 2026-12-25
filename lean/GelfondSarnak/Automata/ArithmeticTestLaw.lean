import GelfondSarnak.Automata.TwoEndsLaw

/-!
# The literal arithmetic test laws of a finite automaton

The laws use the actual carry kernel, frame maps, zero element and
increment. Their identification with the original structured output is
proved from the transition quotient and the actual minimal low image.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The exact uniform carry-kernel law at one actual model-fibre point. -/
def basePointLaw (hq : 2 ≤ q) (target : Image (M := M)) (output : S → A)
    (point : F.base) : OutputLaw A :=
  OutputLaw.uniformImage (fun k : F.carryKernel hq =>
    output (F.frame target ((k : F.transitionGroup) • point)))

/-- Paper: b:aut-law. The actual model-fibre law has exactly
the uniform subgroup-orbit expectation, for every finite-output test. -/
theorem basePointLaw_expectation (hq : 2 ≤ q) (target : Image (M := M))
    (output : S → A) (test : A → ℂ) (point : F.base) :
    (F.basePointLaw hq target output point).expectation test =
      orbitAverage (F.carryKernel hq) (fun v : F.base => test (output (F.frame target v))) point := by
  rw [basePointLaw, OutputLaw.uniformImage_expectation]
  rfl

/-- Paper: b:aut-test. Choosing different representatives of
the same arithmetic quotient element leaves the entire actual law unchanged. -/
theorem basePointLaw_eq_of_quotient (hq : 2 ≤ q) (target : Image (M := M))
    (output : S → A) (first second : F.transitionGroup) (point : F.base)
    (hquotient : F.quotientHom hq first = F.quotientHom hq second) :
    F.basePointLaw hq target output (first • point) =
      F.basePointLaw hq target output (second • point) := by
  apply OutputLaw.ext
  intro a
  apply Complex.ofReal_injective
  rw [OutputLaw.mass_eq_indicator_expectation, OutputLaw.mass_eq_indicator_expectation,
    F.basePointLaw_expectation, F.basePointLaw_expectation]
  exact orbitAverage_eq_of_quotient (F.carryKernel hq) _ first second point hquotient

/-- The actual `b:aut-test` law after a specified minimal lower word. -/
def arithmeticTestLaw (hq : 2 ≤ q) (output : S → A)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (target : Image (M := M)) (lengthClass valueClass : ℕ) : OutputLaw A :=
  F.basePointLaw hq target output
    ((F.zeroElement hq ^ lengthClass * F.increment hq ^ valueClass) •
      ((F.frame ⟨M.image Finset.univ low, hlow⟩).symm
        ⟨M.run low M.initial, M.run_mem_image low (Finset.mem_univ _)⟩))

/-- Paper: b:aut-test-data. The full original word law after
a minimal low word is the actual model-fibre law of its real transition. -/
theorem wordLaw_after_minimal_low (hq : 2 ≤ q) (output : S → A)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (tail : List (Fin q)) :
    F.wordLaw hq output (low ++ tail) =
      F.basePointLaw hq (F.act ⟨M.image Finset.univ low, hlow⟩ tail) output
        (F.groupTransition ⟨M.image Finset.univ low, hlow⟩ tail •
          ((F.frame ⟨M.image Finset.univ low, hlow⟩).symm
            ⟨M.run low M.initial, M.run_mem_image low (Finset.mem_univ _)⟩)) := by
  apply OutputLaw.ext
  intro a
  apply Complex.ofReal_injective
  rw [OutputLaw.mass_eq_indicator_expectation, OutputLaw.mass_eq_indicator_expectation,
    F.wordLaw_expectation, F.basePointLaw_expectation, F.wordMean_after_minimal_low hq _ low hlow]
  unfold framedAverage
  rw [F.frameCoordinate_imageMap]
  rfl

/-- Paper: b:aut-test-data. The actual final image and the
two surviving length/value classes identify the whole original finite
word law with the literal arithmetic test law. -/
theorem wordLaw_eq_arithmeticTestLaw (hq : 2 ≤ q) (output : S → A)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (tail : List (Fin q)) (target : Image (M := M)) (lengthClass valueClass : ℕ)
    (himage : F.act ⟨M.image Finset.univ low, hlow⟩ tail = target)
    (hlength : Nat.ModEq (F.zeroOrder hq) tail.length lengthClass)
    (hvalue : Nat.ModEq (F.incrementOrder hq) (lsdWordValue tail) valueClass) :
    F.wordLaw hq output (low ++ tail) =
      F.arithmeticTestLaw hq output low hlow target lengthClass valueClass := by
  rw [F.wordLaw_after_minimal_low hq output low hlow, himage]
  apply F.basePointLaw_eq_of_quotient
  rw [F.quotient_word, map_mul, map_pow, map_pow]
  change Nat.ModEq (F.incrementOrder hq) (Nat.ofDigits q (tail.map Fin.val)) valueClass at hvalue
  rw [pow_eq_pow_of_modEq hlength (pow_orderOf_eq_one _),
    pow_eq_pow_of_modEq hvalue (pow_orderOf_eq_one _)]

/-- Paper: b:aut-law, b:aut-test-data. Once the actual word
image is minimal, the prescribed zero padding does not change the
whole law of a zero-invariant output. -/
theorem paddedWordLaw_eq_wordLaw_of_minimal (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (hzero : ∀ s, output (M.step zero s) = output s)
    (word : List (Fin q)) (hword : M.MinimalImage (M.image Finset.univ word)) :
    F.paddedWordLaw hq zero output word = F.wordLaw hq output word := by
  apply OutputLaw.ext
  intro a
  apply Complex.ofReal_injective
  rw [OutputLaw.mass_eq_indicator_expectation, OutputLaw.mass_eq_indicator_expectation,
    F.paddedWordLaw_expectation, F.wordLaw_expectation]
  unfold paddedWordMean
  apply F.wordMean_append_of_card
  · exact hword.card_image M _
  · intro state
    change (if output (M.run (List.replicate (Fintype.card S) zero) state) = a then
      (1 : ℂ) else 0) = (if output state = a then 1 else 0)
    rw [M.output_run_replicate zero output hzero]

/-- Paper: b:aut-test-data. The literal original padded law
equals the arithmetic test law on every actual realizing word. Only
the original zero-invariance and the displayed finite test data are used. -/
theorem paddedWordLaw_eq_arithmeticTestLaw (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (hzero : ∀ s, output (M.step zero s) = output s)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (tail : List (Fin q)) (target : Image (M := M)) (lengthClass valueClass : ℕ)
    (himage : F.act ⟨M.image Finset.univ low, hlow⟩ tail = target)
    (hlength : Nat.ModEq (F.zeroOrder hq) tail.length lengthClass)
    (hvalue : Nat.ModEq (F.incrementOrder hq) (lsdWordValue tail) valueClass) :
    F.paddedWordLaw hq zero output (low ++ tail) =
      F.arithmeticTestLaw hq output low hlow target lengthClass valueClass := by
  have hword : M.MinimalImage (M.image Finset.univ (low ++ tail)) := by
    rw [M.image_append]
    exact hlow.image M tail
  rw [F.paddedWordLaw_eq_wordLaw_of_minimal hq zero output hzero _ hword]
  exact F.wordLaw_eq_arithmeticTestLaw hq output low hlow tail target lengthClass valueClass
    himage hlength hvalue

end
end GelfondSarnak.Automata.ResetFrame
