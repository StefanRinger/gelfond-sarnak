import GelfondSarnak.Automata.PaddedOutput
import GelfondSarnak.Automata.FiniteLaw

/-!
# The actual structured output law

The law is a proved probability table on the finite output alphabet. At
minimum rank it is the image of the actual uniform carry-kernel action;
before minimum rank it is the original point mass.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-law. The exact probability law at a minimum-rank
image, including its nonnegative entries and total mass one. -/
def framedLaw (hq : 2 ≤ q) (U : Image (M := M)) (o : S → A) (s : U.val) : OutputLaw A :=
  OutputLaw.uniformImage (fun k : F.carryKernel hq =>
    o (F.frame U ((k : F.transitionGroup) • ((F.frame U).symm s))))

/-- Paper: b:aut-law. The previously constructed scalar structured
mean is the expectation of the actual finite probability law. -/
theorem framedLaw_expectation (hq : 2 ≤ q) (U : Image (M := M))
    (o : S → A) (f : A → ℂ) (s : U.val) :
    (F.framedLaw hq U o s).expectation f = F.framedAverage hq U (f ∘ o) s := by
  rw [framedLaw, OutputLaw.uniformImage_expectation]
  rfl

/-- Paper: b:aut-law. Before a minimum-rank image is reached, the
law keeps the original point mass exactly as prescribed in the paper. -/
def wordLaw (hq : 2 ≤ q) (o : S → A) (w : List (Fin q)) : OutputLaw A :=
  if h : M.MinimalImage (M.image Finset.univ w) then
    F.framedLaw hq ⟨M.image Finset.univ w, h⟩ o
      ⟨M.run w M.initial, M.run_mem_image w (Finset.mem_univ _)⟩
  else OutputLaw.pointMass (o (M.run w M.initial))

theorem wordLaw_expectation (hq : 2 ≤ q) (o : S → A) (f : A → ℂ) (w : List (Fin q)) :
    (F.wordLaw hq o w).expectation f = F.wordMean hq (f ∘ o) w := by
  unfold wordLaw wordMean
  split_ifs <;> simp only [F.framedLaw_expectation, OutputLaw.pointMass_expectation,
    Function.comp_apply]

/-- Paper: b:aut-law. The final law uses precisely the prescribed
number-of-states high-zero suffix. -/
def paddedWordLaw (hq : 2 ≤ q) (zero : Fin q) (o : S → A) (w : List (Fin q)) : OutputLaw A :=
  F.wordLaw hq o (w ++ List.replicate (Fintype.card S) zero)

theorem paddedWordLaw_expectation (hq : 2 ≤ q) (zero : Fin q) (o : S → A)
    (f : A → ℂ) (w : List (Fin q)) :
    (F.paddedWordLaw hq zero o w).expectation f = F.paddedWordMean hq zero (f ∘ o) w :=
  F.wordLaw_expectation hq o f _

/-- Paper: b:aut-law. Extra high-zero padding preserves the whole
probability law, not merely the mean of one distinguished scalar output. -/
theorem paddedWordLaw_append_zeroes (hq : 2 ≤ q) (zero : Fin q) (o : S → A)
    (ho : ∀ s : S, o (M.step zero s) = o s) (w : List (Fin q)) (k : ℕ) :
    F.paddedWordLaw hq zero o (w ++ List.replicate k zero) =
      F.paddedWordLaw hq zero o w := by
  apply OutputLaw.ext
  intro a
  apply Complex.ofReal_injective
  rw [OutputLaw.mass_eq_indicator_expectation, OutputLaw.mass_eq_indicator_expectation,
    F.paddedWordLaw_expectation, F.paddedWordLaw_expectation]
  apply F.paddedWordMean_append_zeroes
  intro s
  simp only [Function.comp_apply, ho s]

end
end ResetFrame
end GelfondSarnak.Automata
