import GelfondSarnak.Automata.WindowFiniteFamily
import GelfondSarnak.Automata.WindowFramedMoments

/-!
# Original offset moments for the actual finite framed machine family

The exact word-operator and literal entry-cube conclusions are specialized
to the complement of the original distinguished machine. The transparent
conclusion definitions retain every original operator, input and terminal
entry. Their generic elaboration avoids expanding finite enumerations.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.FiniteWindowScales

noncomputable section
open Classical

variable {q s a : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} {frames : ∀ j, ResetFrame (M j)}
  {hq : 2 ≤ q} {j₀ : Fin s} [Fintype {j : Fin s // j ≠ j₀}]
  (scales : FiniteWindowScales frames hq j₀ a)

/-- Paper: b:finite-window. The actual complete word operator,
including its actual upper remainder, has the original single-offset
moment bound. Its positive capped gap comes from the constructed common
finite block family and is independent of the window and terminal row. -/
theorem exists_uniform_framedWord_moment_bound (ha : 1 ≤ a) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      scales.ActualFramedWordMomentBound j₀ (badSet scales) Subtype.val g := by
  obtain ⟨g, hg, hsg, hg1, hbackward⟩ := scales.exists_uniform_backward_moment_bound ha
  exact ⟨g, hg, hsg, hg1,
    scales.actualFramedWordMomentBound_of_backward j₀ (badSet scales) Subtype.val g hbackward⟩

/-- Paper: b:finite-window. Every actual framed finite entry
cube has the same positive capped original-offset moment bound, uniformly
in the incoming image/carry array, framed coordinates, terminal tracked
pairs and the ordinary or centered choices of all foreign entries. -/
theorem exists_uniform_framedEntry_moment_bound (ha : 1 ≤ a) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      scales.ActualFramedEntryMomentBound j₀ (badSet scales) Subtype.val g := by
  obtain ⟨g, hg, hsg, hg1, hword⟩ := scales.exists_uniform_framedWord_moment_bound ha
  exact ⟨g, hg, hsg, hg1,
    scales.actualFramedEntryMomentBound_of_word j₀ (badSet scales) Subtype.val g hword⟩

end
end GelfondSarnak.Automata.FiniteWindowScales
