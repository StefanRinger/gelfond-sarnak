import GelfondSarnak.Automata.OriginalEntryCells
import GelfondSarnak.Automata.EntryLowReset
import GelfondSarnak.Automata.WindowResetDecay

/-!
# Original image witnesses and the original finite-family reset error

The entry configuration is reachable because every original incoming
image has its actual word history. Its main/foreign reset union is
exactly the sum over the original finite family. The resulting power
bound is fixed before every window length and incoming carry array.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:finite-window. Actual image histories make the
literal incoming entry configuration reachable at every cube vertex. -/
theorem windowEntryConfiguration_reachable {a : ℕ} (selected : Fin s)
    (incoming : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (carry : CarryState a s) :
    ResetFrame.EntryConfiguration.Reachable (frames selected)
      (fun j : {j : Fin s // j ≠ selected} => frames j.val)
      (windowEntryConfiguration frames selected incoming carry) := by
  exact ⟨fun _vertex => history selected, fun j _vertex => history j.val⟩

/-- Paper: b:finite-window. The selected/foreign reset
union has exactly the original finite-family sum, with no extra factor
from the choice of the distinguished index. -/
theorem entryResetError_windowFamily (selected : Fin s) (dimension length : ℕ) :
    (frames selected).entryResetError
      (fun j : {j : Fin s // j ≠ selected} => frames j.val) dimension length =
        (2 : ℝ) ^ dimension *
          ∑ j : Fin s, resetProbability q (frames j).word.length length := by
  unfold ResetFrame.entryResetError
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.erase selected) (fun j => by simp)
    (fun j => resetProbability q (frames j).word.length length)]
  exact Finset.add_sum_erase Finset.univ
    (fun j => resetProbability q (frames j).word.length length) (Finset.mem_univ selected)

/-- Paper: b:finite-window. The actual raw entry
error has one uniform positive square-root power saving at the literal
low-half length, before offsets, entries and carries are chosen. -/
theorem exists_windowEntryReset_sqrt_power_bound (hq : 2 ≤ q)
    (selected : Fin s) (dimension : ℕ) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧ ∀ length : ℕ,
      Real.sqrt ((frames selected).entryResetError
        (fun j : {j : Fin s // j ≠ selected} => frames j.val)
        dimension (length / 2)) ≤
          constant * ((q : ℝ) ^ length) ^ (-saving) := by
  obtain ⟨saving, constant, hsaving, hconstant, hreset⟩ :=
    exists_uniform_halfWindow_reset_bound hq selected
      (fun j => (frames j).word.length)
      (fun j => List.length_pos_iff.mpr (frames j).word_nonempty)
  have hfactor : 0 < (2 : ℝ) ^ dimension * constant := mul_pos (by positivity) hconstant
  refine ⟨saving / 2, Real.sqrt ((2 : ℝ) ^ dimension * constant),
    half_pos hsaving, Real.sqrt_pos.mpr hfactor, ?_⟩
  intro length
  rw [entryResetError_windowFamily]
  have hpower : (2 : ℝ) ^ dimension *
      (∑ j : Fin s, resetProbability q (frames j).word.length (length / 2)) ≤
        ((2 : ℝ) ^ dimension * constant) * ((q : ℝ) ^ length) ^ (-saving) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hreset length) (by positivity : 0 ≤ (2 : ℝ) ^ dimension)
  simpa only [neg_div] using sqrt_power_majorant hfactor.le
    (by exact_mod_cast (pow_pos (by omega : 0 < q) length)) hpower

end

end GelfondSarnak.Automata
