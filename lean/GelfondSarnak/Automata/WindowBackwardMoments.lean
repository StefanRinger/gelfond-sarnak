import GelfondSarnak.Automata.WindowScaleParameters
import GelfondSarnak.Automata.WindowOffsetDecay

/-!
# Actual backward moments under a finite reindexing

The exact operator statement is elaborated at an abstract foreign index
type before specializing to the complement of a distinguished machine.
This keeps finite enumeration dictionaries abstract. The proposition is
the literal original operator norm bound, not an additional input.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame.WindowScaleParameters

noncomputable section
open Classical

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} {F : ResetFrame M}
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} {Ff : (o : O) → ResetFrame (Mf o)}
  {hq : 2 ≤ q} {a : ℕ} (scales : F.WindowScaleParameters Ff hq a)

/-- The exact original backward square-root moment conclusion after
reindexing the actual foreign machines in the original finite family. -/
def ActualBackwardMomentBound {s : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ scales.blockLength)))
    (index : O → Fin s) (g : ℝ) : Prop :=
  ∀ (Q m : ℕ) (D : Fin s → Fin Q)
    (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a),
    (∀ state, ‖row state‖ ≤ 1) → ∀ state,
      Real.sqrt ‖backwardRowIterate (scales.geometry.actualBlockUnitary Ff hq scales.blockLength)
        (fun offset state => F.framedConfigurationStep Ff hq scales.blockLength state offset)
        (List.ofFn (fun h o => radixPrefix
          (pow_pos (by omega : 0 < q) scales.blockLength) m (D (index o)) h)) row state‖ ≤
        automataOffsetMomentMajorant (m := m)
          (pow_pos (by omega : 0 < q) scales.blockLength) j₀ bad D g

/-- Paper: b:finite-window. The actual backward iteration has the
original single-offset moment bound whenever the finite indexing of the
original bad sets is exact. Only this finite identification is a premise;
the positive capped operator gap itself is constructed from the scales. -/
theorem exists_actualBackwardMomentBound (ha : 1 ≤ a) {s : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ scales.blockLength))) (index : O → Fin s)
    (hcard : Fintype.card O + 1 = s)
    (hgood : ∀ D : Fin s → Fin (q ^ scales.blockLength),
      (∀ o, D (index o) ∉ scales.badSet o) ↔ automataGoodBlock j₀ bad D) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      scales.ActualBackwardMomentBound j₀ bad index g := by
  obtain ⟨g, hg, hsg, hg1, hdecay⟩ := scales.uniform_backward_decay ha
  refine ⟨g, hg, ?_, hg1, ?_⟩
  · simpa only [hcard] using hsg
  · intro Q m D row hrow state
    let hR : 0 < q ^ scales.blockLength := pow_pos (by omega) scales.blockLength
    let blocks : Fin m → Fin s → Fin (q ^ scales.blockLength) :=
      fun h j => radixPrefix hR m (D j) h
    have hnorm := hdecay (List.ofFn (fun h o => blocks h (index o))) row hrow state
    have hcount : backwardGoodBlockCount
        (fun offset => ∀ o, offset o ∉ scales.badSet o)
        (List.ofFn (fun h o => blocks h (index o))) =
        backwardGoodBlockCount (automataGoodBlock j₀ bad) (List.ofFn blocks) := by
      unfold backwardGoodBlockCount
      rw [length_filter_ofFn_eq_sum, length_filter_ofFn_eq_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [hgood (blocks h)]
    rw [hcount] at hnorm
    have hroot := Real.sqrt_le_sqrt hnorm
    rw [← Real.exp_half] at hroot
    exact hroot.trans (exp_automataGoodBlockCount_half_le_majorant hR j₀ bad D g hg.le)

end
end GelfondSarnak.Automata.ResetFrame.WindowScaleParameters
