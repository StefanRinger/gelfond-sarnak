import GelfondSarnak.Automata.CenteredBoundaryNormalization
import GelfondSarnak.Automata.ComparisonBoundaryExpansion

/-!
# One selected centered transition among the original window boundaries

All higher and lower words are expanded into ordinary transition
entries. The terminal coefficient depends only on boundary indices,
including whether the selected exit is minimal, and never on an inner
word variable. The selected entry preserves full-image reachability.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- The exact terminal coefficient after every higher boundary is expanded.
It depends only on the selected exit and the final tracked pair. -/
def selectedComparisonFinalRow (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ)
    (selectedExit finalExit : Automaton.ImageState (S := S)) : ℂ :=
  if M.MinimalImage selectedExit.val.1 then
    comparisonOriginalRow output test finalExit / 2
  else F.comparisonBalancedRow hq zero output test finalExit

/-- Paper: b:aut-comparison. The final coefficient is unit
bounded and has no dependence on any inner window word. -/
theorem norm_selectedComparisonFinalRow_le_one (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (selectedExit finalExit : Automaton.ImageState (S := S)) :
    ‖F.selectedComparisonFinalRow hq zero output test selectedExit finalExit‖ ≤ 1 := by
  unfold selectedComparisonFinalRow
  split_ifs
  · have h := norm_comparisonOriginalRow_le_one output test htest finalExit
    rw [norm_div]
    have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [htwo]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  · exact F.norm_comparisonBalancedRow_le_one hq zero output test htest finalExit

/-- Paper: b:aut-centred-insertion. The higher-word boundary
row is the fixed final coefficient evaluated after the actual ordinary
higher transition. The fixed zero suffix remains inside that coefficient. -/
theorem selectedComparisonBoundaryRow_eq_finalRow (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step zero s) = output s)
    (higher : List (Fin q)) (x : Automaton.ImageState (S := S)) :
    F.selectedComparisonBoundaryRow hq zero output test higher x =
      F.selectedComparisonFinalRow hq zero output test x (M.tracked.run higher x) := by
  unfold selectedComparisonBoundaryRow centeredBoundaryOutput selectedComparisonFinalRow
  by_cases hx : M.MinimalImage x.val.1
  · simp only [hx, ↓reduceIte, comparisonOriginalRow, Function.comp_apply, M.run_append,
      M.output_run_replicate zero output hzero]
    have hstate := congrArg Prod.snd (M.tracked_run higher x)
    exact congrArg (fun s => test (output s) / 2) hstate.symm
  · simp only [hx, ↓reduceIte]
    exact F.higherBalancedOutput_padded_eq_comparisonBalancedRow hq zero output test hzero higher x

/-- Paper: b:aut-comparison. A nonzero selected centered
entry preserves the actual full-image history, even though its state
coordinate may be moved by the original carry-kernel orbit. -/
theorem centeredWindowEntry_outgoing_history (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (word : List (Fin q))
    (hin : ∃ history, M.image Finset.univ history = incoming.val.1)
    (hentry : F.centeredWindowEntry hq incoming outgoing word ≠ 0) :
    ∃ history, M.image Finset.univ history = outgoing.val.1 := by
  obtain ⟨history, hhistory⟩ := hin
  have himage : (M.tracked.run word incoming).val.1 = outgoing.val.1 := by
    by_contra hne
    exact hentry (F.centeredWindowEntry_of_image_ne hq incoming outgoing word hne)
  refine ⟨history ++ word, ?_⟩
  rw [M.image_append, hhistory]
  exact (congrArg Prod.fst (M.tracked_run word incoming)).symm.trans himage

/-- The original lower boundaries, selected exit and original higher boundaries. -/
abbrev SelectedBoundaryIndex (State : Type*) (lowerCount higherCount : ℕ) :=
  (Fin lowerCount → Automaton.ImageState (S := State)) ×
    Automaton.ImageState (S := State) × (Fin higherCount → Automaton.ImageState (S := State))

/-- One original entry per window, with only the fixed selected window centered. -/
def selectedBoundaryWeight {lowerCount higherCount : ℕ} (hq : 2 ≤ q)
    (incoming : Automaton.ImageState (S := S))
    (lower : Fin lowerCount → List (Fin q)) (selected : List (Fin q))
    (higher : Fin higherCount → List (Fin q))
    (index : SelectedBoundaryIndex S lowerCount higherCount) : ℂ :=
  M.ordinaryBoundaryWeight incoming lower index.1 *
    F.centeredWindowEntry hq (Automaton.ordinaryBoundaryExit incoming index.1) index.2.1 selected *
      M.ordinaryBoundaryWeight index.2.1 higher index.2.2

/-- The finite coefficient depends only on the two specified boundary indices. -/
def selectedBoundaryCoefficient {lowerCount higherCount : ℕ} (hq : 2 ≤ q)
    (zero : Fin q) (output : S → A) (test : A → ℂ)
    (index : SelectedBoundaryIndex S lowerCount higherCount) : ℂ :=
  F.selectedComparisonFinalRow hq zero output test index.2.1
    (Automaton.ordinaryBoundaryExit index.2.1 index.2.2)

/-- Paper: b:aut-comparison. The number of selected-boundary
summands is the exact fixed state-count power, independent of word values. -/
theorem card_selectedBoundaryIndex (lowerCount higherCount : ℕ) :
    Fintype.card (SelectedBoundaryIndex S lowerCount higherCount) =
      Fintype.card (Automaton.ImageState (S := S)) ^ (lowerCount + 1 + higherCount) := by
  simp only [SelectedBoundaryIndex, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_add, pow_one, mul_assoc]

/-- Paper: b:aut-comparison. The exact selected expansion
has unit-bounded coefficients with no dependence on inner window words. -/
theorem norm_selectedBoundaryCoefficient_le_one {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A) (test : A → ℂ)
    (htest : ∀ a, ‖test a‖ ≤ 1) (index : SelectedBoundaryIndex S lowerCount higherCount) :
    ‖F.selectedBoundaryCoefficient hq zero output test index‖ ≤ 1 :=
  F.norm_selectedComparisonFinalRow_le_one hq zero output test htest _ _

/-- Paper: b:aut-comparison. The complete selected coefficient
mass has the source fixed power bound before every scale and word choice. -/
theorem sum_norm_selectedBoundaryCoefficient_le {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A) (test : A → ℂ)
    (htest : ∀ a, ‖test a‖ ≤ 1) :
    (∑ index : SelectedBoundaryIndex S lowerCount higherCount,
      ‖F.selectedBoundaryCoefficient hq zero output test index‖) ≤
      (Fintype.card (Automaton.ImageState (S := S)) : ℝ) ^ (lowerCount + 1 + higherCount) := by
  calc
    _ ≤ ∑ _index : SelectedBoundaryIndex S lowerCount higherCount, (1 : ℝ) :=
      Finset.sum_le_sum fun index _ =>
        F.norm_selectedBoundaryCoefficient_le_one hq zero output test htest index
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        card_selectedBoundaryIndex, Nat.cast_pow]

/-- Paper: b:aut-comparison. The actual padded balanced output
has an exact finite expansion on precisely the original lower windows,
one fixed selected centered window, and the original higher windows.
All higher and lower entries are ordinary. Every coefficient depends
only on boundary indices and has the fixed bound proved above. -/
theorem comparisonBalancedRow_eq_selected_expansion {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step zero s) = output s)
    (incoming : Automaton.ImageState (S := S))
    (lower : Fin lowerCount → List (Fin q)) (selected : List (Fin q))
    (higher : Fin higherCount → List (Fin q)) :
    F.comparisonBalancedRow hq zero output test
        (M.tracked.run ((List.ofFn lower).flatten ++
          (selected ++ (List.ofFn higher).flatten)) incoming) =
      ∑ index : SelectedBoundaryIndex S lowerCount higherCount,
        F.selectedBoundaryWeight hq incoming lower selected higher index *
          F.selectedBoundaryCoefficient hq zero output test index := by
  let upperWord := (List.ofFn higher).flatten
  calc
    _ = ∑ lowerStates : Fin lowerCount → Automaton.ImageState (S := S),
        M.ordinaryBoundaryWeight incoming lower lowerStates *
          F.comparisonBalancedRow hq zero output test
            (M.tracked.run (selected ++ upperWord)
              (Automaton.ordinaryBoundaryExit incoming lowerStates)) := by
      rw [M.tracked.run_append]
      exact (M.sum_ordinaryBoundaryWeight_mul incoming lower
        (fun x => F.comparisonBalancedRow hq zero output test
          (M.tracked.run (selected ++ upperWord) x))).symm
    _ = ∑ lowerStates : Fin lowerCount → Automaton.ImageState (S := S),
        ∑ selectedExit : Automaton.ImageState (S := S),
        ∑ higherStates : Fin higherCount → Automaton.ImageState (S := S),
          M.ordinaryBoundaryWeight incoming lower lowerStates *
            F.centeredWindowEntry hq (Automaton.ordinaryBoundaryExit incoming lowerStates)
              selectedExit selected * M.ordinaryBoundaryWeight selectedExit higher higherStates *
                F.selectedComparisonFinalRow hq zero output test selectedExit
                  (Automaton.ordinaryBoundaryExit selectedExit higherStates) := by
      apply Finset.sum_congr rfl
      intro lowerStates _
      rw [F.comparisonBalancedRow_at_selected_boundary hq zero output test hzero,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro selectedExit _
      rw [F.selectedComparisonBoundaryRow_eq_finalRow hq zero output test hzero,
        ← M.sum_ordinaryBoundaryWeight_mul selectedExit higher
          (F.selectedComparisonFinalRow hq zero output test selectedExit)]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro higherStates _
      ring
    _ = _ := by
      simp only [SelectedBoundaryIndex, Fintype.sum_prod_type,
        selectedBoundaryWeight, selectedBoundaryCoefficient]

end
end GelfondSarnak.Automata.ResetFrame
