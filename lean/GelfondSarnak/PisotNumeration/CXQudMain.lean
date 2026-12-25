import GelfondSarnak.PisotNumeration.CXQudTrans
import GelfondSarnak.PisotNumeration.CXQudStmt

/-!
# Complete finite quadratic-unit expansions reduce to case 1

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, paragraph "Quadratic units":
"The entry state is zero by Lemma `c:quadratic-finiteness`. This fixed automaton on genuine
nonnegative digits gives the full-word output, including sign labels. Theorem
`c:finite-state-orbit` applies, including its stronger qualitative assertion for ordinary
aperiodic weights; its prime theorem applies when ordinary progression means exist."

* `cxqud_reduce`: for every quadratic unit `q` and every automaton `A` on the full-word alphabet
  (either direction, optional value at zero) there is a finite automaton `A'` on genuine digits,
  with output `o'` and prescribed value `z'` at zero, such that
  `cxqudSeq q A o dir z = creadSeq q.β 1 A' o' .highFirst z'` (case 1 with `c = 1`). For negative
  norm `A'` is the parity-guessing product of the folded transducer `ccost:fold-transition` with
  both accumulators (`cxqud_reduce_neg`); for positive norm the transducer is the delay of
  `c:quadratic-reflection` (`cxqud_reduce_pos`).
* `quadUnitOrbit_of_case1`, `quadUnitOrbitQual_of_case1`, `quadUnitPrimes_of_case1`: the three
  case-1 propositions imply the corresponding statements for complete finite
  quadratic-unit expansions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Automata GelfondSarnak.Pisot

namespace CQuadData

variable (q : CQuadData)

section Reduce

variable {S' : Type} (A' : Automaton (⌊q.β⌋₊ + 1) S') (o' : S' → ℂ)

/-- The case-1 sequence with `c = 1`, high first, at a positive input. -/
theorem cxqud_creadSeq_pos (z' : Option ℂ) {v : ℕ} (hv : v ≠ 0) :
    creadSeq q.β 1 A' o' .highFirst z' v =
      o' (A'.run (toLetters q.β (creadWord q.β v)) A'.initial) := by
  have hne : toLetters q.β (creadWord q.β ((v : ℝ) / 1)) ≠ [] := by
    intro h
    exact hv ((creadWord_eq_nil_iff q.one_lt one_pos le_rfl v).1 (List.map_eq_nil_iff.1 h))
  unfold creadSeq creadOutput
  rw [ite_eq_right hne, div_one]
  rfl

/-- The case-1 sequence with `c = 1` and the prescribed value `s` at zero. -/
theorem cxqud_creadSeq_zero (s : ℂ) : creadSeq q.β 1 A' o' .highFirst (some s) 0 = s := by
  have h0 := (creadWord_eq_nil_iff q.one_lt one_pos le_rfl 0).2 rfl
  unfold creadSeq creadOutput
  rw [h0]
  rfl

end Reduce

variable {S : Type} (A : Automaton (2 * (⌊q.β⌋₊ + 1) + 1) S)
  (o : S → ℂ) (dir : CReadDir) (z : Option ℂ)

/-- Paper: c:full-automata ("Quadratic units", negative norm). The complete-word output is a
case-1 sequence (`c = 1`, high first) of the automaton that runs the folded transducer
(ccost:fold-transition) on the input padded to even length, stores the positive and the reversed
negative transformation, and inserts the radix transition. -/
theorem cxqud_reduce_neg (hσ : q.σ = -1) :
    cxqudSeq q A o dir z =
      creadSeq q.β 1 (cxqudPar (cxqudB A dir (cxqudFoldM ⌊q.β⌋₊) (cxqudFoldEm ⌊q.β⌋₊)))
        (cxqudParOut (cxqudBOut A dir o)) .highFirst (some (cxqudSeq q A o dir z 0)) := by
  funext v
  by_cases hv : v = 0
  · subst hv; rw [cxqud_creadSeq_zero]
  rw [cxqud_creadSeq_pos _ _ _ _ hv, cxqudPar_spec, (q.cxqud_pad_word v).2]
  have hem := q.cxqud_fold_emit hσ v
  rw [(q.cxqud_pad_word v).2] at hem
  rw [cxqudB_spec A dir _ _ o _ _ (creadWord_noLeadZero q.one_lt (Nat.cast_nonneg v))
    (q.cxqud_negWord_noLeadZero v) hem]
  unfold cxqudSeq cxqudWord
  rw [ite_eq_right hv]

/-- Paper: c:full-automata ("Quadratic units", positive norm). By `c:quadratic-reflection` the
complete-word output is a case-1 sequence (`c = 1`, high first) of the automaton that delays the
input by one digit, stores the positive and the reversed negative transformation, and inserts the
radix transition. -/
theorem cxqud_reduce_pos (hσ : q.σ = 1) :
    cxqudSeq q A o dir z =
      creadSeq q.β 1 (cxqudB A dir (cxqudDelayM ⌊q.β⌋₊) (cxqudDelayEm ⌊q.β⌋₊))
        (cxqudBOut A dir o) .highFirst (some (cxqudSeq q A o dir z 0)) := by
  funext v
  by_cases hv : v = 0
  · subst hv; rw [cxqud_creadSeq_zero]
  rw [cxqud_creadSeq_pos _ _ _ _ hv]
  have h := cxqudB_spec A dir (cxqudDelayM ⌊q.β⌋₊) (cxqudDelayEm ⌊q.β⌋₊) o 0 _
    (creadWord_noLeadZero q.one_lt (Nat.cast_nonneg v)) (q.cxqud_negWord_noLeadZero v)
    (q.cxqud_delay_emit hσ v)
  refine Eq.trans ?_ h.symm
  unfold cxqudSeq cxqudWord
  rw [ite_eq_right hv]

/-- Paper: c:full-automata ("Quadratic units"). Every finite-state output on complete finite
quadratic-unit expansions, read in either direction with an optional value at zero, is a case-1
sequence of Theorem `c:finite-state-orbit`: the output of a fixed automaton on the genuine greedy
digits of `v/1`, read high first, with a prescribed value at zero. -/
theorem cxqud_reduce [Fintype S] [DecidableEq S] :
    ∃ (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (A' : Automaton (⌊q.β⌋₊ + 1) S')
      (o' : S' → ℂ) (z' : Option ℂ), cxqudSeq q A o dir z = creadSeq q.β 1 A' o' .highFirst z' := by
  rcases q.hσ with h | h
  · exact ⟨_, inferInstance, Classical.decEq _, _, _, _, q.cxqud_reduce_pos A o dir z h⟩
  · exact ⟨_, inferInstance, Classical.decEq _, _, _, _, q.cxqud_reduce_neg A o dir z h⟩

end CQuadData

theorem cxqud_one_coe (q : CQuadData) : ((1 : Fld q.β) : ℝ) = 1 := rfl

theorem cxqud_one_pos (q : CQuadData) : 0 < ((1 : Fld q.β) : ℝ) := by
  rw [cxqud_one_coe]; exact one_pos

theorem cxqud_nonint (q : CQuadData) : ∀ m : ℤ, q.β ≠ m := fun m hm => q.nonint m hm.symm

/-- Paper: master:C (ii) for complete finite quadratic-unit expansions, from case 1 of
Theorem `c:finite-state-orbit` (`c:full-automata`, "Quadratic units"). -/
theorem quadUnitOrbit_of_case1 (H : FiniteStateOrbitCase1) : QuadUnitOrbit := by
  intro q S _ _ A o dir z
  obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce A o dir z
  rw [hseq]
  exact H q.β q.isPisot (cxqud_nonint q) 1 (cxqud_one_pos q) S' A' o' .highFirst z'

/-- Paper: master:C (ii), qualitative clause, for complete finite quadratic-unit expansions,
from case 1 of Theorem `c:finite-state-orbit` ("including its stronger qualitative assertion for
ordinary aperiodic weights"). -/
theorem quadUnitOrbitQual_of_case1 (H : FiniteStateOrbitQualCase1) : QuadUnitOrbitQual := by
  intro q S _ _ A o dir z
  obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce A o dir z
  rw [hseq]
  exact H q.β q.isPisot (cxqud_nonint q) 1 (cxqud_one_pos q) S' A' o' .highFirst z'

/-- Paper: master:C (iii) for complete finite quadratic-unit expansions, from case 1 of
Theorem `c:finite-state-primes` ("its prime theorem applies when ordinary progression means
exist"). -/
theorem quadUnitPrimes_of_case1 (H : FiniteStatePrimesCase1) : QuadUnitPrimes := by
  obtain ⟨Hc, Ht, Hm⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · intro q S _ _ A o dir z
    obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce A o dir z
    rw [hseq]
    exact Hc q.β q.isPisot (cxqud_nonint q) 1 (cxqud_one_pos q) S' A' o' .highFirst z'
  · intro q S _ _ A o dir z
    obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce A o dir z
    rw [hseq]
    exact Ht q.β q.isPisot (cxqud_nonint q) 1 (cxqud_one_pos q) S' A' o' .highFirst z'
  · intro q S _ _ A o dir z
    obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce A o dir z
    rw [hseq]
    exact Hm q.β q.isPisot (cxqud_nonint q) 1 (cxqud_one_pos q) S' A' o' .highFirst z'

end GelfondSarnak.PisotNumeration
