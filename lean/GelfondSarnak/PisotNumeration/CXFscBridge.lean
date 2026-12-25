import GelfondSarnak.PisotNumeration.CXFscMain
import GelfondSarnak.PisotNumeration.CXStmtSystems

/-!
# Coding conventions of `c:full-automata` and the bridge to `CXStmtSystems.lean`

Paper, proof of Theorem `c:full-automata`: "Otherwise Lemma `c:full-shift-coding` combines the
cylinder's adjacent outputs into one machine on the complete word of `v = P(n)+b`. Storing finite
state transformations reverses readings; the entry state selects a finite output table." and
"In low-to-high order write `a(v) = Σ_q o T_+(v) e_q e_q^t T_−(v) e_in`, [...] where `T_−` reads
from first entry to just below zero, `T_+` from zero to the top".

* `cxfsc_word_split_low`: the low-to-high reading of the complete word is the positive reading
  after the radix after the negative reading (the factorization through `T_−` and `T_+`);
* `cxfsc_entryStates_finite`: the entry states form a finite set (finite output tables);
* `cxfsc_word_eq_zero_iff`, `cxfsc_isFull_prescribe`: a value prescribed at `v = 0` keeps a
  full-preperiod reading (the complete word of `0` is the radix alone);
* bridge to `CXStmtSystems.lean`: `cxfscWord = cxstmtFullWord`,
  `cxfscRead = cxstmtRead`, `cxstmtPreSeq = cxfscFullSeq` (`cxfsc_preSeq_eq`), the equivalence of
  `CXStmtIsPre`-data with `CXFscIsFull` (`cxfsc_isFull_of_isPre`, `cxfsc_isPre_of_isFull`), and
  the cylinder form of `c:full-shift-coding` for `CXStmtIsPre` (`cxfsc_isPre_cylinder`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ}

/-- Paper, proof of c:full-automata: in low-to-high order the reading of the complete word is
`T_+` (from zero to the top) after the radix after `T_−` (from the first entry to just below
zero). -/
theorem cxfsc_word_split_low {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S) (v : ℕ) :
    cxfscRead δ s₀ .lowFirst (cxfscWord β v) =
      ((creadWord β (v : ℝ)).map (fun d => some (digitLetter ⌊β⌋₊ d))).foldr δ
        (δ none (((List.range (ccharEntryIndex β (v : ℝ))).map
          fun i => some (digitLetter ⌊β⌋₊ (ccharNegDigit β (v : ℝ) i))).foldr δ s₀)) := by
  simp only [cxfscRead, cxfscWord, List.foldr_append, List.foldr_cons]

/-- The digit machine of a machine on the full alphabet (the radix step removed). -/
noncomputable def cxfscDigitMachine {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S) :
    GelfondSarnak.Automata.Automaton (⌊β⌋₊ + 1) S :=
  ⟨s₀, fun d s => δ (some d) s⟩

theorem cxfsc_digitMachine_foldl {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S)
    (l : List (Fin (⌊β⌋₊ + 1))) (s : S) :
    (l.map some).foldl (fun s e => δ e s) s = (cxfscDigitMachine δ s₀).run l s := by
  induction l generalizing s with
  | nil => rfl
  | cons d l ih => exact ih _

theorem cxfsc_digitMachine_foldr {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S)
    (l : List (Fin (⌊β⌋₊ + 1))) (s : S) :
    (l.map some).foldr δ s = (cxfscDigitMachine δ s₀).run l.reverse s := by
  induction l generalizing s with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.reverse_cons,
      GelfondSarnak.Automata.Automaton.run_append]
    rfl

/-- Paper, proof of c:full-automata ("Split the negative and nonnegative letters into
machines"): both readings of the complete word through the digit machine `M` on the positive
letters `toLetters β (creadWord β v)` and the negative letters
`toLetters β (e_{−1}, …, e_{−j(v)})`, joined by the radix step. -/
theorem cxfsc_word_split_machine {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S) (v : ℕ) :
    cxfscRead δ s₀ .highFirst (cxfscWord β v) =
        (cxfscDigitMachine δ s₀).run
          (toLetters β ((List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ))))
          (δ none ((cxfscDigitMachine δ s₀).run (toLetters β (creadWord β (v : ℝ))) s₀)) ∧
      cxfscRead δ s₀ .lowFirst (cxfscWord β v) =
        (cxfscDigitMachine δ s₀).run (toLetters β (creadWord β (v : ℝ))).reverse
          (δ none ((cxfscDigitMachine δ s₀).run (toLetters β ((List.range
            (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ)))).reverse s₀)) := by
  have e1 : (creadWord β (v : ℝ)).map (fun d => some (digitLetter ⌊β⌋₊ d)) =
      (toLetters β (creadWord β (v : ℝ))).map some := by
    unfold toLetters; rw [List.map_map]; rfl
  have e2 : ((List.range (ccharEntryIndex β (v : ℝ))).map
      fun i => some (digitLetter ⌊β⌋₊ (ccharNegDigit β (v : ℝ) i))) =
      (toLetters β ((List.range (ccharEntryIndex β (v : ℝ))).map
        (ccharNegDigit β (v : ℝ)))).map some := by
    unfold toLetters; rw [List.map_map, List.map_map]; rfl
  constructor
  · rw [cxfsc_word_split, e1, e2, cxfsc_digitMachine_foldl δ s₀, cxfsc_digitMachine_foldl δ s₀]
  · rw [cxfsc_word_split_low, e1, e2, cxfsc_digitMachine_foldr δ s₀,
      cxfsc_digitMachine_foldr δ s₀]

/-- Paper: c:preperiod-entry, c:full-automata ("the entry state selects a finite output
table"): the entry states `C(v)` form a finite set. -/
theorem cxfsc_entryStates_finite [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    (Set.range fun v : ℕ => ccharEntryState β (v : ℝ)).Finite :=
  (cxfsc_ESet_finite hP hd).subset (by rintro _ ⟨v, rfl⟩; exact cxfsc_entry_mem hP hd v)

/-! ### A prescribed value at zero -/

/-- The complete word of `v` is the radix alone exactly for `v = 0`. -/
theorem cxfsc_word_eq_zero_iff (hβ : 1 < β) (v : ℕ) : cxfscWord β v = [none] ↔ v = 0 := by
  have hnil := creadWord_eq_nil_iff hβ one_pos le_rfl v
  simp only [div_one] at hnil
  constructor
  · intro h
    apply hnil.mp
    have hl := congrArg List.length h
    simp only [cxfscWord, List.length_append, List.length_map, List.length_cons,
      List.length_range, List.length_nil] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl
    have h0 : ccharEntryIndex β ((0 : ℕ) : ℝ) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      refine ⟨1, one_pos, ?_⟩
      have h : ccharRemNeg β ((0 : ℕ) : ℝ) 0 = 0 := by
        have := cqRem_neg_eq hβ (le_refl (0 : ℝ)) 0
        rw [Nat.cast_zero] at this ⊢
        rw [← this]
        have hm := cqRem_mem hβ (le_refl (0 : ℝ)) (-((0 : ℕ) : ℤ))
        have ht : topPlace β 0 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp))
        rw [cqRem_high (by simp [ht])]
        simp
      rw [h]
      simp [betaMap]
    simp only [cxfscWord, h0, List.range_zero, List.map_nil, hnil.mpr rfl]
    rfl

/-- The detector of the word `[radix]`: `some false` (nothing read), `some true` (exactly the
radix read), `none` (anything else). -/
def cxfscZeroDet (e : CXFscLetter β) : Option Bool → Option Bool
  | some false => if e = none then some true else none
  | _ => none

theorem cxfsc_zeroDet_iff (w : List (CXFscLetter β)) :
    w.foldl (fun s e => cxfscZeroDet e s) (some false) = some true ↔ w = [none] := by
  have hnone : ∀ w : List (CXFscLetter β), w.foldl (fun s e => cxfscZeroDet e s) none = none := by
    intro w
    induction w with
    | nil => rfl
    | cons e w ih => exact ih
  rcases w with _ | ⟨e, w⟩
  · simp
  · rw [List.foldl_cons]
    by_cases he : e = none
    · subst he
      have h1 : cxfscZeroDet (none : CXFscLetter β) (some false) = some true := rfl
      rw [h1]
      rcases w with _ | ⟨e', w'⟩
      · simp
      · rw [List.foldl_cons, show cxfscZeroDet e' (some true) = none from rfl, hnone]
        simp
    · have h1 : cxfscZeroDet e (some false) = none := by simp [cxfscZeroDet, he]
      rw [h1, hnone]
      simp [he]

/-- A value prescribed at `v = 0` keeps a full-preperiod reading. -/
theorem cxfsc_isFull_prescribe (hβ : 1 < β) {dir₀ : CReadDir} {X : Type} {a : ℕ → X}
    (ha : CXFscIsFull β dir₀ a) (x₀ : X) (dir : CReadDir) :
    CXFscIsFull β dir (fun v => if v = 0 then x₀ else a v) := by
  obtain ⟨Q, _, δ, q₀, o, h⟩ := cxfsc_isFull_high ha
  refine cxfsc_isFull_of_high dir _ (fun e (t : Q × Option Bool) => (δ e t.1, cxfscZeroDet e t.2))
    (q₀, some false) (fun t c => if t.2 = some true then x₀ else o t.1 c) fun v => ?_
  have hfold : ∀ (w : List (CXFscLetter β)) (t : Q × Option Bool),
      w.foldl (fun (t : Q × Option Bool) e => (δ e t.1, cxfscZeroDet e t.2)) t =
        (w.foldl (fun s e => δ e s) t.1, w.foldl (fun s e => cxfscZeroDet e s) t.2) := by
    intro w
    induction w with
    | nil => intro t; rfl
    | cons e w ih => intro t; exact ih _
  change _ = (fun t c => if t.2 = some true then x₀ else o t.1 c)
    ((cxfscWord β v).foldl _ (q₀, some false)) _
  rw [hfold]
  simp only [cxfsc_zeroDet_iff, cxfsc_word_eq_zero_iff hβ]
  split_ifs
  · rfl
  · rw [h v]; rfl

/-! ### Bridge to the systems of `CXStmtSystems.lean` -/

theorem cxfsc_word_eq_stmt (v : ℕ) : cxfscWord β v = cxstmtFullWord β v := rfl

theorem cxfsc_read_eq_stmt {α S : Type} (δ : α → S → S) (s₀ : S) (dir : CReadDir)
    (l : List α) : cxfscRead δ s₀ dir l = cxstmtRead δ s₀ dir l := by
  cases dir <;> rfl

/-- `cxstmtPreSeq` is the full-preperiod reading `cxfscFullSeq`. -/
theorem cxfsc_preSeq_eq {S : Type} (δ : CXFscLetter β → S → S) (s₀ : S) (dir : CReadDir)
    (o : S → ℝ → ℂ) : cxstmtPreSeq β δ s₀ dir o = cxfscFullSeq β δ s₀ dir o := by
  funext v
  unfold cxstmtPreSeq cxfscFullSeq
  rw [cxfsc_read_eq_stmt]
  rfl

/-- The data of `CXStmtIsPre` give a full-preperiod reading in every direction. -/
theorem cxfsc_isFull_of_isPre {a : ℕ → ℂ} (ha : CXStmtIsPre a) :
    ∃ β : ℝ, IsPisot β ∧ (∀ m : ℤ, β ≠ m) ∧ ∀ dir : CReadDir, CXFscIsFull β dir a := by
  obtain ⟨β, hP, hint, S, i1, i2, δ, s₀, dir₀, o, z, rfl⟩ := ha
  refine ⟨β, hP, hint, fun dir => ?_⟩
  have h0 : CXFscIsFull β dir₀ (cxstmtPreSeq β δ s₀ dir₀ o) :=
    ⟨S, i1, i2, δ, s₀, o, cxfsc_preSeq_eq δ s₀ dir₀ o⟩
  have := cxfsc_isFull_prescribe hP.2.1 h0 (z.getD (cxstmtPreSeq β δ s₀ dir₀ o 0)) dir
  exact this

/-- A complex-valued full-preperiod reading is a sequence of `CXStmtIsPre`. -/
theorem cxfsc_isPre_of_isFull {β : ℝ} (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m)
    {dir : CReadDir} {a : ℕ → ℂ} (ha : CXFscIsFull β dir a) : CXStmtIsPre a := by
  obtain ⟨S, i1, i2, δ, s₀, o, rfl⟩ := ha
  exact ⟨β, hP, hint, S, i1, i2, δ, s₀, dir, o, none, by
    rw [cxstmtPrescribe_none, cxfsc_preSeq_eq]⟩

/-- Paper: c:full-shift-coding and the first step of the proof of c:full-automata, for the
finite-preperiod readings of master:C (ii) (`CXStmtIsPre`, with a prescribed value at zero): for
every width `h` and readout `Φ`, the cylinder sequence `v ↦ Φ(a(v), …, a(v + h − 1))` is again a
finite-preperiod reading with the entry state as a terminal symbol. -/
theorem cxfsc_isPre_cylinder {a : ℕ → ℂ} (ha : CXStmtIsPre a) (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) :
    CXStmtIsPre (fun v => Φ fun i => a (v + i)) := by
  obtain ⟨β, hP, hint, hfull⟩ := cxfsc_isFull_of_isPre ha
  exact cxfsc_isPre_of_isFull hP hint
    (cxfsc_full_cylinder hP hint (hfull .highFirst) h Φ .highFirst)

end GelfondSarnak.PisotNumeration
