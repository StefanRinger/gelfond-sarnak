import GelfondSarnak.PisotNumeration.CXFscCompleteN
import GelfondSarnak.PisotNumeration.CXFscLength

/-!
# Lemma `c:full-shift-coding` (finite-state closure under fixed input shifts)

Paper, Appendix `pisot.tex`, Lemma `c:full-shift-coding`: "For every Pisot base,
`M(v) = log_β v + O(1)`, `j(v) = ν^{−1} log_β v + O(1)` (`v → ∞`) [...]. A fixed finite tuple of
automaton outputs on the complete preperiodic words of `v + j`, for fixed nonnegative integers
`j`, is a finite-state output on the complete word of `v`, allowing the sign of the index and the
finite entry state as labels. Reading in either direction is allowed."

* `cxfsc_shift_high`: one shift `j` and one high-first reading: the determinized guessing
  machine (`cxfscRel`, subset states `Set CXFscQ`, initial padding by `D` high zeros, terminal
  continuation by `D'` periodic digits) outputs the reading of the complete word of `v + j` and
  `C(v + j)` from the complete word of `v` and `C(v)`. Soundness: `cxfsc_sound_run`,
  `cxfsc_sound_out`; completeness: `cxfsc_complete_run`, `cxfsc_complete_accept`; the paddings
  `D`, `D'` come from the length estimates (`cxfsc_top_shift`, `cxfsc_entry_shift`). No list of
  exceptional small inputs is needed: `D'` bounds `j(v + j) − j(v)` for all `v`.
* `cxfsc_shiftCoding_holds : CXFscShiftCodingStatement` (finite tuples, either direction).
* `cxfsc_full_cylinder`: the cylinder form used in `c:full-automata` ("the cylinder's adjacent
  outputs [combine] into one machine on the complete word of `v = P(n)+b`").
* `cxfsc_length_holds : CXFscLengthStatement` (in `CXFscLength.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-! ### Representations -/

theorem cxfsc_isFull_of (dir : CReadDir) {X Q : Type} [Finite Q] (a : ℕ → X)
    (δ : CXFscLetter β → Q → Q) (q₀ : Q) (o : Q → ℝ → X)
    (h : ∀ v, a v = o (cxfscRead δ q₀ dir (cxfscWord β v)) (ccharEntryState β (v : ℝ))) :
    CXFscIsFull β dir a :=
  ⟨Q, Fintype.ofFinite Q, Classical.decEq Q, δ, q₀, o, funext h⟩

/-- A high-first representation gives a representation in any direction. -/
theorem cxfsc_isFull_of_high (dir : CReadDir) {X Q : Type} [Finite Q] (a : ℕ → X)
    (δ : CXFscLetter β → Q → Q) (q₀ : Q) (o : Q → ℝ → X)
    (h : ∀ v, a v = o (cxfscRead δ q₀ .highFirst (cxfscWord β v)) (ccharEntryState β (v : ℝ))) :
    CXFscIsFull β dir a := by
  obtain ⟨δ', T₀, hT⟩ := cxfsc_high_toDir δ q₀ dir
  refine cxfsc_isFull_of dir a δ' T₀ (fun T c => o (T q₀) c) fun v => ?_
  rw [h v, hT]
  rfl

/-- Every representation gives a high-first one. -/
theorem cxfsc_isFull_high {dir : CReadDir} {X : Type} {a : ℕ → X} (h : CXFscIsFull β dir a) :
    ∃ (Q : Type) (_ : Finite Q) (δ : CXFscLetter β → Q → Q) (q₀ : Q) (o : Q → ℝ → X),
      ∀ v, a v = o (cxfscRead δ q₀ .highFirst (cxfscWord β v)) (ccharEntryState β (v : ℝ)) := by
  obtain ⟨S, _, _, δ, s₀, o, rfl⟩ := h
  obtain ⟨δ', hδ'⟩ := cxfsc_read_toHigh δ s₀ dir
  exact ⟨S → S, inferInstance, δ', id, fun T c => o (T s₀) c, fun v => by
    unfold cxfscFullSeq; rw [hδ']; rfl⟩

/-- Outputs may be post-composed. -/
theorem cxfsc_isFull_comp {dir : CReadDir} {X Y : Type} {a : ℕ → X} (h : CXFscIsFull β dir a)
    (F : X → Y) : CXFscIsFull β dir (F ∘ a) := by
  obtain ⟨S, i1, i2, δ, s₀, o, rfl⟩ := h
  exact ⟨S, i1, i2, δ, s₀, fun s c => F (o s c), rfl⟩

/-! ### One shift -/

/-- Paper: c:full-shift-coding, one shift `j` and one high-first reading `(δ, s₀)`: a finite
high-first machine on the complete word of `v` with terminal symbol `C(v)` computes the reading of
the complete word of `v + j` and the entry state `C(v + j)`. -/
theorem cxfsc_shift_high (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m) (j : ℕ) {S : Type} [Finite S]
    (δ : CXFscLetter β → S → S) (s₀ : S) :
    ∃ (Q : Type) (_ : Finite Q) (δ' : CXFscLetter β → Q → Q) (q₀ : Q) (g : Q → ℝ → S × ℝ),
      ∀ v : ℕ, g (cxfscRead δ' q₀ .highFirst (cxfscWord β v)) (ccharEntryState β (v : ℝ)) =
        (cxfscRead δ s₀ .highFirst (cxfscWord β (v + j)), ccharEntryState β ((v + j : ℕ) : ℝ)) := by
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ : 1 < β := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP fun n h => hint n h.symm
  obtain ⟨D, -, hD⟩ := cxfsc_top_shift hβ j
  obtain ⟨D', hD'⟩ := cxfsc_entry_shift hP hd j
  have := cxfsc_Q_finite hP hd (cxfscBnd β j) S
  set R := cxfscRel (cxfscBnd β j) j δ s₀
  refine ⟨Set (CXFscQ β (cxfscBnd β j) S), inferInstance, cxfscStep R,
    cxfscRunSet R (List.replicate D (some 0)) (cxfscInit β (cxfscBnd β j) S),
    cxfscFinal j D' δ s₀, fun v => ?_⟩
  set L := topPlace β (v : ℝ) + D
  set N := ccharEntryIndex β (v : ℝ) + D'
  have hin : cxfscRunSet R (cxfscCont β D' (ccharEntryState β (v : ℝ)))
      (cxfscRead (cxfscStep R) (cxfscRunSet R (List.replicate D (some 0))
        (cxfscInit β (cxfscBnd β j) S)) .highFirst (cxfscWord β v)) =
      cxfscRunSet R (cxfscLett β (cxfscDigs β (v : ℝ) L L) ++
        none :: cxfscLett β (cxfscDigs β (v : ℝ) 0 N)) (cxfscInit β (cxfscBnd β j) S) := by
    rw [← cxfsc_input_eq hβ D D' v, cxfsc_runSet_append, cxfsc_runSet_append]
    rfl
  apply cxfsc_final_eq
  · rw [hin]
    obtain ⟨q, hq, hTN⟩ := cxfsc_complete_run j δ s₀ hP hd v L N (hD v) (by omega)
    exact ⟨q, hq, cxfsc_complete_accept j hP v N D' rfl (hD' v) hTN⟩
  · rw [hin]
    intro q hq hacc
    exact cxfsc_sound_out j δ s₀ hβ v L N D' (by omega) rfl
      (cxfsc_sound_run j δ s₀ hβ v L N q hq) hacc

/-- One shift of one full-preperiod reading (any direction) is a high-first full-preperiod
reading. -/
theorem cxfsc_shift_isFull (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m) {X : Type} {a : ℕ → X}
    {dir₀ : CReadDir} (ha : CXFscIsFull β dir₀ a) (j : ℕ) :
    ∃ (Q : Type) (_ : Finite Q) (δ : CXFscLetter β → Q → Q) (q₀ : Q) (o : Q → ℝ → X),
      ∀ v, a (v + j) =
        o (cxfscRead δ q₀ .highFirst (cxfscWord β v)) (ccharEntryState β (v : ℝ)) := by
  obtain ⟨S, _, δ, s₀, o, h⟩ := cxfsc_isFull_high ha
  obtain ⟨Q, _, δ', q₀, g, hg⟩ := cxfsc_shift_high hP hint j δ s₀
  refine ⟨Q, inferInstance, δ', q₀, fun T c => o (g T c).1 (g T c).2, fun v => ?_⟩
  rw [h (v + j)]
  simp only [hg v]

/-- Paper: c:full-shift-coding (coding part). A fixed finite tuple of full-preperiod
finite-state outputs at `v + j_i`, each read in its own direction, is one full-preperiod
finite-state output on the complete word of `v`, in either direction, with the entry state as a
terminal symbol. -/
theorem cxfsc_shiftCoding_holds : CXFscShiftCodingStatement := by
  intro β hP hint ι X _ a dir₀ ha j dir
  have hrep : ∀ i, ∃ (Q : Type) (_ : Finite Q) (δ : CXFscLetter β → Q → Q) (q₀ : Q)
      (o : Q → ℝ → X), ∀ v, a i (v + j i) =
        o (cxfscRead δ q₀ .highFirst (cxfscWord β v)) (ccharEntryState β (v : ℝ)) :=
    fun i => cxfsc_shift_isFull hP hint (ha i) (j i)
  choose Q hQ δ q₀ o h using hrep
  have : ∀ i, Finite (Q i) := hQ
  refine cxfsc_isFull_of_high dir _ (fun e (t : ∀ i, Q i) i => δ i e (t i)) q₀
    (fun t c i => o i (t i) c) fun v => ?_
  funext i
  rw [cxfsc_read_pi, h i v]

/-- Paper: c:full-automata ("Lemma c:full-shift-coding combines the cylinder's adjacent outputs
into one machine on the complete word of `v`"): for a full-preperiod reading `a`, a width `h`
and any readout `Φ`, `v ↦ Φ(a(v), …, a(v + h − 1))` is a full-preperiod reading in either
direction. -/
theorem cxfsc_full_cylinder (hP : IsPisot β) (hint : ∀ m : ℤ, β ≠ m) {X Y : Type}
    {a : ℕ → X} {dir₀ : CReadDir} (ha : CXFscIsFull β dir₀ a) (h : ℕ) (Φ : (Fin h → X) → Y)
    (dir : CReadDir) : CXFscIsFull β dir (fun v => Φ fun i => a (v + i)) :=
  cxfsc_isFull_comp (cxfsc_shiftCoding_holds β hP hint (Fin h) X (fun _ => a) (fun _ => dir₀)
    (fun _ => ha) (fun i => (i : ℕ)) dir) Φ

end GelfondSarnak.PisotNumeration
