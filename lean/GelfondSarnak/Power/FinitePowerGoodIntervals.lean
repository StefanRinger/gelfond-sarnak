import GelfondSarnak.Power.IntegerIntervalPieces
import GelfondSarnak.Power.FinitePowerGoodCells
import GelfondSarnak.Power.FinitePowerSublevelCounting

/-! # Original signed good pieces and their actual continuous domains

The original integer sample is split into its true bad centers and the
finite Boolean-by-root-index collection of good centers. Every nonempty
good piece of an original integer interval is its own closed integer
interval. Its sum retains the final endpoint explicitly; analytic input
is needed only between the genuine minimum and maximum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The actual sign and original common root-cell index of a good piece. -/
abbrev FinitePowerGoodIndex {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ) (k : ℕ) :=
  Bool × FinitePowerSublevelIndex c amplitude k

/-- The true original signed integer centers of one good piece. -/
def finitePowerGoodCenters {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) (sample : Finset ℤ) (Y level : ℝ)
    (index : FinitePowerGoodIndex c amplitude k) : Finset ℤ :=
  sample.filter (fun n => (n : ℝ) / Y ∈
    finitePowerGoodCell c amplitude k 1 3 level index.2 index.1)

/-- Paper: b:sp-analytic. Both signs of every original root cell
give a fixed bound for the entire good-piece index family. -/
theorem finitePowerGoodIndex_card_le {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) :
    Fintype.card (FinitePowerGoodIndex c amplitude k) ≤
      2 * (2 * ((k + 2) * (s - 1)) + 1) := by
  simpa only [FinitePowerGoodIndex, Fintype.card_prod, Fintype.card_bool] using
    Nat.mul_le_mul_left 2 (finitePowerSublevelIndex_card_le c amplitude k)

/-- Paper: b:sp-analytic. The finite union of good pieces is
exactly the strict good subset of the original sample. -/
theorem finitePowerGoodCenters_union {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y level : ℝ)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    Finset.univ.biUnion (finitePowerGoodCenters c amplitude k sample Y level) =
      sample.filter (fun n : ℤ => level < |finitePowerJet c amplitude 0 k ((n : ℝ) / Y)|) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨index, _hindex, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hnsample, hncell⟩ := Finset.mem_filter.mp hn
    have hmember : (n : ℝ) / Y ∈
        ⋃ root : FinitePowerSublevelIndex c amplitude k, ⋃ positive : Bool,
          finitePowerGoodCell c amplitude k 1 3 level root positive :=
      Set.mem_iUnion.mpr ⟨index.2, Set.mem_iUnion.mpr ⟨index.1, hncell⟩⟩
    rw [finitePowerGoodCell_union] at hmember
    exact Finset.mem_filter.mpr ⟨hnsample, hmember.2⟩
  · intro hn
    obtain ⟨hnsample, hngood⟩ := Finset.mem_filter.mp hn
    have hmember : (n : ℝ) / Y ∈
        ⋃ root : FinitePowerSublevelIndex c amplitude k, ⋃ positive : Bool,
          finitePowerGoodCell c amplitude k 1 3 level root positive := by
      rw [finitePowerGoodCell_union]
      exact ⟨hbox n hnsample, hngood⟩
    obtain ⟨root, hmember⟩ := Set.mem_iUnion.mp hmember
    obtain ⟨positive, hmember⟩ := Set.mem_iUnion.mp hmember
    exact Finset.mem_biUnion.mpr
      ⟨(positive, root), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hnsample, hmember⟩⟩

/-- Paper: b:sp-analytic. At a nonnegative threshold every
original good center belongs to at most one sign-by-root piece. -/
theorem finitePowerGoodCenters_disjoint {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y : ℝ)
    {level : ℝ} (hlevel : 0 ≤ level)
    {first last : FinitePowerGoodIndex c amplitude k} (hne : first ≠ last) :
    Disjoint (finitePowerGoodCenters c amplitude k sample Y level first)
      (finitePowerGoodCenters c amplitude k sample Y level last) := by
  apply Finset.disjoint_left.mpr
  intro n hfirst hlast
  rcases first with ⟨firstSign, firstIndex⟩
  rcases last with ⟨lastSign, lastIndex⟩
  have hfirstCell := (Finset.mem_filter.mp hfirst).2
  have hlastCell := (Finset.mem_filter.mp hlast).2
  dsimp only [finitePowerGoodCenters] at hfirstCell hlastCell
  by_cases hindices : firstIndex = lastIndex
  · subst lastIndex
    cases firstSign <;> cases lastSign
    · exact hne rfl
    · exact Set.disjoint_left.mp
        (finitePowerGoodCell_opposite_disjoint c amplitude k 1 3 hlevel firstIndex)
        hfirstCell hlastCell
    · exact Set.disjoint_left.mp
        (finitePowerGoodCell_opposite_disjoint c amplitude k 1 3 hlevel firstIndex)
        hlastCell hfirstCell
    · exact hne rfl
  · exact Set.disjoint_left.mp
      (finitePowerGoodCell_index_disjoint c amplitude k 1 3 level hindices
        firstSign lastSign) hfirstCell hlastCell

/-- Paper: b:sp-analytic. The original sum splits exactly into
the actual bad-center sum and the disjoint good-piece sums. No original
mass or endpoint is discarded before this identity. -/
theorem sum_finitePower_bad_good {β : Type*} [AddCommMonoid β]
    {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ) (k : ℕ)
    (sample : Finset ℤ) (Y : ℝ) {level : ℝ} (hlevel : 0 ≤ level)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) (value : ℤ → β) :
    (∑ n ∈ sample, value n) =
      (∑ n ∈ finitePowerBadCenters c amplitude k sample Y level, value n) +
        ∑ index : FinitePowerGoodIndex c amplitude k,
          ∑ n ∈ finitePowerGoodCenters c amplitude k sample Y level index, value n := by
  have hsplit : (∑ n ∈ sample, value n) =
      (∑ n ∈ finitePowerBadCenters c amplitude k sample Y level, value n) +
        ∑ n ∈ sample.filter
          (fun n : ℤ => level < |finitePowerJet c amplitude 0 k ((n : ℝ) / Y)|), value n := by
    unfold finitePowerBadCenters
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hbad : |finitePowerJet c amplitude 0 k ((n : ℝ) / Y)| ≤ level
    · simp only [if_pos hbad, if_neg (not_lt.mpr hbad), add_zero]
    · simp only [if_neg hbad, if_pos (lt_of_not_ge hbad), zero_add]
  calc
    _ = _ := hsplit
    _ = _ := by
      congr 1
      rw [← finitePowerGoodCenters_union c amplitude k sample Y level hbox]
      apply Finset.sum_biUnion
      intro first _ last _ hne
      exact finitePowerGoodCenters_disjoint c amplitude k sample Y hlevel hne

/-- Paper: b:sp-analytic. Every real point between two genuine
good integer centers stays in their actual signed good cell after the
original scaling by `Y`. No successor endpoint is inserted. -/
theorem finitePowerGoodCenters_real_interval {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (level : ℝ) (index : FinitePowerGoodIndex c amplitude k) {first last : ℤ}
    (hfirst : first ∈ finitePowerGoodCenters c amplitude k sample Y level index)
    (hlast : last ∈ finitePowerGoodCenters c amplitude k sample Y level index) :
    ∀ x ∈ Icc (first : ℝ) (last : ℝ),
      x / Y ∈ finitePowerGoodCell c amplitude k 1 3 level index.2 index.1 := by
  intro x hx
  apply (finitePowerGoodCell_ordConnected c amplitude k
    (by norm_num : (0 : ℝ) < 1) 3 level index.2 index.1).out
    (Finset.mem_filter.mp hfirst).2 (Finset.mem_filter.mp hlast).2
  exact ⟨div_le_div_of_nonneg_right hx.1 hY.le,
    div_le_div_of_nonneg_right hx.2 hY.le⟩

/-- Paper: b:sp-analytic. Cutting an original integer interval
by an actual signed good cell gives a genuine integer interval piece. -/
theorem finitePowerGoodCenters_ordConnected {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (level : ℝ) (index : FinitePowerGoodIndex c amplitude k)
    (horiginal : Set.OrdConnected (sample : Set ℤ)) :
    Set.OrdConnected (finitePowerGoodCenters c amplitude k sample Y level index : Set ℤ) := by
  constructor
  intro first hfirst last hlast middle hmiddle
  refine Finset.mem_filter.mpr
    ⟨horiginal.out (Finset.mem_filter.mp hfirst).1 (Finset.mem_filter.mp hlast).1 hmiddle, ?_⟩
  apply finitePowerGoodCenters_real_interval c amplitude k sample hY level index hfirst hlast
  exact ⟨by exact_mod_cast hmiddle.1, by exact_mod_cast hmiddle.2⟩

/-- Paper: b:sp-analytic. A nonempty good piece is exactly the
closed integer interval between its true extrema. -/
theorem finitePowerGoodCenters_eq_Icc {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (level : ℝ) (index : FinitePowerGoodIndex c amplitude k)
    (horiginal : Set.OrdConnected (sample : Set ℤ))
    (hnonempty : (finitePowerGoodCenters c amplitude k sample Y level index).Nonempty) :
    finitePowerGoodCenters c amplitude k sample Y level index =
      Finset.Icc ((finitePowerGoodCenters c amplitude k sample Y level index).min' hnonempty)
        ((finitePowerGoodCenters c amplitude k sample Y level index).max' hnonempty) :=
  int_finset_eq_Icc_extrema _
    (finitePowerGoodCenters_ordConnected c amplitude k sample hY level index horiginal) hnonempty

/-- Paper: b:sp-analytic. The exact good-piece sum is the old
half-open interval sum plus its actual final point. Its derivative-chain
domain is the proved good interval from minimum to maximum. -/
theorem finitePowerGoodCenters_sum_eq_intervalSum_add_last {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (level : ℝ) (index : FinitePowerGoodIndex c amplitude k)
    (horiginal : Set.OrdConnected (sample : Set ℤ))
    (hnonempty : (finitePowerGoodCenters c amplitude k sample Y level index).Nonempty)
    (value : ℤ → ℂ) :
    (∑ n ∈ finitePowerGoodCenters c amplitude k sample Y level index, value n) =
      intervalSum ((finitePowerGoodCenters c amplitude k sample Y level index).min' hnonempty)
        (((finitePowerGoodCenters c amplitude k sample Y level index).max' hnonempty) -
          ((finitePowerGoodCenters c amplitude k sample Y level index).min' hnonempty)).toNat value +
      value ((finitePowerGoodCenters c amplitude k sample Y level index).max' hnonempty) :=
  int_finset_sum_eq_intervalSum_add_last _
    (finitePowerGoodCenters_ordConnected c amplitude k sample hY level index horiginal)
    hnonempty value

/-- Paper: b:sp-analytic. The two actual extrema furnish an
explicit original integer interval and its whole verified real good domain. -/
theorem finitePowerGoodCenters_interval_data {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (level : ℝ) (index : FinitePowerGoodIndex c amplitude k)
    (horiginal : Set.OrdConnected (sample : Set ℤ))
    (hnonempty : (finitePowerGoodCenters c amplitude k sample Y level index).Nonempty) :
    ∃ first last : ℤ, first ≤ last ∧
      finitePowerGoodCenters c amplitude k sample Y level index = Finset.Icc first last ∧
      ∀ x ∈ Icc (first : ℝ) (last : ℝ),
        x / Y ∈ finitePowerGoodCell c amplitude k 1 3 level index.2 index.1 := by
  let piece := finitePowerGoodCenters c amplitude k sample Y level index
  refine ⟨piece.min' hnonempty, piece.max' hnonempty,
    Finset.min'_le piece _ (Finset.max'_mem piece hnonempty),
    finitePowerGoodCenters_eq_Icc c amplitude k sample hY level index horiginal hnonempty, ?_⟩
  exact finitePowerGoodCenters_real_interval c amplitude k sample hY level index
    (Finset.min'_mem piece hnonempty) (Finset.max'_mem piece hnonempty)

/-- Paper: b:sp-analytic. Even the actually nonempty good pieces
are bounded by the fixed complete Boolean-by-root index count. -/
theorem finitePower_nonempty_good_pieces_card_le {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y level : ℝ) :
    (Finset.univ.filter (fun index : FinitePowerGoodIndex c amplitude k =>
      (finitePowerGoodCenters c amplitude k sample Y level index).Nonempty)).card ≤
        2 * (2 * ((k + 2) * (s - 1)) + 1) := by
  exact (Finset.card_filter_le _ _).trans
    (by simpa only [Finset.card_univ] using finitePowerGoodIndex_card_le c amplitude k)

/-- Paper: b:sp-analytic. The unchanged original integer
interval sum splits into its actual bad population and actual good pieces.
No new normalization or endpoint extension occurs in the identity. -/
theorem finitePower_original_intervalSum_eq_bad_good {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (A : ℤ) (L : ℕ) (Y : ℝ)
    {level : ℝ} (hlevel : 0 ≤ level)
    (hbox : ∀ n ∈ Finset.Ico A (A + (L : ℤ)), (n : ℝ) / Y ∈ Icc (1 : ℝ) 3)
    (value : ℤ → ℂ) :
    intervalSum A L value =
      (∑ n ∈ finitePowerBadCenters c amplitude k (Finset.Ico A (A + (L : ℤ))) Y level,
        value n) +
      ∑ index : FinitePowerGoodIndex c amplitude k,
        ∑ n ∈ finitePowerGoodCenters c amplitude k (Finset.Ico A (A + (L : ℤ))) Y level index,
          value n := by
  rw [← integer_original_sum_eq_intervalSum A L value]
  exact sum_finitePower_bad_good c amplitude k (Finset.Ico A (A + (L : ℤ)))
    Y hlevel hbox value

end GelfondSarnak.PowerTransfer
