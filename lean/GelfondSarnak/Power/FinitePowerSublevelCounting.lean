import GelfondSarnak.Power.FinitePowerSublevelLength
import Mathlib.Data.Int.Interval

/-! # Counting the actual integer centers in finite-power sublevel cells

The original finite set of signed integer centers is retained throughout.
Its bad centers partition into the actual disjoint root cells. Each cell
is counted between its true minimum and maximum integer centers, using
the proved normalized diameter.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. A finite set of original signed integer
centers with normalized diameter at most `diameter` has at most
`Y * diameter + 1` elements. The proof uses its actual minimum, maximum
and the full integer interval between them. -/
theorem int_finset_card_le_of_normalized_diameter (sample : Finset ℤ)
    {Y diameter : ℝ} (hY : 0 < Y) (hdiameter : 0 ≤ diameter)
    (hpairs : ∀ first ∈ sample, ∀ last ∈ sample,
      |(last : ℝ) / Y - (first : ℝ) / Y| ≤ diameter) :
    (sample.card : ℝ) ≤ Y * diameter + 1 := by
  classical
  by_cases hsample : sample.Nonempty
  · let first := sample.min' hsample
    let last := sample.max' hsample
    have hfirst : first ∈ sample := Finset.min'_mem sample hsample
    have hlast : last ∈ sample := Finset.max'_mem sample hsample
    have horder : first ≤ last := Finset.min'_le sample last hlast
    have hsubset : sample ⊆ Finset.Icc first last := by
      intro n hn
      exact Finset.mem_Icc.mpr
        ⟨Finset.min'_le sample n hn, Finset.le_max' sample n hn⟩
    have hcard : (sample.card : ℝ) ≤ ((Finset.Icc first last).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    have hinterval : ((Finset.Icc first last).card : ℝ) =
        (last : ℝ) + 1 - first := by
      exact_mod_cast Int.card_Icc_of_le first last (show first ≤ last + 1 by omega)
    have hnormalized : ((last : ℝ) - first) / Y ≤ diameter := by
      calc
        _ = (last : ℝ) / Y - (first : ℝ) / Y := sub_div _ _ _
        _ ≤ |(last : ℝ) / Y - (first : ℝ) / Y| := le_abs_self _
        _ ≤ diameter := hpairs first hfirst last hlast
    have hspan : (last : ℝ) - first ≤ diameter * Y :=
      (div_le_iff₀ hY).mp hnormalized
    rw [hinterval] at hcard
    nlinarith
  · have hempty : sample = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsample
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    have hnonnegative := mul_nonneg hY.le hdiameter
    linarith

/-- The literal bad subset of the supplied original signed integer centers. -/
def finitePowerBadCenters {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) (sample : Finset ℤ) (Y level : ℝ) : Finset ℤ :=
  sample.filter (fun n => |finitePowerJet c amplitude 0 k ((n : ℝ) / Y)| ≤ level)

/-- The original centers lying in one actual normalized sublevel cell. -/
def finitePowerCellCenters {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) (sample : Finset ℤ) (Y level : ℝ)
    (index : FinitePowerSublevelIndex c amplitude k) : Finset ℤ :=
  sample.filter (fun n => (n : ℝ) / Y ∈ finitePowerSublevelCell c amplitude k 1 3 level index)

/-- Paper: b:sp-analytic. The actual bad centers are exactly the
union of their original root-cell subsets. No exceptional center is
discarded, and all interval endpoints and singleton root cells remain. -/
theorem finitePowerBadCenters_eq_biUnion {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y level : ℝ)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    finitePowerBadCenters c amplitude k sample Y level =
      Finset.univ.biUnion (finitePowerCellCenters c amplitude k sample Y level) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hnsample, hnsmall⟩ := Finset.mem_filter.mp hn
    have hmember : (n : ℝ) / Y ∈
        ⋃ index : FinitePowerSublevelIndex c amplitude k,
          finitePowerSublevelCell c amplitude k 1 3 level index := by
      rw [finitePowerSublevelCell_union]
      exact ⟨hbox n hnsample, hnsmall⟩
    obtain ⟨index, hindex⟩ := Set.mem_iUnion.mp hmember
    exact Finset.mem_biUnion.mpr
      ⟨index, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hnsample, hindex⟩⟩
  · intro hn
    obtain ⟨index, _hindex, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hnsample, hncell⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnsample, hncell.2.2⟩

/-- Paper: b:sp-analytic. Distinct actual root cells contain
disjoint subsets of the original integer centers. -/
theorem finitePowerCellCenters_disjoint {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y level : ℝ)
    {first last : FinitePowerSublevelIndex c amplitude k} (hne : first ≠ last) :
    Disjoint (finitePowerCellCenters c amplitude k sample Y level first)
      (finitePowerCellCenters c amplitude k sample Y level last) := by
  apply Finset.disjoint_left.mpr
  intro n hfirst hlast
  apply hne
  apply Fin.ext
  exact (Finset.mem_filter.mp hfirst).2.2.1.symm.trans
    (Finset.mem_filter.mp hlast).2.2.1

/-- Paper: b:sp-analytic. Every original finite sum over bad
centers splits exactly over the disjoint cells, with its original weights
and without changing the normalizing interval. -/
theorem sum_finitePowerBadCenters_eq {β : Type*} [AddCommMonoid β]
    {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ) (k : ℕ)
    (sample : Finset ℤ) (Y level : ℝ)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) (value : ℤ → β) :
    (∑ n ∈ finitePowerBadCenters c amplitude k sample Y level, value n) =
      ∑ index : FinitePowerSublevelIndex c amplitude k,
        ∑ n ∈ finitePowerCellCenters c amplitude k sample Y level index, value n := by
  rw [finitePowerBadCenters_eq_biUnion c amplitude k sample Y level hbox]
  apply Finset.sum_biUnion
  intro first _ last _ hne
  exact finitePowerCellCenters_disjoint c amplitude k sample Y level hne

/-- Paper: b:sp-analytic. The exact bad-center count is the sum
of the original disjoint cell counts, including all empty cells. -/
theorem finitePowerBadCenters_card_eq_sum {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (sample : Finset ℤ) (Y level : ℝ)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    (finitePowerBadCenters c amplitude k sample Y level).card =
      ∑ index : FinitePowerSublevelIndex c amplitude k,
        (finitePowerCellCenters c amplitude k sample Y level index).card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
    sum_finitePowerBadCenters_eq c amplitude k sample Y level hbox (fun _ => (1 : ℕ))

/-- Paper: b:sp-analytic. The proved actual sublevel diameter
counts the original integer centers of one cell, with only the necessary
single endpoint contribution. -/
theorem finitePowerSublevelCell_centers_card_le {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (amplitude : Fin s → ℝ) (k : ℕ)
    {W w : ℝ} (hW : 0 < W) (hw : 0 ≤ w)
    (hmaximum : ∃ index, |amplitude index| = W)
    (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (index : FinitePowerSublevelIndex c amplitude k) :
    ((finitePowerCellCenters c amplitude k sample Y (w * W) index).card : ℝ) ≤
      Y * (((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^
        (1 / (r : ℝ)) * w ^ (1 / (r : ℝ))) + 1 := by
  have hconstant := finitePowerIntervalConstant_pos hc hs k
  apply int_finset_card_le_of_normalized_diameter _ hY
  · exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hconstant.le) _)
      (Real.rpow_nonneg hw _)
  · intro first hfirst last hlast
    exact finitePowerSublevelCell_diameter_bound hc hs hsr amplitude k hW hw hmaximum
      index (Finset.mem_filter.mp hfirst).2 (Finset.mem_filter.mp hlast).2

/-- Paper: b:sp-analytic. The full original bad-center population has the proved power-sublevel
count. The coefficient and component constants precede all amplitudes, scales, samples and levels.
The supplied sample is a finite set of genuine signed integer centers. -/
theorem finitePower_bad_centers_card_le {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) {s r : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (amplitude : Fin s → ℝ) (k : ℕ)
    {W w : ℝ} (hW : 0 < W) (hw : 0 ≤ w)
    (hmaximum : ∃ index, |amplitude index| = W)
    (sample : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    ((finitePowerBadCenters c amplitude k sample Y (w * W)).card : ℝ) ≤
      ((2 * ((k + 2) * (s - 1)) + 1 : ℕ) : ℝ) *
        (Y * (((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^
          (1 / (r : ℝ)) * w ^ (1 / (r : ℝ))) + 1) := by
  let diameter := ((2 : ℝ) ^ r * finitePowerIntervalConstant c s k) ^
    (1 / (r : ℝ)) * w ^ (1 / (r : ℝ))
  have hconstant := finitePowerIntervalConstant_pos hc hs k
  have hdiameter : 0 ≤ diameter :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hconstant.le) _)
      (Real.rpow_nonneg hw _)
  have hcell (index : FinitePowerSublevelIndex c amplitude k) :
      ((finitePowerCellCenters c amplitude k sample Y (w * W) index).card : ℝ) ≤
        Y * diameter + 1 :=
    finitePowerSublevelCell_centers_card_le hc hs hsr amplitude k hW hw hmaximum
      sample hY index
  have hcard : (Fintype.card (FinitePowerSublevelIndex c amplitude k) : ℝ) ≤
      ((2 * ((k + 2) * (s - 1)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast finitePowerSublevelIndex_card_le c amplitude k
  calc
    ((finitePowerBadCenters c amplitude k sample Y (w * W)).card : ℝ) =
        ∑ index : FinitePowerSublevelIndex c amplitude k,
          ((finitePowerCellCenters c amplitude k sample Y (w * W) index).card : ℝ) := by
      rw [finitePowerBadCenters_card_eq_sum c amplitude k sample Y (w * W) hbox,
        Nat.cast_sum]
    _ ≤ ∑ _index : FinitePowerSublevelIndex c amplitude k, (Y * diameter + 1) :=
      Finset.sum_le_sum (fun index _ => hcell index)
    _ = (Fintype.card (FinitePowerSublevelIndex c amplitude k) : ℝ) *
        (Y * diameter + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((2 * ((k + 2) * (s - 1)) + 1 : ℕ) : ℝ) * (Y * diameter + 1) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)

end GelfondSarnak.PowerTransfer
