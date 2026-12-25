module

public import GelfondSarnak.Transfer.OriginalIntervalMass
public import GelfondSarnak.Transfer.PolynomialRows.SelectedTranslation

@[expose] public section

/-! # Original integer centers and the unchanged exceptional-index count -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open PolynomialRows Targets

/-- The literal integer centers of an original interval. -/
def originalIntervalCenters (A : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.range L).image (fun n : ℕ => A + (n : ℤ))

/-- The original exceptional centers, read back as the interval's natural indices. -/
def originalBadIndices (A : ℤ) (L : ℕ) (bad : Finset ℤ) : Finset ℕ :=
  (Finset.range L).filter (fun n => A + (n : ℤ) ∈ bad)

/-- Paper: b:sp-rows, b:sp-trans. Every actual center belongs to the
same finite sample used by the row-selection algorithm. -/
theorem originalIntervalCenters_mem (A : ℤ) (L : ℕ) (n : Fin L) :
    A + (n.val : ℤ) ∈ originalIntervalCenters A L := by
  exact Finset.mem_image.mpr ⟨n.val, Finset.mem_range.mpr n.isLt, rfl⟩

/-- Paper: b:sp-trans. Reading back bad centers preserves their literal membership. -/
theorem originalBadIndices_mem_iff (A : ℤ) (L : ℕ) (bad : Finset ℤ) (n : Fin L) :
    n.val ∈ originalBadIndices A L bad ↔ A + (n.val : ℤ) ∈ bad := by
  simp only [originalBadIndices, Finset.mem_filter, Finset.mem_range,
    n.isLt, true_and]

/-- Paper: b:sp-trans. The exceptional natural indices already lie
inside the original interval. -/
theorem originalBadIndices_inter (A : ℤ) (L : ℕ) (bad : Finset ℤ) :
    Finset.range L ∩ originalBadIndices A L bad = originalBadIndices A L bad := by
  exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)

/-- Paper: b:sp-rows, b:sp-trans. The actual change of center labels
is injective, so deleting original bad indices costs at most the original
bad-center count, with no change in normalization. -/
theorem originalBadIndices_card_le (A : ℤ) (L : ℕ) (bad : Finset ℤ) :
    (originalBadIndices A L bad).card ≤ bad.card := by
  apply Finset.card_le_card_of_injOn (s := originalBadIndices A L bad) (t := bad)
    (fun n : ℕ => A + (n : ℤ))
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro n hn m hm heq
    exact_mod_cast (add_left_cancel heq)

/-- Paper: b:sp-rows, b:sp-trans. The exact original exceptional
power bound passes to the natural interval indices. -/
theorem originalBadIndices_bound (A : ℤ) (L : ℕ) (bad : Finset ℤ)
    {C Y N : ℝ} (height : ℕ)
    (hbad : (bad.card : ℝ) ≤ C * Y * N ^ (-(10 * (height : ℝ)))) :
    ((Finset.range L ∩ originalBadIndices A L bad).card : ℝ) ≤
      C * Y * N ^ (-(10 * (height : ℝ))) := by
  rw [originalBadIndices_inter]
  have hcard : ((originalBadIndices A L bad).card : ℝ) ≤ (bad.card : ℝ) := by
    exact_mod_cast originalBadIndices_card_le A L bad
  exact hcard.trans hbad

/-- Paper: b:sp-rows, b:sp-trans. An original dyadic interval supplies
the nonnegative sample box required by the actual row selection. -/
theorem originalIntervalCenters_box {A : ℤ} {L : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hinterval : ∀ n ∈ Finset.range L,
      Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) :
    ∀ n ∈ originalIntervalCenters A L, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
  exact ⟨hY.trans (hinterval i hi).1, (hinterval i hi).2⟩

/-- Paper: b:sp-adm, b:sp-trans. Every positive original center mass
uses the same row-nonresonance conclusion as the original selection. -/
theorem originalIntervalMass_rowNonresonance {κ : Type*} [Fintype κ]
    (rows : κ → Polynomial ℝ) (active : Finset κ)
    {A : ℤ} {L : ℕ} {Y cutoff tolerance : ℝ} (hY : 0 < Y) (bad : Finset ℤ)
    (hgood : ∀ n ∈ originalIntervalCenters A L, n ∉ bad →
      RowNonresonance (fun a : active => (rows a.val).eval (n : ℝ)) cutoff tolerance) :
    ∀ n : Fin L, 0 < originalIntervalMass Y (originalBadIndices A L bad) n →
      RowNonresonance (fun a : active => (rows a.val).eval ((A + (n.val : ℤ) : ℤ) : ℝ))
        cutoff tolerance := by
  intro n hn
  apply hgood _ (originalIntervalCenters_mem A L n)
  have hg := (originalIntervalMass_pos_iff hY (originalBadIndices A L bad) n).mp hn
  exact fun h => hg ((originalBadIndices_mem_iff A L bad n).mpr h)

end GelfondSarnak.Transfer
