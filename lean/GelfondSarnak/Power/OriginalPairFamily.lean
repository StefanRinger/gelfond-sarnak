import GelfondSarnak.Power.OriginalPairSeparation
import GelfondSarnak.Transfer.PolynomialRows.StoppingTests
import Mathlib.Data.Finset.Max

/-! # The actual original Type-II pair-separation family

The derivative constant is the literal minimum over the original finite
height orders. The exceptional set is the actual product rectangle
filtered by the original nonzero two-frequency tests. Its union bound
retains both original multiplier sets and their original cardinalities.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-sep. The original derivative
constant family always contains the actual order zero. -/
theorem originalPairDerivativeValues_nonempty (c : ℝ) (d : ℕ) :
    ((Finset.univ : Finset (Fin (d + 1))).image
      (fun h => originalPairDerivativeConstant (c - (h.val : ℝ)))).Nonempty := by
  exact ⟨originalPairDerivativeConstant (c - (0 : ℝ)),
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩⟩

/-- Paper: b:sp-sep. The fixed constant is
the actual minimum over all original position orders, before any frequency,
multiplier scale or original rectangle is supplied. -/
def originalPairFamilyDerivativeConstant (c : ℝ) (d : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin (d + 1))).image
    (fun h => originalPairDerivativeConstant (c - (h.val : ℝ)))).min'
      (originalPairDerivativeValues_nonempty c d)

/-- Paper: b:sp-sep. Every actual original
height order has a positive exponent. -/
theorem originalPair_height_exponent_pos {c : ℝ} {d : ℕ}
    (hc : (d : ℝ) < c) (h : Fin (d + 1)) : 0 < c - (h.val : ℝ) := by
  have hh : (h.val : ℝ) ≤ d := by exact_mod_cast (show h.val ≤ d by omega)
  linarith

/-- Paper: b:sp-sep. The literal finite
minimum of the actual derivative constants is positive. -/
theorem originalPairFamilyDerivativeConstant_pos {c : ℝ} {d : ℕ}
    (hc : (d : ℝ) < c) : 0 < originalPairFamilyDerivativeConstant c d := by
  have hmem := Finset.min'_mem
    ((Finset.univ : Finset (Fin (d + 1))).image
      (fun h => originalPairDerivativeConstant (c - (h.val : ℝ))))
    (originalPairDerivativeValues_nonempty c d)
  obtain ⟨h, _hmem, heq⟩ := Finset.mem_image.mp hmem
  change originalPairDerivativeConstant (c - (h.val : ℝ)) =
    originalPairFamilyDerivativeConstant c d at heq
  rw [← heq]
  exact originalPairDerivativeConstant_pos (originalPair_height_exponent_pos hc h)

/-- Paper: b:sp-sep. The fixed actual
minimum is below every original order's derivative constant. -/
theorem originalPairFamilyDerivativeConstant_le (c : ℝ) (d : ℕ)
    (h : Fin (d + 1)) :
    originalPairFamilyDerivativeConstant c d ≤
      originalPairDerivativeConstant (c - (h.val : ℝ)) :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩)

/-- Paper: b:sp-sep. The actual original
bad pair event, with all original height orders and all bounded nonzero
integer two-frequencies, on the unchanged product rectangle. -/
def originalPowerPairFamilyBad (c : ℝ) (d : ℕ) (M : ℝ) (H : ℕ) (eta : ℝ)
    (first second : Finset ℤ) : Finset (ℤ × ℤ) :=
  (first ×ˢ second).filter (fun pair => ∃ h : Fin (d + 1),
    ∃ frequency ∈ (Transfer.frequencyBox (Fin 2) H).filter
      (fun frequency : Fin 2 → ℤ => frequency ≠ 0),
      |originalPowerPairPhase (c - (h.val : ℝ)) M
        (frequency 0) (frequency 1) pair.1 pair.2| ≤ eta)

/-- Paper: b:sp-sep. The actual bad pairs
remain a subset of the full original multiplier rectangle. -/
theorem originalPowerPairFamilyBad_subset (c : ℝ) (d : ℕ) (M : ℝ) (H : ℕ)
    (eta : ℝ) (first second : Finset ℤ) :
    originalPowerPairFamilyBad c d M H eta first second ⊆ first ×ˢ second := by
  intro pair hpair
  exact (Finset.mem_filter.mp hpair).1

/-- Paper: b:sp-sep. The literal bad-pair
predicate is exactly the finite union of its genuine original tests. -/
theorem originalPowerPairFamilyBad_eq_biUnion (c : ℝ) (d : ℕ) (M : ℝ)
    (H : ℕ) (eta : ℝ) (first second : Finset ℤ) :
    originalPowerPairFamilyBad c d M H eta first second =
      (Finset.univ : Finset (Fin (d + 1))).biUnion (fun h =>
        ((Transfer.frequencyBox (Fin 2) H).filter
          (fun frequency : Fin 2 → ℤ => frequency ≠ 0)).biUnion (fun frequency =>
          (first ×ˢ second).filter (fun pair =>
            |originalPowerPairPhase (c - (h.val : ℝ)) M
              (frequency 0) (frequency 1) pair.1 pair.2| ≤ eta))) := by
  ext pair
  constructor
  · intro hpair
    obtain ⟨hrectangle, h, frequency, hfrequency, hnear⟩ := Finset.mem_filter.mp hpair
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨frequency, hfrequency,
        Finset.mem_filter.mpr ⟨hrectangle, hnear⟩⟩⟩
  · intro hpair
    obtain ⟨h, _hh, hheight⟩ := Finset.mem_biUnion.mp hpair
    obtain ⟨frequency, hfrequency, hnear⟩ := Finset.mem_biUnion.mp hheight
    obtain ⟨hrectangle, hnear⟩ := Finset.mem_filter.mp hnear
    exact Finset.mem_filter.mpr ⟨hrectangle, h, frequency, hfrequency, hnear⟩

/-- Paper: b:sp-sep. Outside the actual
bad set every original bounded nonzero two-frequency passes every
original height-order separation test. -/
theorem originalPowerPairFamilyBad_tests (c : ℝ) (d : ℕ) (M : ℝ)
    (H : ℕ) (eta : ℝ) (first second : Finset ℤ)
    (m1 m2 : ℤ) (hm1 : m1 ∈ first) (hm2 : m2 ∈ second)
    (hgood : (m1, m2) ∉ originalPowerPairFamilyBad c d M H eta first second)
    (h : Fin (d + 1)) (frequency : Fin 2 → ℤ) (hne : frequency ≠ 0)
    (hcutoff : ∀ index, |frequency index| ≤ (H : ℤ)) :
    eta ≤ |originalPowerPairPhase (c - (h.val : ℝ)) M
      (frequency 0) (frequency 1) m1 m2| := by
  by_contra hseparation
  apply hgood
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩,
    h, frequency, ?_, (lt_of_not_ge hseparation).le⟩
  exact Finset.mem_filter.mpr ⟨(Transfer.mem_frequencyBox H frequency).mpr hcutoff, hne⟩

private theorem pair_ne_zero_of_frequency_ne_zero (frequency : Fin 2 → ℤ)
    (hne : frequency ≠ 0) : (frequency 0, frequency 1) ≠ (0, 0) := by
  intro hpair
  apply hne
  funext index
  fin_cases index
  · exact congrArg Prod.fst hpair
  · exact congrArg Prod.snd hpair

/-- Paper: b:sp-sep. The entire actual
bad-pair union has the original finite-test cost and the full original
outer cardinality. -/
theorem originalPowerPairFamilyBad_card_le (c : ℝ) (d : ℕ)
    (hc : (d : ℝ) < c) {M eta : ℝ} (hM : 0 < M) (heta : 0 ≤ eta)
    (H : ℕ) (first second : Finset ℤ)
    (hfirst : ∀ n ∈ first, (n : ℝ) ∈ Icc (M / 4) (4 * M))
    (hsecond : ∀ n ∈ second, (n : ℝ) ∈ Icc (M / 4) (4 * M)) :
    ((originalPowerPairFamilyBad c d M H eta first second).card : ℝ) ≤
      ((d : ℝ) + 1) * (((2 * H + 1) ^ 2 : ℕ) : ℝ) *
        max (first.card : ℝ) (second.card : ℝ) *
          (2 * eta * M / originalPairFamilyDerivativeConstant c d + 1) := by
  let frequencies := (Transfer.frequencyBox (Fin 2) H).filter
    (fun frequency : Fin 2 → ℤ => frequency ≠ 0)
  let failed := fun (h : Fin (d + 1)) (frequency : Fin 2 → ℤ) =>
    (first ×ˢ second).filter (fun pair =>
      |originalPowerPairPhase (c - (h.val : ℝ)) M
        (frequency 0) (frequency 1) pair.1 pair.2| ≤ eta)
  let bound := max (first.card : ℝ) (second.card : ℝ) *
    (2 * eta * M / originalPairFamilyDerivativeConstant c d + 1)
  have hK := originalPairFamilyDerivativeConstant_pos hc
  have hbound : 0 ≤ bound := by
    dsimp only [bound]
    positivity
  have hone (h : Fin (d + 1)) (frequency : Fin 2 → ℤ)
      (hfrequency : frequency ∈ frequencies) : ((failed h frequency).card : ℝ) ≤ bound := by
    have hnonzero := (Finset.mem_filter.mp hfrequency).2
    have hcount := card_originalPowerPair_le_max (c - (h.val : ℝ))
      (originalPair_height_exponent_pos hc h) hM (frequency 0) (frequency 1)
      (pair_ne_zero_of_frequency_ne_zero frequency hnonzero) first second heta hfirst hsecond
    have hbudget : 2 * eta * M / originalPairDerivativeConstant (c - (h.val : ℝ)) + 1 ≤
        2 * eta * M / originalPairFamilyDerivativeConstant c d + 1 := by
      linarith [div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * eta * M) hK
        (originalPairFamilyDerivativeConstant_le c d h)]
    exact hcount.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
  have hcard : (originalPowerPairFamilyBad c d M H eta first second).card ≤
      ∑ h : Fin (d + 1), ∑ frequency ∈ frequencies, (failed h frequency).card := by
    rw [originalPowerPairFamilyBad_eq_biUnion]
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun h _ => Finset.card_biUnion_le))
  have hcardReal : ((originalPowerPairFamilyBad c d M H eta first second).card : ℝ) ≤
      ∑ h : Fin (d + 1), ∑ frequency ∈ frequencies, ((failed h frequency).card : ℝ) := by
    exact_mod_cast hcard
  have hfrequencyCount : frequencies.card ≤ (2 * H + 1) ^ 2 := by
    have hfilter : frequencies.card ≤ (Transfer.frequencyBox (Fin 2) H).card :=
      Finset.card_filter_le _ _
    have hcard := Transfer.PolynomialRows.frequencyBox_card (Fin 2) H
    simp only [Fintype.card_fin] at hcard
    exact hfilter.trans_eq hcard
  calc
    _ ≤ ∑ h : Fin (d + 1), ∑ frequency ∈ frequencies, bound :=
      hcardReal.trans (Finset.sum_le_sum (fun h _ =>
        Finset.sum_le_sum (fun frequency hfrequency => hone h frequency hfrequency)))
    _ = ((d : ℝ) + 1) * ((frequencies.card : ℝ) * bound) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one]
    _ ≤ ((d : ℝ) + 1) * ((((2 * H + 1) ^ 2 : ℕ) : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hfrequencyCount) hbound) (by positivity)
    _ = _ := by dsimp only [bound]; ring

end GelfondSarnak.PowerTransfer
