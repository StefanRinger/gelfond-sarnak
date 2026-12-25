import GelfondSarnak.Automata.ComparisonOutputs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exact products used in the automatic comparison

The difference of the original product and the structured product is
normalized by two. Its ordered telescoping expansion has one actual
balanced terminal output per term. The two-group expansion is the product
of two such exact sums; it introduces precisely one pair of selected
positions and preserves the original positions of every output factor.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

/-- Half of the difference between the original and structured products. -/
def comparisonDifference {s : ℕ} (original structured : Fin s → ℂ) : ℂ :=
  ((∏ j, original j) - ∏ j, structured j) / 2

/-- The ordered telescoping term with this selected balanced output. -/
def comparisonTerm {s : ℕ} (original structured : Fin s → ℂ) (selected : Fin s) : ℂ :=
  ((original selected - structured selected) / 2) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin s => j < selected), original j) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin s => selected < j), structured j

/-- Each position retains its original output, its structured output, or
the single selected balanced output. This introduces no new positions. -/
def comparisonFactor {s : ℕ} (original structured : Fin s → ℂ)
    (selected position : Fin s) : ℂ :=
  if position < selected then original position
  else if selected < position then structured position
  else (original position - structured position) / 2

/-- Paper: b:aut-comparison. The normalized product difference is
the exact ordered sum of terms with one selected balanced output. -/
theorem comparisonDifference_eq_sum {s : ℕ} (original structured : Fin s → ℂ) :
    comparisonDifference original structured = ∑ j, comparisonTerm original structured j := by
  have hexpansion := Finset.prod_sub_ordered (Finset.univ : Finset (Fin s))
    structured (fun j => structured j - original j)
  simp only [sub_sub_cancel] at hexpansion
  have hdifference : (∏ j, original j) - ∏ j, structured j =
      ∑ j : Fin s, (original j - structured j) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin s => k < j), original k) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin s => j < k), structured k := by
    calc
      _ = - ∑ j : Fin s, (structured j - original j) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin s => k < j), original k) *
          ∏ k ∈ Finset.univ.filter (fun k : Fin s => j < k), structured k := by
        rw [hexpansion]
        ring
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  unfold comparisonDifference
  rw [hdifference]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold comparisonTerm
  ring

/-- Paper: b:aut-comparison. The selected factor is exactly half
the original-minus-structured output at the same position. -/
theorem comparisonFactor_selected {s : ℕ} (original structured : Fin s → ℂ)
    (selected : Fin s) :
    comparisonFactor original structured selected selected =
      (original selected - structured selected) / 2 := by
  simp [comparisonFactor]

/-- Paper: b:aut-comparison. Every telescoping term is a product
over the unchanged original position set, with exactly the stated rows. -/
theorem comparisonTerm_eq_prod_factors {s : ℕ} (original structured : Fin s → ℂ)
    (selected : Fin s) :
    comparisonTerm original structured selected =
      ∏ position, comparisonFactor original structured selected position := by
  have hfactor (position : Fin s) : comparisonFactor original structured selected position =
      (if position < selected then original position else 1) *
      (if selected < position then structured position else 1) *
      (if position = selected then (original selected - structured selected) / 2 else 1) := by
    rcases lt_trichotomy position selected with h | h | h
    · simp [comparisonFactor, h, not_lt_of_ge h.le, ne_of_lt h]
    · subst position
      simp [comparisonFactor]
    · simp [comparisonFactor, h, not_lt_of_ge h.le, ne_of_gt h]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_filter, ← Finset.prod_filter, Fintype.prod_ite_eq']
  unfold comparisonTerm
  ring

/-- Paper: b:aut-comparison. The normalization by two preserves
the unit bound of the full automatic comparison sequence. -/
theorem norm_comparisonDifference_le_one {s : ℕ} (original structured : Fin s → ℂ)
    (horiginal : ∀ j, ‖original j‖ ≤ 1) (hstructured : ∀ j, ‖structured j‖ ≤ 1) :
    ‖comparisonDifference original structured‖ ≤ 1 := by
  have hprodOriginal : ‖∏ j, original j‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => horiginal j)
  have hprodStructured : ‖∏ j, structured j‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hstructured j)
  have hsub := norm_sub_le (∏ j, original j) (∏ j, structured j)
  unfold comparisonDifference
  rw [norm_div]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith

/-- Paper: b:aut-comparison. Each retained terminal factor has
unit norm; centering the selected output does not alter the transition table. -/
theorem norm_comparisonFactor_le_one {s : ℕ} (original structured : Fin s → ℂ)
    (horiginal : ∀ j, ‖original j‖ ≤ 1) (hstructured : ∀ j, ‖structured j‖ ≤ 1)
    (selected position : Fin s) :
    ‖comparisonFactor original structured selected position‖ ≤ 1 := by
  unfold comparisonFactor
  split_ifs with hfirst hsecond
  · exact horiginal position
  · exact hstructured position
  · have hsub := norm_sub_le (original position) (structured position)
    rw [norm_div]
    have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [htwo]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    linarith [horiginal position, hstructured position]

/-- Paper: b:aut-comparison. Every original telescoping term is
unit bounded before any arithmetic or window transfer is used. -/
theorem norm_comparisonTerm_le_one {s : ℕ} (original structured : Fin s → ℂ)
    (horiginal : ∀ j, ‖original j‖ ≤ 1) (hstructured : ∀ j, ‖structured j‖ ≤ 1)
    (selected : Fin s) :
    ‖comparisonTerm original structured selected‖ ≤ 1 := by
  rw [comparisonTerm_eq_prod_factors, norm_prod]
  exact Finset.prod_le_one₀ (fun position _ => norm_nonneg _)
    (fun position _ => norm_comparisonFactor_le_one original structured
      horiginal hstructured selected position)

/-- Paper: b:aut-comparison. The total absolute mass of the
one-group telescoping expansion is bounded by the number of original positions. -/
theorem sum_norm_comparisonTerm_le {s : ℕ} (original structured : Fin s → ℂ)
    (horiginal : ∀ j, ‖original j‖ ≤ 1) (hstructured : ∀ j, ‖structured j‖ ≤ 1) :
    ∑ selected, ‖comparisonTerm original structured selected‖ ≤ (s : ℝ) := by
  calc
    _ ≤ ∑ _selected : Fin s, (1 : ℝ) := Finset.sum_le_sum fun selected _ =>
      norm_comparisonTerm_le_one original structured horiginal hstructured selected
    _ = (s : ℝ) := by simp

/-- A term in the exact two-group expansion. Both selected positions
remain explicit, so that only the second group need supply a centered window. -/
def comparisonPairTerm {s : ℕ} (original structured original' structured' : Fin s → ℂ)
    (selected selected' : Fin s) : ℂ :=
  comparisonTerm original structured selected *
    conj (comparisonTerm original' structured' selected')

/-- Paper: b:aut-comparison. The Type-II product is the exact
double sum over the two selected original positions, with no extra labels. -/
theorem comparisonDifference_mul_conj_eq_sum {s : ℕ}
    (original structured original' structured' : Fin s → ℂ) :
    comparisonDifference original structured * conj (comparisonDifference original' structured') =
      ∑ selected, ∑ selected',
        comparisonPairTerm original structured original' structured' selected selected' := by
  rw [comparisonDifference_eq_sum, comparisonDifference_eq_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro selected _
  rw [Finset.mul_sum]
  rfl

/-- Paper: b:aut-comparison. Each two-group terminal product is
unit bounded, including the first group's ordinary balanced terminal row. -/
theorem norm_comparisonPairTerm_le_one {s : ℕ}
    (original structured original' structured' : Fin s → ℂ)
    (horiginal : ∀ j, ‖original j‖ ≤ 1) (hstructured : ∀ j, ‖structured j‖ ≤ 1)
    (horiginal' : ∀ j, ‖original' j‖ ≤ 1) (hstructured' : ∀ j, ‖structured' j‖ ≤ 1)
    (selected selected' : Fin s) :
    ‖comparisonPairTerm original structured original' structured' selected selected'‖ ≤ 1 := by
  rw [comparisonPairTerm, norm_mul, Complex.norm_conj]
  have hfirst := norm_comparisonTerm_le_one original structured horiginal hstructured selected
  have hsecond := norm_comparisonTerm_le_one original' structured' horiginal' hstructured' selected'
  simpa only [one_mul] using mul_le_mul hfirst hsecond (norm_nonneg _) zero_le_one

/-- Paper: b:aut-comparison. The two-group telescoping expansion
has total absolute mass at most the square of the original position count. -/
theorem sum_norm_comparisonPairTerm_le {s : ℕ}
    (original structured original' structured' : Fin s → ℂ)
    (horiginal : ∀ j, ‖original j‖ ≤ 1) (hstructured : ∀ j, ‖structured j‖ ≤ 1)
    (horiginal' : ∀ j, ‖original' j‖ ≤ 1) (hstructured' : ∀ j, ‖structured' j‖ ≤ 1) :
    ∑ selected, ∑ selected',
      ‖comparisonPairTerm original structured original' structured' selected selected'‖ ≤
      (s : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _selected : Fin s, ∑ _selected' : Fin s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro selected _
      exact Finset.sum_le_sum fun selected' _ =>
        norm_comparisonPairTerm_le_one original structured original' structured'
          horiginal hstructured horiginal' hstructured' selected selected'
    _ = (s : ℝ) ^ 2 := by simp [pow_two]

end
end GelfondSarnak.Automata
