module

public import GelfondSarnak.Transfer.PolynomialOriginalRanges
public import GelfondSarnak.Transfer.BilinearExceptions

@[expose] public section

/-! # The original Type-II diagonal and its unchanged pair density -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Filter Parameters

/-- The literal diagonal in the original dyadic multiplier interval. -/
def typeIIDiagonal (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico M (2 * M)).diag

/-- Paper: b:sp-II, b:sp-inner. Membership in the original diagonal uses the actual interval and
equality of the original multipliers. -/
theorem mem_typeIIDiagonal (M first second : ℕ) :
    (first, second) ∈ typeIIDiagonal M ↔
      first ∈ Finset.Ico M (2 * M) ∧ first = second := by
  simp only [typeIIDiagonal, Finset.mem_diag]

/-- Paper: b:sp-II. Every diagonal atom belongs to the unchanged original multiplier-pair box. -/
theorem typeIIDiagonal_subset (M : ℕ) :
    typeIIDiagonal M ⊆ (Finset.Ico M (2 * M)) ×ˢ (Finset.Ico M (2 * M)) := by
  intro pair hpair
  have h := Finset.mem_diag.mp hpair
  exact Finset.mem_product.mpr ⟨h.1, h.2 ▸ h.1⟩

/-- Paper: b:sp-II, b:sp-inner. The actual original diagonal contains exactly M pairs, including the
empty-box case M=0. -/
theorem typeIIDiagonal_card (M : ℕ) : (typeIIDiagonal M).card = M := by
  simp only [typeIIDiagonal, Finset.diag_card, Nat.card_Ico]
  omega

/-- Paper: b:sp-II. For original interval pairs, deleting precisely the diagonal means that the two
original multipliers are distinct. -/
theorem not_mem_typeIIDiagonal_iff {M first second : ℕ}
    (hfirst : first ∈ Finset.Ico M (2 * M)) :
    (first, second) ∉ typeIIDiagonal M ↔ first ≠ second := by
  rw [mem_typeIIDiagonal]
  simp only [hfirst, true_and]

/-- Paper: b:sp-II. The unchanged density of the diagonal in the original M-by-M pair box is exactly
1/M. -/
theorem typeIIDiagonal_density {M : ℕ} (hM : 0 < M) :
    ((typeIIDiagonal M).card : ℝ) / (M : ℝ) ^ 2 = 1 / (M : ℝ) := by
  rw [typeIIDiagonal_card]
  have hMreal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hMreal]

/-- Paper: b:sp-II, b:mb-scalechecks. Every actual multiplier-length lower bound supplies the
corresponding original diagonal power density. -/
theorem typeIIDiagonal_card_le_power {M : ℕ} {N exponent : ℝ}
    (hN : 0 < N) (hscale : N ^ exponent ≤ (M : ℝ)) :
    ((typeIIDiagonal M).card : ℝ) ≤ (M : ℝ) ^ 2 * N ^ (-exponent) := by
  have hM : (0 : ℝ) < M := (Real.rpow_pos_of_pos hN _).trans_le hscale
  have hinv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN _) hscale
  rw [one_div, one_div, ← Real.rpow_neg hN.le] at hinv
  rw [typeIIDiagonal_card]
  calc
    (M : ℝ) = (M : ℝ) ^ 2 * (M : ℝ)⁻¹ := by field_simp [hM.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)

/-- Paper: b:sp-II, b:sp-scalar. The original upper-test length bound makes diagonal pairs
negligible at every weaker prescribed lower-test exponent. -/
theorem typeIIDiagonal_slope_density {M : ℕ} {N C omega : ℝ}
    (hN : 1 ≤ N) (hscale : N ^ (5000 * C) ≤ (M : ℝ))
    (hbudget : 30 * omega ≤ 5000 * C) :
    ((typeIIDiagonal M).card : ℝ) ≤ (M : ℝ) ^ 2 * N ^ (-(30 * omega)) := by
  apply (typeIIDiagonal_card_le_power (zero_lt_one.trans_le hN) hscale).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hbudget)

/-- Paper: b:sp-II. The actual factor-four multiplier range gives a fixed positive diagonal density
saving on the original product scale. -/
theorem eventually_typeIIDiagonal_outer_density {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, ∀ M : ℕ,
      X ^ b / 4 ≤ (M : ℝ) → (M : ℝ) ≤ 4 * X ^ (1 - b) →
        ((typeIIDiagonal M).card : ℝ) ≤ (M : ℝ) ^ 2 * X ^ (-(b / 2)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_original_bilinear_ranges hb]
    with X hX hrange
  intro M hMlow hMhigh
  exact typeIIDiagonal_card_le_power (zero_lt_one.trans_le hX) (hrange M hMlow hMhigh).1

/-- Paper: b:sp-II. Adjoining the actual original diagonal to an existing original bad-pair set
costs only the sum of their original densities. -/
theorem typeIIDiagonal_union_card {M : ℕ} (bad : Finset (ℕ × ℕ))
    {N exponent constant : ℝ} (hN : 0 < N) (hscale : N ^ exponent ≤ (M : ℝ))
    (hbad : (bad.card : ℝ) ≤ (M : ℝ) ^ 2 * (constant * N ^ (-exponent))) :
    ((typeIIDiagonal M ∪ bad).card : ℝ) ≤
      (M : ℝ) ^ 2 * ((constant + 1) * N ^ (-exponent)) := by
  have hunion : ((typeIIDiagonal M ∪ bad).card : ℝ) ≤
      ((typeIIDiagonal M).card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast Finset.card_union_le (typeIIDiagonal M) bad
  apply hunion.trans
  have hdiag := typeIIDiagonal_card_le_power hN hscale
  nlinarith

/-- The actual two-group multiplier reader, with the second group retained as reference. -/
def twoGroupMultiplier (first second : ℕ) (group : Fin 2) : ℕ :=
  if group = 0 then first else second

/-- Paper: b:sp-II. The original two distinct multipliers identify the group index uniquely. -/
theorem twoGroupMultiplier_injective {first second : ℕ} (hne : first ≠ second) :
    Function.Injective (twoGroupMultiplier first second) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [twoGroupMultiplier]

/-- Paper: b:sp-II, b:mb-slopeleading. Outside the actual diagonal, multiplier equality is exactly
group equality. -/
theorem twoGroupMultiplier_eq_iff {first second : ℕ} (hne : first ≠ second) (i j : Fin 2) :
    twoGroupMultiplier first second i = twoGroupMultiplier first second j ↔ i = j :=
  (twoGroupMultiplier_injective hne).eq_iff

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The same exact group classification holds after
the original multipliers are cast into the real slope polynomials. -/
theorem twoGroupMultiplier_real_eq_iff {first second : ℕ} (hne : first ≠ second) (i j : Fin 2) :
    (twoGroupMultiplier first second i : ℝ) = (twoGroupMultiplier first second j : ℝ) ↔ i = j := by
  rw [Nat.cast_inj, twoGroupMultiplier_eq_iff hne]

/-- Paper: b:mb-slopeleading. The original Fin-2 multiplier reader agrees exactly with the
lower-test family's reference-group Boolean convention. -/
theorem twoGroupMultiplier_eq_sameGroup (first second : ℕ) (i : Fin 2) :
    (twoGroupMultiplier first second i : ℝ) =
      if decide (i = 1) then (second : ℝ) else (first : ℝ) := by
  fin_cases i <;> simp [twoGroupMultiplier]

/-- Paper: b:sp-II. Both original interval multipliers are nonzero, independently of the subsequent
diagonal deletion. -/
theorem twoGroupMultiplier_real_ne_zero {M first second : ℕ} (hM : 1 ≤ M)
    (hfirst : first ∈ Finset.Ico M (2 * M)) (hsecond : second ∈ Finset.Ico M (2 * M))
    (i : Fin 2) : (twoGroupMultiplier first second i : ℝ) ≠ 0 := by
  have hfirstPos : 0 < first := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hfirst).1
  have hsecondPos : 0 < second := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hsecond).1
  fin_cases i
  · change (first : ℝ) ≠ 0
    exact_mod_cast hfirstPos.ne'
  · change (second : ℝ) ≠ 0
    exact_mod_cast hsecondPos.ne'

end GelfondSarnak.Transfer
