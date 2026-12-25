module

public import GelfondSarnak.Local.CellValueBounds
public import GelfondSarnak.Local.WindowProduct

@[expose] public section

/-! # Original boundary budgets for products of bounded cell values

Each factor retains its own original radix, cell table and translation.
Only actual cell entries are bounded. The telescoping error is linear
in the original boundary costs, including for tables with zero entries.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:thm-window-transfer.
A product of bounded actual cell values stays in the closed unit disk. -/
theorem norm_circleCellProduct_le_one {ι : Type*} (s : Finset ι)
    (Q : ι → ℕ) (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ)
    (hbound : ∀ i ∈ s, ∀ v, v < Q i → ‖table i v‖ ≤ 1)
    (offset : ι → ℝ) (x : UnitAddCircle) :
    ‖∏ i ∈ s, circleCellValue (Q i) (table i) (x + (offset i : UnitAddCircle))‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i hi => norm_circleCellValue_le_one (hQ i hi) (table i) (hbound i hi) _)

/-- Paper: b:thm-window-transfer. Products of the actual translated cell tables are measurable. -/
theorem measurable_circleCellProduct {ι : Type*} (s : Finset ι)
    (Q : ι → ℕ) (table : ι → ℕ → ℂ) (offset : ι → ℝ) :
    Measurable (fun x : UnitAddCircle =>
      ∏ i ∈ s, circleCellValue (Q i) (table i) (x + (offset i : UnitAddCircle))) := by
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_circleCellValue (Q i) (table i)).comp (measurable_id.add_const _)

/-- Paper: b:thm-window-transfer.
Actual bounded products are Haar integrable without smoothing their cells. -/
theorem integrable_circleCellProduct {ι : Type*} (s : Finset ι)
    (Q : ι → ℕ) (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ)
    (hbound : ∀ i ∈ s, ∀ v, v < Q i → ‖table i v‖ ≤ 1) (offset : ι → ℝ) :
    Integrable (fun x : UnitAddCircle =>
      ∏ i ∈ s, circleCellValue (Q i) (table i) (x + (offset i : UnitAddCircle))) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_circleCellProduct s Q table offset).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_circleCellProduct_le_one s Q hQ table hbound offset)

/-- Paper: b:thm-window-transfer.
Translation errors add over the original finite cell population, keeping
each original grid and each actual shift. No lower bound on entries is used. -/
theorem integral_norm_circleCellProduct_sub_translate_le {ι : Type*} (s : Finset ι)
    (Q : ι → ℕ) (hQ : ∀ i ∈ s, 0 < Q i) (table : ι → ℕ → ℂ)
    (hbound : ∀ i ∈ s, ∀ v, v < Q i → ‖table i v‖ ≤ 1)
    (offset shift : ι → ℝ) :
    (∫ x : UnitAddCircle,
      ‖(∏ i ∈ s, circleCellValue (Q i) (table i) (x + (offset i : UnitAddCircle))) -
        ∏ i ∈ s, circleCellValue (Q i) (table i)
          (x + ((offset i + shift i : ℝ) : UnitAddCircle))‖) ≤
      ∑ i ∈ s, 4 * (Q i : ℝ) * |shift i| := by
  let a (i : ι) (x : UnitAddCircle) :=
    circleCellValue (Q i) (table i) (x + (offset i : UnitAddCircle))
  let b (i : ι) (x : UnitAddCircle) :=
    circleCellValue (Q i) (table i) (x + ((offset i + shift i : ℝ) : UnitAddCircle))
  have ha (i : ι) (hi : i ∈ s) : Integrable (a i) :=
    (integrable_circleCellValue (hQ i hi) (table i) (hbound i hi)).comp_add_right _
  have hb (i : ι) (hi : i ∈ s) : Integrable (b i) :=
    (integrable_circleCellValue (hQ i hi) (table i) (hbound i hi)).comp_add_right _
  have hpa : Integrable (fun x => ∏ i ∈ s, a i x) :=
    integrable_circleCellProduct s Q hQ table hbound offset
  have hpb : Integrable (fun x => ∏ i ∈ s, b i x) :=
    integrable_circleCellProduct s Q hQ table hbound (fun i => offset i + shift i)
  change (∫ x, ‖(∏ i ∈ s, a i x) - ∏ i ∈ s, b i x‖) ≤ _
  calc
    _ ≤ ∫ x, ∑ i ∈ s, ‖a i x - b i x‖ := by
      apply integral_mono (hpa.sub hpb).norm
        (integrable_finset_sum s fun i hi => ((ha i hi).sub (hb i hi)).norm)
      intro x
      exact norm_prod_sub_prod_le_sum s _ _
        (fun i hi => norm_circleCellValue_le_one (hQ i hi) (table i) (hbound i hi) _)
        (fun i hi => norm_circleCellValue_le_one (hQ i hi) (table i) (hbound i hi) _)
    _ = ∑ i ∈ s, ∫ x, ‖a i x - b i x‖ := integral_finsetSum s
      (fun i hi => ((ha i hi).sub (hb i hi)).norm)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have heq : (fun x => ‖a i x - b i x‖) =
          (fun x : UnitAddCircle => ‖circleCellValue (Q i) (table i) x -
            circleCellValue (Q i) (table i) (x + (shift i : UnitAddCircle))‖) ∘
              (fun x => x + (offset i : UnitAddCircle)) := by
        funext x
        simp only [a, b, Function.comp_apply, AddCircle.coe_add, add_assoc]
      rw [heq]
      change (∫ x, (fun y : UnitAddCircle => ‖circleCellValue (Q i) (table i) y -
        circleCellValue (Q i) (table i) (y + (shift i : UnitAddCircle))‖)
          (x + (offset i : UnitAddCircle))) ≤ _
      exact (integral_add_right_eq_self
        (fun y : UnitAddCircle => ‖circleCellValue (Q i) (table i) y -
          circleCellValue (Q i) (table i) (y + (shift i : UnitAddCircle))‖)
        (offset i : UnitAddCircle)).le.trans
          (integral_norm_circleCellValue_sub_translate_le (hQ i hi)
            (table i) (hbound i hi) (shift i))

end GelfondSarnak.Local
