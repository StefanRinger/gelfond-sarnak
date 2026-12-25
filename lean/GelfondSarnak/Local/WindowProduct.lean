module

public import GelfondSarnak.Local.CircleWindow

@[expose] public section

/-! # Linear boundary costs for arbitrary finite products of digit windows -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Products of unit-disc factors obey the exact telescoping norm bound. -/
theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have has (j : ι) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have hbs (j : ι) (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    have hprod : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hbs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖(a i - b i) * (∏ j ∈ s, b j) +
          a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)‖ := by congr 1; ring
      _ ≤ ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ +
          ‖a i‖ * ‖(∏ j ∈ s, a j) - ∏ j ∈ s, b j‖ := by
        simpa only [norm_mul] using norm_add_le
          ((a i - b i) * (∏ j ∈ s, b j))
          (a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j))
      _ ≤ ‖a i - b i‖ * 1 + 1 * ∑ j ∈ s, ‖a j - b j‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        · exact mul_le_mul (ha i (Finset.mem_insert_self _ _)) (ih has hbs)
            (norm_nonneg _) (by norm_num)
      _ = _ := by ring

/-- Paper: lower elimination in b:local-window.
Haar translation errors of finite products add linearly in the original grids. -/
theorem integral_norm_windowProduct_sub_translate_le {ι : Type*} (s : Finset ι)
    (q Q : ι → ℕ) (hQ : ∀ i ∈ s, 0 < Q i) (w : ι → ℕ → ℝ)
    (offset shift : ι → ℝ) :
    (∫ x : UnitAddCircle,
      ‖(∏ i ∈ s, circleWindow (q i) (Q i) (w i) (x + (offset i : UnitAddCircle))) -
        ∏ i ∈ s, circleWindow (q i) (Q i) (w i)
          (x + ((offset i + shift i : ℝ) : UnitAddCircle))‖) ≤
      ∑ i ∈ s, 4 * (Q i : ℝ) * |shift i| := by
  let a (i : ι) (x : UnitAddCircle) :=
    circleWindow (q i) (Q i) (w i) (x + (offset i : UnitAddCircle))
  let b (i : ι) (x : UnitAddCircle) :=
    circleWindow (q i) (Q i) (w i) (x + ((offset i + shift i : ℝ) : UnitAddCircle))
  have ha (i : ι) : Integrable (a i) :=
    (integrable_circleWindow (q i) (Q i) (w i)).comp_add_right _
  have hb (i : ι) : Integrable (b i) :=
    (integrable_circleWindow (q i) (Q i) (w i)).comp_add_right _
  have hpa : Integrable (fun x => ∏ i ∈ s, a i x) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact (Finset.measurable_prod _ fun i _ =>
        (measurable_circleWindow (q i) (Q i) (w i)).comp
          (measurable_id.add_const _)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      simp only [a, norm_prod, norm_circleWindow, Finset.prod_const_one, le_refl]
  have hpb : Integrable (fun x => ∏ i ∈ s, b i x) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact (Finset.measurable_prod _ fun i _ =>
        (measurable_circleWindow (q i) (Q i) (w i)).comp
          (measurable_id.add_const _)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      simp only [b, norm_prod, norm_circleWindow, Finset.prod_const_one, le_refl]
  change (∫ x, ‖(∏ i ∈ s, a i x) - ∏ i ∈ s, b i x‖) ≤ _
  calc
    _ ≤ ∫ x, ∑ i ∈ s, ‖a i x - b i x‖ := by
      apply integral_mono (hpa.sub hpb).norm
        (integrable_finset_sum s fun i _ => ((ha i).sub (hb i)).norm)
      intro x
      exact norm_prod_sub_prod_le_sum s _ _ (by intro i _; simp [a])
        (by intro i _; simp [b])
    _ = ∑ i ∈ s, ∫ x, ‖a i x - b i x‖ := integral_finsetSum s
      (fun i _ => ((ha i).sub (hb i)).norm)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have heq : (fun x => ‖a i x - b i x‖) =
          (fun x : UnitAddCircle => ‖circleWindow (q i) (Q i) (w i) x -
            circleWindow (q i) (Q i) (w i) (x + (shift i : UnitAddCircle))‖) ∘
              (fun x => x + (offset i : UnitAddCircle)) := by
        funext x
        simp only [a, b, Function.comp_apply, AddCircle.coe_add, add_assoc]
      rw [heq]
      change (∫ x, (fun y : UnitAddCircle => ‖circleWindow (q i) (Q i) (w i) y -
        circleWindow (q i) (Q i) (w i) (y + (shift i : UnitAddCircle))‖)
          (x + (offset i : UnitAddCircle))) ≤ _
      exact (integral_add_right_eq_self
        (fun y : UnitAddCircle => ‖circleWindow (q i) (Q i) (w i) y -
          circleWindow (q i) (Q i) (w i) (y + (shift i : UnitAddCircle))‖)
        (offset i : UnitAddCircle)).le.trans
          (integral_norm_circleWindow_sub_translate_le (hQ i hi) (q i) (w i) (shift i))

end GelfondSarnak.Local
