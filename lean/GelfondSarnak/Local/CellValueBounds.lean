module

public import GelfondSarnak.Local.StabilityAverage
public import GelfondSarnak.Local.CircleWindow

@[expose] public section

/-! # Stability of bounded values on the original readout cells

Only entries whose indices are strictly below the original radix are
bounded. The estimates use the same readout-change event and the same
circle boundary set as the digit-window estimates.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:thm-window-transfer.
Only actual cell entries are used by the original readout. -/
theorem norm_cellValue_le_one {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1) (x : ℝ) :
    ‖table (windowReadout Q x)‖ ≤ 1 :=
  hbound _ (windowReadout_lt hQ x)

/-- Paper: b:thm-window-transfer.
The pair error of a bounded cell table is supported on changed readouts. -/
theorem norm_cellValue_sub_le_indicator {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1) (x y : ℝ) :
    ‖table (windowReadout Q x) - table (windowReadout Q y)‖ ≤
      2 * (if windowReadout Q x ≠ windowReadout Q y then 1 else 0) := by
  by_cases h : windowReadout Q x = windowReadout Q y
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ite_true, mul_one]
    calc
      _ ≤ ‖table (windowReadout Q x)‖ + ‖table (windowReadout Q y)‖ :=
        norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_cellValue_le_one hQ table hbound x)
        (norm_cellValue_le_one hQ table hbound y)
      _ = 2 := by norm_num

/-- Paper: a:grid-stability and b:thm-window-transfer. Bounded cell values inherit the exact
original-interval stability estimate, including both translated endpoints. -/
theorem cellValue_stability_average {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1)
    (c v r : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (b : ℤ) (hb : |(b : ℝ)| ≤ B) (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q)
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r),
      |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖table (windowReadout Q
          ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + r))) -
        table (windowReadout Q
          ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + b + r)))‖ ≤
          160 * ((s : ℝ) + 1) * σ := by
  let P (t : ℤ) :=
    windowReadout Q ((Stability.perturbedAffine c v g).eval ((t : ℝ) + r)) ≠
      windowReadout Q ((Stability.perturbedAffine c v g).eval (((t + b : ℤ) : ℝ) + r))
  have hcount := Stability.window_stability_translated
    hQ hB hL hs c v r g hgdeg hσ hσone b hb hreturn hg
  have hsum : (∑ t : Fin L,
      ‖table (windowReadout Q
          ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + r))) -
        table (windowReadout Q
          ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + b + r)))‖) ≤
      2 * (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) := by
    rw [← interval_indicator_sum L P, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    simpa only [P, Int.cast_add, Int.cast_natCast] using
      norm_cellValue_sub_le_indicator (show 0 < Q by omega) table hbound
        ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + r))
        ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + b + r))
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg L))
  change (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) / L ≤ _ at hcount
  rw [div_eq_mul_inv] at hcount
  nlinarith

/-- The literal cell table evaluated at the canonical circle representative. -/
def circleCellValue (Q : ℕ) (table : ℕ → ℂ) (x : UnitAddCircle) : ℂ :=
  table (windowReadout Q (circleRepresentative x))

/-- Paper: b:thm-window-transfer.
Every real lift yields the same actual circle cell. -/
@[simp] theorem circleCellValue_coe (Q : ℕ) (table : ℕ → ℂ) (x : ℝ) :
    circleCellValue Q table (x : UnitAddCircle) = table (windowReadout Q x) := by
  simp only [circleCellValue, circleRepresentative_coe, windowReadout, Int.fract_fract]

/-- Paper: b:thm-window-transfer.
A translated circle cell agrees with the same translated real readout. -/
theorem circleCellValue_add_real (Q : ℕ) (table : ℕ → ℂ)
    (x : UnitAddCircle) (c : ℝ) :
    circleCellValue Q table (x + (c : UnitAddCircle)) =
      table (windowReadout Q (circleRepresentative x + c)) := by
  conv_lhs => rw [← coe_circleRepresentative x, ← AddCircle.coe_add, circleCellValue_coe]

/-- Paper: b:thm-window-transfer.
Bounds on actual cells suffice on the whole circle. -/
theorem norm_circleCellValue_le_one {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1) (x : UnitAddCircle) :
    ‖circleCellValue Q table x‖ ≤ 1 :=
  norm_cellValue_le_one hQ table hbound (circleRepresentative x)

/-- Paper: b:thm-window-transfer. The discontinuous cell table is measurable without any regularity
assumption on its finite list of complex entries. -/
theorem measurable_circleCellValue (Q : ℕ) (table : ℕ → ℂ) :
    Measurable (circleCellValue Q table) :=
  (measurable_of_countable table).comp
    ((measurable_windowReadout Q).comp measurable_circleRepresentative)

/-- Paper: b:thm-window-transfer.
A bounded actual cell table is Haar integrable. -/
theorem integrable_circleCellValue {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1) :
    Integrable (circleCellValue Q table) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_circleCellValue Q table).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_circleCellValue_le_one hQ table hbound)

/-- Paper: b:thm-window-transfer.
A changed cell value lies in the same original boundary set as a changed readout. -/
theorem changed_circleCellValue_mem_boundary {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (x : UnitAddCircle) (shift : ℝ)
    (hchange : circleCellValue Q table x ≠
      circleCellValue Q table (x + (shift : UnitAddCircle))) :
    x ∈ windowBoundary Q |shift| := by
  have hr : windowReadout Q (circleRepresentative x) ≠
      windowReadout Q (circleRepresentative x + shift) := by
    intro heq
    apply hchange
    rw [← coe_circleRepresentative x, ← AddCircle.coe_add]
    simp only [circleCellValue_coe, heq]
  simpa only [coe_circleRepresentative] using
    changed_readout_mem_windowBoundary hQ (circleRepresentative x) shift hr

/-- Paper: b:thm-window-transfer.
The norm of the translation error is bounded on the original boundary. -/
theorem norm_circleCellValue_sub_translate_le {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1)
    (shift : ℝ) (x : UnitAddCircle) :
    ‖circleCellValue Q table x - circleCellValue Q table (x + (shift : UnitAddCircle))‖ ≤
      (windowBoundary Q |shift|).indicator (fun _ => (2 : ℝ)) x := by
  by_cases hx : x ∈ windowBoundary Q |shift|
  · rw [indicator_of_mem hx]
    calc
      _ ≤ ‖circleCellValue Q table x‖ +
          ‖circleCellValue Q table (x + (shift : UnitAddCircle))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_circleCellValue_le_one hQ table hbound x)
        (norm_circleCellValue_le_one hQ table hbound (x + (shift : UnitAddCircle)))
      _ = 2 := by norm_num
  · rw [indicator_of_notMem hx]
    have heq : circleCellValue Q table x =
        circleCellValue Q table (x + (shift : UnitAddCircle)) := by
      by_contra hn
      exact hx (changed_circleCellValue_mem_boundary hQ table x shift hn)
    simp only [heq, sub_self, norm_zero, le_refl]

/-- Paper: b:thm-window-transfer.
Arbitrary bounded cell values have the same linear Haar translation cost,
with the original radix and the actual real shift. -/
theorem integral_norm_circleCellValue_sub_translate_le {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1) (shift : ℝ) :
    (∫ x : UnitAddCircle,
      ‖circleCellValue Q table x - circleCellValue Q table (x + (shift : UnitAddCircle))‖) ≤
      4 * (Q : ℝ) * |shift| := by
  have hf := integrable_circleCellValue hQ table hbound
  have hb := measurable_windowBoundary Q |shift|
  calc
    _ ≤ ∫ x : UnitAddCircle,
        (windowBoundary Q |shift|).indicator (fun _ => (2 : ℝ)) x := by
      apply integral_mono (hf.sub (hf.comp_add_right (shift : UnitAddCircle))).norm
        ((integrable_const (2 : ℝ)).indicator hb)
      exact norm_circleCellValue_sub_translate_le hQ table hbound shift
    _ = volume.real (windowBoundary Q |shift|) * 2 := by
      rw [integral_indicator hb, setIntegral_const]
      simp only [smul_eq_mul, measureReal_def]
    _ ≤ (2 * (Q : ℝ) * |shift|) * 2 :=
      mul_le_mul_of_nonneg_right (volume_windowBoundary_le Q (abs_nonneg shift)) (by norm_num)
    _ = _ := by ring

end GelfondSarnak.Local
