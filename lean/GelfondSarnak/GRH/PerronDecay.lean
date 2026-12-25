import GelfondSarnak.GRH.PerronKernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integrable decay for the sublinear Perron strip

The fixed vertical growth exponent `4/5` combines with the two factors
in the triangular kernel to give an integrable majorant. Horizontal
segments decay with the explicit exponent `-6/5`.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace GelfondSarnak.GRH

noncomputable section

/-- The height majorant after multiplying sublinear growth by the Perron kernel. -/
def perronHeightMajorant (height : ℝ) : ℝ :=
  (2 + |height|) ^ (4 / 5 : ℝ) / (1 + height ^ 2)

/-- Paper: a:grh-progression. A global comparison with an integrable
Japanese-bracket power, with an explicit constant. -/
theorem perronHeightMajorant_le (height : ℝ) :
    perronHeightMajorant height ≤
      (8 : ℝ) ^ (2 / 5 : ℝ) * (1 + height ^ 2) ^ (-3 / 5 : ℝ) := by
  have hbase : 0 < 1 + height ^ 2 := by positivity
  have hsquare : (2 + |height|) ^ 2 ≤ 8 * (1 + height ^ 2) := by
    nlinarith [sq_nonneg (|height| - 2), sq_nonneg height, sq_abs height]
  have hpower : (2 + |height|) ^ (4 / 5 : ℝ) ≤
      (8 : ℝ) ^ (2 / 5 : ℝ) * (1 + height ^ 2) ^ (2 / 5 : ℝ) := by
    calc
      _ = ((2 + |height|) ^ (2 : ℕ)) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ (8 * (1 + height ^ 2)) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hsquare (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) hbase.le
  have hquotient : (1 + height ^ 2) ^ (2 / 5 : ℝ) / (1 + height ^ 2) =
      (1 + height ^ 2) ^ (-3 / 5 : ℝ) := by
    rw [← Real.rpow_sub_one hbase.ne']
    norm_num
  calc
    _ ≤ ((8 : ℝ) ^ (2 / 5 : ℝ) * (1 + height ^ 2) ^ (2 / 5 : ℝ)) /
        (1 + height ^ 2) := div_le_div_of_nonneg_right hpower hbase.le
    _ = _ := by rw [mul_div_assoc, hquotient]

/-- Paper: a:grh-progression. The fixed height majorant is continuous. -/
theorem continuous_perronHeightMajorant : Continuous perronHeightMajorant := by
  unfold perronHeightMajorant
  apply ((continuous_const.add continuous_id.abs).rpow_const
    (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 4 / 5))).div
    (continuous_const.add (continuous_id.pow 2))
  intro height
  exact (show (0 : ℝ) < 1 + height ^ 2 by positivity).ne'

/-- Paper: a:grh-progression. The triangular kernel has enough decay
for the actual sublinear-growth estimate on the shifted vertical line. -/
theorem integrable_perronHeightMajorant : Integrable perronHeightMajorant := by
  have hbase : Integrable (fun height : ℝ =>
      (1 + height ^ 2) ^ (-3 / 5 : ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := (6 / 5 : ℝ)) (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs,
      show -(6 / 5 : ℝ) / 2 = -3 / 5 by norm_num] using h
  apply (hbase.const_mul ((8 : ℝ) ^ (2 / 5 : ℝ))).mono'
    continuous_perronHeightMajorant.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro height
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold perronHeightMajorant; positivity)]
  exact perronHeightMajorant_le height

/-- The fixed finite integral controlling all shifted vertical integrals. -/
def perronHeightIntegral : ℝ := ∫ height : ℝ, perronHeightMajorant height

/-- Paper: a:grh-progression. The universal contour constant is nonnegative. -/
theorem perronHeightIntegral_nonneg : 0 ≤ perronHeightIntegral := by
  apply integral_nonneg
  intro height
  unfold perronHeightMajorant
  positivity

/-- Paper: a:grh-progression. The horizontal Perron bound tends to zero
at an explicit power rate after multiplication by vertical growth `4/5`. -/
theorem perron_horizontal_height_le {height : ℝ} (hheight : 1 ≤ height) :
    (2 + |height|) ^ (4 / 5 : ℝ) / height ^ 2 ≤
      (3 : ℝ) ^ (4 / 5 : ℝ) * height ^ (-6 / 5 : ℝ) := by
  have hpositive : 0 < height := zero_lt_one.trans_le hheight
  have hpower : (2 + |height|) ^ (4 / 5 : ℝ) ≤
      (3 : ℝ) ^ (4 / 5 : ℝ) * height ^ (4 / 5 : ℝ) := by
    rw [abs_of_pos hpositive]
    calc
      _ ≤ (3 * height) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) hpositive.le
  have hquotient : height ^ (4 / 5 : ℝ) / height ^ (2 : ℕ) =
      height ^ (-6 / 5 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hpositive]
    norm_num
  calc
    _ ≤ ((3 : ℝ) ^ (4 / 5 : ℝ) * height ^ (4 / 5 : ℝ)) / height ^ 2 :=
      div_le_div_of_nonneg_right hpower (sq_nonneg _)
    _ = _ := by rw [mul_div_assoc, hquotient]

/-- Paper: a:grh-progression. The horizontal height bound vanishes at
infinity, as required by the unbounded contour transfer. -/
theorem perron_horizontal_height_tendsto_zero :
    Tendsto (fun height : ℝ => (2 + |height|) ^ (4 / 5 : ℝ) / height ^ 2)
      atTop (𝓝 0) := by
  have hlimit : Tendsto (fun height : ℝ =>
      (3 : ℝ) ^ (4 / 5 : ℝ) * height ^ (-6 / 5 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 5)).const_mul
      ((3 : ℝ) ^ (4 / 5 : ℝ))
    simpa only [neg_div, mul_zero] using h
  apply squeeze_zero' _ _ hlimit
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with height hheight
    exact perron_horizontal_height_le hheight

end

end GelfondSarnak.GRH
