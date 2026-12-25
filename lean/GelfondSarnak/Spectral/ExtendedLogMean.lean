import GelfondSarnak.Spectral.UniformFibres
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Extended logarithmic means and their finite truncations

The extended mean is the difference of the genuine positive and negative
Lebesgue integrals of `ENNReal.log`. In particular, a zero contributes
minus infinity to the logarithm. No integrability of the negative part
is assumed. Monotone convergence identifies that negative integral with
the increasing supremum of the losses of the finite real truncations.

This supplies the analytic input needed by the compactness argument in
`UniformFibres`, including the case of an extended mean equal to minus
infinity.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ENNReal Topology

/-- Paper: e:uniform-fibres. The extended logarithmic mean is the
positive-part Lebesgue integral minus the negative-part Lebesgue integral.
For continuous functions on a compact space with a finite measure, its
positive part is finite; its negative part may be infinite. -/
def extendedLogMean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) : EReal :=
  (∫⁻ x, (ENNReal.log (ENNReal.ofReal ‖f x‖)).toENNReal ∂μ).toEReal -
    (∫⁻ x, (-ENNReal.log (ENNReal.ofReal ‖f x‖)).toENNReal ∂μ).toEReal

/-- Paper: e:uniform-fibres. At a nonzero phase value, logarithmic
truncation is exactly the maximum of the real logarithm and `-J`. -/
theorem truncatedLogValue_eq_max_log (J : ℕ) {z : ℂ} (hz : z ≠ 0) :
    truncatedLogValue J z = max (Real.log ‖z‖) (-(J : ℝ)) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases h : Real.exp (-(J : ℝ)) ≤ ‖z‖
  · rw [truncatedLogValue, max_eq_left h,
      max_eq_left ((Real.le_log_iff_exp_le hzpos).mpr h)]
  · have h' : ‖z‖ ≤ Real.exp (-(J : ℝ)) := le_of_not_ge h
    rw [truncatedLogValue, max_eq_right h', Real.log_exp,
      max_eq_right ((Real.log_le_iff_le_exp hzpos).mpr h')]

/-- Paper: e:uniform-fibres. The zeroth truncation is the nonnegative
part of the extended logarithm, also at a zero phase value. -/
theorem extendedLog_positive_part (z : ℂ) :
    (ENNReal.log (ENNReal.ofReal ‖z‖)).toENNReal =
      ENNReal.ofReal (truncatedLogValue 0 z) := by
  by_cases hz : z = 0
  · subst z
    simp [truncatedLogValue]
  · rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hz),
      EReal.real_coe_toENNReal, truncatedLogValue_eq_max_log 0 hz]
    simp

/-- Paper: e:uniform-fibres. The zeroth logarithmic truncation is
nonnegative. -/
theorem truncatedLogValue_zero_nonneg (z : ℂ) : 0 ≤ truncatedLogValue 0 z := by
  simp only [truncatedLogValue, Nat.cast_zero, neg_zero, Real.exp_zero]
  exact Real.log_nonneg (le_max_right ‖z‖ 1)

/-- Paper: e:uniform-fibres. The true negative part of the extended
logarithm is the increasing supremum of the truncation losses. The
identity includes an infinite negative part at `z = 0`. -/
theorem extendedLog_negative_part_eq_iSup (z : ℂ) :
    (-ENNReal.log (ENNReal.ofReal ‖z‖)).toENNReal =
      ⨆ J : ℕ, ENNReal.ofReal (truncatedLogValue 0 z - truncatedLogValue J z) := by
  by_cases hz : z = 0
  · subst z
    have hzero (J : ℕ) : truncatedLogValue J 0 = -(J : ℝ) := by
      simp only [truncatedLogValue, norm_zero,
        max_eq_right (Real.exp_pos _).le, Real.log_exp]
    simp only [norm_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.neg_bot, EReal.toENNReal_top, hzero, Nat.cast_zero, neg_zero,
      zero_sub, neg_neg, ENNReal.ofReal_natCast, ENNReal.iSup_natCast]
  · rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hz),
      ← EReal.coe_neg, EReal.real_coe_toENNReal]
    simp_rw [truncatedLogValue_eq_max_log _ hz]
    simp only [Nat.cast_zero, neg_zero]
    apply le_antisymm
    · obtain ⟨J, hJ⟩ := exists_nat_gt (-Real.log ‖z‖)
      have hJ' : -(J : ℝ) ≤ Real.log ‖z‖ := by linarith
      apply le_iSup_of_le J
      rw [max_eq_left hJ']
      by_cases hlog : 0 ≤ Real.log ‖z‖
      · rw [max_eq_left hlog, sub_self,
          ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hlog), ENNReal.ofReal_zero]
      · rw [max_eq_right (le_of_not_ge hlog), zero_sub]
    · apply iSup_le
      intro J
      by_cases hlog : 0 ≤ Real.log ‖z‖
      · rw [max_eq_left hlog,
          ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_max_left _ _))]
        exact bot_le
      · apply ENNReal.ofReal_le_ofReal
        rw [max_eq_right (le_of_not_ge hlog), zero_sub]
        exact neg_le_neg (le_max_left _ _)

/-- Paper: e:uniform-fibres. Monotone convergence identifies the genuine
negative logarithmic integral with the supremum of the finite integral
losses. No finite negative logarithmic moment is required. -/
theorem lintegral_extendedLog_negative_eq_iSup {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℂ) (hf : Continuous f) :
    (∫⁻ x, (-ENNReal.log (ENNReal.ofReal ‖f x‖)).toENNReal ∂μ) =
      ⨆ J : ℕ, ENNReal.ofReal
        ((∫ x, truncatedLogValue 0 (f x) ∂μ) -
          ∫ x, truncatedLogValue J (f x) ∂μ) := by
  have hint (J : ℕ) : Integrable (fun x => truncatedLogValue J (f x)) μ :=
    ((continuous_truncatedLogValue J).comp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫⁻ x, ⨆ J : ℕ,
        ENNReal.ofReal (truncatedLogValue 0 (f x) - truncatedLogValue J (f x)) ∂μ :=
      lintegral_congr (fun x => extendedLog_negative_part_eq_iSup (f x))
    _ = ⨆ J : ℕ, ∫⁻ x,
        ENNReal.ofReal (truncatedLogValue 0 (f x) - truncatedLogValue J (f x)) ∂μ := by
      apply lintegral_iSup
      · intro J
        exact (((continuous_truncatedLogValue 0).comp hf).sub
          ((continuous_truncatedLogValue J).comp hf)).measurable.ennreal_ofReal
      · intro J K hJK x
        exact ENNReal.ofReal_le_ofReal
          (sub_le_sub_left (truncatedLogValue_antitone (f x) hJK) _)
    _ = _ := by
      apply iSup_congr
      intro J
      have hdiff : Integrable (fun x =>
          truncatedLogValue 0 (f x) - truncatedLogValue J (f x)) μ :=
        (hint 0).sub (hint J)
      rw [← ofReal_integral_eq_lintegral_ofReal hdiff
        (Filter.Eventually.of_forall (fun x =>
          sub_nonneg.mpr (truncatedLogValue_antitone (f x) (Nat.zero_le J)))),
        integral_sub (hint 0) (hint J)]

/-- Paper: e:uniform-fibres. On a compact space with a finite measure,
the positive part of the true logarithmic mean is the ordinary integral
of the zeroth truncation. The negative part remains extended. -/
theorem extendedLogMean_eq_zero_truncation_sub {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℂ) (hf : Continuous f) :
    extendedLogMean μ f =
      (∫ x, truncatedLogValue 0 (f x) ∂μ : ℝ) -
        (∫⁻ x, (-ENNReal.log (ENNReal.ofReal ‖f x‖)).toENNReal ∂μ).toEReal := by
  have hint : Integrable (fun x => truncatedLogValue 0 (f x)) μ :=
    ((continuous_truncatedLogValue 0).comp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpos : 0 ≤ ∫ x, truncatedLogValue 0 (f x) ∂μ :=
    integral_nonneg (fun x => truncatedLogValue_zero_nonneg (f x))
  unfold extendedLogMean
  simp_rw [extendedLog_positive_part]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x => truncatedLogValue_zero_nonneg (f x))),
    EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast hpos)]

private theorem ereal_sub_ofReal_sub (A b : ℝ) (hb : b ≤ A) :
    (A : EReal) - (ENNReal.ofReal (A - b)).toEReal = (b : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast sub_nonneg.mpr hb),
    ← EReal.coe_sub]
  congr 1
  ring

/-- Paper: e:uniform-fibres. A strict bound on the actual extended
logarithmic mean is equivalent to a strict bound on some finite real
truncation. The forward implication uses monotone convergence and remains
valid when the extended mean is minus infinity. -/
theorem extendedLogMean_lt_iff_exists_truncation {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℂ) (hf : Continuous f) (a : ℝ) :
    extendedLogMean μ f < (a : EReal) ↔
      ∃ J : ℕ, (∫ x, truncatedLogValue J (f x) ∂μ) < a := by
  let F : ℕ → ℝ := fun J => ∫ x, truncatedLogValue J (f x) ∂μ
  have hint (J : ℕ) : Integrable (fun x => truncatedLogValue J (f x)) μ :=
    ((continuous_truncatedLogValue J).comp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF (J : ℕ) : F J ≤ F 0 :=
    integral_mono (hint J) (hint 0)
      (fun x => truncatedLogValue_antitone (f x) (Nat.zero_le J))
  rw [extendedLogMean_eq_zero_truncation_sub μ f hf,
    lintegral_extendedLog_negative_eq_iSup μ f hf]
  change (F 0 : EReal) - (⨆ J : ℕ, ENNReal.ofReal (F 0 - F J)).toEReal < a ↔
    ∃ J : ℕ, F J < a
  constructor
  · intro h
    by_contra hn
    have hlow : ∀ J : ℕ, a ≤ F J := by simpa only [not_exists, not_lt] using hn
    have hsup : (⨆ J : ℕ, ENNReal.ofReal (F 0 - F J)) ≤
        ENNReal.ofReal (F 0 - a) :=
      iSup_le (fun J => ENNReal.ofReal_le_ofReal (sub_le_sub_left (hlow J) _))
    have hbound : (a : EReal) ≤
        (F 0 : EReal) - (⨆ J : ℕ, ENNReal.ofReal (F 0 - F J)).toEReal := by
      rw [← ereal_sub_ofReal_sub (F 0) a (hlow 0)]
      exact EReal.sub_le_sub le_rfl
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsup)
    exact (not_lt_of_ge hbound) h
  · rintro ⟨J, hJ⟩
    have hbound : (F 0 : EReal) -
        (⨆ K : ℕ, ENNReal.ofReal (F 0 - F K)).toEReal ≤ (F J : EReal) := by
      rw [← ereal_sub_ofReal_sub (F 0) (F J) (hF J)]
      exact EReal.sub_le_sub le_rfl
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (le_iSup (fun K : ℕ => ENNReal.ofReal (F 0 - F K)) J))
    exact hbound.trans_lt (EReal.coe_lt_coe_iff.mpr hJ)

/-- Paper: e:uniform-fibres, corrected to a common finite frequency
support. A strict actual extended logarithmic mean at every parameter of
a compact continuous coefficient family yields one positive integer
cutoff and one positive margin for every parameter. The logarithmic mean
may equal minus infinity, and no nonvanishing or negative-part
integrability assumption is imposed. -/
theorem finitePhase_extendedLogMean_uniform_gap {ι X Y : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : ι → C(X, ℂ))
    (c : Y → ι → ℂ) (hc : ∀ i, Continuous (fun y => c y i)) (a : ℝ)
    (hpoint : ∀ y, extendedLogMean μ (fun x => ∑ i : ι, c y i * χ i x) < (a : EReal)) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ y, finitePhaseLogMoment μ χ J (c y) ≤ a - 3 * γ := by
  apply finitePhaseLogMoment_uniform_gap μ χ c hc a
  intro y
  exact (extendedLogMean_lt_iff_exists_truncation μ
    (fun x => ∑ i : ι, c y i * χ i x)
    (continuous_finsetSum Finset.univ
      (fun i _ => continuous_const.mul (χ i).continuous)) a).mp (hpoint y)

end GelfondSarnak.Spectral
