/- Adapted from `LambertDigits`: LargeHeightLRemainder.lean. Commit
c71cbfc0124c4b0a50bb669d94f092af56ac11f6; Apache-2.0. See THIRD_PARTY.md. -/
import GelfondSarnak.GRH.Periodic
import GelfondSarnak.PrimeInputs.GRHStatement
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Periodic remainder and its Mellin continuation

The mean is not set to zero. This allows principal and nonprincipal
characters to be treated in the same argument.
-/

set_option autoImplicit false

noncomputable section
open Finset Filter MeasureTheory Set
open scoped BigOperators Topology

namespace GelfondSarnak.GRH

def charMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  periodsMean q (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod q))

def charPartialSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q)

def charSumsRemainder {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  if 1 < x then charPartialSum χ x - (x : ℂ) * charMean χ else 0

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem char_shift_periodic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Function.Periodic (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod q)) q := by
  intro n
  simp [Nat.cast_add, add_assoc, add_comm, add_left_comm]

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem charPartialSum_eq_range {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    charPartialSum χ x = ∑ n ∈ Finset.range ⌊x⌋₊, χ ((n + 1 : ℕ) : ZMod q) := by
  have h (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)) =
      ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  exact h ⌊x⌋₊

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_char_mean_le_one {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) :
    ‖charMean χ‖ ≤ 1 :=
  norm_periods_mean_le_one hq (fun _ => χ.norm_le_one _)

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_charPartialSum_sub_mean_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖charPartialSum χ x - (x : ℂ) * charMean χ‖ ≤ 2 * (q : ℝ) + 1 := by
  rw [charPartialSum_eq_range]
  exact norm_periodic_real_sum_sub_mean_le hq (char_shift_periodic χ)
    (fun _ => χ.norm_le_one _) hx

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_char_sums_remainder_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖charSumsRemainder χ x‖ ≤ 2 * (q : ℝ) + 1 := by
  by_cases hx : 1 < x
  · rw [charSumsRemainder, if_pos hx]
    exact norm_charPartialSum_sub_mean_le hq χ (zero_le_one.trans hx.le)
  · simp [charSumsRemainder, hx]
    positivity

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem measurable_char_sums_remainder {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (charSumsRemainder χ) := by
  have hp : Measurable (charPartialSum χ) :=
    (measurable_of_countable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q))).comp
      measurable_id.nat_floor
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (hp.sub (Complex.measurable_ofReal.mul_const _)) measurable_const

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem locally_integrable_on_char_sums_remainder {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn (charSumsRemainder χ) (Set.Ioi (0 : ℝ)) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro K hK hcompact
  have hc : Integrable (fun _x : ℝ => 2 * (q : ℝ) + 1) (volume.restrict K) :=
    integrableOn_const hcompact.measure_ne_top
  exact hc.mono' (measurable_char_sums_remainder χ).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun x => norm_char_sums_remainder_le hq χ x)

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem char_sums_remainder_is_big_o_top {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) :
    charSumsRemainder χ =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (2 * (q : ℝ) + 1)
  filter_upwards [] with x
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using norm_char_sums_remainder_le hq χ x

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem char_sums_remainder_is_big_o_zero {q : ℕ}
    (χ : DirichletCharacter ℂ q) (b : ℝ) :
    charSumsRemainder χ =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  apply Asymptotics.IsBigO.of_bound 0
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear] with x hx
  simp [charSumsRemainder, not_lt.mpr hx.le]

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem mellin_convergent_char_sums_remainder {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (charSumsRemainder χ) (-s) := by
  apply mellinConvergent_of_isBigO_rpow (locally_integrable_on_char_sums_remainder hq χ)
    (char_sums_remainder_is_big_o_top hq χ) (by simpa using neg_neg_of_pos hs)
    (char_sums_remainder_is_big_o_zero χ (-s.re - 1))
  simp only [Complex.neg_re]
  linarith

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem differentiable_at_mellin_char_sums_remainder {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin (charSumsRemainder χ) (-z)) s := by
  have hm := mellin_differentiableAt_of_isBigO_rpow
    (locally_integrable_on_char_sums_remainder hq χ) (char_sums_remainder_is_big_o_top hq χ)
    (s := -s) (by simpa using neg_neg_of_pos hs)
    (char_sums_remainder_is_big_o_zero χ (-s.re - 1)) (by simp only [Complex.neg_re]; linarith)
  exact hm.comp s differentiableAt_id.neg

def lAbelExtension {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  charMean χ * s / (s - 1) + s * mellin (charSumsRemainder χ) (-s)

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem differentiable_at_l_abel_extension {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (lAbelExtension χ) s := by
  unfold lAbelExtension
  have hid : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  exact ((hid.const_mul (charMean χ)).div
    (hid.sub_const (1 : ℂ)) (sub_ne_zero.mpr hs1)).add
      (hid.mul (differentiable_at_mellin_char_sums_remainder hq χ hs))

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem mellin_char_sums_remainder_eq_integral {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (charSumsRemainder χ) (-s) =
      ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) *
        (charPartialSum χ x - (x : ℂ) * charMean χ) := by
  have hf : (fun x : ℝ => (x : ℂ) ^ (-s - 1) • charSumsRemainder χ x) =
      (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1) *
        (charPartialSum χ x - (x : ℂ) * charMean χ)) := by
    funext x
    by_cases hx : 1 < x <;> simp [charSumsRemainder, Set.indicator, hx, smul_eq_mul]
  rw [mellin, hf, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem integrableOn_charRest_kernel {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) *
      (charPartialSum χ x - (x : ℂ) * charMean χ)) (Set.Ioi (1 : ℝ)) := by
  have hh := (mellin_convergent_char_sums_remainder hq χ hs).mono_set
    (Set.Ioi_subset_Ioi zero_le_one)
  apply hh.congr_fun _ measurableSet_Ioi
  intro x hx
  have hx1 : 1 < x := hx
  simp [charSumsRemainder, hx1, smul_eq_mul]

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_mellin_char_sums_remainder_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    ‖mellin (charSumsRemainder χ) (-s)‖ ≤ (2 * (q : ℝ) + 1) / s.re := by
  rw [mellin_char_sums_remainder_eq_integral]
  have hexp : -s.re - 1 < -1 := by linarith
  have hi : IntegrableOn (fun x : ℝ => (2 * (q : ℝ) + 1) * x ^ (-s.re - 1))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  calc
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), (2 * (q : ℝ) + 1) * x ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact (mul_le_mul_of_nonneg_left (norm_charPartialSum_sub_mean_le hq χ hx0.le)
        (Real.rpow_nonneg hx0.le _)).trans_eq (mul_comm _ _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [hs.ne']
      <;> ring

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem norm_l_abel_extension_le {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    ‖lAbelExtension χ s‖ ≤
      ‖s‖ * (1 / ‖s - 1‖ + (2 * (q : ℝ) + 1) / s.re) := by
  unfold lAbelExtension
  calc
    _ ≤ ‖charMean χ * s / (s - 1)‖ + ‖s * mellin (charSumsRemainder χ) (-s)‖ :=
      norm_add_le _ _
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * ((2 * (q : ℝ) + 1) / s.re) := by
      rw [norm_div, norm_mul, norm_mul]
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_char_mean_le_one hq χ)
      · exact mul_le_mul_of_nonneg_left (norm_mellin_char_sums_remainder_le hq χ hs) (norm_nonneg _)
    _ = _ := by ring


end GelfondSarnak.GRH
