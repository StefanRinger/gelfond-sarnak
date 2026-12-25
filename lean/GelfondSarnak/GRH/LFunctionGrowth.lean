/- Adapted from `LambertDigits`: LargeHeightLGrowth.lean. Commit
c71cbfc0124c4b0a50bb669d94f092af56ac11f6; Apache-2.0. See THIRD_PARTY.md. -/
import GelfondSarnak.GRH.LFunctionRemainder
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A polynomial upper bound for the continued Dirichlet L-function

Partial summation with the periodic mean, followed by the identity theorem on the upper and
lower parts of the right half-plane.
-/

set_option autoImplicit false

noncomputable section
open Finset Filter MeasureTheory Set Complex
open scoped BigOperators Topology

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem l_function_eq_l_abel_extension_of_one_lt_re {q : ℕ} [NeZero q]
    (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = lAbelExtension χ s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hsne : s ≠ 1 := by intro h; simpa [h] using hs
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
      _ = _ := by simp [Nat.card_Icc]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with n
    rw [one_mul, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact hsum n
  have hL := LSeries_eq_mul_integral' (fun n : ℕ => χ (n : ZMod q)) zero_le_one hs hO
  rw [show -(s + 1) = -s - 1 by ring] at hL
  have hpower (x : ℝ) (hx : 1 < x) :
      (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hx).ne'
    conv_lhs => lhs; rw [← Complex.cpow_one (x : ℂ)]
    rw [← Complex.cpow_add _ _ hx0]
    congr 1
    ring
  have hfun : Set.EqOn
      (fun x : ℝ => charPartialSum χ x * (x : ℂ) ^ (-s - 1))
      (fun x : ℝ => charMean χ * (x : ℂ) ^ (-s) + (x : ℂ) ^ (-s - 1) *
        (charPartialSum χ x - (x : ℂ) * charMean χ)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    calc
      _ = charMean χ * ((x : ℂ) * (x : ℂ) ^ (-s - 1)) +
          (x : ℂ) ^ (-s - 1) * (charPartialSum χ x - (x : ℂ) * charMean χ) := by ring
      _ = _ := by rw [hpower x hx]
  have hc : IntegrableOn (fun x : ℝ => charMean χ * (x : ℂ) ^ (-s))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) zero_lt_one).const_mul _
  have hmean : (∫ x in Set.Ioi (1 : ℝ), charMean χ * (x : ℂ) ^ (-s)) =
      charMean χ / (s - 1) := by
    rw [integral_const_mul,
      integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    rw [show -s + 1 = -(s - 1) by ring]
    field_simp [sub_ne_zero.mpr hsne]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hL]
  change s * (∫ x in Set.Ioi (1 : ℝ), charPartialSum χ x * (x : ℂ) ^ (-s - 1)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hfun,
    integral_add hc (integrableOn_charRest_kernel hq χ hs0), hmean,
    ← mellin_char_sums_remainder_eq_integral]
  dsimp [lAbelExtension]
  ring

/-- Paper: a:grh-progression, an analytic or arithmetic proof component. -/
theorem l_function_eq_l_abel_extension_on {q : ℕ} [NeZero q]
    (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hre : ∀ s ∈ U, 0 < s.re) (hne : ∀ s ∈ U, s ≠ 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hzre : 1 < z₀.re) :
    Set.EqOn χ.LFunction (lAbelExtension χ) U := by
  have hL : AnalyticOnNhd ℂ χ.LFunction U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro s hs
    exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl (hne s hs))).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (lAbelExtension χ) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro s hs
    exact (differentiable_at_l_abel_extension hq χ (hre s hs) (hne s hs)).differentiableWithinAt
  have heq : χ.LFunction =ᶠ[𝓝 z₀] lAbelExtension χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzre] with s hs
    exact l_function_eq_l_abel_extension_of_one_lt_re hq χ hs
  exact hL.eqOn_of_preconnected_of_eventuallyEq hA hconn hz₀ heq

/-- Paper: a:grh-progression.
Identification with Mathlib's actual analytic continuation away from
the real axis, on the whole positive real half-plane. -/
theorem l_function_eq_l_abel_extension {q : ℕ} [NeZero q]
    (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (him : s.im ≠ 0) :
    χ.LFunction s = lAbelExtension χ s := by
  rcases lt_or_gt_of_ne him with him | him
  · let U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}
    have hopen : IsOpen U :=
      (isOpen_Ioi.preimage Complex.continuous_re).inter
        (isOpen_Iio.preimage Complex.continuous_im)
    have hpre : IsPreconnected U :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hne : ∀ z ∈ U, z ≠ 1 := by
      intro z hz he
      have h := hz.2
      simpa [he] using h
    exact l_function_eq_l_abel_extension_on hq χ hopen hpre
      (fun _ hz => hz.1) hne (z₀ := 2 - Complex.I)
      (by norm_num [U]) (by norm_num) ⟨hs, him⟩
  · let U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
    have hopen : IsOpen U :=
      (isOpen_Ioi.preimage Complex.continuous_re).inter
        (isOpen_Ioi.preimage Complex.continuous_im)
    have hpre : IsPreconnected U :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hne : ∀ z ∈ U, z ≠ 1 := by
      intro z hz he
      have h := hz.2
      simpa [he] using h
    exact l_function_eq_l_abel_extension_on hq χ hopen hpre
      (fun _ hz => hz.1) hne (z₀ := 2 + Complex.I)
      (by norm_num [U]) (by norm_num) ⟨hs, him⟩

/-- Paper: a:grh-progression.
The uniform polynomial bound for all characters, including the
principal character, without a primitive-modulus hypothesis. -/
theorem norm_LFunction_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (1 / 2 : ℝ) ≤ s.re) (hi : 1 ≤ |s.im|) :
    ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * ‖s‖ := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 < s.re := by linarith
  have him : s.im ≠ 0 := by intro h; simp only [h, abs_zero] at hi; linarith
  have hd : 1 ≤ ‖s - 1‖ := hi.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hd0 : 0 < ‖s - 1‖ := zero_lt_one.trans_le hd
  have hinv : 1 / ‖s - 1‖ ≤ 1 := (div_le_one hd0).mpr hd
  have hrest : (2 * (q : ℝ) + 1) / s.re ≤ 2 * (2 * (q : ℝ) + 1) := by
    apply (div_le_iff₀ hs0).mpr
    nlinarith
  rw [l_function_eq_l_abel_extension hq χ hs0 him]
  calc
    _ ≤ ‖s‖ * (1 / ‖s - 1‖ + (2 * (q : ℝ) + 1) / s.re) :=
      norm_l_abel_extension_le hq χ hs0
    _ ≤ ‖s‖ * (7 * (q : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      linarith
    _ = _ := by ring


end GelfondSarnak.GRH
