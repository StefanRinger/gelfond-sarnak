import GelfondSarnak.GRH.RegularizedL
import GelfondSarnak.GRH.LFunctionGrowth

/-!
# Uniform growth of the pole-removed L-function

The periodic mean is retained for principal characters and proved to
vanish for nonprincipal characters. Analytic uniqueness then identifies
the regularized Abel integral on the entire positive half-plane,
including the point `1`, where the pole was removed.
-/

set_option autoImplicit false

open Set Metric Complex Filter
open scoped BigOperators Topology Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. A complete period of natural-number
representatives is the sum over the actual residue ring. -/
theorem sum_range_character_eq_univ {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) :
    (∑ n ∈ Finset.range modulus, character (n : ZMod modulus)) =
      ∑ a : ZMod modulus, character a := by
  refine Finset.sum_bij (fun n _ => (n : ZMod modulus)) (by simp) ?_ ?_ (by simp)
  · intro n hn m hm heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)] using h
  · intro a _
    exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩

/-- Paper: a:grh-progression. The periodic mean of a nonprincipal
character is zero; no primitive-character restriction is present. -/
theorem charMean_eq_zero {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (hcharacter : character ≠ 1) :
    charMean character = 0 := by
  have htel := Finset.sum_range_sub (fun n : ℕ => character (n : ZMod modulus)) modulus
  have hshift : (∑ n ∈ Finset.range modulus, character ((n + 1 : ℕ) : ZMod modulus)) =
      ∑ n ∈ Finset.range modulus, character (n : ZMod modulus) := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa only [ZMod.natCast_self, Nat.cast_zero, sub_self] using htel
  rw [charMean, periodsMean, hshift, sum_range_character_eq_univ,
    character.sum_eq_zero_of_ne_one hcharacter, zero_div]

/-- The regularized Abel integral, with the mean kept in the principal case. -/
def regularizedAbel {modulus : ℕ} (character : DirichletCharacter ℂ modulus)
    (s : ℂ) : ℂ :=
  if character = 1 then
    charMean character + (s - 1) * mellin (charSumsRemainder character) (-s)
  else s * mellin (charSumsRemainder character) (-s)

/-- Paper: a:grh-progression. The regularized Abel integral is
holomorphic throughout the positive half-plane. -/
theorem differentiableAt_regularizedAbel {modulus : ℕ} (hmodulus : 1 ≤ modulus)
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularizedAbel character) s := by
  have hm := differentiable_at_mellin_char_sums_remainder hmodulus character hs
  by_cases hcharacter : character = 1
  · have hreg : regularizedAbel character = fun z =>
        charMean character + (z - 1) * mellin (charSumsRemainder character) (-z) := by
      funext z
      simp [regularizedAbel, hcharacter]
    rw [hreg]
    exact ((differentiableAt_id.sub_const (1 : ℂ)).mul hm).const_add (charMean character)
  · have hreg : regularizedAbel character = fun z =>
        z * mellin (charSumsRemainder character) (-z) := by
      funext z
      simp [regularizedAbel, hcharacter]
    rw [hreg]
    exact differentiableAt_id.mul hm

/-- Paper: a:grh-progression. Direct identification on the half-plane
of absolute convergence, for every character, principal or not. -/
theorem regularizedL_eq_abel_of_one_lt_re {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 1 < s.re) :
    regularizedL character s = regularizedAbel character s := by
  have hmodulus : 1 ≤ modulus := Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hsne : s ≠ 1 := by intro h; norm_num [h] at hs
  have hsnonzero : s ≠ 0 := by intro h; norm_num [h] at hs
  rw [regularizedL_eq_formula character hsne,
    l_function_eq_l_abel_extension_of_one_lt_re hmodulus character hs]
  by_cases hcharacter : character = 1
  · simp only [regularizedAbel, if_pos hcharacter, lAbelExtension]
    field_simp [sub_ne_zero.mpr hsne, hsnonzero]
    <;> ring
  · simp only [regularizedAbel, if_neg hcharacter, lAbelExtension,
      charMean_eq_zero character hcharacter, zero_mul, zero_div, zero_add, mul_one]

/-- Paper: a:grh-progression. The continued Abel formula holds on the
entire positive half-plane, including the principal point `s = 1`. -/
theorem regularizedL_eq_abel {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 0 < s.re) :
    regularizedL character s = regularizedAbel character s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hmodulus : 1 ≤ modulus := Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (regularizedL character) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact (differentiableAt_regularizedL character hz).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (regularizedAbel character) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact (differentiableAt_regularizedAbel hmodulus character hz).differentiableWithinAt
  have heq : regularizedL character =ᶠ[𝓝 (2 : ℂ)] regularizedAbel character := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact regularizedL_eq_abel_of_one_lt_re character hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hA
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num [U] : (2 : ℂ) ∈ U) heq hs

/-- Paper: a:grh-progression. A global elementary growth bound for the
regularized function, valid at every positive real part. -/
theorem norm_regularizedL_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 0 < s.re) :
    ‖regularizedL character s‖ ≤
      1 + (‖s‖ + 1) * ((2 * (modulus : ℝ) + 1) / s.re) := by
  have hmodulus : 1 ≤ modulus := Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hratio : 0 ≤ (2 * (modulus : ℝ) + 1) / s.re := by positivity
  have hrest := norm_mellin_char_sums_remainder_le hmodulus character hs
  rw [regularizedL_eq_abel character hs, regularizedAbel]
  split_ifs with hcharacter
  · calc
      _ ≤ ‖charMean character‖ +
          ‖(s - 1) * mellin (charSumsRemainder character) (-s)‖ := norm_add_le _ _
      _ ≤ 1 + (‖s‖ + 1) * ((2 * (modulus : ℝ) + 1) / s.re) := by
        apply add_le_add (norm_char_mean_le_one hmodulus character)
        rw [norm_mul]
        apply mul_le_mul _ hrest (norm_nonneg _) (by positivity)
        simpa using norm_sub_le s 1
  · rw [norm_mul]
    calc
      _ ≤ ‖s‖ * ((2 * (modulus : ℝ) + 1) / s.re) :=
        mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ ≤ _ := by nlinarith

/-- Paper: a:grh-progression. On every outer paper disk, the elementary
bound is uniform in the character and the modulus. -/
theorem norm_regularizedL_disk_le {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) (height : ℝ)
    {s : ℂ} (hs : s ∈ ball (⟨2, height⟩ : ℂ) (7 / 5 : ℝ)) :
    ‖regularizedL character s‖ ≤ 20 * (modulus : ℝ) * (2 + |height|) := by
  have hmodulus : (1 : ℝ) ≤ modulus := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus)
  have hnorm : ‖s - (⟨2, height⟩ : ℂ)‖ < (7 / 5 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s - (⟨2, height⟩ : ℂ))).trans_lt hnorm
  have him := (Complex.abs_im_le_norm (s - (⟨2, height⟩ : ℂ))).trans_lt hnorm
  change |s.re - 2| < (7 / 5 : ℝ) at hre
  change |s.im - height| < (7 / 5 : ℝ) at him
  have hsre : (3 / 5 : ℝ) < s.re := by have := (abs_lt.mp hre).1; linarith
  have hsreupper : s.re < (17 / 5 : ℝ) := by have := (abs_lt.mp hre).2; linarith
  have hspos : 0 < s.re := by linarith
  have hsim : |s.im| ≤ |s.im - height| + |height| := by
    calc
      |s.im| = |(s.im - height) + height| := by congr 1; ring
      _ ≤ |s.im - height| + |height| := abs_add_le _ _
  have hsnorm : ‖s‖ ≤ 5 + |height| := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hspos] at hh
    linarith
  have hratio : (2 * (modulus : ℝ) + 1) / s.re ≤ 5 * modulus := by
    apply (div_le_iff₀ hspos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsre.le (by positivity : 0 ≤ (modulus : ℝ))]
  calc
    _ ≤ 1 + (‖s‖ + 1) * ((2 * (modulus : ℝ) + 1) / s.re) :=
      norm_regularizedL_le character hspos
    _ ≤ 1 + (6 + |height|) * (5 * modulus) := by
      exact add_le_add le_rfl
        (mul_le_mul (by linarith) hratio (by positivity) (by positivity))
    _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ (modulus : ℝ)) (abs_nonneg height)]

end

end GelfondSarnak.GRH
