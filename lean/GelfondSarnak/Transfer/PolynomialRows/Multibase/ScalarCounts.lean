module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.GenericLinearScalar

@[expose] public section

/-! Original Type-II multiplier counts for every scalar monomial of degree
at least two, with the full `N^(-50ω)` exceptional fraction. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters TestGeometry

/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
Every higher-degree scalar monomial fails on at most `7 N^(-50ω)` of the
original multiplier interval, uniformly in its coefficient, constant part,
interval origin, and every allowed interval length. -/
theorem eventually_multibase_higher_scalar_count {degree k : ℕ} (hdegree : 2 ≤ degree)
    (hk : 2 ≤ k) (hks : k ≤ degree) (baseCount : ℕ)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ (5000 * (modulusConstant baseCount degree)) ≤ L →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * testAlpha degree lambda)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-2 : ℝ))).card : ℝ) / L ≤
          7 * N ^ (-(50 * testOmega degree lambda separation)) := by
  have hm := multibase_scalar_count_margins hdegree (by omega : 1 ≤ k) hks baseCount hlambda hlambda1 hsep
  have hcount := eventual_moderate_monomial_count hk hm.1 hm.2.1 hm.2.2.1
    hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2
  filter_upwards [eventually_ge_atTop (1 : ℝ), hcount] with N hN hcounts
  intro L A a c hL haLow haHigh
  have hlow : N ^ (-2 * (1 / 2 : ℝ)) ≤ |a| := by norm_num; exact haLow
  have hhigh : |a| ≤ N ^ (-((k : ℝ) * multibaseScalarRho k (testAlpha degree lambda) / 2)) := by
    rw [multibaseScalarRho_identity (by omega : 1 ≤ k) (testAlpha degree lambda)]
    exact haHigh
  have hmain := hcounts L A a c hL hlow hhigh
  have hsmall : N ^ (-2 : ℝ) ≤ N ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hcard : (Finset.univ.filter (fun p : Fin L =>
      circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-2 : ℝ))).card ≤
      (Finset.univ.filter (fun p : Fin L =>
      circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-(1 / 2 : ℝ)))).card := by
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans_le hsmall⟩
  have hcast : ((Finset.univ.filter (fun p : Fin L =>
      circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-2 : ℝ))).card : ℝ) ≤
      ((Finset.univ.filter (fun p : Fin L =>
      circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) := by
    exact_mod_cast hcard
  have hle := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg L)
  apply hle.trans
  convert hmain using 1
  congr 2
  ring


/-- Paper: b:mb-slopedifference, b:sp-scalar. The original degree-one
multibase scalar obeys the same complete exceptional fraction as the higher degrees. -/
theorem eventually_multibase_linear_scalar_count {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * testAlpha degree lambda)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + p.val : ℤ) : ℝ)) + c) < N ^ (-2 : ℝ))).card : ℝ) / L ≤
          7 * N ^ (-(50 * testOmega degree lambda separation)) := by
  have hm := multibase_scalar_count_margins hdegree (by omega : 1 ≤ 1) (by omega : 1 ≤ degree)
    baseCount hlambda hlambda1 hsep
  have ho := (testOmega_bounds hdegree hlambda hlambda1 hsep).1
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have hf := hm.2.2.2.1
  have ht := hm.2.2.2.2.2.1
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, mul_one, multibaseScalarRho, div_one] at hf ht
  exact eventually_general_linear_scalar_count ho (by linarith) (by linarith) (by nlinarith [hm.2.2.1])

/-- Paper: b:sp-scalar. All actual scalar degrees have one original
uniform threshold, with the smaller multibase `omega` and the true upper
coefficient bound `N^(-2 alpha)`. No single-base decimal exponent is substituted. -/
theorem eventually_multibase_scalar_count {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ degree →
      ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * testAlpha degree lambda)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-2 : ℝ))).card : ℝ) / L ≤
          7 * N ^ (-(50 * testOmega degree lambda separation)) := by
  have hper (k : ℕ) (hk : k ∈ Finset.Icc 1 degree) :
      ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * testAlpha degree lambda)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + p.val : ℤ) : ℝ)) ^ k + c) < N ^ (-2 : ℝ))).card : ℝ) / L ≤
          7 * N ^ (-(50 * testOmega degree lambda separation)) := by
    have hb := Finset.mem_Icc.mp hk
    by_cases hOne : k = 1
    · subst k
      simpa only [pow_one] using eventually_multibase_linear_scalar_count hdegree baseCount hlambda hlambda1 hsep
    · exact eventually_multibase_higher_scalar_count hdegree (by omega) hb.2 baseCount hlambda hlambda1 hsep
  filter_upwards [(eventually_all_finset (Finset.Icc 1 degree)).mpr hper] with N hN
  intro k hk hks
  exact hN k (Finset.mem_Icc.mpr ⟨hk, hks⟩)

/-- Paper: b:mb-scalechecks, b:sp-scalar. The actual Type-I scalar
is separated without exclusions for every positive alpha and the matching
small original multiplier range. -/
theorem eventually_multibase_typeI_scalar_separation (degree : ℕ) {alpha : ℝ} (halpha : 0 < alpha) :
    ∀ᶠ N : ℝ in atTop, ∀ (k m : ℕ) (a : ℝ), k ≤ degree → 1 ≤ m →
      (m : ℝ) ^ degree ≤ N ^ (alpha / 1000) →
      N ^ (-1 : ℝ) ≤ |a| → |a| ≤ N ^ (-(2 * alpha)) →
      N ^ (-2 : ℝ) ≤ circleNorm (a * (m : ℝ) ^ k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 2 (show -2 * alpha + alpha / 1000 < 0 by linarith)]
    with N hN hsmall
  intro k m a hk hm hmHeight haLow haHigh
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpower : (m : ℝ) ^ k ≤ N ^ (alpha / 1000) :=
    (pow_le_pow_right₀ hmReal hk).trans hmHeight
  have hupper : |a * (m : ℝ) ^ k| ≤ N ^ (-2 * alpha + alpha / 1000) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ k)]
    calc
      _ ≤ N ^ (-(2 * alpha)) * N ^ (alpha / 1000) :=
        mul_le_mul haHigh hpower (by positivity) (Real.rpow_nonneg hNpos.le _)
      _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hhalf : |a * (m : ℝ) ^ k| ≤ 1 / 2 := by
    simp only [Real.rpow_zero] at hsmall
    linarith
  rw [circleNorm_eq_abs_of_abs_le_half hhalf, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ k)]
  calc
    _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ |a| := haLow
    _ ≤ |a| * (m : ℝ) ^ k := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hmReal)

end
end GelfondSarnak.Transfer.PolynomialRows
