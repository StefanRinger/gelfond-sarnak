import GelfondSarnak.Power.DegreeGaps

/-! # An explicit fixed Type-I power scale gap

The actual local degree is the natural floor of the original exponent.
The analytic order, gap and outer exponent are explicit fixed functions
of the original exponent and smoothing parameter. Every scale ratio is
supplied only after those choices. No degree-gap witness is an input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. The actual Type-I local Taylor degree. -/
def typeIPowerDegree (c : ℝ) : ℕ := ⌊c⌋₊

/-- Paper: b:sp-powerscales. A fixed larger analytic derivative order. -/
def typeIPowerAnalyticOrder (c : ℝ) : ℕ := typeIPowerDegree c + 5

/-- Paper: b:sp-powerscales. The fixed positive Type-I scale gap,
using the actual distances of the original exponent to its two adjacent
integers and to the lower endpoint one. -/
def typeIPowerScaleGap (c : ℝ) : ℝ :=
  min (c - (typeIPowerDegree c : ℝ))
    (min (1 + (typeIPowerDegree c : ℝ) - c) (c - 1)) /
      (10000 * (typeIPowerAnalyticOrder c : ℝ) ^ 2)

/-- Paper: b:sp-powerscales. The outer exponent is fixed before
the actual scale ratio and retains the original multiplier-power reserve. -/
def typeIPowerOuterExponent (c zeta : ℝ) : ℝ :=
  min (1 / 100 : ℝ)
    (min (typeIPowerScaleGap c / (100 * (typeIPowerAnalyticOrder c : ℝ)))
      (zeta / (10000 * (typeIPowerAnalyticOrder c : ℝ))))

/-- Paper: b:sp-powerscales. The actual natural floor lies strictly
between the two adjacent integers for the original nonintegral exponent. -/
theorem typeIPowerDegree_bounds {c : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    1 ≤ typeIPowerDegree c ∧ (typeIPowerDegree c : ℝ) < c ∧
      c < (typeIPowerDegree c : ℝ) + 1 := by
  have hfloor : (typeIPowerDegree c : ℝ) ≤ c := Nat.floor_le (by linarith)
  have hupper : c < (typeIPowerDegree c : ℝ) + 1 := Nat.lt_floor_add_one c
  have hne : (typeIPowerDegree c : ℝ) ≠ c := by
    intro heq
    apply hnonintegral
    refine ⟨(typeIPowerDegree c : ℤ), ?_⟩
    simpa only [Int.cast_natCast] using heq
  have hpositive : (0 : ℝ) < typeIPowerDegree c := by linarith
  have hpositiveNat : 0 < typeIPowerDegree c := by exact_mod_cast hpositive
  exact ⟨by omega, lt_of_le_of_ne hfloor hne, hupper⟩

/-- Paper: b:sp-powerscales. The fixed analytic order genuinely
exceeds the actual local degree and the original real exponent. -/
theorem typeIPowerAnalyticOrder_bounds {c : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    typeIPowerDegree c + 1 ≤ typeIPowerAnalyticOrder c ∧
      2 ≤ typeIPowerAnalyticOrder c ∧ c < (typeIPowerAnalyticOrder c : ℝ) := by
  have hd := typeIPowerDegree_bounds hc hnonintegral
  constructor
  · unfold typeIPowerAnalyticOrder
    omega
  constructor
  · unfold typeIPowerAnalyticOrder
    omega
  · unfold typeIPowerAnalyticOrder
    push_cast
    linarith [hd.2.2]

/-- Paper: b:sp-powerscales. The literal fixed gap is positive. -/
theorem typeIPowerScaleGap_pos {c : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    0 < typeIPowerScaleGap c := by
  have hd := typeIPowerDegree_bounds hc hnonintegral
  have hr : (0 : ℝ) < typeIPowerAnalyticOrder c := by
    exact_mod_cast (by have := (typeIPowerAnalyticOrder_bounds hc hnonintegral).2.1; omega :
      0 < typeIPowerAnalyticOrder c)
  unfold typeIPowerScaleGap
  apply div_pos
  · exact lt_min (by linarith [hd.2.1])
      (lt_min (by linarith [hd.2.2]) (by linarith))
  · positivity

/-- Paper: b:sp-powerscales. The actual gap has fixed reserves
inside both adjacent-integer distances, before any moving scale ratio. -/
theorem typeIPowerScaleGap_reserves {c : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    typeIPowerScaleGap c ≤ c - (typeIPowerDegree c : ℝ) ∧
      2 * typeIPowerScaleGap c ≤ 1 + (typeIPowerDegree c : ℝ) - c := by
  let numerator := min (c - (typeIPowerDegree c : ℝ))
    (min (1 + (typeIPowerDegree c : ℝ) - c) (c - 1))
  have hv := typeIPowerScaleGap_pos hc hnonintegral
  have hr : (1 : ℝ) ≤ typeIPowerAnalyticOrder c := by
    exact_mod_cast (by have := (typeIPowerAnalyticOrder_bounds hc hnonintegral).2.1; omega :
      1 ≤ typeIPowerAnalyticOrder c)
  have hden : (2 : ℝ) ≤ 10000 * (typeIPowerAnalyticOrder c : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((typeIPowerAnalyticOrder c : ℝ) - 1)]
  have hidentity : typeIPowerScaleGap c *
      (10000 * (typeIPowerAnalyticOrder c : ℝ) ^ 2) = numerator := by
    unfold typeIPowerScaleGap
    exact div_mul_cancel₀ _ (by positivity)
  have htwice : 2 * typeIPowerScaleGap c ≤ numerator := by
    have h := mul_le_mul_of_nonneg_left hden hv.le
    rw [hidentity] at h
    simpa only [mul_comm] using h
  have hfirst : numerator ≤ c - (typeIPowerDegree c : ℝ) := min_le_left _ _
  have hsecond : numerator ≤ 1 + (typeIPowerDegree c : ℝ) - c :=
    (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨(by linarith : typeIPowerScaleGap c ≤ numerator).trans hfirst,
    htwice.trans hsecond⟩

/-- Paper: b:sp-powerscales. The actual fixed outer exponent is
positive when the original smoothing exponent is positive. -/
theorem typeIPowerOuterExponent_pos {c zeta : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hzeta : 0 < zeta) :
    0 < typeIPowerOuterExponent c zeta := by
  have hv := typeIPowerScaleGap_pos hc hnonintegral
  have hr : (0 : ℝ) < typeIPowerAnalyticOrder c := by
    exact_mod_cast (by have := (typeIPowerAnalyticOrder_bounds hc hnonintegral).2.1; omega :
      0 < typeIPowerAnalyticOrder c)
  exact lt_min (by norm_num) (lt_min (div_pos hv (by positivity))
    (div_pos hzeta (by positivity)))

/-- Paper: b:sp-powerscales. Each literal minimum cap is retained
by the actual fixed outer exponent. -/
theorem typeIPowerOuterExponent_caps (c zeta : ℝ) :
    typeIPowerOuterExponent c zeta ≤ 1 / 100 ∧
      typeIPowerOuterExponent c zeta ≤
        typeIPowerScaleGap c / (100 * (typeIPowerAnalyticOrder c : ℝ)) ∧
      typeIPowerOuterExponent c zeta ≤
        zeta / (10000 * (typeIPowerAnalyticOrder c : ℝ)) := by
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Paper: b:sp-powerscales. Every actual scale ratio in the
original Type-I range has the required fixed adjacent-integer gap. -/
theorem typeIPowerScaleGap_of_ratio {c zeta : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hzeta : 0 < zeta)
    (rho : ℝ) (hrho : 1 ≤ rho)
    (hrhoUpper : rho ≤ (1 - 2 * typeIPowerOuterExponent c zeta)⁻¹) :
    (typeIPowerDegree c : ℝ) + typeIPowerScaleGap c ≤ c * rho ∧
      c * rho ≤ (typeIPowerDegree c : ℝ) + 1 - typeIPowerScaleGap c := by
  let b := typeIPowerOuterExponent c zeta
  let v := typeIPowerScaleGap c
  let r := (typeIPowerAnalyticOrder c : ℝ)
  have hb : 0 < b := typeIPowerOuterExponent_pos hc hnonintegral hzeta
  have hv : 0 < v := typeIPowerScaleGap_pos hc hnonintegral
  have hcaps := typeIPowerOuterExponent_caps c zeta
  have hcap : b ≤ 1 / 100 := hcaps.1
  have hcR : c < r := (typeIPowerAnalyticOrder_bounds hc hnonintegral).2.2
  have hrpos : 0 < r := lt_trans (by linarith : 0 < c) hcR
  have hbr : b * (100 * r) ≤ v :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * r)).mp hcaps.2.1
  have hbc : b * c ≤ b * r := mul_le_mul_of_nonneg_left hcR.le hb.le
  have hleft : 2 * b * c ≤ v / 50 := by nlinarith
  have hden : 0 < 1 - 2 * b := by linarith
  have hdenSmall : (1 / 50 : ℝ) ≤ 1 - 2 * b := by linarith
  have hright : v / 50 ≤ v * (1 - 2 * b) := by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hdenSmall hv.le
  have hstep : c / (1 - 2 * b) ≤ c + v := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [hleft.trans hright]
  have hscale : c * rho ≤ c / (1 - 2 * b) := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hrhoUpper (by linarith : 0 ≤ c)
  have hlow : c ≤ c * rho := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrho (by linarith : 0 ≤ c)
  have hreserves := typeIPowerScaleGap_reserves hc hnonintegral
  constructor
  · linarith [hreserves.1]
  · have hhigh := hscale.trans hstep
    change c * rho ≤ (typeIPowerDegree c : ℝ) + 1 - v
    linarith [hreserves.2]

/-- Paper: b:sp-powerscales. The same actual outer choice pays
the original multiplier-to-local-degree exponent with a fixed reserve. -/
theorem typeIPower_multiplier_degree_budget {c zeta : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hzeta : 0 < zeta) :
    2 * typeIPowerOuterExponent c zeta * (typeIPowerDegree c : ℝ) /
        (1 - 2 * typeIPowerOuterExponent c zeta) ≤ zeta / 1000 := by
  let b := typeIPowerOuterExponent c zeta
  let d := (typeIPowerDegree c : ℝ)
  let r := (typeIPowerAnalyticOrder c : ℝ)
  have hb : 0 < b := typeIPowerOuterExponent_pos hc hnonintegral hzeta
  have hcaps := typeIPowerOuterExponent_caps c zeta
  have hcap : b ≤ 1 / 100 := hcaps.1
  have hrpos : 0 < r := by
    dsimp only [r]
    exact_mod_cast (by have := (typeIPowerAnalyticOrder_bounds hc hnonintegral).2.1; omega :
      0 < typeIPowerAnalyticOrder c)
  have hdR : d ≤ r := by
    dsimp only [d, r, typeIPowerAnalyticOrder]
    push_cast
    linarith
  have hbr : b * (10000 * r) ≤ zeta :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 10000 * r)).mp hcaps.2.2
  have hbd : b * d ≤ b * r := mul_le_mul_of_nonneg_left hdR hb.le
  have hleft : 2 * b * d ≤ zeta / 5000 := by nlinarith
  have hden : 0 < 1 - 2 * b := by linarith
  have hdenSmall : (1 / 5 : ℝ) ≤ 1 - 2 * b := by linarith
  have hright : zeta / 5000 ≤ (zeta / 1000) * (1 - 2 * b) := by
    have h := mul_le_mul_of_nonneg_left hdenSmall
      (div_nonneg hzeta.le (by norm_num : (0 : ℝ) ≤ 1000))
    convert h using 1 <;> ring
  exact (div_le_iff₀ hden).mpr (hleft.trans hright)

/-- Paper: b:sp-powerscales. One explicit fixed choice gives the
positive Type-I gap, outer range, original multiplier budget and all
actual later scale-ratio gaps together. -/
theorem typeIPowerScale_choice {c zeta : ℝ} (hc : 1 < c)
    (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hzeta : 0 < zeta) :
    0 < typeIPowerScaleGap c ∧ 0 < typeIPowerOuterExponent c zeta ∧
      typeIPowerOuterExponent c zeta ≤ 1 / 100 ∧
      2 * typeIPowerOuterExponent c zeta * (typeIPowerDegree c : ℝ) /
          (1 - 2 * typeIPowerOuterExponent c zeta) ≤ zeta / 1000 ∧
      ∀ rho : ℝ, 1 ≤ rho →
        rho ≤ (1 - 2 * typeIPowerOuterExponent c zeta)⁻¹ →
        (typeIPowerDegree c : ℝ) + typeIPowerScaleGap c ≤ c * rho ∧
          c * rho ≤ (typeIPowerDegree c : ℝ) + 1 - typeIPowerScaleGap c := by
  exact ⟨typeIPowerScaleGap_pos hc hnonintegral,
    typeIPowerOuterExponent_pos hc hnonintegral hzeta,
    (typeIPowerOuterExponent_caps c zeta).1,
    typeIPower_multiplier_degree_budget hc hnonintegral hzeta,
    fun rho hrho hrhoUpper =>
      typeIPowerScaleGap_of_ratio hc hnonintegral hzeta rho hrho hrhoUpper⟩

end GelfondSarnak.PowerTransfer
