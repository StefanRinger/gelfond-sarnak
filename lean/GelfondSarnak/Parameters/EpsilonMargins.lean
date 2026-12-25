module

public import GelfondSarnak.Parameters.RoundedBands
public import GelfondSarnak.Parameters.StepScales

@[expose] public section

/-! # The common epsilon simultaneously pays every band and leaf budget -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Targets

/-- Paper: `b:window-tree`, every backward exponent is at least the terminal value 300. -/
theorem leafExponent_ge_terminal {s : ℕ} (hs : 1 ≤ s) (K e : ℕ) :
    300 ≤ leafExponent s K e := by
  have hh := (reverseLeafExponent_strictMono hs K).monotone (Nat.zero_le (K - e))
  simpa only [leafExponent, reverseLeafExponent] using hh

/-- Paper: `b:window-tree`, the exact selected epsilon satisfies the unmultiplied internal-node
budget. -/
theorem localEpsilon_internal_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {gamma : ℝ} (hgamma : minimumGamma fixed ≤ gamma) :
    localEpsilon fixed * (100000 * (shape.degree : ℝ) ^ 2) ≤ gamma := by
  have heps : localEpsilon fixed = nonlinearEpsilon fixed := by
    simp only [localEpsilon, if_neg (show shape.degree ≠ 1 by omega)]
  have hh := nonlinearEpsilon_gamma_budget fixed hgamma
  rw [← heps] at hh
  have hspos : (0 : ℝ) < shape.degree := by exact_mod_cast shape.degree_pos
  have hE : (1 : ℝ) ≤ leafExponent shape.degree (leafCount fixed) 0 := by
    exact_mod_cast (show 1 ≤ leafExponent shape.degree (leafCount fixed) 0 from
      (by omega : 1 ≤ 300).trans (leafExponent_ge_terminal shape.degree_pos _ _))
  have he := mul_le_mul_of_nonneg_left hE (localEpsilon_pos fixed).le
  have hh' := (le_div_iff₀ (by positivity : 0 < 100000 * (shape.degree : ℝ) ^ 2)).1 hh
  calc
    _ ≤ (localEpsilon fixed * leafExponent shape.degree (leafCount fixed) 0) *
        (100000 * (shape.degree : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by simpa only [mul_one] using he) (by positivity)
    _ ≤ gamma := hh'

/-- Paper: `b:sp-width`, the concrete epsilon absorbs all rounding losses in the final exponent
bound. -/
theorem localEpsilon_width_budget {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {gamma : ℝ} (hgamma : minimumGamma fixed ≤ gamma) :
    localEpsilon fixed * (shape.degree + 7 : ℕ) ≤ gamma / 20 := by
  have hbase := localEpsilon_internal_budget fixed hs hgamma
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  have hfactor : ((shape.degree + 7 : ℕ) : ℝ) ≤ 5000 * (shape.degree : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((shape.degree : ℝ) - 1)]
  have hh := mul_le_mul_of_nonneg_left hfactor (localEpsilon_pos fixed).le
  nlinarith

/-- Paper: `b:sp-width`, every child width is large enough to survive the shifted bottom-grid
endpoint. -/
theorem localEpsilon_band_survives {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {gamma width : ℝ} (hgamma : minimumGamma fixed ≤ gamma)
    (hwidth : gamma / 21 ≤ width) :
    (shape.degree : ℝ) + 5 < width / localEpsilon fixed := by
  have heps := localEpsilon_pos fixed
  have hbase := localEpsilon_internal_budget fixed hs hgamma
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  have hfactor : 21 * ((shape.degree : ℝ) + 5) < 100000 * (shape.degree : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((shape.degree : ℝ) - 1)]
  have hh := mul_lt_mul_of_pos_left hfactor heps
  apply (lt_div_iff₀ heps).2
  nlinarith

/-- Paper: `b:sp-width`, the actual epsilon makes every rounded child range nonempty on every
admissible radix. -/
theorem roundedBand_nonempty_of_localEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {Q lowerHeight : ℕ} (hQ : 2 ≤ Q)
    {N gamma lower upper : ℝ} (hN : 1 < N) (hQupper : (Q : ℝ) ≤ N ^ localEpsilon fixed)
    (hgamma : minimumGamma fixed ≤ gamma) (hwidth : gamma / 21 ≤ upper - lower)
    (hupper : 0 ≤ upper)
    (hlower : |(lowerHeight : ℝ) - lower * Real.logb (Q : ℝ) N| ≤ (shape.degree : ℝ) + 5) :
    lowerHeight < roundedHeight Q N upper := by
  have hlog := logb_lower_of_radix_upper hQ hN (localEpsilon_pos fixed) hQupper
  have hsurvive := localEpsilon_band_survives fixed hs hgamma hwidth
  have hwidthpos : 0 < upper - lower := by
    have hgammaPos := (minimumGamma_pos fixed).trans_le hgamma
    linarith
  apply roundedBand_nonempty hQ hN.le hupper (show (lowerHeight : ℝ) ≤ lower * Real.logb (Q : ℝ) N + ((shape.degree : ℝ) + 5) by linarith [(abs_le.1 hlower).2])
  apply hsurvive.trans_le
  simpa only [div_eq_mul_inv, one_div, one_mul] using mul_le_mul_of_nonneg_left hlog hwidthpos.le

/-- Paper: `b:window-tree`, the deterministic upper bound for a leaf's logarithmic exponent fits
every parent selection margin. -/
theorem leaf_selection_exponent_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {e : ℕ} (he : e < leafCount fixed)
    {nu gamma : ℝ} (hnu : 0 < nu) (hgamma : minimumGamma fixed ≤ gamma)
    (hgammaUpper : gamma ≤ fixed.kappa * nu / 1000) :
    2 * localEpsilon fixed * leafDifferenceExponent shape.degree (leafCount fixed) e ≤
      fixed.kappa * nu / 1000000 := by
  have heps : localEpsilon fixed = nonlinearEpsilon fixed := by
    simp only [localEpsilon, if_neg (show shape.degree ≠ 1 by omega)]
  have hbudget := nonlinearEpsilon_gamma_budget fixed hgamma
  rw [← heps] at hbudget
  have hF : (2 : ℝ) * leafDifferenceExponent shape.degree (leafCount fixed) e ≤
      leafExponent shape.degree (leafCount fixed) 0 := by
    exact_mod_cast leafDifferenceExponent_le_first shape.degree_pos (leafCount fixed) he
  have hproduct := mul_le_mul_of_nonneg_left hF (localEpsilon_pos fixed).le
  have hsR : (1 : ℝ) ≤ shape.degree := by exact_mod_cast shape.degree_pos
  have hden : 1000 ≤ 100000 * (shape.degree : ℝ) ^ 2 := by nlinarith [sq_nonneg ((shape.degree : ℝ) - 1)]
  have hgammaPos := (minimumGamma_pos fixed).trans_le hgamma
  have hdiv := div_le_div_of_nonneg_left hgammaPos.le (by norm_num : (0 : ℝ) < 1000) hden
  have hsmall := hbudget.trans hdiv
  nlinarith

end GelfondSarnak.Parameters
