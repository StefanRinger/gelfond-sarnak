module

public import GelfondSarnak.Transfer.PolynomialTruncation
public import GelfondSarnak.Transfer.PolynomialLocalLengths
public import GelfondSarnak.Transfer.PolynomialRows.ShiftSizes

@[expose] public section

/-! # The original polynomial data satisfy the actual floor and truncation bounds -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
noncomputable section

namespace GelfondSarnak.Transfer

open Classical Polynomial PolynomialRows Parameters Targets Filter

/-- Paper: b:sp-avoid, b:sp-trans. Every actual local finite sample fits the full polynomial shift
box. -/
theorem local_sample_coordinates_le_square {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N)
    (hlength : (localInnerLength fixed (localEpsilon fixed) N : ℝ) ≤ N)
    (x : Fin (localOuterLength N)) (t : Fin (localInnerLength fixed (localEpsilon fixed) N)) :
    |(x.val : ℝ)| ≤ N ^ (2 : ℕ) ∧ |(t.val : ℝ)| ≤ N ^ (2 : ℕ) := by
  have hx : (x.val : ℝ) ≤ localOuterLength N := by exact_mod_cast x.isLt.le
  have houter : (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) := by
    simpa only [localOuterLength, Int.floor_toNat] using Nat.floor_le (sq_nonneg N)
  have ht : (t.val : ℝ) ≤ localInnerLength fixed (localEpsilon fixed) N := by exact_mod_cast t.isLt.le
  rw [abs_of_nonneg (show (0 : ℝ) ≤ x.val by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ t.val by positivity)]
  exact ⟨hx.trans houter, (ht.trans hlength).trans (by nlinarith)⟩

/-- Paper: b:sp-avoid, b:sp-trans. The genuine b′Du step and original finite x,t ranges imply the
paper shift bound uniformly. -/
theorem eventually_polynomial_actual_shifts {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (B : ℕ) (hB : shape.degree + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF shape.degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ denominator D u step : ℕ,
      1 ≤ denominator → 1 ≤ D → 1 ≤ u →
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega shape.degree ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC shape.degree : ℝ) + 1) →
      (u : ℝ) ≤ Y ^ (2 * tau) →
      step = constraintDenominator shape.degree denominator * D * u →
      ∀ (x : Fin (localOuterLength (Y ^ zeta)))
        (t : Fin (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta))),
        |(x.val : ℝ) + (step : ℝ) * (t.val : ℝ)| ≤ Y ^ (3 * tau) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_polynomial_transfer_lengths fixed hs hcap hzeta,
    eventually_polynomial_shift_sizes shape.degree B shape.degree_pos hB htau hzeta hsmall]
    with Y hY hlength hshift
  intro denominator D u step hdenominator hD hu hdenominatorHeight hDHeight huHeight hstep x t
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hbox := local_sample_coordinates_le_square fixed hN hlength.2 x t
  have hh := hshift denominator D 1 u hdenominator hD hu hdenominatorHeight hDHeight huHeight
    (x.val : ℤ) (t.val : ℤ)
    (by simpa only [Int.cast_natCast] using hbox.1)
    (by simpa only [Int.cast_natCast] using hbox.2)
  simpa only [hstep, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh.2.1

/-- Paper: b:sp-pol, b:sp-trans. At one fixed-polynomial threshold all original finite local samples
have nonnegative floors below the actual ceiling top moduli. -/
theorem eventually_polynomialLocalDatum_floor_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hcap : fixed.testPower ≤ (1 / 1000 : ℝ)) (B : ℕ) (hB : shape.degree + 10 ≤ B)
    (P : ℝ[X]) (hP : P.natDegree = shape.degree) (hleading : 0 < P.leadingCoeff)
    (kappa : ℝ) (hkappa : 0 ≤ kappa) {tau zeta : ℝ}
    (htau : 0 < tau) (htauSmall : 3 * tau < 1) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF shape.degree B))
    (hmargin : kappa * shape.degree < zeta * fixed.windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ denominator D u step : ℕ,
      1 ≤ denominator → 1 ≤ D → 1 ≤ u →
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega shape.degree ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC shape.degree : ℝ) + 1) →
      (u : ℝ) ≤ Y ^ (2 * tau) →
      step = constraintDenominator shape.degree denominator * D * u →
      ∀ X center : ℝ, X ≤ Y ^ kappa → Y ≤ center → center ≤ 2 * Y →
      ∀ (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
        (position : LocalLabel shape → ℝ),
      (∀ i, 1 ≤ multiplier i ∧ multiplier i * Y ≤ 2 * X) →
      (∀ label, 0 ≤ position label ∧ position label ≤ X) →
      ∀ (returnModulus : ℕ) (hstep : 1 ≤ step) (hreturn : 1 ≤ returnModulus)
        (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree),
      let datum := polynomialLocalDatum shape P hP multiplier hmultiplier position center
        step returnModulus hstep hreturn twist htwist
      ∀ (x : Fin (localOuterLength (Y ^ zeta)))
        (t : Fin (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta)))
        (label : LocalLabel shape),
      0 ≤ Int.floor ((datum.polynomial label).eval ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) ∧
      Int.floor ((datum.polynomial label).eval ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ))) <
        (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) label.2.1 : ℤ) ^
          localUpperHeight fixed (localEpsilon fixed) (Y ^ zeta) label.2.1 := by
  have hdegree : 1 ≤ P.natDegree := by rw [hP]; exact shape.degree_pos
  filter_upwards [eventually_polynomial_actual_shifts fixed hs hcap B hB htau hzeta hsmall,
    eventually_original_shift_small htauSmall,
    eventually_fixed_polynomial_inputs_nonnegative P hdegree hleading,
    eventually_fixed_original_polynomial_truncation fixed P kappa zeta hkappa hzeta
      (by simpa only [hP] using hmargin),
    (tendsto_rpow_atTop hzeta).eventually (eventual_local_radix_bounds fixed)]
    with Y hshift hsmallShift hnonnegative htruncation hradix
  intro denominator D u step hdenominator hD hu hdenominatorHeight hDHeight huHeight hstepEq
    X center hXY hcenter hcenter' multiplier hmultiplier position hmult hposition
    returnModulus hstep hreturn twist htwist
  dsimp only
  intro x t label
  rw [polynomialLocalDatum_eval]
  have hsamp := hshift denominator D u step hdenominator hD hu hdenominatorHeight hDHeight
    huHeight hstepEq x t
  have hsampSmall := hsmallShift _ hsamp
  exact ⟨hnonnegative X (multiplier label.1) center (position label)
      ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)) hcenter hcenter'
      (hmult label.1).1 (hmult label.1).2 (hposition label).1 (hposition label).2 hsampSmall,
    htruncation X (multiplier label.1) center (position label)
      ((x.val : ℝ) + (step : ℝ) * (t.val : ℝ)) hcenter hcenter'
      (hmult label.1).1 (hmult label.1).2 (hposition label).1 (hposition label).2 hsampSmall
      hXY label.2.1 (by have := (hradix.2 label.2.1).2.2; omega)⟩

end GelfondSarnak.Transfer
