import GelfondSarnak.Transfer.PolynomialOriginalFloors
import GelfondSarnak.Transfer.PolynomialIntervalClosure
import GelfondSarnak.Automata.WindowSubstitutionConstruction

/-!
# Cutoff-indexed floor bounds and window translation error absorption

This module connects in two ways the polynomial row/floor infrastructure
(`Transfer/PolynomialRows/`) and `Targets.WindowTranslation`:

1. `eventually_polynomialLocalDatum_floor_bounds_cutoff`: generalizes the
   local floor/truncation bounds to the auxiliary row degree `cutoff`
   used by `eventually_original_selection_with_translation`.
2. `intervalSum_sub_originalPairMean_le`: turns an `OriginalPolynomialTranslation`
   identity plus the original exceptional-set deletion into the literal
   `WindowTranslation.translation_error` bound against any complex sequence
   `G : ℤ → ℂ` with `∀ n, ‖G n‖ ≤ 1`. -/

set_option autoImplicit false

namespace GelfondSarnak.AutomataComparison

noncomputable section
open Classical
open scoped BigOperators
open Polynomial Parameters Targets Filter Transfer PolynomialRows

/-- Paper: b:sp-rows. Every auxiliary row tolerance exponent `rowTau r k`
with `1 ≤ r` satisfies `3 * rowTau r k < 1`, ensuring `eventually_original_shift_small`. -/
theorem rowTau_three_mul_lt_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    3 * rowTau r k < 1 := by
  have hh := rowTau_le_first hr k
  have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (100 : ℝ) ≤ 100 * r := by linarith
  have hdiv : rowTau r k ≤ 1 / 100 :=
    hh.trans (one_div_le_one_div_of_le (by norm_num) hd)
  linarith

/-- Paper: b:sp-avoid, b:sp-trans. Same as `eventually_polynomial_actual_shifts`,
parameterized by the auxiliary row degree `cutoff ≥ shape.degree`. -/
theorem eventually_polynomial_actual_shifts_cutoff {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (cutoff B : ℕ) (hcutoff : shape.degree ≤ cutoff) (hB : cutoff + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ denominator D u step : ℕ,
      1 ≤ denominator → 1 ≤ D → 1 ≤ u →
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega cutoff ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
      (u : ℝ) ≤ Y ^ (2 * tau) →
      step = constraintDenominator cutoff denominator * D * u →
      ∀ (x : Fin (localOuterLength (Y ^ zeta)))
        (t : Fin (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta))),
        |(x.val : ℝ) + (step : ℝ) * (t.val : ℝ)| ≤ Y ^ (3 * tau) := by
  have hcpos : 1 ≤ cutoff := shape.degree_pos.trans hcutoff
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_polynomial_transfer_lengths fixed hs hcap hzeta,
    eventually_polynomial_shift_sizes cutoff B hcpos hB htau hzeta hsmall]
    with Y hY hlength hshift
  intro denominator D u step hdenominator hD hu hdenominatorHeight hDHeight huHeight hstep x t
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hbox := local_sample_coordinates_le_square fixed hN hlength.2 x t
  have hh := hshift denominator D 1 u hdenominator hD hu hdenominatorHeight hDHeight huHeight
    (x.val : ℤ) (t.val : ℤ)
    (by simpa only [Int.cast_natCast] using hbox.1)
    (by simpa only [Int.cast_natCast] using hbox.2)
  simpa only [hstep, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh.2.1

/-- Paper: b:sp-pol, b:sp-trans. At one fixed-polynomial threshold, all local samples
using an auxiliary row degree `cutoff ≥ shape.degree` have nonnegative integer floors strictly
below the rounded top moduli `Q_a^{H_a}`. -/
theorem eventually_polynomialLocalDatum_floor_bounds_cutoff {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    (cutoff B : ℕ) (hcutoff : shape.degree ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (P : ℝ[X]) (hP : P.natDegree = shape.degree) (hleading : 0 < P.leadingCoeff)
    (kappa : ℝ) (hkappa : 0 ≤ kappa) {tau zeta : ℝ}
    (htau : 0 < tau) (htauSmall : 3 * tau < 1) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF cutoff B))
    (hmargin : kappa * shape.degree < zeta * fixed.windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ denominator D u step : ℕ,
      1 ≤ denominator → 1 ≤ D → 1 ≤ u →
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega cutoff ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
      (u : ℝ) ≤ Y ^ (2 * tau) →
      step = constraintDenominator cutoff denominator * D * u →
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
  filter_upwards [eventually_polynomial_actual_shifts_cutoff fixed hs hcap cutoff B hcutoff hB
      htau hzeta hsmall,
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

/-- Paper: b:sp-trans, b:thm-window-transfer. Weight-independent translation and
exceptional-set deletion yield the exact `WindowTranslation.translation_error` bound
against any sequence `G : ℤ → ℂ` bounded by one, without introducing any local or
arithmetic contraction estimate. -/
theorem intervalSum_sub_originalPairMean_le {Position Group : Type*}
    [Fintype Position] [Fintype Group]
    {shape : LocalShape} (fixed : LocalFixed shape)
    (cutoff B : ℕ) (hcutoff : 2 ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    {active : Finset (OriginalLabel Position Group cutoff)}
    (representation : RowRepresentation (originalRows cutoff polynomial constant)
      (originalOrder cutoff) active)
    {Y tau zeta : ℝ} (hY : 0 < Y) (hN : 1 ≤ Y ^ zeta) (htau : 0 < tau) (hzeta : 0 < zeta)
    (D M R : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R) (hMD : M ∣ D ^ 2) (hMR : M = D * R)
    (hDheight : (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1))
    (hRheight : (R : ℝ) ≤ Y ^ zeta)
    {U : ℕ} [NeZero U]
    [NeZero (localOuterLength (Y ^ zeta))]
    [NeZero (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta))]
    (hU : U = ⌊Y ^ (2 * tau)⌋₊)
    (hXheight : (localOuterLength (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ 2)
    (hTheight : (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ 2)
    (A : ℤ) (L : ℕ)
    (hinterval : ∀ n ∈ Finset.range L,
      Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y)
    (hL : (L : ℝ) ≤ 2 * Y)
    (exceptional : Finset ℤ)
    (hbad : (exceptional.card : ℝ) ≤
      (3 : ℝ) ^ B * Y * (Y ^ zeta) ^ (-(10 * (weightG cutoff B : ℝ))))
    (htranslation : OriginalPolynomialTranslation cutoff hcutoff polynomial constant representation
      (originalIntervalCenters A L) Y tau zeta)
    (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (weight : ℤ → Fin U → ℝ)
    (hweight : ∀ n u, 0 ≤ weight n u)
    (hWheight : ∀ n u, weight n u ≤ (Y ^ zeta) ^ (weightG cutoff B : ℝ))
    (hweight_eq : ∀ n u, weight n u =
      (constraintCoordinates (fun a : active => originalOrder cutoff a.val) cutoff
        representation.denominator D M representation.denominator_pos hD hM
        (fun a => (originalOrder_bounds hcutoff a.val).2) hMD).weight
        (constraintRadius (fun a : active => originalOrder cutoff a.val) cutoff (Y ^ zeta))
        (fun a : active => (originalRows cutoff polynomial constant a.val).eval (n : ℝ))
        (fun _ => 0) ((1 : ℤ) + u.val)) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L G -
      ∑ i : Fin (Fintype.card (Fin L × Fin U)),
        (originalIntervalMass Y (originalBadIndices A L exceptional)
          (originalPairEnumeration L U i).1 *
          weight (A + ((originalPairEnumeration L U i).1.val : ℤ))
            (originalPairEnumeration L U i).2 / U : ℂ) *
        ((∑ x : Fin (localOuterLength (Y ^ zeta)),
          ∑ t : Fin (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta)),
            G (A + ((originalPairEnumeration L U i).1.val : ℤ) +
              originalPolynomialShift cutoff representation.denominator D
                ((originalPairEnumeration L U i).2, (x, t)))) /
          ((localOuterLength (Y ^ zeta) : ℂ) *
            (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta) : ℂ)))‖ ≤
      ((3 : ℝ) ^ B + 1) * (Y ^ zeta) ^ (-1 : ℝ) := by
  let N := Y ^ zeta
  let Xlen := localOuterLength N
  let Tlen := localInnerLength fixed (localEpsilon fixed) N
  let inner := (FiniteLaw.uniform (Fin Xlen)).prod (FiniteLaw.uniform (Fin Tlen))
  let joint := (FiniteLaw.uniform (Fin U)).prod inner
  let shift := fun (u : Fin U) (p : Fin Xlen × Fin Tlen) =>
    originalPolynomialShift cutoff representation.denominator D (u, p)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have htrans := htranslation D M R hD hM hR hMD hMR hDheight hRheight
    U Xlen Tlen hU hXheight hTheight A L
    (fun n hn => originalIntervalCenters_mem A L ⟨n, Finset.mem_range.mp hn⟩)
    hinterval hL G hG
  have htrans' : ‖(Y : ℂ)⁻¹ * intervalSum A L G - (Y : ℂ)⁻¹ * intervalSum A L
      (fun n => joint.complex (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))‖ ≤
      N ^ (-1 : ℝ) := by
    convert htrans using 2
    dsimp only [joint, inner, shift]
    apply congrArg (fun f : ℤ → ℂ =>
      (Y : ℂ)⁻¹ * intervalSum A L G - (Y : ℂ)⁻¹ * intervalSum A L f)
    funext n
    congr 1
    funext p
    rw [hweight_eq n p.1]
    rfl
  let bad := originalBadIndices A L exceptional
  have hbad' : ((Finset.range L ∩ bad).card : ℝ) ≤
      (3 : ℝ) ^ B * Y * N ^ (-(10 * (weightG cutoff B : ℝ))) :=
    originalBadIndices_bound A L exceptional (weightG cutoff B) hbad
  let V : ℤ → Fin U × (Fin Xlen × Fin Tlen) → ℂ := fun n p => G (n + shift p.1 p.2)
  have hdel := normalized_original_exception_deletion joint A L
    (fun n p => weight n p.1) V bad hY hNpos (weightG cutoff B)
    (fun n p => hweight n p.1) (fun n p => hWheight n p.1) (fun n p => hG _) hbad'
  have hGheight : (1 : ℝ) ≤ (weightG cutoff B : ℝ) := by
    exact_mod_cast (weight_parameters_pos (by omega : 1 ≤ cutoff) hB).2.1
  have hpow9 : N ^ (-(9 * (weightG cutoff B : ℝ))) ≤ N ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hmeanEq :
      (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, (if n ∈ bad then (0 : ℂ) else
        joint.complex (fun p => (weight (A + (n : ℤ)) p.1 : ℂ) * G (A + (n : ℤ) + shift p.1 p.2))) =
      ∑ i : Fin (Fintype.card (Fin L × Fin U)),
        (originalIntervalMass Y bad (originalPairEnumeration L U i).1 *
          weight (A + ((originalPairEnumeration L U i).1.val : ℤ))
            (originalPairEnumeration L U i).2 / U : ℂ) *
        ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
          G (A + ((originalPairEnumeration L U i).1.val : ℤ) + shift (originalPairEnumeration L U i).2 (x, t))) /
          ((Xlen : ℂ) * (Tlen : ℂ))) := by
    rw [← originalIntervalMass_complex_sum Y bad (fun n => joint.complex
      (fun p => (weight (A + (n : ℤ)) p.1 : ℂ) * G (A + (n : ℤ) + shift p.1 p.2)))]
    rw [Fintype.sum_equiv (originalPairEnumeration L U) _
      (fun p : Fin L × Fin U =>
        (originalIntervalMass Y bad p.1 * weight (A + (p.1.val : ℤ)) p.2 / U : ℂ) *
          ((∑ x : Fin Xlen, ∑ t : Fin Tlen,
            G (A + (p.1.val : ℤ) + shift p.2 (x, t))) / ((Xlen : ℂ) * (Tlen : ℂ))))
      (fun _ => rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [joint, inner]
    rw [FiniteLaw.prod_complex, FiniteLaw.uniform_complex]
    simp only [Fintype.card_fin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hinner :
        ((FiniteLaw.uniform (Fin Xlen)).prod (FiniteLaw.uniform (Fin Tlen))).complex
          (fun p => (weight (A + (n.val : ℤ)) u : ℂ) * G (A + (n.val : ℤ) + shift u p)) =
        (weight (A + (n.val : ℤ)) u : ℂ) *
          ((∑ x : Fin Xlen, ∑ t : Fin Tlen, G (A + (n.val : ℤ) + shift u (x, t))) /
            ((Xlen : ℂ) * (Tlen : ℂ))) := by
      rw [FiniteLaw.prod_complex, FiniteLaw.uniform_complex]
      simp_rw [FiniteLaw.uniform_complex, Fintype.card_fin]
      simp only [div_eq_mul_inv, mul_inv_rev]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hinner]
    push_cast
    ring
  dsimp only [bad, N, Xlen, Tlen, shift] at hmeanEq
  dsimp only [V] at hdel
  rw [← hmeanEq]
  have hsumEq :
      ((Y : ℂ)⁻¹ * intervalSum A L G -
        (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, (if n ∈ bad then (0 : ℂ) else
          joint.complex (fun p => (weight (A + (n : ℤ)) p.1 : ℂ) * G (A + (n : ℤ) + shift p.1 p.2)))) =
      ((Y : ℂ)⁻¹ * intervalSum A L G -
        (Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))) +
      (((Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
          (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))) -
        (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, (if n ∈ bad then (0 : ℂ) else
          joint.complex (fun p => (weight (A + (n : ℤ)) p.1 : ℂ) * G (A + (n : ℤ) + shift p.1 p.2)))) := by
    ring
  calc
    ‖(Y : ℂ)⁻¹ * intervalSum A L G -
        (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, (if n ∈ bad then (0 : ℂ) else
          joint.complex (fun p => (weight (A + (n : ℤ)) p.1 : ℂ) * G (A + (n : ℤ) + shift p.1 p.2)))‖
        ≤ ‖(Y : ℂ)⁻¹ * intervalSum A L G -
            (Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
              (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))‖ +
          ‖((Y : ℂ)⁻¹ * intervalSum A L (fun n => joint.complex
              (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))) -
            (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, (if n ∈ bad then (0 : ℂ) else
              joint.complex (fun p => (weight (A + (n : ℤ)) p.1 : ℂ) * G (A + (n : ℤ) + shift p.1 p.2)))‖ := by
      rw [hsumEq]
      exact norm_add_le _ _
    _ ≤ N ^ (-1 : ℝ) + (3 : ℝ) ^ B * N ^ (-(9 * (weightG cutoff B : ℝ))) :=
      add_le_add htrans' hdel
    _ ≤ N ^ (-1 : ℝ) + (3 : ℝ) ^ B * N ^ (-1 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow9 (by positivity))
    _ = ((3 : ℝ) ^ B + 1) * (Y ^ zeta) ^ (-1 : ℝ) := by
      dsimp only [N]
      ring

end
end GelfondSarnak.AutomataComparison
