module

public import GelfondSarnak.Transfer.PolynomialPeriodicExtension
public import GelfondSarnak.Transfer.PolynomialPairWeights
public import GelfondSarnak.Transfer.PolynomialOriginalCenters
public import GelfondSarnak.Transfer.PolynomialLocalLengths
public import GelfondSarnak.Transfer.OriginalIntervalPowerSaving

@[expose] public section

/-! # The original polynomial interval after the four local tests

This is the common last step for the one-group and the two-group case. The bounded extension is the
complete original periodic product. Its translated values are identified with the actual polynomial
local data, including the positive drawing coordinate and the original interval mass. The two
remaining inputs here are the selected-row translation and the four local tests; the files of the
two branches and the row-selection theorem supply them.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Local Filter

/-- Paper: b:sp-trans, b:sp-inner. The proved local theorem closes
the unchanged original polynomial interval once its actual four tests
and selected-row translation have been supplied. All thresholds precede
the original polynomial, positions, multiplier, twist, row representation,
interval and digit weights. The exact periodic extension removes any sign
restriction at translated points. This is the common last step of both branches. -/
theorem eventually_polynomial_selected_interval_bound {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (cutoff B : ℕ) (hcutoff : shape.degree ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff,
      originalOrder cutoff a ≤ B)
    (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ hYpositive : 0 < Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = shape.degree)
        (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
        (position : LocalLabel shape → ℝ)
        (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree),
      let polynomial := fun label : LocalLabel shape =>
        scaledInputPolynomial P (multiplier label.1) (position label)
      let constant := fun group : Fin shape.groups =>
        P.leadingCoeff * multiplier group ^ (shape.degree - 1)
      ∀ (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff))
        (representation : RowRepresentation (originalRows cutoff polynomial constant)
          (originalOrder cutoff) active),
      ∀ (D M R : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R)
        (hMD : M ∣ D ^ 2), M = D * R →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC cutoff : ℝ) + 1) →
      (R : ℝ) ≤ Y ^ zeta →
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta))
        (weights : LocalWeights shape),
      (∀ a j, weights a j 0 = 0) →
      ∀ (A : ℤ) (L : ℕ) (exceptional : Finset ℤ),
      (∀ n ∈ Finset.range L,
        Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
      (exceptional.card : ℝ) ≤ (3 : ℝ) ^ B * Y *
        (Y ^ zeta) ^ (-(10 * (weightG cutoff B : ℝ))) →
      OriginalPolynomialTranslation cutoff (by omega) polynomial constant representation
        (originalIntervalCenters A L) Y tau zeta →
      let U := ⌊Y ^ (2 * tau)⌋₊
      let order : active → ℕ := fun a => originalOrder cutoff a.val
      let b := constraintDenominator cutoff representation.denominator
      let coordinates := constraintCoordinates order cutoff representation.denominator D M
        representation.denominator_pos hD hM
        (fun a => (originalOrder_bounds (by omega : 2 ≤ cutoff) a.val).2) hMD
      let radius := constraintRadius order cutoff (Y ^ zeta)
      let value := fun (n : ℤ) (a : active) =>
        (originalRows cutoff polynomial constant a.val).eval (n : ℝ)
      let weight := fun (n : ℤ) (u : Fin U) =>
        coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
      let datum := polynomialPairDatum shape P hP multiplier hmultiplier position
        (fun n : Fin L => A + (n.val : ℤ)) b D R
        (Nat.one_le_pow _ _ representation.denominator_pos) hD hR twist htwist
      ∀ hweight : ∀ n u, 0 ≤ weight n u,
      LocalHypotheses grid
        (originalPairData (originalIntervalMass Y (originalBadIndices A L exceptional))
          (originalIntervalMass_nonneg hYpositive.le (originalBadIndices A L exceptional))
          (fun n : Fin L => weight (A + n.val))
          (fun n => hweight (A + n.val)) datum) →
        ‖(Y : ℂ)⁻¹ * intervalSum A L
          (fun n => periodicPolynomialPhase fixed (localEpsilon fixed) (Y ^ zeta)
            P weights multiplier position twist (n : ℝ))‖ ≤
          C * (Y ^ zeta) ^ (-c * carryDefect (shape.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  have hr : 2 ≤ cutoff := hs.trans hcutoff
  have hsum (active : Finset (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff)) :
      ∑ a : active, originalOrder cutoff a.val ≤ B := by
    simpa only [constraintLabel_card] using originalConstraintLabel_card_le active hcount
  obtain ⟨c, C, hc, hC, hlocal⟩ :=
    eventually_original_interval_power_saving fixed (by positivity : 0 ≤ (3 : ℝ) ^ B)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (show 0 < 2 * tau by positivity),
    (tendsto_rpow_atTop hzeta).eventually hlocal,
    (tendsto_rpow_atTop hzeta).eventually (eventual_local_radix_bounds fixed),
    (tendsto_rpow_atTop hzeta).eventually (eventually_polynomial_local_lengths fixed hs hcap),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 2))]
      with Y hY hU hlocal hradix hlength hZ
  intro hYpositive P hP multiplier hmultiplier position twist htwist
  dsimp only
  intro active representation D M R hD hM hR hMD hMR hDheight hRheight
    grid weights hw A L exceptional hinterval hbad htranslation
  intro hweight hdata
  let N := Y ^ zeta
  have hN : 1 ≤ N := Real.one_le_rpow hY hzeta.le
  let U := ⌊Y ^ (2 * tau)⌋₊
  let X := localOuterLength N
  let T := localInnerLength fixed (localEpsilon fixed) N
  have hUpos : 0 < U := hU.1
  have hXpos : 0 < X := by
    simpa only [X, N, localOuterLength, Int.floor_toNat, Real.rpow_two] using hZ.1
  have hQpos : 0 < localRadix fixed (localEpsilon fixed) N := by
    exact (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4)
      (hradix.2 fixed.reference.2.1).2.2).trans_le
        (localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)
  have hTpos : 0 < T := pow_pos hQpos _
  letI : NeZero U := ⟨Nat.ne_of_gt hUpos⟩
  letI : NeZero X := ⟨Nat.ne_of_gt hXpos⟩
  letI : NeZero T := ⟨Nat.ne_of_gt hTpos⟩
  let inner := (FiniteLaw.uniform (Fin X)).prod (FiniteLaw.uniform (Fin T))
  let polynomial := fun label : LocalLabel shape =>
    scaledInputPolynomial P (multiplier label.1) (position label)
  let constant := fun group : Fin shape.groups =>
    P.leadingCoeff * multiplier group ^ (shape.degree - 1)
  let order : active → ℕ := fun a => originalOrder cutoff a.val
  let b := constraintDenominator cutoff representation.denominator
  let coordinates := constraintCoordinates order cutoff representation.denominator D M
    representation.denominator_pos hD hM (fun a => (originalOrder_bounds hr a.val).2) hMD
  let radius := constraintRadius order cutoff N
  let value := fun (n : ℤ) (a : active) =>
    (originalRows cutoff polynomial constant a.val).eval (n : ℝ)
  let weight := fun (n : ℤ) (u : Fin U) =>
    coordinates.weight radius (value n) (fun _ => 0) ((1 : ℤ) + u.val)
  let G := fun n : ℤ => periodicPolynomialPhase fixed (localEpsilon fixed) N
    P weights multiplier position twist (n : ℝ)
  let shift := fun (u : Fin U) (x : Fin X × Fin T) =>
    originalPolynomialShift cutoff representation.denominator D (u, x)
  let datum := polynomialPairDatum shape P hP multiplier hmultiplier position (U := U)
    (fun n : Fin L => A + (n.val : ℤ)) b D R
    (Nat.one_le_pow _ _ representation.denominator_pos) hD hR twist htwist
  have hG (n : ℤ) : ‖G n‖ ≤ 1 :=
    (norm_periodicPolynomialPhase fixed (localEpsilon fixed) N P weights multiplier position twist _).le
  have hinner (n : Fin L) (u : Fin U) :
      inner.complex (fun x => G (A + n.val + shift u x)) =
        localInnerMean fixed (localEpsilon fixed) N weights (datum n u) := by
    dsimp only [datum, polynomialPairDatum]
    rw [← polynomialLocalDatum_uniform_inner_eq_periodicPhase]
    apply congrArg inner.complex
    funext point
    dsimp only [G, shift, originalPolynomialShift, b]
    congr 1
    push_cast
    ring
  have hWheight (n : ℤ) (u : Fin U) : weight n u ≤ N ^ (weightG cutoff B : ℝ) :=
    (polynomial_constraintWeight_bounds order cutoff B representation.denominator D M
      (by omega) hB (hsum active) representation.denominator_pos hD hM
      (fun a => (originalOrder_bounds hr a.val).2) hMD hN (value n) (fun _ => 0)
      ((1 : ℤ) + u.val)).2
  have hXheight : (X : ℝ) ≤ N ^ 2 := by
    simpa only [X, N, localOuterLength, Int.floor_toNat, Real.rpow_two] using hZ.2.2
  have hTheight : (T : ℝ) ≤ N ^ 2 := hlength.2.trans (by nlinarith)
  have hL : (L : ℝ) ≤ 2 * Y := by
    have h := originalInterval_length_le_real_scale hYpositive.le hinterval
    linarith
  have hshift := htranslation D M R hD hM hR hMD hMR hDheight hRheight
    U X T rfl hXheight hTheight A L
    (fun n hn => originalIntervalCenters_mem A L ⟨n, Finset.mem_range.mp hn⟩)
    hinterval hL G hG
  exact hlocal grid weights hw L U inner Y hYpositive A
    (originalBadIndices A L exceptional) weight hweight G shift datum hG hinner
    (weightG cutoff B) (weight_parameters_pos (by omega) hB).2.1 hWheight
    (originalBadIndices_bound A L exceptional (weightG cutoff B) hbad) hshift hdata

end GelfondSarnak.Transfer
