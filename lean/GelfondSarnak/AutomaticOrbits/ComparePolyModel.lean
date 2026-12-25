import GelfondSarnak.AutomaticOrbits.CompareModelOps
import GelfondSarnak.AutomaticOrbits.WindowCellsShift
import GelfondSarnak.AutomataComparison.PolynomialFloors

/-!
# Polynomial local models after row selection (degree at least two)

Paper, §`b:rational-models`: "The preparation of §`b:sp-pol` applies with one position per
representative base and the additive constant `b_a` in the model for base `a`." The data, the
derivative rows, their stopping scale and the constraint weight `W` are those of the original
preparation and are independent of the constants `b_a`; the constants are added to the model
polynomials only (`cmpShiftData`), which preserves all four local tests
(`localHypotheses_cmpShiftData`). The positive weighted translation `(b:sp-trans)` holds for
every sequence bounded by one (`AutomataComparison.intervalSum_sub_originalPairMean_le`).

`cmp_model_of_selected` is the common last step for one and two groups: from the selected rows,
the translation and the four tests of the unshifted data it produces a `CmpModel` for the shifted
inputs `P(m_g n + j) + b_a` and the signed twist phase.
-/

set_option autoImplicit false

noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Parameters Local Transfer PolynomialRows AutomataComparison

/-- The translation error `(3^B + 1) N^{-1}` of the positive weighted translation. -/
def cmpPolyError (B : ℕ) (N : ℝ) : ℝ := ((3 : ℝ) ^ B + 1) * N ^ (-1 : ℝ)

/-- Paper: §`b:rational-models` and `(b:sp-trans)`. After row selection, translation and the
four local tests of the original data, the shifted model polynomials give a local model with the
original translation error, for every additive constant per base. -/
theorem cmp_model_of_selected {shape : LocalShape} (fixed : LocalFixed shape)
    (cutoff B : ℕ) (hcutoff : 2 ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff,
      originalOrder cutoff a ≤ B)
    {Y tau zeta : ℝ} (hY1 : 1 ≤ Y) (hN2 : 2 ≤ Y ^ zeta) (htau : 0 < tau) (hzeta : 0 < zeta)
    (P : ℝ[X]) (hP : P.natDegree = shape.degree)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) :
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
    ∀ (grid : LocalGrid fixed (localEpsilon fixed) (Y ^ zeta)),
    ∀ (A : ℤ) (L : ℕ) (exceptional : Finset ℤ),
    (∀ n ∈ Finset.range L,
      Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
    (exceptional.card : ℝ) ≤ (3 : ℝ) ^ B * Y *
      (Y ^ zeta) ^ (-(10 * (weightG cutoff B : ℝ))) →
    OriginalPolynomialTranslation cutoff hcutoff polynomial constant representation
      (originalIntervalCenters A L) Y tau zeta →
    0 < ⌊Y ^ (2 * tau)⌋₊ →
    0 < localOuterLength (Y ^ zeta) →
    (localOuterLength (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ 2 →
    0 < localInnerLength fixed (localEpsilon fixed) (Y ^ zeta) →
    (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤ (Y ^ zeta) ^ 2 →
    let U := ⌊Y ^ (2 * tau)⌋₊
    let order : active → ℕ := fun a => originalOrder cutoff a.val
    let b := constraintDenominator cutoff representation.denominator
    let coordinates := constraintCoordinates order cutoff representation.denominator D M
      representation.denominator_pos hD hM
      (fun a => (originalOrder_bounds hcutoff a.val).2) hMD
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
        (originalIntervalMass_nonneg (zero_le_one.trans hY1) (originalBadIndices A L exceptional))
        (fun n : Fin L => weight (A + n.val))
        (fun n => hweight (A + n.val)) datum) →
    ∀ shift : Fin shape.baseCount → ℝ,
      ∃ model : CmpModel ⟨shape, fixed⟩ Y zeta
        (fun label n => P.eval (multiplier label.1 * (n : ℝ) + position label) + shift label.2.1)
        (fun n => ∑ group : Fin shape.groups,
          (-1 : ℝ) ^ group.val * twist.eval (multiplier group * (n : ℝ)))
        (fun G => (Y : ℂ)⁻¹ * intervalSum A L G)
        (cmpPolyError B (Y ^ zeta)),
        model.configuration.scale = Y ^ zeta := by
  intro polynomial constant active representation D M R hD hM hR hMD hMR hDheight hRheight
    grid A L exceptional hinterval hbad htranslation hUpos hXpos hXheight hTpos hTheight
    U order b coordinates radius value weight datum hweight hdata shift
  have hY : 0 < Y := zero_lt_one.trans_le hY1
  have hsum : ∑ a : active, originalOrder cutoff a.val ≤ B := by
    simpa only [constraintLabel_card] using originalConstraintLabel_card_le active hcount
  have hN : 1 ≤ Y ^ zeta := one_le_two.trans hN2
  have hWheight (n : ℤ) (u : Fin U) : weight n u ≤ (Y ^ zeta) ^ (weightG cutoff B : ℝ) :=
    (polynomial_constraintWeight_bounds order cutoff B representation.denominator D M
      (by omega) hB hsum representation.denominator_pos hD hM
      (fun a => (originalOrder_bounds hcutoff a.val).2) hMD hN (value n) (fun _ => 0)
      ((1 : ℤ) + u.val)).2
  have hL : (L : ℝ) ≤ 2 * Y := by
    have h := originalInterval_length_le_real_scale hY.le hinterval
    linarith
  have : NeZero U := ⟨Nat.ne_of_gt hUpos⟩
  have : NeZero (localOuterLength (Y ^ zeta)) := ⟨Nat.ne_of_gt hXpos⟩
  have : NeZero (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta)) := ⟨Nat.ne_of_gt hTpos⟩
  let pairData := originalPairData (originalIntervalMass Y (originalBadIndices A L exceptional))
    (originalIntervalMass_nonneg hY.le (originalBadIndices A L exceptional))
    (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum
  let configuration : CmpConfiguration ⟨shape, fixed⟩ Y zeta :=
    { scale := Y ^ zeta
      scale_ge_two := hN2
      scale_lower := le_rfl
      grid := grid
      count := Fintype.card (Fin L × Fin U)
      data := cmpShiftData pairData (fun _ => shift)
      tests := localHypotheses_cmpShiftData grid pairData (fun _ => shift) hdata }
  let point : Fin configuration.count → Fin (localOuterLength configuration.scale) →
      Fin (localInnerLength fixed (localEpsilon fixed) configuration.scale) → ℤ :=
    fun i x t => A + ((originalPairEnumeration L U i).1.val : ℤ) +
      originalPolynomialShift cutoff representation.denominator D
        ((originalPairEnumeration L U i).2, (x, t))
  have hpointCast (i : Fin configuration.count) (x : Fin (localOuterLength configuration.scale))
      (t : Fin (localInnerLength fixed (localEpsilon fixed) configuration.scale)) :
      ((point i x t : ℤ) : ℝ) = ((A + ((originalPairEnumeration L U i).1.val : ℤ) : ℤ) : ℝ) +
        ((x.val : ℝ) + ((b * D * ((originalPairEnumeration L U i).2.val + 1) : ℕ) : ℝ) *
          (t.val : ℝ)) := by
    simp only [point, originalPolynomialShift, b]
    push_cast
    ring
  refine ⟨⟨configuration, point, ?_, ?_, ?_⟩, rfl⟩
  · intro i x t label
    change ((cmpShiftDatum (pairData.datum i) shift).polynomial label).eval _ = _
    rw [cmpShiftDatum_eval]
    change ((polynomialLocalDatum shape P hP multiplier hmultiplier position
        ((A + ((originalPairEnumeration L U i).1.val : ℤ) : ℤ) : ℝ)
        (b * D * ((originalPairEnumeration L U i).2.val + 1)) R _ hR twist htwist).polynomial
          label).eval _ + shift label.2.1 = _
    rw [polynomialLocalDatum_eval, hpointCast]
    rfl
  · intro i x t
    change (signedInputTwist shape twist multiplier
        ((A + ((originalPairEnumeration L U i).1.val : ℤ) : ℤ) : ℝ)).eval
        ((x.val : ℝ) + ((b * D * ((originalPairEnumeration L U i).2.val + 1) : ℕ) : ℝ) *
          (t.val : ℝ)) = _
    rw [signedInputTwist_eval, hpointCast]
  · intro G hG
    have herr := intervalSum_sub_originalPairMean_le fixed cutoff B hcutoff hB polynomial constant
      representation hY hN htau hzeta D M R hD hM hR hMD hMR hDheight hRheight rfl hXheight
      hTheight A L hinterval hL exceptional hbad htranslation G hG weight hweight hWheight
      (fun _ _ => rfl)
    rw [show cmpPolyError B (Y ^ zeta) = ((3 : ℝ) ^ B + 1) * (Y ^ zeta) ^ (-1 : ℝ) from rfl]
    convert herr using 3
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change ((originalIntervalMass Y (originalBadIndices A L exceptional)
        (originalPairEnumeration L U i).1 *
      weight (A + ((originalPairEnumeration L U i).1.val : ℤ))
        (originalPairEnumeration L U i).2 / (U : ℝ) : ℝ) : ℂ) = _
    push_cast
    rfl

/-- The outer and inner sample lengths are positive and at most `N^2`, eventually in `N`. -/
theorem cmp_eventually_local_lengths {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ)) :
    ∀ᶠ N : ℝ in Filter.atTop, 2 ≤ N ∧ 0 < localOuterLength N ∧
      (localOuterLength N : ℝ) ≤ N ^ 2 ∧
      0 < localInnerLength fixed (localEpsilon fixed) N ∧
      (localInnerLength fixed (localEpsilon fixed) N : ℝ) ≤ N ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), eventual_local_radix_bounds fixed,
    eventually_polynomial_local_lengths fixed hs hcap,
    eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 2)] with N hN hradix hlength hZ
  have hXpos : 0 < localOuterLength N := by
    simpa only [localOuterLength, Int.floor_toNat, Real.rpow_two] using hZ.1
  have hXheight : (localOuterLength N : ℝ) ≤ N ^ 2 := by
    simpa only [localOuterLength, Int.floor_toNat, Real.rpow_two] using hZ.2.2
  have hQpos : 0 < localRadix fixed (localEpsilon fixed) N :=
    (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) (hradix.2 fixed.reference.2.1).2.2).trans_le
      (localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)
  have hTpos : 0 < localInnerLength fixed (localEpsilon fixed) N := pow_pos hQpos _
  have hTheight : (localInnerLength fixed (localEpsilon fixed) N : ℝ) ≤ N ^ 2 :=
    hlength.2.trans (by nlinarith)
  exact ⟨hN, hXpos, hXheight, hTpos, hTheight⟩

end GelfondSarnak.AutomaticOrbits
