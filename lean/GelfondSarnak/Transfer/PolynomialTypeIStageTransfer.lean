module

public import GelfondSarnak.Transfer.PolynomialStageDefs
public import GelfondSarnak.Transfer.PolynomialConfiguration
public import GelfondSarnak.Transfer.PolynomialGridFamily
public import GelfondSarnak.Transfer.PolynomialIntervalClosure
public import Mathlib.Data.Finset.Max
public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.LocalHypotheses

@[expose] public section

/-! # The actual Type-I stopping stage closes the original interval -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters TestGeometry Filter

private theorem finite_positive_constant_bounds {Stage : Type*} [Fintype Stage]
    (small large : Stage → ℝ) (hsmall : ∀ stage, 0 < small stage)
    (hlarge : ∀ stage, 0 < large stage) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ stage, c ≤ small stage) ∧ (∀ stage, large stage ≤ C) := by
  let candidates : Finset ℝ := insert 1 ((Finset.univ : Finset Stage).image small)
  have hne : candidates.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let c := candidates.min' hne
  let C := 1 + ∑ stage, large stage
  have hc : 0 < c := by
    apply (Finset.lt_min'_iff candidates hne).mpr
    intro value hvalue
    rcases Finset.mem_insert.mp hvalue with heq | hvalue
    · rw [heq]
      norm_num
    · obtain ⟨stage, _, rfl⟩ := Finset.mem_image.mp hvalue
      exact hsmall stage
  have hsum : 0 ≤ ∑ stage, large stage :=
    Finset.sum_nonneg (fun stage _ => (hlarge stage).le)
  refine ⟨c, C, hc, by dsimp only [C]; linarith, ?_, ?_⟩
  · intro stage
    apply Finset.min'_le
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
      ⟨stage, Finset.mem_univ _, rfl⟩))
  · intro stage
    have hh := Finset.single_le_sum (f := large)
      (fun other _ => (hlarge other).le) (Finset.mem_univ stage)
    dsimp only [C]
    linarith

/-- Paper: b:sp-rows, b:sp-trans, b:sp-inner, b:mb-slopeleading,
b:mb-slopedifference, b:glob-coefficient-uniformity. The actual original
Type-I stopping-stage selection, arithmetic local hypotheses and weighted
translation give a positive power bound for the complete original periodic
phase at the selected stage. The grid family precedes every polynomial,
position and multiplier. The statement is an actual interval result, before the
later digital-window identification and the global summation over original
intervals. -/
theorem eventually_typeI_polynomial_stage_transfer
    (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff,
      originalOrder cutoff a ≤ B)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    {star : Fin data.bases.count} {referencePosition : Fin (data.positionCount star)}
    {p : ℕ} (hp : p.Prime) {length : ℝ}
    (configuration : PolynomialConfigurationFacts
      (globalLocalShape data degree 1 hdegree (Or.inl rfl))
      star referencePosition cutoff p length fixed)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    {terminal leadingLower : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau cutoff
      (Fintype.card (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff)) /
        (10000 * B * rowHeightExponent cutoff B))
    (hleadingLower : 0 < leadingLower) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ grids : PolynomialGridFamily
        (fun _ : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff => fixed)
        (fun _ => p) (fun _ => (1 / 10 : ℝ))
        (polynomialTransferStageZeta
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal) Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        ∀ a j, (positions a j : ℝ) ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ m : ℕ, 1 ≤ m →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        P.coeff degree * (m : ℝ) ^ degree ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000)) →
      ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
      ∀ weights : LocalWeights (globalLocalShape data degree 1 hdegree (Or.inl rfl)),
      (∀ a j, weights a j 0 = 0) →
      ∀ (A : ℤ) (L : ℕ),
      (∀ n ∈ Finset.range L,
        Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
      ∃ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          periodicPolynomialPhase fixed (localEpsilon fixed)
            (Y ^ polynomialTransferStageZeta
              (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage)
            P weights (fun _ : Fin 1 => (m : ℝ))
            (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
            twist (n : ℝ))‖ ≤
          C * Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  let Stage := PolynomialTransferStage shape cutoff
  let stages := Fintype.card (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff)
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hr : 2 ≤ cutoff := hs.trans hcutoff
  have hr1 : 1 ≤ cutoff := hdegree.trans hcutoff
  have htau (stage : Stage) : 0 < rowTau cutoff stage.val := rowTau_pos hr1 stage.val
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos hr1 B stages hterminal stage.val
  have hsmall (stage : Stage) : zeta stage ≤
      rowTau cutoff stage.val / (1000 * B * weightF cutoff B) :=
    rowZeta_weight_margin hr1 hB hterminal hterminalBound (by have := stage.isLt; omega)
  have hmassBound : 2 ≤ fixed.massBound := by rw [configuration.massBound_eq]
  have hheight := configuration.heightScale_typeI (by rfl)
  have hlocal (stage : Stage) :=
    eventually_typeI_original_local_hypotheses_uniform_of_scale_bound
      data degree cutoff B hdegree hs hcutoff hB hcount hleadingLower fixed
      configuration.retained_eq hmassBound configuration.testPower_le_thousandth
      configuration.badBound_covers configuration.independent_reference hp
      configuration.prime_dvd_reference configuration.epsilon_le_thousandth
      configuration.epsilon_le_row_fourth configuration.epsilon_le_omega_fourth
      configuration.testPower_le_nu hheight homega hC (htau stage) (hzeta stage) (hsmall stage)
  have hclosure (stage : Stage) := eventually_polynomial_selected_interval_bound
    fixed hs cutoff B hcutoff hB hcount configuration.testPower_le_thousandth
    (htau stage) (hzeta stage)
  choose small large hsmallPos hlargePos hclosure using hclosure
  obtain ⟨c, C, hc, hCpos, hcStage, hCStage⟩ :=
    finite_positive_constant_bounds (fun stage => zeta stage * small stage) large
      (fun stage => mul_pos (hzeta stage) (hsmallPos stage)) hlargePos
  have hgrids := eventually_nonempty_polynomialGridFamily
    (fun _ : Stage => fixed) (fun _ => p) (fun _ => (1 / 10 : ℝ)) zeta
    (fun _ => hs) (fun _ => configuration.independent_reference)
    (fun _ => hp) (fun _ => configuration.prime_dvd_reference)
    (fun _ => configuration.epsilon_le_thousandth)
    (fun _ => configuration.epsilon_le_omega_fourth) (fun _ => le_rfl)
    (fun _ => (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hs))
    (fun _ => hheight) hzeta
  refine ⟨c, C, hc, hCpos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hgrids,
    eventually_original_selection_with_translation
      (Position := TypeILabel data degree hdegree) (Group := Fin 1)
      cutoff B hr hB hcount hterminal hterminalBound,
    eventually_all.mpr hlocal, eventually_all.mpr hclosure]
      with Y hY hgrids hselection hlocal hclosure
  let grids : PolynomialGridFamily (fun _ : Stage => fixed) (fun _ => p)
      (fun _ => (1 / 10 : ℝ)) zeta Y := Classical.choice hgrids
  refine ⟨grids, ?_⟩
  intro P hP hleading positions hinjective hpositions m hm hscale twist htwist weights hw A L hinterval
  have hYpositive : 0 < Y := zero_lt_one.trans_le hY
  let polynomial : TypeILabel data degree hdegree → ℝ[X] := fun label =>
    scaledInputPolynomial P (m : ℝ) (positions label.2.1 label.2.2 : ℝ)
  let constant : Fin 1 → ℝ := fun _ => P.coeff degree * (m : ℝ) ^ (degree - 1)
  have hpolynomial (label : TypeILabel data degree hdegree) :
      (polynomial label).natDegree ≤ cutoff :=
    (scaledInputPolynomial_natDegree P hP.le _ _).trans hcutoff
  obtain ⟨index, active, representation, hindex, hremaining, control,
    hbad, hgood, _hmeans, htranslation⟩ :=
    hselection polynomial constant hpolynomial (originalIntervalCenters A L)
      (originalIntervalCenters_box hYpositive.le hinterval)
  have hindex' : index ≤ Fintype.card (OriginalLabel (LocalLabel shape) (Fin shape.groups) cutoff) :=
    hindex
  let stage : Stage := ⟨index, by omega⟩
  let N := Y ^ zeta stage
  let tau := rowTau cutoff index
  let witness := grids stage
  let R := polynomialGridReturnModulus fixed p N
  let D := witness.grid.commonModulus / R
  let exceptional := originalBadSet (typeIRows data degree cutoff hdegree P positions m)
    active (originalIntervalCenters A L) ⌊N ^ (weightF cutoff B : ℝ)⌋₊ (Y ^ (-tau))
  let bad := originalBadIndices A L exceptional
  let center : Fin L → ℤ := fun n => A + (n.val : ℤ)
  have hN : 1 ≤ N := Real.one_le_rpow hY (hzeta stage).le
  have hL : (L : ℝ) ≤ Y + 1 := originalInterval_length_le_real_scale hYpositive.le hinterval
  have hcenter (n : Fin L) (_hn : n.val ∉ bad) :
      Y / 2 ≤ (center n : ℝ) ∧ (center n : ℝ) ≤ 3 * Y := by
    have hh := hinterval n.val (Finset.mem_range.mpr n.isLt)
    dsimp only [center]
    constructor <;> linarith
  have hnonres (n : Fin L) (hn : n.val ∉ bad) :
      RowNonresonance
        (fun a : active => (typeIRows data degree cutoff hdegree P positions m a.val).eval
          (center n : ℝ)) (N ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) := by
    apply hgood (center n) (originalIntervalCenters_mem A L n)
    intro hmem
    exact hn ((originalBadIndices_mem_iff A L exceptional n).mpr hmem)
  obtain ⟨hD, hMD, hweight, hdata⟩ :=
    (hlocal stage) hYpositive P hP hleading witness.grid witness.lowerHeight_eq
      witness.retainedHeight_eq witness.commonMultiplier witness.commonMultiplier_pos
      witness.commonModulus_eq witness.inverse_congruence witness.foreign_divisibility
      witness.commonModulus_le positions hinjective (hpositions stage) m hm (hscale stage)
      twist htwist active representation control L center bad hL hcenter hnonres
  have hDheight : (D : ℝ) ≤ N ^ ((weightC cutoff : ℝ) + 1) := by
    calc
      _ ≤ (witness.grid.commonModulus : ℝ) := by exact_mod_cast witness.quotient_le_common
      _ ≤ N ^ modulusConstant data.bases.count degree := witness.commonModulus_le
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith [hC])
  have hRheight : (R : ℝ) ≤ N := witness.returnModulus_le.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (19 / 25 : ℝ) ≤ 1))
  let order : active → ℕ := fun a => originalOrder cutoff a.val
  have hsum : ∑ a : active, order a ≤ B := by
    simpa only [constraintLabel_card] using originalConstraintLabel_card_le active hcount
  have hweightAll (n : ℤ) (u : Fin ⌊Y ^ (2 * tau)⌋₊) :=
    (polynomial_constraintWeight_bounds order cutoff B representation.denominator D
      witness.grid.commonModulus hr1 hB hsum representation.denominator_pos hD
      witness.grid.commonModulus_pos (fun a => (originalOrder_bounds hr a.val).2) hMD hN
      (fun a : active => (typeIRows data degree cutoff hdegree P positions m a.val).eval (n : ℝ))
      (fun _ => 0) ((1 : ℤ) + u.val)).1
  have hmultiplier : ∀ _ : Fin 1, (m : ℝ) ≠ 0 := by
    intro _
    exact_mod_cast (show m ≠ 0 by omega)
  have hcoeff : P.coeff degree = P.leadingCoeff := by rw [← hP]; rfl
  have hclosed := (hclosure stage) hYpositive P hP (fun _ : Fin 1 => (m : ℝ)) hmultiplier
    (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ)) twist htwist
  rw [← hcoeff] at hclosed
  have hresult := hclosed active representation D witness.grid.commonModulus R hD
    witness.grid.commonModulus_pos witness.returnModulus_pos hMD
    witness.commonModulus_factorization hDheight hRheight witness.grid weights hw A L exceptional
    hinterval hbad htranslation hweightAll hdata
  refine ⟨stage, ?_⟩
  have hdefect : 0 ≤ carryDefect (data.bases.base fixed.reference.2.1)
      (weights fixed.reference.2.1 fixed.reference.2.2) := carryDefect_nonneg _ _
  have hpower : (Y ^ zeta stage) ^ (-small stage *
      carryDefect (data.bases.base fixed.reference.2.1)
        (weights fixed.reference.2.1 fixed.reference.2.2)) ≤
      Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
        (weights fixed.reference.2.1 fixed.reference.2.2)) := by
    rw [← Real.rpow_mul (zero_le_one.trans hY)]
    apply Real.rpow_le_rpow_of_exponent_le hY
    have hh := mul_le_mul_of_nonneg_right (hcStage stage) hdefect
    nlinarith only [hh]
  exact hresult.trans ((mul_le_mul_of_nonneg_left hpower (hlargePos stage).le).trans
    (mul_le_mul_of_nonneg_right (hCStage stage) (Real.rpow_nonneg (zero_le_one.trans hY) _)))

end GelfondSarnak.Transfer
