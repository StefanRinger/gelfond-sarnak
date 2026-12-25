module

public import GelfondSarnak.Transfer.PolynomialStageDefs
public import GelfondSarnak.Transfer.PolynomialConfiguration
public import GelfondSarnak.Transfer.PolynomialGridFamily
public import GelfondSarnak.Transfer.PolynomialIntervalClosure
public import Mathlib.Data.Finset.Max
public import GelfondSarnak.Transfer.PolynomialRows.Connection.LocalHypotheses
public import GelfondSarnak.Transfer.PolynomialRows.Connection.StageUnion

@[expose] public section

/-! # The actual Type-II stopping stage closes the original interval -/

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

/-- Paper: b:sp-rows, b:sp-II, b:sp-trans, b:sp-inner, b:mb-upper, b:sp-scalar, b:glob-coefficient-uniformity. One actual stage-grid family,
chosen before every input and original multiplier pair, has a common
power-density exceptional population and a defect-dependent power bound
for every remaining original pair. The arbitrary first-multiplier law,
the natural dyadic pair count, and the actual periodic phase all retain
their original normalization. Row selection supplies the representation,
control, original exceptional centers, nonresonance and translation;
the concrete stage-union complement supplies the selected stage's genuine
arithmetic good event. -/
theorem eventually_typeII_polynomial_stage_transfer
    (data : GlobalData) (degree cutoff B : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel (Connection.TypeIILabel data degree hdegree) (Fin 2) cutoff,
      originalOrder cutoff a ≤ B)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    {star : Fin data.bases.count} {referencePosition : Fin (data.positionCount star)}
    {p : ℕ} (hp : p.Prime) {length : ℝ}
    (configuration : PolynomialConfigurationFacts
      (globalLocalShape data degree 2 hdegree (Or.inr rfl))
      star referencePosition cutoff p length fixed)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hC : modulusConstant data.bases.count degree ≤ (weightC cutoff : ℝ))
    {terminal leadingLower : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau cutoff
      (Fintype.card (OriginalLabel (Connection.TypeIILabel data degree hdegree) (Fin 2) cutoff)) /
        (10000 * B * rowHeightExponent cutoff B))
    (hleadingLower : 0 < leadingLower) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ grids : PolynomialGridFamily
        (fun _ : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff => fixed)
        (fun _ => p) (fun _ => degreeConstant degree)
        (polynomialTransferStageZeta
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal) Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        P.coeff degree ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100)) →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        ∀ a j, (positions a j : ℝ) ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ (M : ℕ) (hM : 1 ≤ M),
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        (Y ^ polynomialTransferStageZeta
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ)) →
      letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      let stageGrids := fun stage => (grids stage).grid
      let pairBad := Connection.typeIIStagePairBad data degree hdegree positions
        stageGrids (fun _ => p) (P.coeff degree)
      let badPairs := Connection.originalTypeIIStageBadPairs data degree hdegree positions
        stageGrids (fun _ => p) (P.coeff degree) M
      (∀ outer : FiniteLaw (Fin M),
        (outer.prod (FiniteLaw.uniform (Fin M))).real
          (fun pair => if pairBad (M + pair.1.val) (M + pair.2.val) then 1 else 0) ≤
          C * Y ^ (-c)) ∧
      ((badPairs.card : ℝ) ≤ (M : ℝ) ^ 2 * (C * Y ^ (-c))) ∧
      ∀ first second : ℕ,
      first ∈ Finset.Ico M (2 * M) → second ∈ Finset.Ico M (2 * M) →
      (first, second) ∉ badPairs →
      ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
      ∀ weights : LocalWeights (globalLocalShape data degree 2 hdegree (Or.inr rfl)),
      (∀ a j, weights a j 0 = 0) →
      ∀ (A : ℤ) (L : ℕ),
      (∀ n ∈ Finset.range L,
        Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
      ∃ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        ‖(Y : ℂ)⁻¹ * intervalSum A L (fun n =>
          periodicPolynomialPhase fixed (localEpsilon fixed)
            (Y ^ polynomialTransferStageZeta
              (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage)
            P weights (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ))
            (fun label : Connection.TypeIILabel data degree hdegree =>
              (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ))‖ ≤
          C * Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
  let Stage := PolynomialTransferStage shape cutoff
  let stages := Fintype.card (OriginalLabel (Connection.TypeIILabel data degree hdegree) (Fin 2) cutoff)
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
  have hheight := configuration.heightScale_typeII (by rfl)
  have hselectedHeight : fixed.heightScale fixed.reference.2.1 = degreeConstant degree +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) := by
    simpa only [bottomExponent, ite_true, globalLocalShape] using hheight fixed.reference.2.1
  have hlocal (stage : Stage) := Connection.eventually_typeII_original_pair_hypotheses
    data degree cutoff B hdegree hs hcutoff hB hcount fixed configuration.retained_eq
    hmassBound configuration.testPower_le_thousandth configuration.independent_reference hp
    configuration.prime_dvd_reference configuration.testPower_le_nu
    configuration.epsilon_le_omega_fourth configuration.epsilon_le_row_fourth
    hheight homega hC configuration.badBound_covers (htau stage) (hzeta stage) (hsmall stage)
  have hclosure (stage : Stage) := eventually_polynomial_selected_interval_bound
    fixed hs cutoff B hcutoff hB hcount configuration.testPower_le_thousandth
    (htau stage) (hzeta stage)
  choose small large hsmallPos hlargePos hclosure using hclosure
  obtain ⟨cLocal, CLocal, hcLocal, hCLocal, hcStage, hCStage⟩ :=
    finite_positive_constant_bounds (fun stage => zeta stage * small stage) large
      (fun stage => mul_pos (hzeta stage) (hsmallPos stage)) hlargePos
  obtain ⟨cBad, CBad, hcBad, hCBad, hbadPower⟩ := Connection.typeIIStageFailureSum_has_power_bound
    data degree hdegree hs (fun _ : Stage => fixed) (fun _ => p)
    (fun _ => localEpsilon fixed) zeta (fun _ => configuration.independent_reference)
    (fun _ => hp) (fun _ => configuration.prime_dvd_reference) hzeta
  let c := min cLocal cBad
  let C := CLocal + CBad
  have hgrids := eventually_nonempty_polynomialGridFamily
    (fun _ : Stage => fixed) (fun _ => p) (fun _ => degreeConstant degree) zeta
    (fun _ => hs) (fun _ => configuration.independent_reference)
    (fun _ => hp) (fun _ => configuration.prime_dvd_reference)
    (fun _ => configuration.epsilon_le_thousandth)
    (fun _ => configuration.epsilon_le_omega_fourth)
    (fun _ => (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hs))
    (fun _ => le_rfl) (fun _ => hheight) hzeta
  have hunion := Connection.eventually_uniform_typeII_stage_pair_bad_bound
    data degree hdegree hs (fun _ : Stage => fixed) (fun _ => p)
    (fun _ => localEpsilon fixed) zeta (fun _ => configuration.independent_reference)
    (fun _ => hp) (fun _ => configuration.prime_dvd_reference)
    (fun _ => configuration.epsilon_pos) (fun _ => configuration.epsilon_le_thousandth)
    (fun _ => configuration.epsilon_le_omega_fourth) (fun _ => hselectedHeight) hzeta hleadingLower
  refine ⟨c, C, lt_min hcLocal hcBad, add_pos hCLocal hCBad, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hgrids, hunion,
    eventually_original_selection_with_translation
      (Position := Connection.TypeIILabel data degree hdegree) (Group := Fin 2)
      cutoff B hr hB hcount hterminal hterminalBound,
    eventually_all.mpr hlocal, eventually_all.mpr hclosure]
      with Y hY hgrids hunion hselection hlocal hclosure
  let grids : PolynomialGridFamily (fun _ : Stage => fixed) (fun _ => p)
      (fun _ => degreeConstant degree) zeta Y := Classical.choice hgrids
  refine ⟨grids, ?_⟩
  intro P hP hleading hleadingHeight positions hinjective hpositions M hM hMheight
  dsimp only
  have hMpos : 0 < M := hM
  letI : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  let stageGrids := fun stage : Stage => (grids stage).grid
  have hfailure : Connection.typeIIStageFailureSum data degree hdegree
      (fun _ : Stage => fixed) (fun _ => p) (fun _ => localEpsilon fixed) zeta Y ≤
      C * Y ^ (-c) := by
    apply (hbadPower Y hY).trans
    calc
      CBad * Y ^ (-cBad) ≤ CBad * Y ^ (-c) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg (min_le_right cLocal cBad))) hCBad.le
      _ ≤ C * Y ^ (-c) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (Real.rpow_nonneg (zero_le_one.trans hY) _)
  have hcounts (outer : FiniteLaw (Fin M)) :=
    hunion stageGrids (fun stage => (grids stage).lowerHeight_eq)
      (fun stage => (grids stage).retainedHeight_eq)
      (P.coeff degree) hleading hleadingHeight positions hpositions M hMpos hMheight outer
  refine ⟨?_, ?_, ?_⟩
  · intro outer
    exact (hcounts outer).1.trans hfailure
  · exact (hcounts (FiniteLaw.uniform (Fin M))).2.trans
      (mul_le_mul_of_nonneg_left hfailure (sq_nonneg (M : ℝ)))
  intro first second hfirst hsecond hnotPair twist htwist weights hw A L hinterval
  have hYpositive : 0 < Y := zero_lt_one.trans_le hY
  have hgoodUnion : ¬ Connection.typeIIStagePairBad data degree hdegree positions
      stageGrids (fun _ => p) (P.coeff degree) first second := by
    intro hbad
    apply hnotPair
    exact (Connection.mem_originalTypeIIStageBadPairs data degree hdegree positions
      stageGrids (fun _ => p) (P.coeff degree) M first second).mpr ⟨hfirst, hsecond, hbad⟩
  let polynomial : Connection.TypeIILabel data degree hdegree → ℝ[X] := fun label =>
    scaledInputPolynomial P (twoGroupMultiplier first second label.1 : ℝ)
      (positions label.2.1 label.2.2 : ℝ)
  let constant : Fin 2 → ℝ := fun group =>
    P.coeff degree * (twoGroupMultiplier first second group : ℝ) ^ (degree - 1)
  have hpolynomial (label : Connection.TypeIILabel data degree hdegree) :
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
  let exceptional := originalBadSet
    (Connection.typeIIRows data degree cutoff hdegree P positions first second)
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
        (fun a : active => (Connection.typeIIRows data degree cutoff hdegree P positions first second a.val).eval
          (center n : ℝ)) (N ^ (weightF cutoff B : ℝ)) (Y ^ (-tau)) := by
    apply hgood (center n) (originalIntervalCenters_mem A L n)
    intro hmem
    exact hn ((originalBadIndices_mem_iff A L exceptional n).mpr hmem)
  have hgoodStage := (Connection.typeIIStagePairBad_complement data degree hdegree positions
    stageGrids (fun _ => p) (P.coeff degree) first second).mp hgoodUnion stage
  obtain ⟨hD, hMD, hweight, hdata⟩ :=
    (hlocal stage) hYpositive witness.grid witness.lowerHeight_eq witness.retainedHeight_eq
      witness.commonMultiplier witness.commonMultiplier_pos witness.commonModulus_eq
      witness.inverse_congruence witness.foreign_divisibility witness.commonModulus_le
      positions hinjective (hpositions stage) P hP M hM first second hfirst hsecond hgoodStage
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
      (fun a : active =>
        (Connection.typeIIRows data degree cutoff hdegree P positions first second a.val).eval (n : ℝ))
      (fun _ => 0) ((1 : ℤ) + u.val)).1
  have hmultiplier := twoGroupMultiplier_real_ne_zero hM hfirst hsecond
  have hcoeff : P.coeff degree = P.leadingCoeff := by rw [← hP]; rfl
  have hclosed := (hclosure stage) hYpositive P hP
    (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ)) hmultiplier
    (fun label : Connection.TypeIILabel data degree hdegree =>
      (positions label.2.1 label.2.2 : ℝ)) twist htwist
  rw [← hcoeff] at hclosed
  have hresult := hclosed active representation D witness.grid.commonModulus R hD
    witness.grid.commonModulus_pos witness.returnModulus_pos hMD
    witness.commonModulus_factorization hDheight hRheight witness.grid weights hw A L exceptional
    hinterval hbad htranslation hweightAll hdata
  refine ⟨stage, ?_⟩
  have hdefect : 0 ≤ carryDefect (data.bases.base fixed.reference.2.1)
      (weights fixed.reference.2.1 fixed.reference.2.2) := carryDefect_nonneg _ _
  have hcStage' : c ≤ zeta stage * small stage :=
    (min_le_left cLocal cBad).trans (hcStage stage)
  have hpower : (Y ^ zeta stage) ^ (-small stage *
      carryDefect (data.bases.base fixed.reference.2.1)
        (weights fixed.reference.2.1 fixed.reference.2.2)) ≤
      Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
        (weights fixed.reference.2.1 fixed.reference.2.2)) := by
    rw [← Real.rpow_mul (zero_le_one.trans hY)]
    apply Real.rpow_le_rpow_of_exponent_le hY
    have hh := mul_le_mul_of_nonneg_right hcStage' hdefect
    nlinarith only [hh]
  have hCStage' : large stage ≤ C :=
    (hCStage stage).trans (by dsimp only [C]; linarith)
  exact hresult.trans ((mul_le_mul_of_nonneg_left hpower (hlargePos stage).le).trans
    (mul_le_mul_of_nonneg_right hCStage' (Real.rpow_nonneg (zero_le_one.trans hY) _)))

end GelfondSarnak.Transfer
