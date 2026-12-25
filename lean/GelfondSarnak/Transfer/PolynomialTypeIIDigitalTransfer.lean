import GelfondSarnak.Transfer.PolynomialDigitalCore
import GelfondSarnak.Transfer.PolynomialTypeIIStageTransfer

/-! # The original Type-II digital interval transfer -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters TestGeometry Filter

/-- Paper: b:sp-II, b:sp-pol, b:mb-class, b:glob-coefficient-uniformity.
The original two-group digital phase admits arbitrary zero-normalized
digit weights, including the actual combined weights of dependent bases.
The grid family, original pair exception, arbitrary outer law, and natural
pair count are exactly those of the selected-stage transfer. All weights
are chosen after the common threshold and grids. Their selected carry
defect gives the remaining pair contraction without a positivity or
scalar-frequency hypothesis. -/
theorem eventually_typeII_polynomial_digit_weight_transfer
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
    (hleadingLower : 0 < leadingLower)
    (coefficientExponent kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hwindow : ∀ stage : PolynomialTransferStage
        (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
      polynomialStageTruncationExponent degree coefficientExponent kappa ≤
        polynomialTransferStageZeta
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage *
          fixed.windowLength) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ grids : PolynomialGridFamily
        (fun _ : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff => fixed)
        (fun _ => p) (fun _ => degreeConstant degree)
        (polynomialTransferStageZeta
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal) Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        P.coeff degree ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100)) →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ Y) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        ∀ a j, (positions a j : ℝ) ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ (M : ℕ) (hM : 1 ≤ M), (M : ℝ) ≤ Y ^ kappa →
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
      ∀ A L : ℕ,
      (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
        originalPolynomialPhase (globalLocalShape data degree 2 hdegree (Or.inr rfl))
          P weights (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ))
          (fun label : Connection.TypeIILabel data degree hdegree =>
            (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ)‖ ≤
        C * Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
          (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (Connection.TypeIILabel data degree hdegree) (Fin 2) cutoff))
      hterminal stage.val
  obtain ⟨c, C, hc, hCpos, hstage⟩ := eventually_typeII_polynomial_stage_transfer
    data degree cutoff B hdegree hs hcutoff hB hcount fixed hp configuration homega hC
    hterminal hterminalBound hleadingLower
  let pieces : ℝ := ((2 * (Fintype.card (LocalLabel shape) * degree) + 1 : ℕ) : ℝ)
  have hpieces : 1 ≤ pieces := by
    dsimp only [pieces]
    exact_mod_cast (show 1 ≤ 2 * (Fintype.card (LocalLabel shape) * degree) + 1 by omega)
  have hCenlarge : C ≤ pieces * C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpieces hCpos.le
  have htruncation := eventually_uniform_polynomial_stage_truncation
    (fun _ : Stage => fixed) degree coefficientExponent kappa zeta hkappa hzeta hwindow
  have hradix := eventually_all.mpr (fun stage : Stage =>
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventual_local_radix_bounds fixed))
  refine ⟨c, pieces * C, hc, mul_pos (zero_lt_one.trans_le hpieces) hCpos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hstage, htruncation, hradix]
    with Y hY hstage htruncation hradix
  obtain ⟨grids, hstage⟩ := hstage
  refine ⟨grids, ?_⟩
  intro P hP hleading hcoeff hleadingHeight positions hinjective hpositionY hpositions
    M hM hMupper hMheight
  dsimp only
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨hmass, hcard, hcontract⟩ :=
    hstage P hP hleading hleadingHeight positions hinjective hpositions M hM hMheight
  have herror : C * Y ^ (-c) ≤ (pieces * C) * Y ^ (-c) :=
    mul_le_mul_of_nonneg_right hCenlarge (Real.rpow_nonneg (zero_le_one.trans hY) _)
  refine ⟨fun outer => (hmass outer).trans herror,
    hcard.trans (mul_le_mul_of_nonneg_left herror (sq_nonneg (M : ℝ))), ?_⟩
  intro first second hfirst hsecond hnotPair twist htwist weights hw A L hinterval
  let multiplier : Fin 2 → ℝ := fun group => (twoGroupMultiplier first second group : ℝ)
  let position : LocalLabel shape → ℝ := fun label => (positions label.2.1 label.2.2 : ℝ)
  have hmultiplierBox (group : Fin 2) :
      1 ≤ twoGroupMultiplier first second group ∧ twoGroupMultiplier first second group < 2 * M := by
    dsimp only [twoGroupMultiplier]
    split_ifs
    · exact ⟨hM.trans (Finset.mem_Ico.mp hfirst).1, (Finset.mem_Ico.mp hfirst).2⟩
    · exact ⟨hM.trans (Finset.mem_Ico.mp hsecond).1, (Finset.mem_Ico.mp hsecond).2⟩
  have hmultiplierLower (group : Fin 2) : 1 ≤ multiplier group := by
    dsimp only [multiplier]
    exact_mod_cast (hmultiplierBox group).1
  have hmultiplierUpper (group : Fin 2) : multiplier group ≤ 2 * Y ^ kappa := by
    have hlt : multiplier group < 2 * (M : ℝ) := by
      dsimp only [multiplier]
      exact_mod_cast (hmultiplierBox group).2
    exact hlt.le.trans (mul_le_mul_of_nonneg_left hMupper (by norm_num))
  have hmultiplier (group : Fin 2) : multiplier group ≠ 0 :=
    (zero_lt_one.trans_le (hmultiplierLower group)).ne'
  have horiginal : Set.OrdConnected ((Finset.Ico A (A + L) : Finset ℕ) : Set ℕ) := by
    simpa only [Finset.coe_Ico] using
      (Set.ordConnected_Ico : Set.OrdConnected (Set.Ico A (A + L)))
  have hQ (stage : Stage) (a : Fin shape.baseCount) :
      2 ≤ localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta stage) a := by
    have hfour := ((hradix stage).2 a).2.2
    omega
  have hupper (stage : Stage) (center : ℝ) (hcenter : Y ≤ center)
      (hcenterUpper : center ≤ 2 * Y) (label : LocalLabel shape) :
      Int.floor (P.eval (multiplier label.1 * center + position label)) <
        (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta stage) label.2.1 : ℤ) ^
          localUpperHeight fixed (localEpsilon fixed) (Y ^ zeta stage) label.2.1 :=
    htruncation P hP hcoeff (multiplier label.1) center (position label)
      (hmultiplierLower label.1) (hmultiplierUpper label.1)
      hcenter hcenterUpper (Nat.cast_nonneg _) (hpositionY label.2.1 label.2.2)
      stage label.2.1
  have hselected := hcontract first second hfirst hsecond hnotPair twist htwist weights hw
  have hnorm := norm_originalPolynomialPhase_sum_le_of_selected_stages
    fixed (fun stage : Stage => Y ^ zeta stage) Y P hP weights multiplier hmultiplier
    position twist htwist (Finset.Ico A (A + L)) horiginal hinterval hQ hw hupper
    (mul_nonneg hCpos.le (Real.rpow_nonneg (zero_le_one.trans hY) _)) hselected
  dsimp only [pieces]
  rw [mul_assoc]
  convert hnorm <;> rfl

/-- Paper: b:sp-II, b:sp-pol, b:sp-bil, b:glob-coefficient-uniformity.
The original Type-II digital correlations have a common positive power
bound outside the unchanged actual stage-union exceptional population.
The entire grid family is chosen before the polynomial and multiplier
pairs. Its exceptional mass under every original first-multiplier law,
its natural pair count, and every remaining digital correlation satisfy
the displayed bounds with the same constants. Sign cells may select
different stages from that family; no further exceptional event or
analytic estimate is introduced in passing to the actual digital phase. -/
theorem eventually_typeII_polynomial_digital_transfer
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
    (hleadingLower : 0 < leadingLower)
    (coefficientExponent kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hwindow : ∀ stage : PolynomialTransferStage
        (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
      polynomialStageTruncationExponent degree coefficientExponent kappa ≤
        polynomialTransferStageZeta
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage *
          fixed.windowLength) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ grids : PolynomialGridFamily
        (fun _ : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff => fixed)
        (fun _ => p) (fun _ => degreeConstant degree)
        (polynomialTransferStageZeta
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal) Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        P.coeff degree ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100)) →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ Y) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff,
        ∀ a j, (positions a j : ℝ) ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 2 hdegree (Or.inr rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ (M : ℕ) (hM : 1 ≤ M), (M : ℝ) ≤ Y ^ kappa →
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
      ∀ (frequency : GlobalFrequency data) (A L : ℕ),
      (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
        globalPhase data P.eval positions frequency twist (first * n) *
          conj (globalPhase data P.eval positions frequency twist (second * n))‖ ≤
        C * Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
          (fun digit => frequency fixed.reference.2.1 fixed.reference.2.2 * (digit : ℝ))) := by
  obtain ⟨c, C, hc, hCpos, hgeneral⟩ := eventually_typeII_polynomial_digit_weight_transfer
    data degree cutoff B hdegree hs hcutoff hB hcount fixed hp configuration homega hC
    hterminal hterminalBound hleadingLower coefficientExponent kappa hkappa hwindow
  refine ⟨c, C, hc, hCpos, ?_⟩
  filter_upwards [hgeneral] with Y hgeneral
  obtain ⟨grids, hgeneral⟩ := hgeneral
  refine ⟨grids, ?_⟩
  intro P hP hleading hcoeff hleadingHeight positions hinjective hpositionY hpositions
    M hM hMupper hMheight
  dsimp only
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨hmass, hcard, hcontract⟩ := hgeneral P hP hleading hcoeff hleadingHeight
    positions hinjective hpositionY hpositions M hM hMupper hMheight
  refine ⟨hmass, hcard, ?_⟩
  intro first second hfirst hsecond hnotPair twist htwist frequency A L hinterval
  let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
  let weights : LocalWeights shape := fun a j digit => frequency a j * (digit : ℝ)
  have hw (a : Fin shape.baseCount) (j : Fin (shape.positionCount a)) : weights a j 0 = 0 := by
    simp only [weights, Nat.cast_zero, mul_zero]
  have hresult := hcontract first second hfirst hsecond hnotPair twist htwist weights hw A L hinterval
  have hsum :
      (∑ n ∈ Finset.Ico A (A + L),
        originalPolynomialPhase shape P weights
          (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ))
          (fun label : Connection.TypeIILabel data degree hdegree =>
            (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ)) =
      ∑ n ∈ Finset.Ico A (A + L),
        globalPhase data P.eval positions frequency twist (first * n) *
          conj (globalPhase data P.eval positions frequency twist (second * n)) := by
    apply Finset.sum_congr rfl
    intro n _
    convert originalPolynomialPhase_eq_globalPhase_typeII data degree hdegree P positions frequency
      twist (twoGroupMultiplier first second) n <;> rfl
  rw [hsum] at hresult
  exact hresult

end GelfondSarnak.Transfer
