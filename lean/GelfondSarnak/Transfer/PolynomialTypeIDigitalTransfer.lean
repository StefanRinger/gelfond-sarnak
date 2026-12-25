import GelfondSarnak.Transfer.PolynomialDigitalCore
import GelfondSarnak.Transfer.PolynomialTypeIStageTransfer

/-! # The original Type-I digital interval transfer -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters TestGeometry Filter

/-- Paper: b:sp-I, b:sp-pol, b:mb-class, b:glob-coefficient-uniformity.
The original Type-I digital phase with arbitrary zero-normalized digit
weights has a uniform positive power bound on every original interval.
All weights, including the actual combined weights of dependent bases,
are chosen after the common scale threshold and actual grid family.
Only the selected weight's carry defect enters the saving. No positivity
or scalar-frequency restriction is imposed on the digit weights. -/
theorem eventually_typeI_polynomial_digit_weight_transfer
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
    (hleadingLower : 0 < leadingLower)
    (coefficientExponent kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hwindow : ∀ stage : PolynomialTransferStage
        (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
      polynomialStageTruncationExponent degree coefficientExponent kappa ≤
        polynomialTransferStageZeta
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage *
          fixed.windowLength) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ grids : PolynomialGridFamily
        (fun _ : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff => fixed)
        (fun _ => p) (fun _ => (1 / 10 : ℝ))
        (polynomialTransferStageZeta
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal) Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ Y) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        ∀ a j, (positions a j : ℝ) ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Y ^ kappa →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        P.coeff degree * (m : ℝ) ^ degree ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000)) →
      ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
      ∀ weights : LocalWeights (globalLocalShape data degree 1 hdegree (Or.inl rfl)),
      (∀ a j, weights a j 0 = 0) →
      ∀ A L : ℕ,
      (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
        originalPolynomialPhase (globalLocalShape data degree 1 hdegree (Or.inl rfl))
          P weights (fun _ : Fin 1 => (m : ℝ))
          (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
          twist (n : ℝ)‖ ≤
        C * Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
          (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  let Stage := PolynomialTransferStage shape cutoff
  let zeta : Stage → ℝ := polynomialTransferStageZeta shape cutoff B terminal
  have hzeta (stage : Stage) : 0 < zeta stage :=
    rowZeta_pos (hdegree.trans hcutoff) B
      (Fintype.card (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
      hterminal stage.val
  obtain ⟨c, C, hc, hCpos, hstage⟩ := eventually_typeI_polynomial_stage_transfer
    data degree cutoff B hdegree hs hcutoff hB hcount fixed hp configuration homega hC
    hterminal hterminalBound hleadingLower
  let pieces : ℝ := ((2 * (Fintype.card (LocalLabel shape) * degree) + 1 : ℕ) : ℝ)
  have hpieces : 1 ≤ pieces := by
    dsimp only [pieces]
    exact_mod_cast (show 1 ≤ 2 * (Fintype.card (LocalLabel shape) * degree) + 1 by omega)
  have htruncation := eventually_uniform_polynomial_typeI_stage_truncation
    (fun _ : Stage => fixed) degree coefficientExponent kappa zeta hkappa hzeta hwindow
  have hradix := eventually_all.mpr (fun stage : Stage =>
    (tendsto_rpow_atTop (hzeta stage)).eventually (eventual_local_radix_bounds fixed))
  refine ⟨c, pieces * C, hc, mul_pos (zero_lt_one.trans_le hpieces) hCpos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hstage, htruncation, hradix]
    with Y hY hstage htruncation hradix
  obtain ⟨grids, hstage⟩ := hstage
  refine ⟨grids, ?_⟩
  intro P hP hleading hcoeff positions hinjective hpositionY hpositions m hm hmheight
    hscale twist htwist weights hw A L hinterval
  let multiplier : Fin 1 → ℝ := fun _ => (m : ℝ)
  let position : LocalLabel shape → ℝ := fun label => (positions label.2.1 label.2.2 : ℝ)
  have hmreal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmultiplier (group : Fin 1) : multiplier group ≠ 0 :=
    (zero_lt_one.trans_le hmreal).ne'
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
    htruncation P hP hcoeff (m : ℝ) center (position label) hmreal hmheight
      hcenter hcenterUpper (Nat.cast_nonneg _) (hpositionY label.2.1 label.2.2)
      stage label.2.1
  have hselected := hstage P hP hleading positions hinjective hpositions m hm hscale
    twist htwist weights hw
  have hnorm := norm_originalPolynomialPhase_sum_le_of_selected_stages
    fixed (fun stage : Stage => Y ^ zeta stage) Y P hP weights multiplier hmultiplier
    position twist htwist (Finset.Ico A (A + L)) horiginal hinterval hQ hw hupper
    (mul_nonneg hCpos.le (Real.rpow_nonneg (zero_le_one.trans hY) _)) hselected
  dsimp only [pieces]
  rw [mul_assoc]
  convert hnorm <;> rfl

/-- Paper: b:sp-I, b:sp-pol, b:glob-coefficient-uniformity. The
actual Type-I digital phase has a uniform positive power bound on every
original dyadic interval. The whole grid family precedes the polynomial,
all its coefficients, every original position, and the multiplier. The
coefficient, multiplier, position, and window conditions are literal
numerical ranges; no representation, local estimate, translation, sign,
truncation, or periodic-sum conclusion is an input assumption. -/
theorem eventually_typeI_polynomial_digital_transfer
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
    (hleadingLower : 0 < leadingLower)
    (coefficientExponent kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hwindow : ∀ stage : PolynomialTransferStage
        (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
      polynomialStageTruncationExponent degree coefficientExponent kappa ≤
        polynomialTransferStageZeta
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage *
          fixed.windowLength) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ grids : PolynomialGridFamily
        (fun _ : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff => fixed)
        (fun _ => p) (fun _ => (1 / 10 : ℝ))
        (polynomialTransferStageZeta
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal) Y,
      ∀ (P : ℝ[X]) (hP : P.natDegree = degree), leadingLower ≤ P.coeff degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ coefficientExponent) →
      ∀ positions : GlobalPosition data,
      (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ Y) →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        ∀ a j, (positions a j : ℝ) ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage) ^
          (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
            (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)) →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Y ^ kappa →
      (∀ stage : PolynomialTransferStage
          (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff,
        P.coeff degree * (m : ℝ) ^ degree ≤
          (Y ^ polynomialTransferStageZeta
            (globalLocalShape data degree 1 hdegree (Or.inl rfl)) cutoff B terminal stage) ^
          (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p) / 1000)) →
      ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
      ∀ (frequency : GlobalFrequency data) (A L : ℕ),
      (∀ n ∈ Finset.Ico A (A + L), Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico A (A + L),
        globalPhase data P.eval positions frequency twist (m * n)‖ ≤
        C * Y ^ (-c * carryDefect (data.bases.base fixed.reference.2.1)
          (fun digit => frequency fixed.reference.2.1 fixed.reference.2.2 * (digit : ℝ))) := by
  obtain ⟨c, C, hc, hCpos, hgeneral⟩ := eventually_typeI_polynomial_digit_weight_transfer
    data degree cutoff B hdegree hs hcutoff hB hcount fixed hp configuration homega hC
    hterminal hterminalBound hleadingLower coefficientExponent kappa hkappa hwindow
  refine ⟨c, C, hc, hCpos, ?_⟩
  filter_upwards [hgeneral] with Y hgeneral
  obtain ⟨grids, hgeneral⟩ := hgeneral
  refine ⟨grids, ?_⟩
  intro P hP hleading hcoeff positions hinjective hpositionY hpositions m hm hmheight
    hscale twist htwist frequency A L hinterval
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  let weights : LocalWeights shape := fun a j digit => frequency a j * (digit : ℝ)
  have hw (a : Fin shape.baseCount) (j : Fin (shape.positionCount a)) : weights a j 0 = 0 := by
    simp only [weights, Nat.cast_zero, mul_zero]
  have hresult := hgeneral P hP hleading hcoeff positions hinjective hpositionY hpositions
    m hm hmheight hscale twist htwist weights hw A L hinterval
  have hsum :
      (∑ n ∈ Finset.Ico A (A + L),
        originalPolynomialPhase shape P weights (fun _ : Fin 1 => (m : ℝ))
          (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
          twist (n : ℝ)) =
      ∑ n ∈ Finset.Ico A (A + L), globalPhase data P.eval positions frequency twist (m * n) := by
    apply Finset.sum_congr rfl
    intro n _
    exact originalPolynomialPhase_eq_globalPhase_typeI data degree hdegree P positions frequency twist m n
  rw [hsum] at hresult
  exact hresult

end GelfondSarnak.Transfer
