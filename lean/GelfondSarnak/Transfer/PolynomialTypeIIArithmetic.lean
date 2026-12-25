import GelfondSarnak.Transfer.PolynomialTypeIIOriginalTransfer
import GelfondSarnak.Transfer.PolynomialDigitWeightPhase
import GelfondSarnak.Transfer.PolynomialArithmeticNorm
import GelfondSarnak.Transfer.DefectInterfaces

/-! # The polynomial original pairs supply the actual Type-II interface

The pair exception is the original stage-union set. Good-pair sums on
every actual interval and its natural exceptional count are proved before
the bilinear reduction is used. Column coefficients retain their
true squared norm in the resulting arithmetic estimate.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters Arithmetic Filter

/-- Paper: b:sp-II, b:sp-bil, a:l2-bilinear,
b:glob-coefficient-uniformity, b:digital-estimate. The constructed original pair
transfer proves the full Type-II estimate at a prescribed common
outer cutoff. Its genuine exceptional count is absorbed at the same
selected carry defect; no pair or local estimate is a premise. -/
theorem exists_typeII_polynomial_arithmetic_estimate
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    {b leadingLower : ℝ} (hb : 0 < b) (hbSmall : b ≤ 1 / 4)
    (hleadingLower : 0 < leadingLower) (coefficientPower : ℝ) :
    ∃ epsilon gain C : ℝ,
      0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < gain ∧ 0 < C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ weights : GlobalDigitWeight data, (∀ a j, weights a j 0 = 0) →
        TypeIIEstimate Xreal (Xreal ^ b)
          (Xreal ^ (-gain * carryDefect (data.bases.base star) (weights star referencePosition))) C
          (digitWeightGlobalPhase data P.eval positions weights twist) := by
  let hdegree : 1 ≤ degree := by omega
  let shape := globalLocalShape data degree 2 hdegree (Or.inr rfl)
  obtain ⟨epsilon, c, C, hepsilon, hepsilonOne, _hepsilonInner, hc, hC,
    cutoff, B, terminal, length, fixed, _hcutoff, _hB, _hterminal,
    _hterminalOne, _hterminalSmall, _hlength, _configuration, htransfer⟩ :=
    exists_typeII_polynomial_original_transfer data degree hdegree hs star referencePosition
      hindep hp hpdvd hb hbSmall hleadingLower coefficientPower
  let gain := min c (c / 2) / 2
  have hgain : 0 < gain := div_pos (lt_min hc (by positivity)) (by norm_num)
  refine ⟨epsilon, gain, C + C, hepsilon, hepsilonOne, hgain, add_pos hC hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htransfer] with Xreal hX htransfer
  intro P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    twist htwist weights hw
  let f := digitWeightGlobalPhase data P.eval positions weights twist
  let defect := carryDefect (data.bases.base star) (weights star referencePosition)
  have hinterface : TypeIIEstimate Xreal (Xreal ^ b)
      (Xreal ^ (-gain * defect)) ((C + 0) + C) f := by
    apply typeIIEstimate_of_original_defect_pairs
      (c := c) (eta := c) (Cmain := C) (Cerror := (0 : ℝ)) (Cbad := C)
      f hX hc hc (carryDefect_nonneg _ _) (carryDefect_le_two _ _)
      hC.le (by norm_num) hC.le
      (fun n => norm_digitWeightGlobalPhase_le_one data P.eval positions weights twist n)
    intro interval M Y hM hY hMU hYU _hXY hYX
    have hbox := typeII_arithmetic_box_original_bounds (zero_lt_one.trans_le hX)
      hMU hYU hYX
    obtain ⟨grids, hgrid⟩ := htransfer (Y : ℝ) hbox.2.2.1 hbox.2.2.2
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    obtain ⟨_hsubset, _hmass, hcard, hcontract⟩ := hgrid M hM hbox.1 hbox.2.1
      P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    let bad := Connection.originalTypeIIStageBadPairs data degree hdegree positions
      (fun stage => (grids stage).grid) (fun _ => p) (P.coeff degree) M
    refine ⟨bad, hcard, ?_⟩
    intro first hfirst second hsecond hgood inner
    let A := naturalIntervalStart inner.indices
    let L := inner.indices.card
    have hcanonical := summationInterval_canonical_Ico inner
    have hraw := hcontract first second hfirst hsecond hgood twist htwist weights hw A L
      (fun n hn => ⟨(hcanonical.2 n hn).1, (hcanonical.2 n hn).2.le⟩)
    have hsum : (∑ n ∈ Finset.Ico A (A + L),
        originalPolynomialPhase shape P weights
          (fun group : Fin 2 => (twoGroupMultiplier first second group : ℝ))
          (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ)) =
        ∑ n ∈ Finset.Ico A (A + L), f (first * n) * conj (f (second * n)) := by
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [shape, f]
      convert originalPolynomialPhase_eq_digitWeightGlobalPhase_typeII
        data degree hdegree P positions weights twist (twoGroupMultiplier first second) n <;>
        first | rfl | simp only [twoGroupMultiplier, ite_true,
          show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [hsum] at hraw
    have hscale : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
    have hnorm := norm_le_original_scale_mul_of_normalized_bound hscale _ hraw
    rw [hcanonical.1]
    calc
      _ ≤ (Y : ℝ) * (C * Xreal ^ (-c * defect)) := hnorm
      _ = C * Y * Xreal ^ (-c * defect) + 0 * Y * Xreal ^ (-c) := by ring
  simpa only [add_zero] using hinterface

end GelfondSarnak.Transfer
