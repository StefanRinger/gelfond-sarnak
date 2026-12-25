import GelfondSarnak.Transfer.PolynomialTypeIOriginalTransfer
import GelfondSarnak.Transfer.PolynomialDigitWeightPhase
import GelfondSarnak.Transfer.PolynomialArithmeticNorm

/-! # The polynomial original transfer supplies the actual Type-I interface

The canonical interval is the literal preimage of the original product
cutoff. Its endpoints, multiplier range and normalization are unchanged.
All scalar and merged digit weights remain after the common threshold.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial Targets Parameters Arithmetic Filter

/-- Paper: b:sp-I, a:weight-transfer, b:glob-coefficient-uniformity,
b:digital-estimate. The constructed polynomial transfer proves the Type-I input on every
original product interval. General merged digit weights are allowed. -/
theorem exists_typeI_polynomial_arithmetic_estimate
    (data : GlobalData) (degree : ℕ) (hs : 2 ≤ degree)
    (star : Fin data.bases.count) (referencePosition : Fin (data.positionCount star))
    (hindep : ∀ a, a ≠ star →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base star)
    (leadingLower coefficientPower : ℝ) (hleadingLower : 0 < leadingLower) :
    ∃ b epsilon c C : ℝ,
      0 < b ∧ b ≤ 1 / 4 ∧ 0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ Xreal : ℝ in atTop,
        ∀ (P : ℝ[X]) (hP : P.natDegree = degree),
        leadingLower ≤ P.coeff degree → P.coeff degree ≤ Xreal ^ epsilon →
        (∀ i < degree, |P.coeff i| ≤ Xreal ^ coefficientPower) →
        ∀ positions : GlobalPosition data,
        (∀ a, Function.Injective (positions a)) →
        (∀ a j, (positions a j : ℝ) ≤ Xreal ^ epsilon) →
        ∀ (twist : ℝ[X]), twist.natDegree ≤ data.twistDegree →
        ∀ weights : GlobalDigitWeight data, (∀ a j, weights a j 0 = 0) →
        TypeIEstimate Xreal (Xreal ^ b)
          (Xreal ^ (-c * carryDefect (data.bases.base star) (weights star referencePosition))) C
          (digitWeightGlobalPhase data P.eval positions weights twist) := by
  obtain ⟨b, epsilon, c, C, hb, hbSmall, hepsilon, hepsilonOne, hc, hC, htransfer⟩ :=
    exists_typeI_polynomial_original_transfer data degree hs star referencePosition
      hindep hp hpdvd leadingLower coefficientPower hleadingLower
  refine ⟨b, epsilon, c, C, hb, hbSmall, hepsilon, hepsilonOne, hc, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htransfer] with Xreal hX htransfer
  intro P hP hleading hleadingUpper hcoefficients positions hinjective hpositions
    twist htwist weights hw interval m hm hmUpper
  let f := digitWeightGlobalPhase data P.eval positions weights twist
  let hdegree : 1 ≤ degree := by omega
  let shape := globalLocalShape data degree 1 hdegree (Or.inl rfl)
  let inner := typeIProductInterval interval m hm
  let A := naturalIntervalStart inner.indices
  let L := inner.indices.card
  have hcanonical := typeISum_eq_canonical_Ico f interval m hm
  have hmPower : (m : ℝ) ≤ Xreal ^ (2 * b) := by
    have hpower : (Xreal ^ b) ^ (2 : ℕ) = Xreal ^ (2 * b) := by
      rw [Parameters.rpow_nat_power (zero_le_one.trans hX)]
      congr 1
      push_cast
      ring
    exact hmUpper.trans_eq hpower
  have hraw := htransfer P hP hleading hleadingUpper hcoefficients positions
    hinjective hpositions m hm hmPower twist htwist weights hw A L
    (fun n hn => ⟨(hcanonical.2 n hn).1, (hcanonical.2 n hn).2.le⟩)
  have hsum : (∑ n ∈ Finset.Ico A (A + L),
      originalPolynomialPhase shape P weights (fun _ : Fin 1 => (m : ℝ))
        (fun label => (positions label.2.1 label.2.2 : ℝ)) twist (n : ℝ)) =
      ∑ n ∈ Finset.Ico A (A + L), f (m * n) := by
    apply Finset.sum_congr rfl
    intro n _
    exact originalPolynomialPhase_eq_digitWeightGlobalPhase_typeI
      data degree hdegree P positions weights twist m n
  rw [hsum] at hraw
  have hmPositive : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hscale : 0 < Xreal / (m : ℝ) :=
    div_pos (zero_lt_one.trans_le hX) hmPositive
  have hnorm := norm_le_original_scale_mul_of_normalized_bound hscale _ hraw
  rw [hcanonical.1]
  calc
    _ ≤ (Xreal / (m : ℝ)) *
        (C * Xreal ^ (-c * carryDefect (data.bases.base star) (weights star referencePosition))) :=
      hnorm
    _ = _ := by ring

end GelfondSarnak.Transfer
