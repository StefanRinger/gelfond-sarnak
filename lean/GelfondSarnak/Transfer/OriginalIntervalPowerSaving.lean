module

public import GelfondSarnak.Transfer.OriginalIntervalContraction
public import GelfondSarnak.Transfer.OuterPowerSaving

@[expose] public section

/-! # The proved local theorem closes the original translated interval -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows Parameters Local Filter

/-- Paper: b:sp-trans, b:sp-inner. The complete original
translation and bad-center deletion, together with the original local
tests, give one positive defect-dependent power saving. The local
estimate itself is proved by A, and the original errors are absorbed
uniformly even at zero defect. The threshold precedes all original
weights, data, interval endpoints, complex functions and drawing laws. -/
theorem eventually_original_interval_power_saving {shape : LocalShape}
    (fixed : LocalFixed shape) {badConstant : ℝ} (hbadConstant : 0 ≤ badConstant) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape),
      (∀ a j, weights a j 0 = 0) →
      ∀ (L U : ℕ) [Nonempty (Fin U)] (inner : FiniteLaw (Fin (localOuterLength N) ×
        Fin (localInnerLength fixed (localEpsilon fixed) N))),
      ∀ (Y : ℝ) (hY : 0 < Y) (A : ℤ) (bad : Finset ℕ)
        (weight : ℤ → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
        (G : ℤ → ℂ) (shift : Fin U → (Fin (localOuterLength N) ×
          Fin (localInnerLength fixed (localEpsilon fixed) N)) → ℤ)
        (datum : Fin L → Fin U → LocalDatum shape),
      (∀ n, ‖G n‖ ≤ 1) →
      (∀ n : Fin L, ∀ u,
        inner.complex (fun x => G (A + n.val + shift u x)) =
          localInnerMean fixed (localEpsilon fixed) N weights (datum n u)) →
      ∀ height : ℕ, 1 ≤ height →
      (∀ n u, weight n u ≤ N ^ (height : ℝ)) →
      ((Finset.range L ∩ bad).card : ℝ) ≤ badConstant * Y * N ^ (-(10 * (height : ℝ))) →
      (‖(Y : ℂ)⁻¹ * intervalSum A L G -
        (Y : ℂ)⁻¹ * intervalSum A L
          (fun n => ((FiniteLaw.uniform (Fin U)).prod inner).complex
            (fun p => (weight n p.1 : ℂ) * G (n + shift p.1 p.2)))‖ ≤ N ^ (-1 : ℝ)) →
      LocalHypotheses grid
        (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
          (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum) →
        ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤
          C * N ^ (-c * carryDefect (shape.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := eventually_local_power_saving fixed
  refine ⟨min c (1 / 2), C + (1 + badConstant), lt_min hc (by norm_num), by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with N hbound hN
  intro grid weights hw L U instU inner Y hY A bad weight hweight G shift datum hG hinner
    height hheight hWheight hbad htranslation hdata
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hlocal := hbound grid weights hw _
    (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg hY.le bad)
      (fun n : Fin L => weight (A + n.val)) (fun n => hweight (A + n.val)) datum)
    hdata (fun _ => 1) (by intro i; simp)
  have h := original_interval_bound_from_translation fixed (localEpsilon fixed) N weights inner hY hNpos
    A bad weight hweight G hG shift datum hinner height hWheight hbad htranslation hlocal
  have herror : N ^ (-(9 * (height : ℝ))) ≤ N ^ (-1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hh : (1 : ℝ) ≤ height := by exact_mod_cast hheight
    linarith
  have hcombined : ‖(Y : ℂ)⁻¹ * intervalSum A L G‖ ≤
      C * N ^ (-c * carryDefect (shape.base fixed.reference.2.1)
        (weights fixed.reference.2.1 fixed.reference.2.2)) + (1 + badConstant) * N ^ (-1 : ℝ) := by
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left herror hbadConstant
    nlinarith
  exact absorb_transfer_error hN hc (by norm_num : (0 : ℝ) < 1)
    (carryDefect_nonneg _ _) (carryDefect_le_two _ _) hC.le (by positivity) hcombined

end GelfondSarnak.Transfer
