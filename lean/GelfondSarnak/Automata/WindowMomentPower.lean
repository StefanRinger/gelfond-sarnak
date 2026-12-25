import GelfondSarnak.Automata.WindowOffsetDecay
import GelfondSarnak.Automata.WindowOffsetMarginals

/-!
# Power decay of the explicit original-offset window majorant

This file integrates the concrete entry-error and offset-moment majorant.
Its only measure hypotheses are the original one-offset event marginals.
The upper quotient retains the same marginal constant. No pointwise
automaton-window estimate is assumed here: the function being integrated
is the explicit majorant itself.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory

/-- The smaller of the actual low-entry and upper-iteration savings. -/
def halfWindowSaving (q blockLength : ℕ) (kappa g : ℝ) : ℝ :=
  min kappa (3 * g / (16 * (blockLength : ℝ) * Real.log q))

/-- Paper: b:finite-window. The combined saving is strictly positive
once the actual reset and uniform block losses are positive. -/
theorem halfWindowSaving_pos {q blockLength : ℕ} {kappa g : ℝ}
    (hq : 2 ≤ q) (hblockLength : 0 < blockLength)
    (hkappa : 0 < kappa) (hg : 0 < g) :
    0 < halfWindowSaving q blockLength kappa g :=
  lt_min hkappa (halfWindow_saving_pos hq hblockLength hg)

/-- Paper: b:finite-window. The explicit low-entry plus upper-offset
majorant has one positive power saving in the full original observation
scale. The constant is linear in the original marginal bound, which is
preserved exactly by summing out the low digits. -/
theorem integral_halfWindow_original_majorant {Ω : Type*} [MeasurableSpace Ω]
    {q s blockLength : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (hq : 2 ≤ q) (hblockLength : 0 < blockLength) (ell : ℕ) (j₀ : Fin s)
    (bad : Fin s → Finset (Fin (q ^ blockLength)))
    (D : Ω → Fin s → Fin (q ^ (ell / 2) * q ^ (ell - ell / 2)))
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j)) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E (fun x => D x j) C)
    (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : ∀ j, j ≠ j₀ → ((bad j).card : ℝ) / (q ^ blockLength : ℕ) ≤
      1 / (8 * (s : ℝ)))
    (kappa K : ℝ) (hK : 0 ≤ K) :
    (∫ x in E,
      (K * ((q : ℝ) ^ ell) ^ (-kappa) +
        automataOffsetMomentMajorant (m := halfWindowBlockCount ell blockLength)
          (by positivity : 0 < q ^ blockLength) j₀ bad
          (fun j => (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2))
            (by positivity) (D x j)).2) g) ∂μ) ≤
      C * (K + Real.exp (3 * g / 8)) *
        ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) := by
  have hqpos : 0 < q := by omega
  have hlo : 0 < q ^ (ell / 2) := pow_pos hqpos _
  have hhi : 0 < q ^ (ell - ell / 2) := pow_pos hqpos _
  have hR : 0 < q ^ blockLength := pow_pos hqpos _
  let upper (x : Ω) (j : Fin s) : Fin (q ^ (ell - ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D x j)).2
  have hupper : ∀ j, j ≠ j₀ → Measurable (fun x => upper x j) := by
    intro j hj
    exact measurable_finLowHigh_upper hlo (fun x => D x j) (hD j hj)
  have hupperbound : ∀ j, j ≠ j₀ →
      OriginalMarginalBound μ E (fun x => upper x j) C :=
    originalMarginalBounds_finLowHigh_upper μ E hlo hhi j₀ D hD C hbound
  let entry := K * ((q : ℝ) ^ ell) ^ (-kappa)
  have hentry : 0 ≤ entry := mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have hintegral := integral_window_of_pointwise_majorant
    (m := halfWindowBlockCount ell blockLength) μ E hR hhi
    (halfWindowBlockCount_dvd q ell blockLength) j₀ bad upper hupper C hC hupperbound
    g hg hsg hbad entry hentry
    (fun x => entry + automataOffsetMomentMajorant
      (m := halfWindowBlockCount ell blockLength) hR j₀ bad (upper x) g)
    (fun x => add_nonneg hentry (automataOffsetMomentMajorant_nonneg hR j₀ bad (upper x) g))
    (fun _ => le_rfl)
  have hscale := exp_halfWindowBlockCount_le_rpow hq hblockLength ell g hg
  have hC0 : 0 ≤ C := by linarith
  have hbase : 1 ≤ (q : ℝ) ^ ell :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hpowReset : ((q : ℝ) ^ ell) ^ (-kappa) ≤
      ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) :=
    Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_left _ _))
  have hpowBlocks : ((q : ℝ) ^ ell) ^ (-3 * g / (16 * (blockLength : ℝ) * Real.log q)) ≤
      ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) := by
    simpa only [neg_div, neg_mul, halfWindowSaving] using Real.rpow_le_rpow_of_exponent_le hbase
      (neg_le_neg (min_le_right kappa (3 * g / (16 * (blockLength : ℝ) * Real.log q))))
  have hKscaled : K ≤ C * K := by nlinarith
  have hresetFinal : entry ≤ (C * K) *
      ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) := by
    exact (mul_le_mul_of_nonneg_left hpowReset hK).trans
      (mul_le_mul_of_nonneg_right hKscaled (Real.rpow_nonneg (by positivity) _))
  have hblocksFinal : C * Real.exp
      (-3 * g * (halfWindowBlockCount ell blockLength : ℝ) / 8) ≤
        (C * Real.exp (3 * g / 8)) *
          ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) := by
    calc
      _ ≤ C * (Real.exp (3 * g / 8) *
          ((q : ℝ) ^ ell) ^ (-3 * g / (16 * (blockLength : ℝ) * Real.log q))) :=
        mul_le_mul_of_nonneg_left hscale hC0
      _ ≤ C * (Real.exp (3 * g / 8) *
          ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpowBlocks (Real.exp_pos _).le) hC0
      _ = _ := by ring
  exact hintegral.trans (by
    calc
      _ ≤ (C * K) * ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) +
          (C * Real.exp (3 * g / 8)) *
            ((q : ℝ) ^ ell) ^ (-halfWindowSaving q blockLength kappa g) :=
        add_le_add hresetFinal hblocksFinal
      _ = _ := by ring)

end
end GelfondSarnak.Automata
