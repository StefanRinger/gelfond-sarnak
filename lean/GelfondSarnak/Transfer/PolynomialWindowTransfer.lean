import GelfondSarnak.Transfer.WindowLocalSourceBounds
import GelfondSarnak.Transfer.WindowOriginalEstimates
import GelfondSarnak.Transfer.WindowWeightedDyadic
import GelfondSarnak.Transfer.WindowDyadicAssembly

/-! # The unchanged window-transfer target for polynomial inputs

The local bounded-cell theorem supplies the translation source estimate.
The original Type-I and Type-II interfaces, all five weights, arbitrary
progressions and exact dyadic assembly are then reused in that order.
-/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: b:thm-window-transfer.
The exact shared target holds on the original polynomial input class.
The sole extra analytic input inside the unchanged target is the actual
retained random-offset test supplied by each original substitution. -/
theorem polynomial_windowTransfer : WindowTransfer polynomialInputs := by
  intro input hinput
  cases input with
  | power scale exponent hscale hexponent hnoninteger => exact False.elim hinput
  | polynomial polynomial hpolynomial hleading =>
    intro q hq positions twistDegree htwistDegree templateCount templates
      familyCount family hfamily sequence hbounded parameters hpreparation
    have hdegree (i : Fin templateCount) : 2 ≤ (templates i).shape.degree := by
      rw [(templates i).input_order]
      exact hpolynomial
    obtain ⟨rho, D, threshold, hrho, hD, hthreshold, hsource⟩ :=
      exists_window_translation_power_bound templates hdegree family hfamily parameters
    let rawGain := min rho parameters.errorPower / 2
    let gain := min rawGain (1 / 4)
    let C := D + (parameters.constant + 1)
    have hparameters := window_original_estimate_parameters parameters hrho hD.le
    have hrawGain : 0 < rawGain := hparameters.1
    have hgain : 0 < gain := lt_min hrawGain (by norm_num)
    have hgainQuarter : gain ≤ 1 / 4 := min_le_right _ _
    have hC : 1 ≤ C := hparameters.2
    have hestimates : ∀ X : ℝ, threshold ≤ X → ∀ twist : Polynomial ℝ,
        twist.natDegree ≤ twistDegree →
        TypeIEstimate X (X ^ parameters.cutoffPower) (X ^ (-gain)) C
          (windowTwistedSequence X sequence twist) ∧
        TypeIIEstimate X (X ^ parameters.cutoffPower) (X ^ (-gain)) C
          (windowTwistedSequence X sequence twist) := by
      intro X hX twist htwist
      have hXparameters := hthreshold.trans hX
      have hXone : 1 ≤ X :=
        (show 1 ≤ parameters.threshold by linarith [parameters.threshold_ge_three]).trans
          hXparameters
      have hXzero : 0 ≤ X := zero_le_one.trans hXone
      have hraw := window_original_estimates_of_translation_bounds templates family
        parameters sequence hpreparation hXparameters hrho hD.le (hbounded X)
        (hsource X hX) twist htwist
      have hE : 0 ≤ X ^ (-rawGain) := Real.rpow_nonneg hXzero _
      have hElarge : X ^ (-rawGain) ≤ X ^ (-gain) :=
        Real.rpow_le_rpow_of_exponent_le hXone (neg_le_neg (min_le_left _ _))
      exact ⟨typeIEstimate_mono_original_parameters hXzero
        (Real.rpow_nonneg hXzero _) le_rfl hE hElarge
        (zero_le_one.trans hC) le_rfl hraw.1,
        typeIIEstimate_mono_original_parameters hE hElarge le_rfl hraw.2⟩
    have hdyadic := windowDyadicConclusion_of_twisted_estimates parameters sequence
      twistDegree htwistDegree hbounded hgain hgainQuarter hC hestimates
    exact ⟨hdyadic, windowGlobalConclusion_of_dyadic parameters sequence twistDegree
      hbounded hdyadic⟩

end GelfondSarnak.Transfer
