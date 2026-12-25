import GelfondSarnak.Transfer.WindowLocalSourceBoundsAllDegrees
import GelfondSarnak.Transfer.WindowOriginalEstimates
import GelfondSarnak.Transfer.WindowWeightedDyadic
import GelfondSarnak.Transfer.WindowDyadicAssembly

/-! # The window-transfer theorem for both input classes

The local cell theorem includes the affine Taylor degree. The Type-I/II estimates, the five
arithmetic weights, the progression masks and the dyadic assembly are those of the
polynomial case. The preparation `WindowPreparation` is a hypothesis of the window-transfer
statement and has to be constructed for each application. The global digital estimate for
nonintegral powers is proved separately in `Power/PowerGlobalConclusion.lean`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: b:thm-window-transfer.
The exact shared window-transfer target holds for all original admissible
inputs, including local degree one. Its actual preparation and retained
random-offset test supply the premises of the window transfer. -/
theorem windowTransfer_allInputs : WindowTransfer allInputs := by
  intro input _ q hq positions twistDegree htwistDegree templateCount templates
    familyCount family hfamily sequence hbounded parameters hpreparation
  obtain ⟨rho, D, threshold, hrho, hD, hthreshold, hsource⟩ :=
    exists_window_translation_power_bound_all_degrees templates family hfamily parameters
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

/-- Paper: b:thm-window-transfer. Restricting the common exact transfer
theorem gives the nonintegral-power input class without weakening its
preparation, retained function test or weighted conclusions. -/
theorem power_windowTransfer : WindowTransfer powerInputs :=
  WindowTransfer.mono windowTransfer_allInputs (fun _ _ => True.intro)

end GelfondSarnak.Transfer
