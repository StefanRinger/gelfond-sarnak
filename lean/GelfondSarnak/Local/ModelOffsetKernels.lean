module

public import GelfondSarnak.Local.OriginalModelLeafShifts
public import GelfondSarnak.Local.OffsetPairs
public import GelfondSarnak.Local.UpperFamilyFourier

@[expose] public section

/-! # The genuine selected model kernels retain their original offset laws -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Probability
open scoped BigOperators

namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- Paper: b:sp-iteration, original offset marginals in b:local-window. For any observable of a
copied displacement, the genuine original model kernel is exactly its original independent pair law,
with every prior offset and the original selected step retained. -/
theorem copy_stage_real (n : ℕ) (hn : n < model.stages)
    (d : History model.DrawPool n) (u : History model.UniformPool n)
    (copy : UpperCopyIndex model.directions (n + 1)) (f : ℤ → ℝ) :
    (model.kernel n d u).real (fun draw => f ((model.copies (n + 1) (d, draw) copy).offset)) =
      (FiniteLaw.independent (fun j => (model.family n d u j).prod (model.family n d u j))).real
        (fun pairs => f ((model.copies n d copy.1).offset + model.step n * cubePairShiftInt copy.2 pairs)) := by
  rw [kernel, dif_pos hn, upperStagePoolLaw_real]
  apply congrArg (FiniteLaw.independent (fun j => (model.family n d u j).prod (model.family n d u j))).real
  funext pairs
  apply congrArg f
  change (model.copies n d copy.1).offset + model.step n *
    (∑ j ∈ copy.2, model.readDraw n
      (Function.update (upperDrawPoolBase model.stages model.directions model.drawLength
        (fun e _ => model.drawLength_pos e)) ⟨n, hn⟩ pairs) j) = _
  rw [show (∑ j ∈ copy.2, model.readDraw n
      (Function.update (upperDrawPoolBase model.stages model.directions model.drawLength
        (fun e _ => model.drawLength_pos e)) ⟨n, hn⟩ pairs) j) = cubePairShiftInt copy.2 pairs by
    change (∑ j ∈ copy.2, upperDrawPoolVector _ _ _ _ _ j) = _
    rw [upperDrawPoolVector_face_sum _ _ _ n hn, Function.update_self]]

end UpperIterationModel

/-- Paper: b:sp-inherit, b:sp-upperdraw. Every direction of the genuine original nonlinear model has
the exact inherited Fourier domination with the full paper monomial cap, uniformly in every original
prefix. -/
theorem originalUpperModel_family_fourier {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (n : ℕ)
    (d : History (OriginalHistoryDrawPool fixed N) n)
    (u : History (UpperUniformPool (originalUpperPoolLength fixed N)) n)
    (j : Fin (originalUpperDirections fixed n)) :
    ∃ m : ℕ, m ≤ (leafCount fixed + shape.degree + 5) ^ shape.degree ∧
      ∀ f, ‖((originalUpperModel fixed hs grid weights datum x hQ).family n d u j).complex f‖ ≤
        (upperRadius (localRadix fixed (localEpsilon fixed) N) (originalUpperRadius fixed N n)
          (shape.degree - 1) ^ m)⁻¹ * linearPeak f := by
  obtain ⟨m, hm, hdom⟩ := (originalUpperModel fixed hs grid weights datum x hQ).family_fourier n d u j
  refine ⟨m, hm.trans ?_, hdom⟩
  exact Nat.pow_le_pow_left (by dsimp only [originalUpperModel]; omega) _

end GelfondSarnak.Local
