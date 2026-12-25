module

public import GelfondSarnak.Local.SubstitutionStages
public import GelfondSarnak.Local.OriginalSample

@[expose] public section

/-! # Exact original-product substitution, with every endpoint error retained -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets
open scoped BigOperators

/-- Paper: b:sp-subs. Averaging a function of the root alone in the full original product returns
its unchanged original interval mean. -/
theorem originalTreeLaw_root_mean {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) (f : ℤ → ℂ) :
    (originalTreeLaw fixed N hpos).complex (fun v => f (originalSampleInput fixed N v 0)) =
      intervalMean 0 (localOuterLength N) f := by
  rw [originalTreeLaw_resample fixed N hpos 0 (fun x => f (x 0))]
  simp only [Fin.val_zero, Function.update_self, originalInputLength_zero, FiniteLaw.complex_const]

/-- Paper: b:sp-subs. One actual child insertion has precisely the two-endpoint interval cost under
the original unconditioned sample law. -/
theorem originalTreeLaw_substitution_step {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (k : OriginalInputIndex fixed) (hk : k.val ≤ (parameterTree fixed).processed.length)
    (f : ℤ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) {B : ℝ}
    (hshift : ∀ v : OriginalTreeSample fixed N,
      |(insertionShift fixed hs grid datum (originalSampleInput fixed N v) k.val : ℝ)| ≤ B) :
    ‖(originalTreeLaw fixed N hpos).complex (fun v =>
        f (partialTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) (k.val + 1))) -
      (originalTreeLaw fixed N hpos).complex (fun v =>
        f (partialTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) k.val))‖ ≤
      2 * B / originalInputLength fixed N k := by
  rw [originalTreeLaw_resample fixed N hpos k
    (fun x => f (partialTreeTranslation fixed hs grid datum x (k.val + 1))),
    originalTreeLaw_resample fixed N hpos k
    (fun x => f (partialTreeTranslation fixed hs grid datum x k.val))]
  simp_rw [partialTreeTranslation_coordinate_shift fixed hs grid datum _ k.val _ hk]
  exact finite_function_substitution_bound (originalTreeLaw fixed N hpos) (fun _ => 0)
    (originalInputLength fixed N k)
    (fun v => insertionShift fixed hs grid datum (originalSampleInput fixed N v) k.val)
    (fun v z => f (partialTreeTranslation fixed hs grid datum
      (Function.update (originalSampleInput fixed N v) k.val z) k.val))
    (fun _ _ => hf _) hshift

/-- Paper: b:sp-subs. The complete actual substitution obeys the sum of its explicit original
interval endpoint costs; the bound is taken only after all original means. -/
theorem originalTreeLaw_substitution_error {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (f : ℤ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (error : ℕ → ℝ)
    (hbudget : ∀ k : OriginalInputIndex fixed, k.val ≤ (parameterTree fixed).processed.length →
      ∃ B : ℝ, (∀ v : OriginalTreeSample fixed N,
        |(insertionShift fixed hs grid datum (originalSampleInput fixed N v) k.val : ℝ)| ≤ B) ∧
        2 * B / originalInputLength fixed N k ≤ error k.val) :
    ‖(originalTreeLaw fixed N hpos).complex (fun v =>
        f (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v))) -
      intervalMean 0 (localOuterLength N) f‖ ≤
      ∑ k ∈ Finset.range ((parameterTree fixed).processed.length + 1), error k := by
  let means (k : ℕ) := (originalTreeLaw fixed N hpos).complex
    (fun v => f (partialTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) k))
  have hcreated : (parameterTree fixed).processed.length ≤ (parameterTree fixed).created.length := by
    have h := congrArg List.length (parameterTree_queue_partition fixed)
    simp only [List.length_append, List.length_map] at h
    omega
  have hstep (k : ℕ) (hk : k < (parameterTree fixed).processed.length + 1) :
      ‖means (k + 1) - means k‖ ≤ error k := by
    let ki : OriginalInputIndex fixed := ⟨k, by omega⟩
    obtain ⟨B, hB, herror⟩ := hbudget ki (by dsimp [ki]; omega)
    exact (originalTreeLaw_substitution_step fixed hs grid datum hpos ki
      (by dsimp [ki]; omega) f hf hB).trans herror
  have h := substitution_chain_error means error ((parameterTree fixed).processed.length + 1) hstep
  simpa only [means, partialTreeTranslation_final, partialTreeTranslation_zero,
    originalTreeLaw_root_mean] using h

end GelfondSarnak.Local
