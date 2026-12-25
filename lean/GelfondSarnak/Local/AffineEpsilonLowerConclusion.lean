import GelfondSarnak.Local.OriginalLowerConclusion
import GelfondSarnak.Local.AffineEpsilonBudgets

/-! # The proved lower analytic estimate at the supplied epsilon

The generic complete lower contraction is instantiated with the
actual original radices, inner length and freely chosen fixed population
caps. It is not a transport of the complete original local theorem and
adds no new analytic assumption to the lower estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: lower elimination and final uniformity in b:local-window.
The original Q, Q^300 interval and all original base radices satisfy the
complete lower estimate. Constants precede the scale, the varying copy
counts, all digit weights, all finite original measures and affine data.
Zero discarded count, zero defect and zero measure are included. -/
theorem exists_original_lower_contraction_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (A R : ℕ) (hR : 0 < R) (C₀ B : ℝ) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ N : ℝ in atTop, ∀ a r : ℕ, a ≤ A → 0 < r → r ≤ R →
    ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ], μ.real univ ≤ fixed.massBound →
    ∀ (E : Set Ω), MeasurableSet E →
    ∀ (w : Fin r → ℕ → ℝ), (∀ j, w j 0 = 0) →
    ∀ (j₀ : Fin r) (baseIndex : Fin a → Fin shape.baseCount)
      (weight : Fin a → ℕ → ℝ) (data : Ω → LowerAffineDatum a r),
      (∀ x ∈ E, (data x).Valid (localRadix fixed epsilon N)
        (localInnerLength fixed epsilon N) shape.degree) →
      (∀ x, (data x).retainedOffsets j₀ = 0) →
      μ.real Eᶜ ≤ B / localRadix fixed epsilon N →
      (∀ j, j ≠ j₀ → OriginalMarginalBound μ E
        (fun x => windowResiduesModulo (localRadix_positive fixed epsilon N)
          (localRadix fixed epsilon N) (data x).retainedOffsets j) C₀) →
      (∫ x, lowerAffineQuantity (shape.base fixed.reference.2.1)
        (localRadix fixed epsilon N) (localInnerLength fixed epsilon N)
        w (fun j => shape.base (baseIndex j))
        (fun j => localBaseRadix fixed epsilon N (baseIndex j)) weight (data x) ∂μ) ≤
        K * (localRadix fixed epsilon N : ℝ) ^
          (-c * carryDefect (shape.base fixed.reference.2.1) (w j₀)) := by
  have hC : (1 : ℝ) ≤ localBaseCap shape := by exact_mod_cast localBaseCap_ge_one shape
  obtain ⟨c, K, hc, hK, hb⟩ := exists_uniform_complete_lower_contraction A R shape.degree
    (shape.base fixed.reference.2.1) hR shape.degree_pos (shape.base_ge_two fixed.reference.2.1)
    (localBaseCap shape) fixed.massBound C₀ B hC fixed.massBound_pos.le hC₀ hB
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [eventual_local_radix_bounds_atEpsilon fixed hepsilon, eventually_original_lower_lengths_atEpsilon fixed hepsilon A] with N hradix hlength
  intro a r ha hr hrR Ω _ _ _ μ _ hmass E hE w hw j₀ baseIndex weight data hdata hzero hbad hmargin
  let Q := localRadix fixed epsilon N
  have hQ : 4 ≤ Q := ((hradix.2 fixed.reference.2.1).2.2).trans
    (localBaseRadix_le_selected fixed epsilon N fixed.reference.2.1)
  let k := (Int.floor (epsilon * (Real.log N / Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat
  have hQeq : shape.base fixed.reference.2.1 ^ k = Q := rfl
  exact hb a r ha hr hrR Ω μ hmass E hE Q (Q ^ 100)
    (localInnerLength fixed epsilon N) k hQ hQeq hlength.1 hlength.2.1 (hlength.2.2 a ha)
    w hw j₀ (fun j => shape.base (baseIndex j))
    (fun j => localBaseRadix fixed epsilon N (baseIndex j))
    (fun j => ⟨(hradix.2 (baseIndex j)).2.2, localBaseRadix_le_selected fixed epsilon N (baseIndex j)⟩)
    (fun j => localBaseRadix_comparison fixed epsilon N (baseIndex j))
    weight data hdata hzero hbad hmargin

end GelfondSarnak.Local
