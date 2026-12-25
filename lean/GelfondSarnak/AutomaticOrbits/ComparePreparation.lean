import GelfondSarnak.AutomaticOrbits.CompareClosing
import GelfondSarnak.AutomaticOrbits.WindowMulti

/-!
# Reduction of `b:z1-comparison` to local data

Paper: `appendices/integer-automata.tex`, §`b:comparison-reduction`, §`b:rational-models`,
§`b:affine-models`, "Closing the comparison".

`CmpSelPreparationStatement` is the output of the reduction to local data: for a fixed finite
list of multi-base templates and fixed translation parameters, every normalized Type-I sum and
every Type-II row correlation off a bad set of pairs admits a `CmpTranslation`, i.e. a bounded
number of verified local configurations with exact cell expansions whose cells pass the retained
random-offset test (Lemma `b:z1-cells` with `b:finite-window`). The theorem
`cmpSelCorrelation_of_preparation` derives `CmpSelCorrelationStatement` from it with
`cmp_translation_power_bound`, and `zOneComparison_of_preparation` closes
`ZOneComparisonStatement`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Arithmetic Transfer

/-- Paper: §`b:comparison-reduction` with §`b:rational-models` (degree at least two) and
§`b:affine-models` (degree one). Fixed templates and parameters; for every scale `X ≥ X₀`, every
shift `|b_a| ≤ X^{B₀}`, every output row of modulus at most one invariant under the zero step and
every twist of degree at most `k`:

* every normalized Type-I sum `(m/X) Σ f(mn)` over a subinterval of `[X, 2X)`, `m ≤ X^{2c}`, has
  a translation;
* for every Type-II box, off a bad set of pairs of relative density `D X^{-ρ}`, every
  normalized row correlation `Y⁻¹ Σ_n f(m₁n) conj f(m₂n)` has a translation.

Here `f = cmpSelSeq …` is the telescoped term with the balanced factor in base `sel`. -/
def CmpSelPreparationStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a), MulIndependentBases q →
  ∀ (S : Fin t → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
    (M : ∀ a, Automaton (q a) (S a)) (F : ∀ a, ResetFrame (M a)),
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ B₀ : ℝ, 0 < B₀ → ∀ k : ℕ, ∀ (sel : Fin t) (structured : Fin t → Bool),
  ∃ (templateCount : ℕ) (templates : Fin templateCount → CmpTemplate)
    (parameters : CmpParameters) (c ρ D X₀ : ℝ), 0 < c ∧ c ≤ 1 / 4 ∧ 0 < ρ ∧ 0 ≤ D ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
    ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hq a; omega⟩ s) = o a s) →
    ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
      (∀ (interval : SummationInterval X) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (X ^ c) ^ 2 →
        Nonempty (CmpTranslation templates parameters X
          (((m : ℂ) / (X : ℂ)) *
            typeISum (cmpSelSeq hq F sel structured o P b Q) interval m))) ∧
      ∀ (interval : SummationInterval X) (Mb Y : ℕ), 1 ≤ Mb → 1 ≤ Y →
        X ^ c / 2 < (Mb : ℝ) → X ^ c / 2 < (Y : ℝ) →
        X / 4 < (Mb : ℝ) * (Y : ℝ) → (Mb : ℝ) * (Y : ℝ) < 2 * X →
        ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) ∧
          ∀ m₁ ∈ Finset.Ico Mb (2 * Mb), ∀ m₂ ∈ Finset.Ico Mb (2 * Mb), (m₁, m₂) ∉ bad →
            Nonempty (CmpTranslation templates parameters X
              ((Y : ℂ)⁻¹ * rowCorrelation (Finset.Ico Y (2 * Y))
                (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
                  (interval.indices : Set ℕ)) m₁ m₂))

/-- Paper: "Closing the comparison", first sentences: Lemma `b:z1-cells` for each expanded
term gives `O(Y X^{-δ})` per Type-I sum and per good Type-II correlation. -/
theorem cmpSelCorrelation_of_preparation (h : CmpSelPreparationStatement) :
    CmpSelCorrelationStatement := by
  intro t q hq hind S _ _ M F P hPint hdeg hlc B₀ hB₀ k sel structured
  obtain ⟨templateCount, templates, parameters, c, ρ, D, X₀, hc, hc4, hρ, hD, hprep⟩ :=
    h t q hq hind S M F P hPint hdeg hlc B₀ hB₀ k sel structured
  obtain ⟨gain, Cst, thr, hgain, hCst, hthr, hbound⟩ :=
    cmp_translation_power_bound templates parameters
  refine ⟨c, min gain ρ, max Cst D, max X₀ thr, hc, hc4, lt_min hgain hρ,
    hD.trans (le_max_right _ _), ?_⟩
  intro X hX b hb o ho hzero Q hQ
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hXthr : thr ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := hthr.trans hXthr
  have hXpos : 0 < X := by linarith
  have hgainle : X ^ (-gain) ≤ X ^ (-(min gain ρ)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg (min_le_left _ _))
  have hρle : X ^ (-ρ) ≤ X ^ (-(min gain ρ)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg (min_le_right _ _))
  obtain ⟨hI, hII⟩ := hprep X hX₀ b hb o ho hzero Q hQ
  refine ⟨?_, ?_⟩
  · intro interval m hm hmU
    obtain ⟨tr⟩ := hI interval m hm hmU
    have hsrc := hbound X hXthr _ tr
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hscale : 0 < X / (m : ℝ) := div_pos hXpos hmpos
    have hnormalized : ‖((X / (m : ℝ) : ℝ) : ℂ)⁻¹ *
        typeISum (cmpSelSeq hq F sel structured o P b Q) interval m‖ ≤ Cst * X ^ (-gain) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast, inv_div] using hsrc
    have hnorm := norm_le_original_scale_mul_of_normalized_bound hscale _ hnormalized
    calc _ ≤ (X / (m : ℝ)) * (Cst * X ^ (-gain)) := hnorm
      _ ≤ (X / (m : ℝ)) * (max Cst D * X ^ (-(min gain ρ))) := by
          apply mul_le_mul_of_nonneg_left _ hscale.le
          exact mul_le_mul (le_max_left _ _) hgainle (Real.rpow_nonneg hXpos.le _)
            (hCst.le.trans (le_max_left _ _))
      _ = max Cst D * (X / (m : ℝ)) * X ^ (-(min gain ρ)) := by ring
  · intro interval Mb Y hM hY hMU hYU hXY hYX
    obtain ⟨bad, hbad, hgood⟩ := hII interval Mb Y hM hY hMU hYU hXY hYX
    refine ⟨bad, ?_, ?_⟩
    · calc (bad.card : ℝ) ≤ D * (Mb : ℝ) ^ 2 * X ^ (-ρ) := hbad
        _ ≤ max Cst D * (Mb : ℝ) ^ 2 * X ^ (-(min gain ρ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hρle
            (Real.rpow_nonneg hXpos.le _)
          exact mul_nonneg (hD.trans (le_max_right _ _)) (sq_nonneg _)
    · intro m₁ hm₁ m₂ hm₂ hnot
      obtain ⟨tr⟩ := hgood m₁ hm₁ m₂ hm₂ hnot
      have hsrc := hbound X hXthr _ tr
      have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
      have hnormalized : ‖((Y : ℝ) : ℂ)⁻¹ * rowCorrelation (Finset.Ico Y (2 * Y))
          (productCutoffKernel (cmpSelSeq hq F sel structured o P b Q)
            (interval.indices : Set ℕ)) m₁ m₂‖ ≤ Cst * X ^ (-gain) := by
        simpa only [Complex.ofReal_natCast] using hsrc
      have hnorm := norm_le_original_scale_mul_of_normalized_bound hYpos _ hnormalized
      calc _ ≤ (Y : ℝ) * (Cst * X ^ (-gain)) := hnorm
        _ ≤ (Y : ℝ) * (max Cst D * X ^ (-(min gain ρ))) := by
            apply mul_le_mul_of_nonneg_left _ hYpos.le
            exact mul_le_mul (le_max_left _ _) hgainle (Real.rpow_nonneg hXpos.le _)
              (hCst.le.trans (le_max_left _ _))
        _ = max Cst D * (Y : ℝ) * X ^ (-(min gain ρ)) := by ring

/-- Paper: `b:z1-comparison` from the reduction to local data. -/
theorem zOneComparison_of_preparation (h1 : CmpSelPreparationStatement)
    (h2 : CmpScalarAffineBilinearStatement) : ZOneComparisonStatement :=
  zOneComparison_of_leaves (cmpSelCorrelation_of_preparation h1) h2

end GelfondSarnak.AutomaticOrbits
