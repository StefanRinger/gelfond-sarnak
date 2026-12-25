import GelfondSarnak.AutomaticOrbits.DilationPowerModel

/-!
# The two cases of the arithmetic preparation of `F2`/`F3`

Paper, `appendices/integer-fixed.tex`, "A pure power plus a constant" and "For `s = 1`". The leaf
`DilPowerModelStatement` is the conjunction of the pure-power case (`s ≥ 2`,
`DilPurePowerModelStatement`) and the affine case (`s = 1`, `DilAffineModelStatement`); both have
literally the conclusion of the leaf (`DilPowerModelConclusion`). This file also contains the
translation estimate shared by both cases: averaging a sum over an interval along nonnegative
shifts bounded by `H` costs at most `2H`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata PisotNumeration Targets Parameters Local Transfer

/-- The conclusion of `DilPowerModelStatement` for fixed bases, selected base, polynomial and
shift exponent. -/
def DilPowerModelConclusion {t : ℕ} (q : Fin t → ℕ) (sel : Fin t) (P : Polynomial ℚ)
    (B₀ : ℝ) : Prop :=
  ∃ (labels : DilPowerShape q sel) (cap : ℝ), 0 < cap ∧
    ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ cap → ∀ cubeCap copyCap : ℕ,
    ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p' → p' < p →
      ∃ (scalePower errorPower errorConstant X₀ : ℝ), 0 < scalePower ∧ 0 < errorPower ∧
        ∀ X : ℝ, X₀ ≤ X → 2 ≤ X → ∀ b : Fin t → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
          ∀ θ : ℝ, ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            (∀ n ∈ Finset.Icc m₁ m₂, DilPositive P b p p' n) →
            ∃ lm : DilTwoLocalModel (labels.model.template epsilon hepsilon cubeCap copyCap)
                X scalePower (dilPowerModel P) (dilPowerShift labels P b)
                (dilPowerShift labels P b) (fun w => θ * w)
                (fun G => (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc m₁ m₂, G n)
                (errorConstant * X ^ (-errorPower)),
              lm.configuration.grid.retainedHeight ≤
                localUpperHeight labels.model.fixed epsilon lm.configuration.scale
                  labels.model.fixed.reference.2.1 ∧
              ∀ label, ∀ n ∈ Finset.Icc m₁ m₂,
                ((p ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
                    dilPowerShift labels P b label <
                  (localBaseRadix labels.model.fixed epsilon lm.configuration.scale
                    label.2.1 : ℝ) ^
                    localUpperHeight labels.model.fixed epsilon lm.configuration.scale
                      label.2.1 ∧
                ((p' ^ P.natDegree : ℕ) : ℝ) * dilPowerModel P n +
                    dilPowerShift labels P b label <
                  (localBaseRadix labels.model.fixed epsilon lm.configuration.scale
                    label.2.1 : ℝ) ^
                    localUpperHeight labels.model.fixed epsilon lm.configuration.scale
                      label.2.1

/-- Paper: "A pure power plus a constant", `s ≥ 2` (`integer-fixed.tex`). -/
def DilPurePowerModelStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ), (∀ a, 2 ≤ q a) → MulIndependentBases q → ∀ sel : Fin t,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      DilPurePower P → ∀ B₀ : ℝ, 0 < B₀ → DilPowerModelConclusion q sel P B₀

/-- Paper: "For `s = 1` take exactly the affine Type I grid" (`integer-fixed.tex`). -/
def DilAffineModelStatement : Prop :=
  ∀ (t : ℕ) (q : Fin t → ℕ), (∀ a, 2 ≤ q a) → MulIndependentBases q → ∀ sel : Fin t,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      DilAffine P → ∀ B₀ : ℝ, 0 < B₀ → DilPowerModelConclusion q sel P B₀

/-- The leaf `DilPowerModelStatement` is the conjunction of its two cases. -/
theorem dilPowerModel_of_cases (hpure : DilPurePowerModelStatement)
    (haffine : DilAffineModelStatement) : DilPowerModelStatement := by
  intro t q hq hind sel P hPint hdeg hlc hc B₀ hB₀
  rcases hc with h | h
  · exact hpure t q hq hind sel P hPint hdeg hlc h B₀ hB₀
  · exact haffine t q hq hind sel P hPint hdeg hlc h B₀ hB₀

/-! ## The translation estimate -/

/-- Shifting a sum of `K` consecutive terms bounded by one by `s` changes it by at most `2s`. -/
theorem dil_shift_sum_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (K s : ℕ) :
    ‖(∑ i ∈ Finset.range K, f i) - ∑ i ∈ Finset.range K, f (s + i)‖ ≤ 2 * s := by
  have h1 := Finset.sum_range_add f s K
  have h2 := Finset.sum_range_add f K s
  rw [add_comm s K] at h1
  have hdiff : (∑ i ∈ Finset.range K, f i) - ∑ i ∈ Finset.range K, f (s + i) =
      (∑ i ∈ Finset.range s, f i) - ∑ i ∈ Finset.range s, f (K + i) := by
    rw [h1] at h2
    linear_combination (-1 : ℂ) * h2
  rw [hdiff]
  have hb : ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → ‖∑ i ∈ Finset.range s, g i‖ ≤ s := by
    intro g hg
    refine (norm_sum_le _ _).trans ?_
    calc (∑ i ∈ Finset.range s, ‖g i‖) ≤ ∑ _i ∈ Finset.range s, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hg i
      _ = s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  refine (norm_sub_le _ _).trans ?_
  have := hb f hf
  have := hb (fun i => f (K + i)) (fun i => hf _)
  linarith

/-- Paper: "The translation costs `O(...)/X`": the normalized sum over `K` consecutive integers
starting at `a` against its average along nonnegative shifts `shift x t ≤ H`. -/
theorem dil_translation_avg_le {Z T : ℕ} (hZ : 0 < Z) (hT : 0 < T) {X : ℝ} (hX : 0 < X)
    (G : ℤ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) (a : ℤ) (K : ℕ) (shift : Fin Z → Fin T → ℕ) (H : ℕ)
    (hshift : ∀ x t, shift x t ≤ H) :
    ‖(X : ℂ)⁻¹ * ∑ i ∈ Finset.range K, G (a + i) -
        ∑ i ∈ Finset.range K, ((X⁻¹ : ℝ) : ℂ) *
          ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift x t)) / ((Z : ℂ) * (T : ℂ)))‖ ≤
      2 * H / X := by
  have hZT : ((Z : ℂ) * (T : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < (Z : ℝ) * (T : ℝ) := by positivity
    exact_mod_cast this.ne'
  let f : ℕ → ℂ := fun i => G (a + i)
  have hswap : (∑ i ∈ Finset.range K, ((X⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin Z, ∑ t : Fin T, G (a + i + shift x t)) / ((Z : ℂ) * (T : ℂ)))) =
      (X : ℂ)⁻¹ * ((∑ x : Fin Z, ∑ t : Fin T,
        ∑ i ∈ Finset.range K, f (shift x t + i)) / ((Z : ℂ) * (T : ℂ))) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    congr 2
    · push_cast; rfl
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    simp only [f]
    congr 1
    push_cast
    ring
  rw [hswap, ← mul_sub]
  have hconst : (∑ i ∈ Finset.range K, G (a + i)) =
      (∑ x : Fin Z, ∑ t : Fin T, ∑ i ∈ Finset.range K, f i) / ((Z : ℂ) * (T : ℂ)) := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      mul_div_cancel_left₀ _ hZT]
  rw [hconst, ← sub_div, ← Finset.sum_sub_distrib]
  have hin : ∀ x : Fin Z, ((∑ _t : Fin T, ∑ i ∈ Finset.range K, f i) -
      ∑ t : Fin T, ∑ i ∈ Finset.range K, f (shift x t + i)) =
      ∑ t : Fin T, ((∑ i ∈ Finset.range K, f i) - ∑ i ∈ Finset.range K, f (shift x t + i)) :=
    fun x => (Finset.sum_sub_distrib _ _).symm
  rw [Finset.sum_congr rfl (fun x _ => hin x)]
  rw [norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  have hnormZT : ‖(Z : ℂ) * (T : ℂ)‖ = (Z : ℝ) * (T : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [hnormZT]
  have hsum : ‖∑ x : Fin Z, ∑ t : Fin T, ((∑ i ∈ Finset.range K, f i) -
      ∑ i ∈ Finset.range K, f (shift x t + i))‖ ≤ (Z : ℝ) * (T : ℝ) * (2 * H) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ x : Fin Z, ‖∑ t : Fin T, ((∑ i ∈ Finset.range K, f i) -
          ∑ i ∈ Finset.range K, f (shift x t + i))‖)
        ≤ ∑ _x : Fin Z, ∑ _t : Fin T, (2 * (H : ℝ)) := by
          apply Finset.sum_le_sum
          intro x _
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          refine (dil_shift_sum_le f (fun n => hG _) K (shift x t)).trans ?_
          have : (shift x t : ℝ) ≤ H := by exact_mod_cast hshift x t
          linarith
      _ = (Z : ℝ) * (T : ℝ) * (2 * H) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hZTpos : (0 : ℝ) < (Z : ℝ) * (T : ℝ) := by positivity
  calc X⁻¹ * (‖∑ x : Fin Z, ∑ t : Fin T, ((∑ i ∈ Finset.range K, f i) -
        ∑ i ∈ Finset.range K, f (shift x t + i))‖ / ((Z : ℝ) * (T : ℝ)))
      ≤ X⁻¹ * ((Z : ℝ) * (T : ℝ) * (2 * H) / ((Z : ℝ) * (T : ℝ))) := by
        gcongr
    _ = 2 * H / X := by field_simp

end GelfondSarnak.AutomaticOrbits
