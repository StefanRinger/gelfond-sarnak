import GelfondSarnak.LocalLaws.OstProblemFiveA
import GelfondSarnak.LocalLaws.OstPerturb
import GelfondSarnak.LocalLaws.OstPeriod

/-!
# Comparison with Problem 5 (Paragraph "Comparison with Problem 5", addition)

Paper, `cllt:ostrowski-laws`, Paragraph "Comparison with Problem 5": for an eventually
periodic expansion with `d = 1`, `P(n) = n`, `b = 0`, the four analogues of [DMS, Problem 5].

* (i) from the prime attainment (`ostPrimeAttainment_holds`, `j₀ = 0`, `r_* = s_* = 1`),
* (ii) from `OstPerturbStatement` with `M' = μ log X/log λ(0)`, `V' = σ² log X/log λ(0)`
  (`ostPeriodConstants_holds`), `dρ_X = 1` (`ostCoprimeRho_holds`) and
  `(log L)^9/L ≪_ε (log X)^{−1+ε}` (`L ≍ log X`),
* (iii) `ost_residue_law`, (iv) `ost_sum_bound`,
* the small arc: `j = 0` in the perturbed (cllt:o-small), `ρ̂_X(0) = 1` and
  `(log L)^8 ≪_ν (log X)^ν`.

The density condition is proved for eventually periodic expansions (`ost_density_periodic`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_rhoHat_zero_one (hd : dAlpha a A = 1) {P : Polynomial ℚ} {b j₀ : ℕ} {rS sS : ℤ}
    {prime : Bool} {X : ℝ}
    (hρ : (dAlpha a A : ℝ) * ostRho a A P b j₀ rS sS prime X 0 = 1) :
    ostRhoHat a A P b j₀ rS sS prime X 0 = 1 := by
  unfold ostRhoHat
  rw [hd] at hρ ⊢
  rw [Nat.cast_one, one_mul] at hρ
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, ost_eR_zero, mul_one]
  rw [hρ, Complex.ofReal_one]

/-- Paper: `cllt:ostrowski-laws`, Paragraph "Comparison with Problem 5". -/
theorem ostProblemFive_holds : OstProblemFiveStatement := by
  intro a A hb p N hper hd l₀ hl₀ hN
  have hdens : DensityCondition a A := ost_density_periodic hper
  have hres : ResChoice a (dAlpha a A) 0 1 1 := by rw [hd]; exact ost_resChoice_one a
  have hcop : IsCoprime (1 : ℤ) (dAlpha a A : ℤ) := isCoprime_one_left
  obtain ⟨-, -, -, hlin⟩ := ostPeriodConstants_holds a A hb p N hper l₀ hl₀ hN
  obtain ⟨C₁, hC₁⟩ := hlin 1 le_rfl
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 2 le_rfl).1
  obtain ⟨c', Cp, Xp, hc', hpert⟩ := ostPerturb_holds a A hb hdens Polynomial.X ost_X_intValued
    ost_X_natDegree ost_X_leading 1 one_pos 0 1 1 hres C₁ hC₁0
  obtain ⟨c₁, Cc, Xc, hc₁, hcut⟩ := ostCutOrder_holds a A hb 1 le_rfl
  simp only [Polynomial.natDegree_X] at hpert
  set ℓ := Real.log (ostPerron a l₀ p 0) with hℓ
  set μ := ostPerMu a l₀ p with hμ
  set σ := ostPerSigma2 a l₀ p with hσ
  set X₀ := max (max Xp Xc) 3 with hX₀
  -- the common consequence of the perturbed laws
  have hkey : ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
      (1 ≤ (ostCut a 1 X : ℝ) ∧ 1 ≤ Real.log X ∧ c₁ * Real.log X ≤ ostCut a 1 X ∧
        (ostCut a 1 X : ℝ) ≤ Cc * Real.log X) ∧
      (∀ k : ℤ, |ostProb prime X (fun n => (z a n : ℤ) = k) -
          ostGauss (μ * Real.log X / ℓ) (σ * Real.log X / ℓ) k| ≤
        Cp * Real.log (ostCut a 1 X) ^ 9 / (ostCut a 1 X : ℝ)) ∧
      ∀ t : ℝ, |t| ≤ 1 / 2 →
        ‖ostMeanC prime X (fun n => eR (t * (z a n : ℝ))) -
            eR (μ * Real.log X / ℓ * t) *
              (Real.exp (-(2 * Real.pi ^ 2 * (σ * Real.log X / ℓ) * t ^ 2)) : ℂ)‖ ≤
          Cp * (|t| * Real.log (ostCut a 1 X) ^ 8) := by
    intro prime X hX
    have hXp : Xp ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hXc : Xc ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
    have hX0 : 0 < X := by linarith
    have hX2 : (2 : ℝ) ≤ X := by linarith
    have hlogX : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX3
    obtain ⟨-, -, hlow, hupp⟩ := hcut X hXc
    have hL1 : 1 ≤ (ostCut a 1 X : ℝ) := by
      have hpos : (0 : ℝ) < ostCut a 1 X := lt_of_lt_of_le (by positivity) hlow
      have : 0 < ostCut a 1 X := by exact_mod_cast hpos
      exact_mod_cast this
    obtain ⟨hM, hV⟩ := hC₁ X hX2
    simp only [Nat.cast_one, mul_one] at hM hV
    have hb0 : ((0 : ℕ) : ℝ) ≤ 1 * X ^ 1 := by simp; linarith
    obtain ⟨hloc, hsmall⟩ := hpert prime X hXp 0 hb0 (μ * Real.log X / ℓ) (σ * Real.log X / ℓ)
      (by rw [abs_sub_comm]; exact hM) (by rw [abs_sub_comm]; exact hV)
    refine ⟨⟨hL1, hlogX, hlow, hupp⟩, fun k => ?_, fun t ht => ?_⟩
    · have h := hloc k
      have hev : (fun n => (ostScore a (ostV Polynomial.X 0 n) : ℤ) = k) =
          (fun n => (z a n : ℤ) = k) := by
        funext n; rw [ost_score_X]
      have hρ := ostCoprimeRho_holds a A hb Polynomial.X 0 1 1 hcop prime X hX2 0 k
      rw [hev, hρ, one_mul] at h
      exact h
    · have h := hsmall 0 (by rw [hd]; norm_num) t (by rw [hd, Nat.cast_one, mul_one]; exact ht)
      have hρ := ostCoprimeRho_holds a A hb Polynomial.X 0 1 1 hcop prime X hX2 0 0
      rw [ost_rhoHat_zero_one hd (by exact_mod_cast hρ), one_mul] at h
      simp only [Nat.cast_zero, zero_div, zero_add, ite_true, add_zero] at h
      rw [ost_phi_X] at h
      exact h
  refine ⟨?_, ?_, ost_residue_law hb hdens hd, ost_sum_bound hb hdens hd, ?_⟩
  · -- (i) primes
    obtain ⟨K₀, hK⟩ := ostPrimeAttainment_holds a A hb hdens Polynomial.X ost_X_intValued
      ost_X_natDegree ost_X_leading 0 1 1 hres hcop 0
    refine ⟨K₀, fun k hk => ?_⟩
    obtain ⟨p', hp', -, hz⟩ := hK k hk
    refine ⟨p', hp', ?_⟩
    simpa [ost_intEval_X] using hz
  · -- (ii) the local law
    intro ε hε
    set ε' := min ε (1 / 2) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε'ε : ε' ≤ ε := min_le_left _ _
    refine ⟨|Cp| * ((9 / ε') ^ 9 * c₁ ^ (ε' - 1)), X₀, fun prime X hX k => ?_⟩
    obtain ⟨⟨hL1, hlogX, hlow, -⟩, hloc, -⟩ := hkey prime X hX
    have h1 := hloc k
    have h2 := ost_err_nine hc₁ hε'0 hε'1 hL1 (by linarith) hlow
    have h3 : Real.log X ^ (-1 + ε') ≤ Real.log X ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hlogX (by linarith)
    have hK0 : 0 ≤ (9 / ε') ^ 9 * c₁ ^ (ε' - 1) := by positivity
    have hr : 0 ≤ Real.log (ostCut a 1 X) ^ 9 / (ostCut a 1 X : ℝ) := by
      have : 0 ≤ Real.log (ostCut a 1 X) := Real.log_nonneg hL1
      positivity
    calc _ ≤ Cp * Real.log (ostCut a 1 X) ^ 9 / (ostCut a 1 X : ℝ) := h1
      _ = Cp * (Real.log (ostCut a 1 X) ^ 9 / (ostCut a 1 X : ℝ)) := by ring
      _ ≤ |Cp| * (Real.log (ostCut a 1 X) ^ 9 / (ostCut a 1 X : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hr
      _ ≤ |Cp| * ((9 / ε') ^ 9 * c₁ ^ (ε' - 1) * Real.log X ^ (-1 + ε')) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ |Cp| * ((9 / ε') ^ 9 * c₁ ^ (ε' - 1) * Real.log X ^ (-1 + ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK0) (abs_nonneg _)
      _ = |Cp| * ((9 / ε') ^ 9 * c₁ ^ (ε' - 1)) * Real.log X ^ (-1 + ε) := by ring
  · -- the small arc
    intro ν hν
    refine ⟨|Cp| * ((8 / ν) ^ 8 * Cc ^ ν), X₀, fun prime X hX t ht => ?_⟩
    obtain ⟨⟨hL1, hlogX, -, hupp⟩, -, hsm⟩ := hkey prime X hX
    have h1 := hsm t ht
    have h2 := ost_err_eight hν hL1 hupp (by linarith)
    have hr : 0 ≤ |t| * Real.log (ostCut a 1 X) ^ 8 := by
      have : 0 ≤ Real.log (ostCut a 1 X) := Real.log_nonneg hL1
      positivity
    calc _ ≤ Cp * (|t| * Real.log (ostCut a 1 X) ^ 8) := h1
      _ ≤ |Cp| * (|t| * Real.log (ostCut a 1 X) ^ 8) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hr
      _ ≤ |Cp| * (|t| * ((8 / ν) ^ 8 * Cc ^ ν * Real.log X ^ ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (abs_nonneg _)
      _ = |Cp| * ((8 / ν) ^ 8 * Cc ^ ν) * |t| * Real.log X ^ ν := by ring

end GelfondSarnak.LocalLaws
