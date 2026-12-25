import GelfondSarnak.Spectral.Statements
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From large deviations to first moments and almost sure growth

Paper: e:torus-amplification, e:line (final step). An abstract lemma: a nonnegative family with
Perron second moments and exponentially small exceptional sets off which it grows slower than
`θ^{n/2}` has a strictly saving first moment, and (Borel--Cantelli) almost surely a strictly
smaller upper exponential growth. The operator norm is dominated by the Frobenius norm.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter
open scoped BigOperators Matrix

/-- The Euclidean operator norm is at most the Frobenius norm. -/
theorem momOp_le_frobenius {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    euclideanOperatorNorm M ≤ frobeniusNorm M := by
  unfold euclideanOperatorNorm frobeniusNorm
  refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
  rintro r ⟨v, hv, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(M *ᵥ v) i‖ ≤ ∑ j, ‖M i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖v j‖)
  rw [hv, mul_one] at h2
  have h0 : 0 ≤ ‖(M *ᵥ v) i‖ := norm_nonneg _
  nlinarith

/-- Pointwise splitting: on the exceptional set use `f ≤ (s f² + s⁻¹)/2`. -/
theorem momPointwise {X : Type*} (E : Set X) (f : X → ℝ) (s B : ℝ) (hs : 0 < s) (hB : 0 ≤ B)
    (hf : ∀ x ∉ E, f x ≤ B) (x : X) :
    f x ≤ s / 2 * f x ^ 2 + 1 / (2 * s) * E.indicator 1 x + B := by
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have h1 : 2 * s * f x ≤ s ^ 2 * f x ^ 2 + 1 := by nlinarith [sq_nonneg (s * f x - 1)]
    have h2 : f x ≤ s / 2 * f x ^ 2 + 1 / (2 * s) := by
      have he : s / 2 * f x ^ 2 + 1 / (2 * s) - f x = (s * f x - 1) ^ 2 / (2 * s) := by
        field_simp; ring
      have : 0 ≤ (s * f x - 1) ^ 2 / (2 * s) := by positivity
      linarith
    linarith
  · rw [Set.indicator_of_notMem hx]
    have := hf x hx
    have : 0 ≤ s / 2 * f x ^ 2 := by positivity
    linarith

/-- Paper: e:torus-amplification and e:line (moment step). Abstract large-deviation to moment
and almost sure growth transfer. -/
theorem momAbstract {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (θ : ℝ) (hθ : 1 < θ) (f g : ℕ → X → ℝ)
    (hfint : ∀ n, Integrable (f n) μ) (hf2int : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (C₀ : ℝ) (h2 : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ C₀ * θ ^ n)
    (hg : ∀ n x, g n x ≤ f n x)
    (C c ω : ℝ) (hC : 0 < C) (hc : 0 < c) (hω : ω < Real.log θ / 2)
    (hE : ∀ n : ℕ, 1 ≤ n → ∃ E : Set X, MeasurableSet E ∧
      μ E ≤ ENNReal.ofReal (C * Real.exp (-c * n)) ∧
      ∀ x ∉ E, f n x ≤ C * Real.exp (ω * n)) :
    ∃ (C' ε : ℝ), 0 ≤ C' ∧ 0 < ε ∧
      (∀ n : ℕ, 1 ≤ n → (∫ x, f n x ∂μ) ≤ C' * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) ∧
      (∀ᵐ x ∂μ, ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal (g n x)) ≤
        ((Real.log θ / 2 - ε : ℝ) : EReal)) := by
  have hθ0 : 0 < θ := by linarith
  have hlog : 0 < Real.log θ := Real.log_pos hθ
  set ε := min (c / 2) (Real.log θ / 2 - ω) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ c / 2 := min_le_left _ _
  have hε2 : ε ≤ Real.log θ / 2 - ω := min_le_right _ _
  choose E hEm hEμ hEb using hE
  -- the second-moment constant is nonnegative
  have hC₀ : 0 ≤ C₀ := by
    have h := h2 0
    simp only [pow_zero, mul_one] at h
    exact (integral_nonneg fun x => sq_nonneg (f 0 x)).trans h
  refine ⟨C₀ / 2 + C / 2 + C, ε, by positivity, hε, ?_, ?_⟩
  · intro n hn
    set a := θ ^ ((n : ℝ) / 2) with ha
    set q := Real.exp (-(c / 2) * n) with hq
    have ha0 : 0 < a := Real.rpow_pos_of_pos hθ0 _
    have hq0 : 0 < q := Real.exp_pos _
    have hsq : θ ^ n = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul_natCast hθ0.le]
      congr 1; ring
    have hqsq : Real.exp (-c * n) = q ^ 2 := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have haexp : a = Real.exp (Real.log θ / 2 * n) := by
      rw [ha, Real.rpow_def_of_pos hθ0]; congr 1; ring
    set s := q / a with hs
    have hs0 : 0 < s := div_pos hq0 ha0
    set B := C * Real.exp (ω * n)
    have hB0 : 0 ≤ B := by positivity
    have hpt := momPointwise (E n hn) (f n) s B hs0 hB0 (hEb n hn)
    have hind : Integrable ((E n hn).indicator (1 : X → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hEm n hn)
    have hint : Integrable (fun x => s / 2 * f n x ^ 2 + 1 / (2 * s) * (E n hn).indicator 1 x + B)
        μ := (((hf2int n).const_mul _).add (hind.const_mul _)).add (integrable_const _)
    have hmono := integral_mono (hfint n) hint hpt
    have hI : (∫ x, s / 2 * f n x ^ 2 + 1 / (2 * s) * (E n hn).indicator 1 x + B ∂μ) =
        s / 2 * (∫ x, f n x ^ 2 ∂μ) + 1 / (2 * s) * μ.real (E n hn) + B := by
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_indicator_one (hEm n hn), integral_const]
      · simp only [probReal_univ, smul_eq_mul, one_mul]
      · exact (hf2int n).const_mul _
      · exact hind.const_mul _
      · exact ((hf2int n).const_mul _).add (hind.const_mul _)
      · exact integrable_const _
    rw [hI] at hmono
    have hEr : μ.real (E n hn) ≤ C * q ^ 2 := by
      rw [← hqsq]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hEμ n hn)
    have hfirst : s / 2 * ∫ x, f n x ^ 2 ∂μ ≤ C₀ / 2 * (a * q) := by
      have := h2 n
      rw [hsq] at this
      calc s / 2 * ∫ x, f n x ^ 2 ∂μ ≤ s / 2 * (C₀ * a ^ 2) := by gcongr
        _ = C₀ / 2 * (a * q) := by rw [hs]; field_simp
    have hsecond : 1 / (2 * s) * μ.real (E n hn) ≤ C / 2 * (a * q) := by
      calc 1 / (2 * s) * μ.real (E n hn) ≤ 1 / (2 * s) * (C * q ^ 2) := by gcongr
        _ = C / 2 * (a * q) := by rw [hs]; field_simp
    have hqε : q ≤ Real.exp (-ε * n) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [hq]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hBε : B ≤ C * (a * Real.exp (-ε * n)) := by
      have : Real.exp (ω * n) ≤ a * Real.exp (-ε * n) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [haexp, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left this hC.le
    have haq : a * q ≤ a * Real.exp (-ε * n) := mul_le_mul_of_nonneg_left hqε ha0.le
    have h3 : C₀ / 2 * (a * q) ≤ C₀ / 2 * (a * Real.exp (-ε * n)) :=
      mul_le_mul_of_nonneg_left haq (by positivity)
    have h4 : C / 2 * (a * q) ≤ C / 2 * (a * Real.exp (-ε * n)) :=
      mul_le_mul_of_nonneg_left haq (by positivity)
    calc (∫ x, f n x ∂μ) ≤ _ := hmono
      _ ≤ C₀ / 2 * (a * Real.exp (-ε * n)) + C / 2 * (a * Real.exp (-ε * n)) +
          C * (a * Real.exp (-ε * n)) := by linarith
      _ = (C₀ / 2 + C / 2 + C) * a * Real.exp (-ε * n) := by ring
  · set F : ℕ → Set X := fun n => if h : 1 ≤ n then E n h else ∅ with hF
    have hFμ : ∀ n, μ (F n) ≤ ENNReal.ofReal (C * Real.exp (-c * n)) := by
      intro n
      by_cases h : 1 ≤ n
      · simp only [F, h, ↓reduceDIte]; exact hEμ n h
      · simp only [F, h, ↓reduceDIte, measure_empty]; exact bot_le
    have hsum : Summable (fun n : ℕ => C * Real.exp (-c * n)) := by
      have : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine (this.mul_left C).congr fun n => ?_
      rw [← Real.exp_nat_mul]; congr 2; ring
    have htsum : ∑' n, μ (F n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFμ)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with x hx
    have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (g n x) ≤
        ENNReal.ofReal C * EReal.exp ((ω : EReal) * n) := by
      filter_upwards [hx, eventually_ge_atTop 1] with n hn h1
      have hn' : x ∉ E n h1 := by simpa [F, h1] using hn
      have := (hg n x).trans (hEb n h1 x hn')
      have hc : ((ω : EReal) * (n : EReal)) = ((ω * n : ℝ) : EReal) := by
        rw [EReal.coe_mul]; rfl
      rw [hc, EReal.exp_coe, ← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal this
    calc _ ≤ ExpGrowth.expGrowthSup (fun n : ℕ => EReal.exp ((ω : EReal) * n)) :=
          ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev
      _ = ω := ExpGrowth.expGrowthSup_exp
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (by linarith)

end GelfondSarnak.Spectral
