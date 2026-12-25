import GelfondSarnak.LocalLaws.OstCompareG
import Mathlib.Analysis.Polynomial.Basic

/-!
# (cllt:o-compare), the combination of both sides

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions":
`E[e(jz(V)/d)∏ d(V)] − ρ̂_X(j) E∏ d(U)` is split through the common main term `A^r ρ̂ T₀`.

* `ost_intEval_nonneg_eventually`: copied from `mixed_intEval_nonneg_eventually`,
  `LocalLaws/MixedAsymp.lean`, for `IntegerValued`;
* `ost_neg_count`: at most `n₀` negative inputs `V = P(n) + b`;
* `ost_rhoHat_norm_le`: `|ρ̂_X(j)| ≤ 1`;
* `ost_compare_core`: the combined error with abstract smoothing and frequency errors.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus Filter
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- Copied from `mixed_intEval_nonneg_eventually`, `LocalLaws/MixedAsymp.lean`,
for `IntegerValued P`. -/
theorem ost_intEval_nonneg_eventually {P : Polynomial ℚ} (hP : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n := by
  set R : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hdeg' : 0 < R.degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlc : 0 ≤ R.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    simpa using (show (0 : ℝ) ≤ (P.leadingCoeff : ℝ) by exact_mod_cast hlead.le)
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdeg' hlc).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (0 : ℝ)))
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  simp only [Function.comp] at h2
  obtain ⟨m, hm⟩ := hP n
  have hI : intEval P n = m := by unfold intEval; rw [hm]; simp
  have hR : R.eval (n : ℝ) = (m : ℝ) := by
    simp only [R]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast, hm]; simp
  rw [hI]
  have : (0 : ℝ) ≤ (m : ℝ) := hR ▸ h2
  exact_mod_cast this

theorem ost_neg_count {P : Polynomial ℚ} (hP : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ n₀ : ℕ, ∀ (S : Finset ℕ) (b : ℕ), (S.filter (fun n => ostV P b n < 0)).card ≤ n₀ := by
  obtain ⟨N₀, hN₀⟩ := ost_intEval_nonneg_eventually hP hdeg hlead
  refine ⟨N₀, fun S b => ?_⟩
  calc (S.filter (fun n => ostV P b n < 0)).card ≤ (range N₀).card := by
        refine Finset.card_le_card fun n hn => ?_
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_range]
        by_contra h
        have := hN₀ n (by omega)
        have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
        unfold ostV at hn
        omega
    _ = N₀ := Finset.card_range _

theorem ost_prob_sum_le (prime : Bool) (X : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ c ∈ range m, ostProb prime X (fun n => n % m = c) ≤ 1 := by
  simp_rw [ost_prob_class]
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (by omega)))]
  exact div_self_le_one _

theorem ost_rhoHat_norm_le (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ)
    (prime : Bool) (X : ℝ) (j : ℕ) : ‖ostRhoHat a A P b j₀ rS sS prime X j‖ ≤ 1 := by
  have := isProbabilityMeasure_volume_torus (ι := Fin 1)
  have hm : 1 ≤ ostB P * dAlpha a A := Nat.mul_pos (Nat.factorial_pos _) (cost_dAlpha_pos hb)
  rw [ost_rhoHat_eq hb]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => ?_).trans
    (ost_prob_sum_le prime X hm))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp : 0 ≤ ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) := by
    unfold ostProb; positivity
  rw [abs_of_nonneg hp]
  have hint : ‖∫ x, ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j x‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin 1))))
      (f := ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j) (C := 1)
      (Filter.Eventually.of_forall fun x => (ostArcRd_norm _ _ _ _ _ _ x).le)
    simpa using this
  calc ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) *
        ‖∫ x, ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j x‖
      ≤ ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) * 1 :=
        mul_le_mul_of_nonneg_left hint hp
    _ = _ := mul_one _

/-- The combined error of (cllt:o-compare), with abstract smoothing errors `Ea`, `Ed` and
frequency errors `ηθ`, `ηL`. -/
theorem ost_compare_core (hb : Bounded a A) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) {P : Polynomial ℚ} (hPint : IntegerValued P)
    (prime : Bool) (X : ℝ) (b j : ℕ) {K : ℕ} (hK : 1 ≤ K) {r : ℕ} (i : Fin r → ℕ)
    (hi : ∀ l, 1 ≤ i l) {Q : ℕ} (hQ : 1 ≤ Q) (hN : 0 < (ostSample prime X).card) {n₀ : ℕ}
    (hn₀ : ((ostSample prime X).filter (fun n => ostV P b n < 0)).card ≤ n₀)
    {Ea Ed ηθ ηL : ℝ} (hηθ0 : 0 ≤ ηθ) (hηL0 : 0 ≤ ηL)
    (hEa : (∑ n ∈ ostSample prime X,
        ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
            (ostYA a (dAlpha a A) (ostV P b n)) -
          fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
            (intEval P (n % (ostB P * dAlpha a A)) + b) j)
            (ostYA a (dAlpha a A) (ostV P b n))‖) / ((ostSample prime X).card : ℝ) ≤ Ea)
    (hEdV : ∀ l, (∑ n ∈ ostSample prime X,
        ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
          fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖) /
        ((ostSample prime X).card : ℝ) ≤ Ed)
    (hEdU : ∀ l, (∑ v ∈ range Q,
        ‖ostDigitRd a A (i l) (ostYD a (i l + 1) v) -
          fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) v)‖) / (Q : ℝ) ≤ Ed)
    (hθ : ∀ c < ostB P * dAlpha a A, ∀ k ∈ torusBox (ι := Fin 1) K,
      ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K),
      ¬ (k = 0 ∧ ostLam a i p = 0) →
        ‖∑ n ∈ (ostSample prime X).filter (fun n => n % (ostB P * dAlpha a A) = c),
            eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ))‖ /
          ((ostSample prime X).card : ℝ) ≤ ηθ)
    (hLm : ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K), ostLam a i p ≠ 0 →
      ‖∑ v ∈ range Q, eR (ostLam a i p * v)‖ / Q ≤ ηL) :
    ‖ostMeanC prime X (ostTV a A P b j i) -
        ostRhoHat a A P b j₀ rS sS prime X j *
          ((∑ v ∈ range Q, ∏ l, (digit a (i l) v : ℂ)) / (Q : ℂ))‖ ≤
      2 * (A : ℝ) ^ r * n₀ / ((ostSample prime X).card : ℝ) + (A : ℝ) ^ r * (Ea + r * Ed) +
        (A : ℝ) ^ r * ((ostB P * dAlpha a A : ℕ) *
          (ηθ * ((2 * (K : ℝ) + 1) * ((2 * (K : ℝ) + 1) ^ 2) ^ r))) +
        ((A : ℝ) ^ r * (r * Ed) + (A : ℝ) ^ r * (ηL * ((2 * (K : ℝ) + 1) ^ 2) ^ r)) := by
  set N : ℝ := ((ostSample prime X).card : ℝ)
  have hN0 : 0 < N := Nat.cast_pos.mpr hN
  have hA0 : (0 : ℝ) ≤ (A : ℝ) ^ r := by positivity
  have hV := ost_V_side hb hRC hPint prime X b j hK i hi hηθ0 hN hθ
  have hU := ost_U_side hb i hi hK hQ hηL0 hLm
  set ρ := ostRhoHat a A P b j₀ rS sS prime X j
  have hρ : ‖ρ‖ ≤ 1 := ost_rhoHat_norm_le hb P b j₀ rS sS prime X j
  set Uav := (∑ v ∈ range Q, ∏ l, (digit a (i l) v : ℂ)) / (Q : ℂ)
  have hsplit : ostMeanC prime X (ostTV a A P b j i) - ρ * Uav =
      (ostMeanC prime X (ostTV a A P b j i) - (A : ℂ) ^ r * ρ * ostT0 a A K i) -
        ρ * (Uav - (A : ℂ) ^ r * ostT0 a A K i) := by ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine hV.trans ?_
    have hneg : (2 * (A : ℝ) ^ r *
        ((ostSample prime X).filter (fun n => ostV P b n < 0)).card) / N ≤
        2 * (A : ℝ) ^ r * n₀ / N := by
      apply div_le_div_of_nonneg_right _ hN0.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hn₀
    have hdig : (∑ l, ∑ n ∈ ostSample prime X,
        ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
          fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖) / N ≤
        r * Ed := by
      rw [Finset.sum_div]
      calc _ ≤ ∑ _l : Fin r, Ed := Finset.sum_le_sum fun l _ => hEdV l
        _ = r * Ed := by simp
    rw [add_div, mul_div_assoc ((A : ℝ) ^ r), add_div]
    have h2 : (A : ℝ) ^ r * ((∑ n ∈ ostSample prime X,
        ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
            (ostYA a (dAlpha a A) (ostV P b n)) -
          fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
            (intEval P (n % (ostB P * dAlpha a A)) + b) j)
            (ostYA a (dAlpha a A) (ostV P b n))‖) / N +
        (∑ l, ∑ n ∈ ostSample prime X,
        ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
          fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖) / N) ≤
        (A : ℝ) ^ r * (Ea + r * Ed) :=
      mul_le_mul_of_nonneg_left (add_le_add hEa hdig) hA0
    linarith
  · rw [norm_mul]
    have hU' : ‖Uav - (A : ℂ) ^ r * ostT0 a A K i‖ ≤
        (A : ℝ) ^ r * (r * Ed) + (A : ℝ) ^ r * (ηL * ((2 * (K : ℝ) + 1) ^ 2) ^ r) := by
      refine hU.trans (add_le_add ?_ le_rfl)
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hA0
      rw [Finset.sum_div]
      calc _ ≤ ∑ _l : Fin r, Ed := Finset.sum_le_sum fun l _ => hEdU l
        _ = r * Ed := by simp
    have h0 : 0 ≤ ‖Uav - (A : ℂ) ^ r * ostT0 a A K i‖ := norm_nonneg _
    calc ‖ρ‖ * ‖Uav - (A : ℂ) ^ r * ostT0 a A K i‖ ≤ 1 * ‖Uav - (A : ℂ) ^ r * ostT0 a A K i‖ :=
          mul_le_mul_of_nonneg_right hρ h0
      _ ≤ _ := by rw [one_mul]; exact hU'

end GelfondSarnak.LocalLaws
