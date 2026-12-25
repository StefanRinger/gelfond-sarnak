import GelfondSarnak.LocalLaws.OstCompareD

/-!
# (cllt:o-compare), assembly of the `V` side and the `U` side

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": the `V` side against
`A^r ρ̂_X(j) T₀` (`ost_V_side`) and the `U` side against `A^r T₀` (`ost_U_side`), with the
errors of the negative inputs, of the smoothing and of the nonzero frequencies.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_TV_norm (hb : Bounded a A) (P : Polynomial ℚ) (b j : ℕ) {r : ℕ} (i : Fin r → ℕ)
    (n : ℕ) : ‖ostTV a A P b j i n‖ ≤ (A : ℝ) ^ r := by
  unfold ostTV
  rw [norm_mul, ost_eR_norm, one_mul, norm_prod]
  calc ∏ l, ‖(ostDigit a (i l) (ostV P b n) : ℂ)‖ ≤ ∏ _l : Fin r, (A : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
        rw [Complex.norm_natCast]; exact_mod_cast ost_digit_le hb (i l) _
    _ = (A : ℝ) ^ r := by simp

theorem ost_RV_norm (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (j : ℕ)
    {r : ℕ} (i : Fin r → ℕ) (hi : ∀ l, 1 ≤ i l) (n : ℕ) :
    ‖ostRV a A P b j₀ rS sS j i n‖ ≤ 1 := by
  unfold ostRV
  rw [norm_mul, ostArcRd_norm, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ostDigitRd_norm_le hb (hi l) _

theorem ost_prob_class (prime : Bool) (X : ℝ) (m c : ℕ) :
    ostProb prime X (fun n => n % m = c) =
      (((ostSample prime X).filter (fun n => n % m = c)).card : ℝ) / (ostSample prime X).card := by
  unfold ostProb
  congr 3
  ext n; simp

/-- The `V` side over an arbitrary finite set `S`, against `A^r ρ T₀` with
`ρ = ∑_c ĝ_c(0) |S_c|/|S|`. -/
theorem ost_V_side_gen (hb : Bounded a A) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) {P : Polynomial ℚ} (hPint : IntegerValued P)
    (S : Finset ℕ) (b j : ℕ) {K : ℕ} (hK : 1 ≤ K) {r : ℕ} (i : Fin r → ℕ)
    (hi : ∀ l, 1 ≤ i l) {ηθ : ℝ} (hηθ0 : 0 ≤ ηθ) (hN : 0 < S.card) (ρ : ℂ)
    (hρ : ρ = ∑ c ∈ range (ostB P * dAlpha a A), ostGh a A P b j₀ rS sS j K c 0 *
      (((S.filter (fun n => n % (ostB P * dAlpha a A) = c)).card : ℂ) / (S.card : ℂ)))
    (hθ : ∀ c < ostB P * dAlpha a A, ∀ k ∈ torusBox (ι := Fin 1) K,
      ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K),
      ¬ (k = 0 ∧ ostLam a i p = 0) →
        ‖∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
            eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ))‖ /
          (S.card : ℝ) ≤ ηθ) :
    ‖(∑ n ∈ S, ostTV a A P b j i n) / (S.card : ℂ) - (A : ℂ) ^ r * ρ * ostT0 a A K i‖ ≤
      (2 * (A : ℝ) ^ r * (S.filter (fun n => ostV P b n < 0)).card +
        (A : ℝ) ^ r * ((∑ n ∈ S,
            ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
                (ostYA a (dAlpha a A) (ostV P b n)) -
              fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
                (intEval P (n % (ostB P * dAlpha a A)) + b) j)
                (ostYA a (dAlpha a A) (ostV P b n))‖) +
          ∑ l, ∑ n ∈ S,
            ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
              fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖)) /
          (S.card : ℝ) +
        (A : ℝ) ^ r * ((ostB P * dAlpha a A : ℕ) *
          (ηθ * ((2 * (K : ℝ) + 1) * ((2 * (K : ℝ) + 1) ^ 2) ^ r))) := by
  classical
  have hm : 1 ≤ ostB P * dAlpha a A := Nat.mul_pos (Nat.factorial_pos _) (cost_dAlpha_pos hb)
  have hN0 : (0 : ℝ) < S.card := Nat.cast_pos.mpr hN
  have hNc : ((S.card : ℕ) : ℂ) = (((S.card : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  have hAr : ‖(A : ℂ) ^ r‖ = (A : ℝ) ^ r := by simp
  -- decomposition
  have hdec : ∑ n ∈ S, ostTV a A P b j i n =
      ∑ n ∈ S, (ostTV a A P b j i n - (A : ℂ) ^ r * ostRV a A P b j₀ rS sS j i n) +
      (A : ℂ) ^ r * ∑ n ∈ S, (ostRV a A P b j₀ rS sS j i n - ostRVK a A P b j₀ rS sS j K i n) +
      (A : ℂ) ^ r * ∑ c ∈ range (ostB P * dAlpha a A),
        ∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
          ostRVK a A P b j₀ rS sS j K i n := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun n => n % (ostB P * dAlpha a A))
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (by omega)))]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hmean : (∑ n ∈ S, ostTV a A P b j i n) / (S.card : ℂ) -
        (A : ℂ) ^ r * ρ * ostT0 a A K i =
      (∑ n ∈ S, (ostTV a A P b j i n - (A : ℂ) ^ r * ostRV a A P b j₀ rS sS j i n)) /
          (((S.card : ℕ) : ℝ) : ℂ) +
        (A : ℂ) ^ r * ((∑ n ∈ S, (ostRV a A P b j₀ rS sS j i n -
          ostRVK a A P b j₀ rS sS j K i n)) / (((S.card : ℕ) : ℝ) : ℂ)) +
        (A : ℂ) ^ r * ∑ c ∈ range (ostB P * dAlpha a A),
          ((∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
            ostRVK a A P b j₀ rS sS j K i n) / (((S.card : ℕ) : ℝ) : ℂ) -
          ostGh a A P b j₀ rS sS j K c 0 *
            (((S.filter (fun n => n % (ostB P * dAlpha a A) = c)).card : ℂ) /
              (((S.card : ℕ) : ℝ) : ℂ)) * ostT0 a A K i) := by
    have hc : ∑ c ∈ range (ostB P * dAlpha a A),
          ((∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
            ostRVK a A P b j₀ rS sS j K i n) / (((S.card : ℕ) : ℝ) : ℂ) -
          ostGh a A P b j₀ rS sS j K c 0 *
            (((S.filter (fun n => n % (ostB P * dAlpha a A) = c)).card : ℂ) /
              (((S.card : ℕ) : ℝ) : ℂ)) * ostT0 a A K i) =
        (∑ c ∈ range (ostB P * dAlpha a A), ∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
            ostRVK a A P b j₀ rS sS j K i n) / (((S.card : ℕ) : ℝ) : ℂ) -
          (∑ c ∈ range (ostB P * dAlpha a A), ostGh a A P b j₀ rS sS j K c 0 *
            (((S.filter (fun n => n % (ostB P * dAlpha a A) = c)).card : ℂ) /
              (((S.card : ℕ) : ℝ) : ℂ))) * ostT0 a A K i := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    rw [hc, hdec, hρ, ← hNc]
    ring
  rw [hmean]
  have h1 : ‖(∑ n ∈ S, (ostTV a A P b j i n - (A : ℂ) ^ r * ostRV a A P b j₀ rS sS j i n)) /
        (((S.card : ℕ) : ℝ) : ℂ)‖ ≤
      2 * (A : ℝ) ^ r * (S.filter (fun n => ostV P b n < 0)).card / (S.card : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
    apply div_le_div_of_nonneg_right _ hN0.le
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hV : ostV P b n < 0
    · simp only [hV, ite_true, Nat.cast_one, mul_one]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hAr]
      have h1 := ost_TV_norm hb P b j i n
      have h2 := ost_RV_norm hb P b j₀ rS sS j i hi n
      have h3 : (A : ℝ) ^ r * ‖ostRV a A P b j₀ rS sS j i n‖ ≤ (A : ℝ) ^ r := by
        calc (A : ℝ) ^ r * ‖ostRV a A P b j₀ rS sS j i n‖ ≤ (A : ℝ) ^ r * 1 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := mul_one _
      linarith
    · simp only [hV, ite_false, Nat.cast_zero, mul_zero]
      rw [ost_TV_readout hb hRC hPint b j i hi (not_lt.mp hV), sub_self, norm_zero]
  have h2 : ‖(A : ℂ) ^ r * ((∑ n ∈ S, (ostRV a A P b j₀ rS sS j i n -
        ostRVK a A P b j₀ rS sS j K i n)) / (((S.card : ℕ) : ℝ) : ℂ))‖ ≤
      (A : ℝ) ^ r * ((∑ n ∈ S,
            ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
                (ostYA a (dAlpha a A) (ostV P b n)) -
              fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
                (intEval P (n % (ostB P * dAlpha a A)) + b) j)
                (ostYA a (dAlpha a A) (ostV P b n))‖) +
          ∑ l, ∑ n ∈ S,
            ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
              fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖) /
        (S.card : ℝ) := by
    rw [norm_mul, hAr, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hN0.le
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_comm (s := univ), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => ost_RV_smooth hb P b j₀ rS sS j K hK i hi n
  have h3 : ‖(A : ℂ) ^ r * ∑ c ∈ range (ostB P * dAlpha a A),
          ((∑ n ∈ S.filter (fun n => n % (ostB P * dAlpha a A) = c),
            ostRVK a A P b j₀ rS sS j K i n) / (((S.card : ℕ) : ℝ) : ℂ) -
          ostGh a A P b j₀ rS sS j K c 0 *
            (((S.filter (fun n => n % (ostB P * dAlpha a A) = c)).card : ℂ) /
              (((S.card : ℕ) : ℝ) : ℂ)) * ostT0 a A K i)‖ ≤
      (A : ℝ) ^ r * ((ostB P * dAlpha a A : ℕ) *
        (ηθ * ((2 * (K : ℝ) + 1) * ((2 * (K : ℝ) + 1) ^ 2) ^ r))) := by
    rw [norm_mul, hAr]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c hc => ost_V_class hb P b j₀ rS sS j hK i hi S hN0 hηθ0
      (hθ c (Finset.mem_range.mp hc))).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    |>.trans (le_of_eq ?_)
  rw [add_div]

/-- The `V` side of (cllt:o-compare) against `A^r ρ̂_X(j) T₀`. -/
theorem ost_V_side (hb : Bounded a A) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) {P : Polynomial ℚ} (hPint : IntegerValued P)
    (prime : Bool) (X : ℝ) (b j : ℕ) {K : ℕ} (hK : 1 ≤ K) {r : ℕ} (i : Fin r → ℕ)
    (hi : ∀ l, 1 ≤ i l) {ηθ : ℝ} (hηθ0 : 0 ≤ ηθ) (hN : 0 < (ostSample prime X).card)
    (hθ : ∀ c < ostB P * dAlpha a A, ∀ k ∈ torusBox (ι := Fin 1) K,
      ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K),
      ¬ (k = 0 ∧ ostLam a i p = 0) →
        ‖∑ n ∈ (ostSample prime X).filter (fun n => n % (ostB P * dAlpha a A) = c),
            eR (((k 0 : ℝ) * alpha a / dAlpha a A + ostLam a i p) * (ostV P b n : ℝ))‖ /
          ((ostSample prime X).card : ℝ) ≤ ηθ) :
    ‖ostMeanC prime X (ostTV a A P b j i) -
        (A : ℂ) ^ r * ostRhoHat a A P b j₀ rS sS prime X j * ostT0 a A K i‖ ≤
      (2 * (A : ℝ) ^ r * ((ostSample prime X).filter (fun n => ostV P b n < 0)).card +
        (A : ℝ) ^ r * ((∑ n ∈ ostSample prime X,
            ‖ostArcRd a (dAlpha a A) j₀ rS sS (intEval P (n % (ostB P * dAlpha a A)) + b) j
                (ostYA a (dAlpha a A) (ostV P b n)) -
              fejerSmooth K (ostArcRd a (dAlpha a A) j₀ rS sS
                (intEval P (n % (ostB P * dAlpha a A)) + b) j)
                (ostYA a (dAlpha a A) (ostV P b n))‖) +
          ∑ l, ∑ n ∈ ostSample prime X,
            ‖ostDigitRd a A (i l) (ostYD a (i l + 1) (ostV P b n)) -
              fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) (ostV P b n))‖)) /
          ((ostSample prime X).card : ℝ) +
        (A : ℝ) ^ r * ((ostB P * dAlpha a A : ℕ) *
          (ηθ * ((2 * (K : ℝ) + 1) * ((2 * (K : ℝ) + 1) ^ 2) ^ r))) := by
  unfold ostMeanC
  refine ost_V_side_gen hb hRC hPint _ b j hK i hi hηθ0 hN _ ?_ hθ
  rw [ost_rhoHat_eq hb]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ost_prob_class, ostGh, fejerWeight_zero, mFourierCoeff_zero_eq]
  push_cast
  ring

theorem ost_split_one {π : Type} (Pset : Finset π) (β : π → ℂ) (M : π → ℂ) (Z : π → Prop)
    [DecidablePred Z] (hM₀ : ∀ p ∈ Pset, Z p → M p = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ p ∈ Pset, ¬ Z p → ‖M p‖ ≤ η) :
    ‖(∑ p ∈ Pset, β p * M p) - ∑ p ∈ Pset.filter Z, β p‖ ≤ η * ∑ p ∈ Pset, ‖β p‖ := by
  classical
  have h := ost_split_main ({()} : Finset Unit) Pset () (Finset.mem_singleton_self _) (fun _ => 1) β
    (fun _ p => M p) Z 1 hM₀ hη0 (fun _ _ p hp hne => hη p hp fun hZ => hne ⟨rfl, hZ⟩)
  simpa using h

/-- The `U` side of (cllt:o-compare) against `A^r T₀`. -/
theorem ost_U_side (hb : Bounded a A) {r : ℕ} (i : Fin r → ℕ) (hi : ∀ l, 1 ≤ i l) {K : ℕ}
    (hK : 1 ≤ K) {Q : ℕ} (hQ : 1 ≤ Q) {ηL : ℝ} (hηL0 : 0 ≤ ηL)
    (hLm : ∀ p ∈ Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K), ostLam a i p ≠ 0 →
      ‖∑ v ∈ range Q, eR (ostLam a i p * v)‖ / Q ≤ ηL) :
    ‖(∑ v ∈ range Q, ∏ l, (digit a (i l) v : ℂ)) / (Q : ℂ) - (A : ℂ) ^ r * ostT0 a A K i‖ ≤
      (A : ℝ) ^ r * (∑ l, ∑ v ∈ range Q,
          ‖ostDigitRd a A (i l) (ostYD a (i l + 1) v) -
            fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) v)‖) / Q +
        (A : ℝ) ^ r * (ηL * ((2 * (K : ℝ) + 1) ^ 2) ^ r) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hAr : ‖(A : ℂ) ^ r‖ = (A : ℝ) ^ r := by simp
  have hA0 : (A : ℂ) ≠ 0 := by
    have := ost_one_le_A hb; exact_mod_cast (show A ≠ 0 by omega)
  set F : ℕ → Fin r → ℂ := fun v l => ostDigitRd a A (i l) (ostYD a (i l + 1) v)
  set FK : ℕ → Fin r → ℂ := fun v l => fejerSmooth K (ostDigitRd a A (i l)) (ostYD a (i l + 1) v)
  have hread : ∀ v, ∏ l, (digit a (i l) v : ℂ) = (A : ℂ) ^ r * ∏ l, F v l := by
    intro v
    have : ∀ l, (digit a (i l) v : ℂ) = A * F v l := by
      intro l
      simp only [F, ostYD]
      rw [ostDigitRd_read hb (hi l)]
      field_simp
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set Pset := Fintype.piFinset (fun _ : Fin r => torusBox (ι := Fin 2) K)
  set β : (Fin r → Fin 2 → ℤ) → ℂ := fun p => ∏ l, ostFh a A (i l) K (p l)
  set M : (Fin r → Fin 2 → ℤ) → ℂ := fun p => (∑ v ∈ range Q, eR (ostLam a i p * v)) / Q
  have hexp : ∀ v : ℕ, ∏ l, FK v l = ∑ p ∈ Pset, β p * eR (ostLam a i p * v) := by
    intro v
    simp only [FK, ostYD]
    exact ost_expand_digits i _ _ _ (fun l y => ost_fh_expand hb (hi l) hK y) _
  have hsumK : (∑ v ∈ range Q, ∏ l, FK v l) / (Q : ℂ) = ∑ p ∈ Pset, β p * M p := by
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [M]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hdec : (∑ v ∈ range Q, ∏ l, (digit a (i l) v : ℂ)) / (Q : ℂ) - (A : ℂ) ^ r * ostT0 a A K i =
      (A : ℂ) ^ r * ((∑ v ∈ range Q, ((∏ l, F v l) - ∏ l, FK v l)) / (Q : ℂ)) +
        (A : ℂ) ^ r * ((∑ p ∈ Pset, β p * M p) - ostT0 a A K i) := by
    simp_rw [hread]
    rw [← hsumK, ← Finset.mul_sum, Finset.sum_sub_distrib]
    field_simp
    ring
  rw [hdec]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, hAr, norm_div, Complex.norm_natCast, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ hQ0.le
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have htel := norm_prod_sub_prod_le_pow univ (F v) (FK v) zero_le_one
      (fun l _ => ostDigitRd_norm_le hb (hi l) _)
      (fun l _ => norm_fejerSmooth_le hK (ostDigitRd_norm_le hb (hi l)) _)
    rw [one_pow, one_mul] at htel
    exact htel
  · rw [norm_mul, hAr]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := ost_split_one Pset β M (fun p => ostLam a i p = 0) (fun p _ hp => by
        simp only [M, hp, zero_mul]
        have h0 : eR 0 = 1 := by unfold eR; simp
        simp [h0, hQc]) hηL0 (fun p hp hne => by
        simp only [M, norm_div, Complex.norm_natCast]; exact hLm p hp hne)
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ hηL0
    exact ost_mass_digits _ _ fun l => ost_fh_mass hb (hi l) K

end GelfondSarnak.LocalLaws
