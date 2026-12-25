import GelfondSarnak.Baker.Plan
import LambertDigits.Resonance.Natural.BakerFiniteType
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The saturated pair for `(q, φ)` and the height of `(x + yφ)/z`

Paper: `cllt:sparse`, eq. `cllt:jointbaker`.
* `GoldenPairStatement`: the `LambertDigits` saturation in `K = ℚ(φ)` (the saturated pair
  lives in the same field, so `φ ∈ b.K`); `log φ / log q` is irrational because
  `φ^n = F_n φ + F_{n−1}`.
* `GoldenHeightStatement`: for an algebraic integer `α`, `h(α) ≤ [K:ℚ] · log⁺ house α`;
  then `h((x + yφ)/z) ≤ h(x + yφ) + h(z) = O(log (M + 2))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms Height NumberField

/-! ## Saturation in the same field -/

/-- `saturated_pair_in_numberField` of `LambertDigits`
(`LambertDigits/Transcendence/LinearForms/Saturation.lean`), copied with the additional
conclusion `b.K = K` (the constructed pair lives in the given field). -/
theorem saturated_pair_in_numberField_same (K : Subfield ℝ) [NumberField K]
    (u₀ v₀ : K) (hui : IsIntegral ℤ u₀) (hvi : IsIntegral ℤ v₀)
    (hu : 1 < (u₀ : ℝ)) (hv : 1 < (v₀ : ℝ))
    (hirr : Irrational (Real.log (v₀ : ℝ) / Real.log (u₀ : ℝ))) :
    ∃ (b : BakerPair) (A D : ℕ) (E : ℤ), b.K = K ∧
      1 ≤ A ∧ 1 ≤ D ∧ E ≤ 0 ∧
      Real.log (u₀ : ℝ) = (A : ℝ) * Real.log (b.u : ℝ) +
        (E : ℝ) * Real.log (b.v : ℝ) ∧
      Real.log (v₀ : ℝ) = (D : ℝ) * Real.log (b.v : ℝ) := by
  let H : ℝ := max 1 (max (NumberField.house u₀) (NumberField.house v₀))
  have hH : 1 ≤ H := le_max_left _ _
  have hbase : SaturationCandidate K (Real.log (u₀ : ℝ)) (Real.log (v₀ : ℝ)) H (u₀, v₀) := by
    refine ⟨hui, hvi, hu, hv, ?_, ?_, 1, 1, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro σ
      exact (NumberField.norm_embedding_le_house u₀ σ).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro σ
      exact (NumberField.norm_embedding_le_house v₀ σ).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · simp
    · simp
  obtain ⟨w, hw, hru, hrv, hruv⟩ := exists_saturated_candidate K hH (Real.log_pos hu).ne'
    hirr ⟨(u₀, v₀), hbase⟩
  let b : BakerPair := {
    K := K
    numberField := inferInstance
    u := w.1
    v := w.2
    u_integral := hw.left_integral.algebraMap
    v_integral := hw.right_integral.algebraMap
    u_gt_one := hw.left_gt
    v_gt_one := hw.right_gt
    degree := Module.finrank ℚ K
    degree_pos := Module.finrank_pos
    degree_eq := rfl
    root_independent := sqrt_pair_linearIndependent K w.1.property w.2.property
      (by linarith [hw.left_gt]) (by linarith [hw.right_gt]) hru hrv hruv }
  obtain ⟨A, D, E, hA, hD, hE, hX, hY⟩ := hw.coefficients
  exact ⟨b, A, D, E, rfl, hA, hD, hE, hX, hY⟩

/-! ## The golden ratio -/

theorem mixedPhi_eq_goldenRatio' : LocalLaws.mixedPhi = Real.goldenRatio := rfl

theorem isIntegral_mixedPhi : IsIntegral ℤ LocalLaws.mixedPhi := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · have e : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℤ) =
        Polynomial.X ^ 2 - (Polynomial.X + 1) := by ring
    rw [e]
    apply Polynomial.monic_X_pow_sub
    calc (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 := by compute_degree
      _ < 2 := by norm_num
  · have h := Real.goldenRatio_sq
    rw [← mixedPhi_eq_goldenRatio'] at h
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one]
    rw [h]
    ring

/-- `log φ / log q` is irrational: `φ^n` is never an integer for `n ≥ 1`. -/
theorem irrational_log_mixedPhi_div_log (q : ℕ) (hq : 2 ≤ q) :
    Irrational (Real.log LocalLaws.mixedPhi / Real.log (q : ℝ)) := by
  rintro ⟨r, hr⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hφ1 : 1 < LocalLaws.mixedPhi := Real.one_lt_goldenRatio
  have hlφ : 0 < Real.log LocalLaws.mixedPhi := Real.log_pos hφ1
  have hrpos : (0 : ℝ) < r := by rw [hr]; positivity
  have hrq : (0 : ℚ) < r := by exact_mod_cast hrpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrq
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hnumcast : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
    rw [← Int.cast_natCast, this]
  have key : (r.den : ℝ) * Real.log LocalLaws.mixedPhi =
      ((r.num.toNat : ℕ) : ℝ) * Real.log (q : ℝ) := by
    rw [hnumcast]
    have h1 : Real.log LocalLaws.mixedPhi = (r : ℝ) * Real.log (q : ℝ) := by
      rw [hr]; field_simp
    rw [h1, Rat.cast_def]
    field_simp
  have hpow : LocalLaws.mixedPhi ^ r.den = (q : ℝ) ^ r.num.toNat := by
    have h := congrArg Real.exp key
    rwa [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by linarith),
      Real.exp_log (by linarith)] at h
  obtain ⟨n, hn⟩ : ∃ n, r.den = n + 1 := ⟨r.den - 1, by have := r.den_pos; omega⟩
  rw [hn, mixedPhi_eq_goldenRatio', ← Real.goldenRatio_mul_fib_succ_add_fib n] at hpow
  have hF : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  apply Real.goldenRatio_irrational
  refine ⟨((q : ℚ) ^ r.num.toNat - Nat.fib n) / Nat.fib (n + 1), ?_⟩
  push_cast
  rw [div_eq_iff hF.ne']
  linarith

/-- **The saturated pair for `(q, φ)`** (proof of `GoldenPairStatement`). -/
theorem goldenPair : GoldenPairStatement := by
  intro q hq
  have hφi : IsIntegral ℤ LocalLaws.mixedPhi := isIntegral_mixedPhi
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {LocalLaws.mixedPhi}
  let _ : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hφi.tower_top
  let _ : NumberField F := {}
  let K : Subfield ℝ := F.toSubfield
  let _ : NumberField K := inferInstanceAs (NumberField F)
  have hφK : LocalLaws.mixedPhi ∈ K := IntermediateField.subset_adjoin ℚ {_} (by simp)
  let u₀ : K := ⟨(q : ℝ), natCast_mem K q⟩
  let v₀ : K := ⟨LocalLaws.mixedPhi, hφK⟩
  have hui : IsIntegral ℤ u₀ :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)).mp (isIntegral_natCast q)
  have hvi : IsIntegral ℤ v₀ :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)).mp hφi
  obtain ⟨b, A, D, E, hbK, -, -, -, hlogu, hlogv⟩ :=
    saturated_pair_in_numberField_same K u₀ v₀ hui hvi
      (by change (1 : ℝ) < (q : ℝ); exact_mod_cast (show 1 < q by omega))
      Real.one_lt_goldenRatio (irrational_log_mixedPhi_div_log q hq)
  refine ⟨b, A, D, E, ?_, hlogu, hlogv⟩
  rw [hbK]
  exact hφK

/-! ## Heights of algebraic integers -/

/-- For an algebraic integer the finite places contribute nothing. -/
theorem logHeight₁_le_of_isIntegral {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) :
    logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) * Real.posLog (NumberField.house x) := by
  classical
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x)]
    let x' : 𝓞 K := ⟨x, hx⟩
    have h := NumberField.FinitePlace.norm_le_one K v.maximalIdeal x'
    rw [FinitePlace.norm_embedding_eq] at h
    exact h
  rw [hfin, add_zero]
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x)
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (NumberField.house x) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.posLog_le_posLog (by linarith [apply_nonneg v x])
        rw [← InfinitePlace.norm_embedding_eq v x]
        exact NumberField.norm_embedding_le_house x v.embedding
    _ = (Module.finrank ℚ K : ℝ) * Real.posLog (NumberField.house x) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem posLog_le_log_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.posLog x = Real.log x := by
  unfold Real.posLog
  exact max_eq_right (Real.log_nonneg hx)

/-- **Height of `(x + yφ)/z`** (proof of `GoldenHeightStatement`). -/
theorem goldenHeight : GoldenHeightStatement := by
  intro K _ hφK
  let φK : K := ⟨LocalLaws.mixedPhi, hφK⟩
  have hφint : IsIntegral ℤ φK :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)).mp isIntegral_mixedPhi
  set c : ℝ := 1 + NumberField.house φK with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith [NumberField.house_nonneg φK]
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d * (2 + Real.log c) + 1, by positivity, ?_⟩
  intro x y z M γ hz hγ hx hy hzM
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    linarith
  set P := Real.log (M + 2) with hP
  have hP1 : 1 ≤ P := by
    rw [hP, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set α : K := (x : K) + (y : K) * φK with hα
  have hγeq : γ = α / (z : K) := by
    apply Subtype.ext
    rw [hγ, hα]
    push_cast
    rfl
  have hαint : IsIntegral ℤ α := (isIntegral_intCast x).add ((isIntegral_intCast y).mul hφint)
  have hzint : IsIntegral ℤ (z : K) := isIntegral_intCast z
  -- the two heights
  have hhouseα : NumberField.house α ≤ M * c := by
    calc NumberField.house α ≤ NumberField.house (x : K) + NumberField.house ((y : K) * φK) :=
          NumberField.house_add_le _ _
      _ ≤ |(x : ℝ)| + |(y : ℝ)| * NumberField.house φK := by
          have := NumberField.house_mul_le (y : K) φK
          rw [NumberField.house_intCast] at this ⊢
          push_cast at this ⊢
          linarith
      _ ≤ M + M * NumberField.house φK :=
          add_le_add hx (mul_le_mul_of_nonneg_right hy (NumberField.house_nonneg _))
      _ = M * c := by rw [hc]; ring
  have hMc1 : 1 ≤ M * c := one_le_mul_of_one_le_of_one_le hM1 hc1
  have hlogα : Real.posLog (NumberField.house α) ≤ (1 + Real.log c) * P := by
    calc Real.posLog (NumberField.house α) ≤ Real.posLog (M * c) :=
          Real.posLog_le_posLog (by linarith [NumberField.house_nonneg α]) hhouseα
      _ = Real.log M + Real.log c := by
          rw [posLog_le_log_of_one_le hMc1, Real.log_mul (by linarith) (by linarith)]
      _ ≤ P + Real.log c * P := by
          have h1 : Real.log M ≤ P := Real.log_le_log (by linarith) (by linarith)
          have h2 : Real.log c * 1 ≤ Real.log c * P := mul_le_mul_of_nonneg_left hP1 hlogc
          linarith
      _ = (1 + Real.log c) * P := by ring
  have hlogz : Real.posLog (NumberField.house (z : K)) ≤ P := by
    rw [NumberField.house_intCast]
    push_cast
    calc Real.posLog |(z : ℝ)| ≤ Real.posLog M :=
          Real.posLog_le_posLog (by linarith [abs_nonneg (z : ℝ)]) hzM
      _ = Real.log M := posLog_le_log_of_one_le hM1
      _ ≤ P := Real.log_le_log (by linarith) (by linarith)
  have hα' := logHeight₁_le_of_isIntegral α hαint
  have hz' := logHeight₁_le_of_isIntegral (z : K) hzint
  have hdiv : logHeight₁ γ ≤ logHeight₁ α + logHeight₁ (z : K) := by
    rw [hγeq, div_eq_mul_inv]
    calc logHeight₁ (α * (z : K)⁻¹) ≤ logHeight₁ α + logHeight₁ ((z : K)⁻¹) :=
          logHeight₁_mul_le _ _
      _ = logHeight₁ α + logHeight₁ (z : K) := by rw [logHeight₁_inv]
  rw [← hd] at hα' hz'
  have e1 := mul_le_mul_of_nonneg_left hlogα hd0
  have e2 := mul_le_mul_of_nonneg_left hlogz hd0
  nlinarith

end GelfondSarnak.Baker
