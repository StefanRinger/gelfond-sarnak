import GelfondSarnak.Morphic.OrdPolyWords

/-!
# Averaging over translates

Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `0 < L < ∞`: "Average
(d:ordered-phase-average) over its first `J` translates. Endpoints cost `O(J/K)`; the increment
formula and uniform continuity give upper limit at most
`∫_0^1 |F(u)| |J^{-1} ∑_{j<J} e^{ijω(u)}| du`. Take `J → ∞` and use dominated convergence away
from the finite resonance set."

* `dirMean J y = J^{-1} ∑_{j<J} e^{ijy}` and its bounds;
* `svf_bound`: the finite form of the averaging over `J` translates;
* `riemann_partial`: uniform partial Riemann sums of a continuous function on `[0,1]`;
* `tendsto_integral_dirMean`: dominated convergence away from a countable resonance set.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset Complex MeasureTheory

/-- The Dirichlet mean `D_J(y) = J^{-1} ∑_{j<J} e^{ijy}`. -/
def dirMean (J : ℕ) (y : ℝ) : ℂ := (∑ j ∈ range J, exp (((j * y : ℝ) : ℂ) * I)) / J

theorem norm_dirMean_le_one (J : ℕ) (y : ℝ) : ‖dirMean J y‖ ≤ 1 := by
  unfold dirMean
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [norm_div, Complex.norm_natCast, div_le_one hJ0]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl (fun j _ => Complex.norm_exp_ofReal_mul_I _)]
  simp

theorem norm_dirMean_le (J : ℕ) (hJ : 0 < J) (y : ℝ) (hy : exp ((y : ℂ) * I) ≠ 1) :
    ‖dirMean J y‖ ≤ 2 / (J * ‖exp ((y : ℂ) * I) - 1‖) := by
  unfold dirMean
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hq : exp ((y : ℂ) * I) - 1 ≠ 0 := sub_ne_zero.mpr hy
  have hgeom : ∑ j ∈ range J, exp (((j * y : ℝ) : ℂ) * I) =
      (exp ((y : ℂ) * I) ^ J - 1) / (exp ((y : ℂ) * I) - 1) := by
    rw [← geom_sum_eq hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hgeom, norm_div, norm_div, Complex.norm_natCast]
  have hnum : ‖exp ((y : ℂ) * I) ^ J - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
    norm_num
  have hd : 0 < ‖exp ((y : ℂ) * I) - 1‖ := norm_pos_iff.mpr hq
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ J * ‖exp ((y : ℂ) * I) - 1‖)
  linarith

theorem tendsto_dirMean (y : ℝ) (hy : exp ((y : ℂ) * I) ≠ 1) :
    Tendsto (fun J => dirMean J y) atTop (𝓝 0) := by
  have hd : 0 < ‖exp ((y : ℂ) * I) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun J : ℕ => 2 / ‖exp ((y : ℂ) * I) - 1‖ * (1 / (J : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 / ‖exp ((y : ℂ) * I) - 1‖)
  refine squeeze_zero' (Eventually.of_forall fun J => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with J hJ
  refine (norm_dirMean_le J hJ y hy).trans (le_of_eq ?_)
  field_simp

theorem norm_dirMean_sub_le (J : ℕ) (y y' : ℝ) :
    ‖dirMean J y - dirMean J y'‖ ≤ J * |y - y'| := by
  unfold dirMean
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hJ0]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ range J, ‖exp (((j * y : ℝ) : ℂ) * I) - exp (((j * y' : ℝ) : ℂ) * I)‖
      ≤ ∑ j ∈ range J, (J * |y - y'|) := Finset.sum_le_sum fun j hj => by
        refine (norm_cexp_sub_le _ _).trans ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ = J * |y - y'| * J := by simp [mul_comm]

/-- The finite form of averaging over `J` translates. -/
theorem svf_bound (K J : ℕ) (hJ : 0 < J) (Θ y l : ℕ → ℝ) (c : ℕ → ℂ)
    (hc : ∀ k, ‖c k‖ ≤ l k) {M : ℝ} (hM : ∀ k < K, ‖c k‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖∑ k ∈ range K, exp ((Θ k : ℂ) * I) * c k‖ ≤
      ∑ k ∈ range K, l k * ‖dirMean J (y k)‖ + J * M +
        ∑ k ∈ range (K - J), ∑ j ∈ range J,
          (l (k + j) * |Θ (k + j) - Θ k - j * y k| + ‖c (k + j) - c k‖) / J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set f : ℕ → ℂ := fun k => exp ((Θ k : ℂ) * I) * c k with hf
  have hfn : ∀ k < K, ‖f k‖ ≤ M := fun k hk => by
    rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hM k hk
  set S := ∑ k ∈ range K, f k with hS
  -- the endpoints
  have hR : ∀ j < J, ‖S - ∑ k ∈ range (K - J), f (k + j)‖ ≤ J * M := by
    intro j hj
    rcases le_or_gt J K with hJK | hKJ
    · have e1 : S = ∑ k ∈ range j, f k + ∑ k ∈ range (K - j), f (j + k) := by
        rw [hS, ← Finset.sum_range_add, Nat.add_sub_cancel' (by omega)]
      have e2 : ∑ k ∈ range (K - j), f (j + k) = ∑ k ∈ range (K - J), f (j + k) +
          ∑ k ∈ range (J - j), f (j + (K - J + k)) := by
        rw [← Finset.sum_range_add, show K - J + (J - j) = K - j by omega]
      have e3 : ∑ k ∈ range (K - J), f (k + j) = ∑ k ∈ range (K - J), f (j + k) :=
        Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
      rw [e3, e1, e2]
      have h1 : ‖∑ k ∈ range j, f k‖ ≤ j * M := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ range j, ‖f k‖ ≤ ∑ k ∈ range j, M :=
              Finset.sum_le_sum fun k hk => hfn k (by have := Finset.mem_range.mp hk; omega)
          _ = j * M := by simp
      have h2 : ‖∑ k ∈ range (J - j), f (j + (K - J + k))‖ ≤ (J - j : ℕ) * M := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ range (J - j), ‖f (j + (K - J + k))‖ ≤ ∑ k ∈ range (J - j), M :=
              Finset.sum_le_sum fun k hk => hfn _ (by have := Finset.mem_range.mp hk; omega)
          _ = (J - j : ℕ) * M := by simp
      have h3 : (j : ℝ) * M + (J - j : ℕ) * M = J * M := by
        rw [Nat.cast_sub hj.le]; ring
      calc ‖∑ k ∈ range j, f k + (∑ k ∈ range (K - J), f (j + k) +
            ∑ k ∈ range (J - j), f (j + (K - J + k))) - ∑ k ∈ range (K - J), f (j + k)‖
          = ‖∑ k ∈ range j, f k + ∑ k ∈ range (J - j), f (j + (K - J + k))‖ := by
            congr 1; ring
        _ ≤ j * M + (J - j : ℕ) * M := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = J * M := h3
    · rw [show K - J = 0 by omega, Finset.sum_range_zero, sub_zero, hS]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ range K, ‖f k‖ ≤ ∑ k ∈ range K, M :=
            Finset.sum_le_sum fun k hk => hfn k (Finset.mem_range.mp hk)
        _ = K * M := by simp
        _ ≤ J * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hKJ.le) hM0
  -- the main part
  set err : ℕ → ℕ → ℂ := fun k j =>
    f (k + j) - exp ((Θ k : ℂ) * I) * exp (((j * y k : ℝ) : ℂ) * I) * c k with herr
  have hmain : ∑ j ∈ range J, ∑ k ∈ range (K - J), f (k + j) =
      ∑ k ∈ range (K - J), (J : ℂ) * (exp ((Θ k : ℂ) * I) * c k * dirMean J (y k)) +
        ∑ k ∈ range (K - J), ∑ j ∈ range J, err k j := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
    have : (J : ℂ) * (exp ((Θ k : ℂ) * I) * c k * dirMean J (y k)) =
        ∑ j ∈ range J, exp ((Θ k : ℂ) * I) * exp (((j * y k : ℝ) : ℂ) * I) * c k := by
      unfold dirMean
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [herr]
    ring
  have herrb : ∀ k j, ‖err k j‖ ≤ l (k + j) * |Θ (k + j) - Θ k - j * y k| + ‖c (k + j) - c k‖ := by
    intro k j
    have e : err k j = (exp ((Θ (k + j) : ℂ) * I) - exp (((Θ k + j * y k : ℝ) : ℂ) * I)) *
        c (k + j) + exp (((Θ k + j * y k : ℝ) : ℂ) * I) * (c (k + j) - c k) := by
      rw [herr, hf]
      simp only
      rw [show (((Θ k + j * y k : ℝ) : ℂ) * I) = (Θ k : ℂ) * I + ((j * y k : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_add]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm]
      refine mul_le_mul (hc _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hc _))
      refine (norm_cexp_sub_le _ _).trans (le_of_eq ?_)
      congr 1; ring
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hl0 : ∀ k, 0 ≤ l k := fun k => (norm_nonneg _).trans (hc k)
  -- assemble
  have hJS : (J : ℂ) * S = ∑ j ∈ range J, (S - ∑ k ∈ range (K - J), f (k + j)) +
      ∑ j ∈ range J, ∑ k ∈ range (K - J), f (k + j) := by
    rw [← Finset.sum_add_distrib]
    simp
  have hnorm : (J : ℝ) * ‖S‖ ≤ J * (J * M) + J * ∑ k ∈ range K, l k * ‖dirMean J (y k)‖ +
      ∑ k ∈ range (K - J), ∑ j ∈ range J,
        (l (k + j) * |Θ (k + j) - Θ k - j * y k| + ‖c (k + j) - c k‖) := by
    have e1 : (J : ℝ) * ‖S‖ = ‖(J : ℂ) * S‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [e1, hJS, hmain, add_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ j ∈ range J, (S - ∑ k ∈ range (K - J), f (k + j))‖
          ≤ ∑ j ∈ range J, ‖S - ∑ k ∈ range (K - J), f (k + j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range J, (J * M) := Finset.sum_le_sum fun j hj => hR j (Finset.mem_range.mp hj)
        _ = J * (J * M) := by simp
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ range (K - J), ‖(J : ℂ) * (exp ((Θ k : ℂ) * I) * c k * dirMean J (y k))‖
            ≤ ∑ k ∈ range (K - J), J * (l k * ‖dirMean J (y k)‖) :=
              Finset.sum_le_sum fun k _ => by
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
                  Complex.norm_natCast]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc k)
                  (norm_nonneg _)) hJ0.le
          _ = J * ∑ k ∈ range (K - J), l k * ‖dirMean J (y k)‖ := by rw [Finset.mul_sum]
          _ ≤ J * ∑ k ∈ range K, l k * ‖dirMean J (y k)‖ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_subset_range.mpr (Nat.sub_le K J)) fun k _ _ =>
                mul_nonneg (hl0 k) (norm_nonneg _)) hJ0.le
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => herrb k j))
  have hfin : ∑ k ∈ range (K - J), ∑ j ∈ range J,
      (l (k + j) * |Θ (k + j) - Θ k - j * y k| + ‖c (k + j) - c k‖) / J =
      (∑ k ∈ range (K - J), ∑ j ∈ range J,
        (l (k + j) * |Θ (k + j) - Θ k - j * y k| + ‖c (k + j) - c k‖)) / J := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
  rw [hfin]
  rw [← mul_le_mul_iff_of_pos_left hJ0]
  calc (J : ℝ) * ‖S‖ ≤ _ := hnorm
    _ = J * (∑ k ∈ range K, l k * ‖dirMean J (y k)‖ + J * M +
          (∑ k ∈ range (K - J), ∑ j ∈ range J,
            (l (k + j) * |Θ (k + j) - Θ k - j * y k| + ‖c (k + j) - c k‖)) / J) := by
        field_simp
        ring

/-- Uniform partial Riemann sums of a continuous function on `[0,1]`. -/
theorem riemann_partial {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ k : ℕ, k ≤ K →
      |(∑ k' ∈ range k, f (k' / K)) / K - ∫ u in (0 : ℝ)..(k / K), f u| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc).uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨K₀ + 1, fun K hK k hk => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKδ : 1 / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hK0]
    have : (K₀ : ℝ) + 1 ≤ K := by exact_mod_cast hK
    rw [div_lt_iff₀ hδ] at hK₀
    nlinarith
  have hmem : ∀ k' : ℕ, k' ≤ K → (k' : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 := fun k' hk' =>
    ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk')⟩
  have hint : ∀ k' : ℕ, k' < K → IntervalIntegrable f volume ((k' : ℝ) / K) (((k' + 1 : ℕ) : ℝ) / K) := by
    intro k' hk'
    refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by gcongr; linarith)]
    exact Set.Icc_subset_Icc (hmem k' hk'.le).1 (hmem (k' + 1) hk').2
  have hsplit : ∫ u in (0 : ℝ)..(k / K), f u =
      ∑ k' ∈ range k, ∫ u in ((k' : ℝ) / K)..(((k' + 1 : ℕ) : ℝ) / K), f u := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k' : ℕ => (k' : ℝ) / K) (n := k) (fun k' hk' => hint k' (by omega))
    simpa using this.symm
  have hpiece : ∀ k' ∈ range k, |f (k' / K) / K -
      ∫ u in ((k' : ℝ) / K)..(((k' + 1 : ℕ) : ℝ) / K), f u| ≤ ε / K := by
    intro k' hk'
    have hk'K : k' < K := by have := Finset.mem_range.mp hk'; omega
    have hle : (k' : ℝ) / K ≤ ((k' + 1 : ℕ) : ℝ) / K := by gcongr; linarith
    have hconst : f (k' / K) / K = ∫ _ in ((k' : ℝ) / K)..(((k' + 1 : ℕ) : ℝ) / K), f (k' / K) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k' hk'K)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k' : ℝ) / K)
      (b := ((k' + 1 : ℕ) : ℝ) / K) (C := ε) (f := fun u => f (k' / K) - f u) (fun u hu => by
        rw [Set.uIoc_of_le hle] at hu
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        refine hU u ⟨le_trans (hmem k' hk'K.le).1 hu.1.le, le_trans hu.2 (hmem (k' + 1) hk'K).2⟩
          _ (hmem k' hk'K.le) ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        have : u - k' / K ≤ ((k' + 1 : ℕ) : ℝ) / K - k' / K := by linarith [hu.2]
        refine this.trans ?_
        push_cast
        rw [show ((k' : ℝ) + 1) / K - k' / K = 1 / K by ring]
        exact hKδ)
    rw [Real.norm_eq_abs] at hb
    refine hb.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]
    push_cast
    field_simp
    ring
  rw [hsplit, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k' ∈ range k, |f (k' / K) / K - ∫ u in ((k' : ℝ) / K)..(((k' + 1 : ℕ) : ℝ) / K), f u|
      ≤ ∑ k' ∈ range k, ε / K := Finset.sum_le_sum hpiece
    _ = k * (ε / K) := by simp
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ = ε := by field_simp

/-- Dominated convergence away from a countable resonance set:
`∫_0^1 |B(u)| |D_J(ω(u))| du → 0` as `J → ∞`. -/
theorem tendsto_integral_dirMean {B ω : ℝ → ℝ} (hB : ContinuousOn B (Set.Icc 0 1))
    (hω : ContinuousOn ω (Set.Icc 0 1))
    (hres : ∀ n : ℤ, {u ∈ Set.Icc (0 : ℝ) 1 | ω u = 2 * Real.pi * n}.Finite) :
    Tendsto (fun J : ℕ => ∫ u in (0 : ℝ)..1, |B u| * ‖dirMean J (ω u)‖) atTop (𝓝 0) := by
  set E : Set ℝ := ⋃ n : ℤ, {u ∈ Set.Icc (0 : ℝ) 1 | ω u = 2 * Real.pi * n} with hE
  have hEc : E.Countable := Set.countable_iUnion fun n => (hres n).countable
  have hE0 : volume E = 0 := hEc.measure_zero _
  have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
  have hcontD : ∀ J : ℕ, Continuous fun y : ℝ => dirMean J y := by
    intro J
    unfold dirMean
    refine Continuous.div_const (continuous_finsetSum _ fun j _ => ?_) _
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (l := atTop)
    (F := fun (J : ℕ) (u : ℝ) => |B u| * ‖dirMean J (ω u)‖) (f := fun _ => (0 : ℝ))
    (fun u => |B u|)
    (Eventually.of_forall fun J => by
      refine (ContinuousOn.mono ?_ hsub).aestronglyMeasurable measurableSet_uIoc
      exact hB.abs.mul ((continuous_norm.comp (hcontD J)).comp_continuousOn hω))
    (Eventually.of_forall fun J => Eventually.of_forall fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_dirMean_le_one J _))
    ((hB.abs.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
    (by
      have hae : ∀ᵐ u ∂volume, u ∉ E := by
        rw [ae_iff]; simpa using hE0
      filter_upwards [hae] with u hu hu01
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := hsub hu01
      have hne : exp ((ω u : ℂ) * I) ≠ 1 := by
        intro h1
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
        apply hu
        refine Set.mem_iUnion.mpr ⟨n, hu', ?_⟩
        have := congrArg Complex.im hn
        simp at this
        linarith
      have := ((tendsto_dirMean (ω u) hne).norm).const_mul |B u|
      simpa using this)
  simpa using h

end

end GelfondSarnak.Morphic
