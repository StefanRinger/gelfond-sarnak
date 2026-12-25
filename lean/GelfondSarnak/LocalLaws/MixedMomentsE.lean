import GelfondSarnak.LocalLaws.MixedMomentsD

/-!
# Mixed laws: the inputs of the comparison at one sample size

Paper, Section `cllt:jointcentral` and Lemma `cllt:jointmom`. For the retained heights:
* the frequencies of single modes and of lists of `t` modes, in terms of `K` and `w`
  (eq. `cllt:jointheight`: `e^{-L+w/2} ≤ |λ| ≤ e^{-w/2}` for single modes);
* the arithmetic single-mode means through Lemma `cllt:jointminor`, including the completed
  values at the boundedly many negative inputs ("Negative inputs cost `O_q(1/B(X))`");
* measurability and the split of the model means.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-! ### Heights of retained digits -/

theorem mixed_zeckRetained_mem {η L : ℝ} {h : ℕ} (hh : h ∈ zeckRetained η L) :
    h ≤ ⌊L / Real.log mixedPhi⌋₊ ∧ mixedW η L ≤ (h : ℝ) * Real.log mixedPhi ∧
      (h : ℝ) * Real.log mixedPhi ≤ L - mixedW η L := by
  unfold zeckRetained at hh
  rw [Finset.mem_filter, Finset.mem_range] at hh
  exact ⟨by omega, hh.2.1, hh.2.2⟩

theorem mixed_ordRetained_mem {q : ℕ} {η L : ℝ} {j : ℕ} (hj : j ∈ ordRetained q η L) :
    j ≤ ⌊L / Real.log (q : ℝ)⌋₊ ∧ mixedW η L ≤ (j : ℝ) * Real.log (q : ℝ) ∧
      (j : ℝ) * Real.log (q : ℝ) ≤ L - mixedW η L := by
  unfold ordRetained at hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  exact ⟨by omega, hj.2.1, hj.2.2⟩

theorem mixed_phi_inv_pow_le {η L : ℝ} {h : ℕ} (hh : h ∈ zeckRetained η L) :
    φ⁻¹ ^ h ≤ Real.exp (-mixedW η L) := by
  obtain ⟨-, h1, -⟩ := mixed_zeckRetained_mem hh
  rw [← mixedPhi_eq_goldenRatio, inv_pow, ← Real.exp_log (pow_pos (by
    rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_pos) h), ← Real.exp_neg,
    Real.exp_le_exp, Real.log_pow]
  linarith

theorem mixed_phi_inv_pow_ge {η L : ℝ} {h : ℕ} (hh : h ∈ zeckRetained η L) :
    Real.exp (-(L - mixedW η L)) ≤ φ⁻¹ ^ h := by
  obtain ⟨-, -, h2⟩ := mixed_zeckRetained_mem hh
  rw [← mixedPhi_eq_goldenRatio, inv_pow, ← Real.exp_log (pow_pos (by
    rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_pos) h), ← Real.exp_neg,
    Real.exp_le_exp, Real.log_pow]
  linarith

theorem mixed_q_inv_pow_le {q : ℕ} (hq : 2 ≤ q) {η L : ℝ} {j : ℕ} (hj : j ∈ ordRetained q η L) :
    ((q : ℝ) ^ j)⁻¹ ≤ Real.exp (-mixedW η L) := by
  obtain ⟨-, h1, -⟩ := mixed_ordRetained_mem hj
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [← Real.exp_log (pow_pos hq0 j), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
  linarith

theorem mixed_q_inv_pow_ge {q : ℕ} (hq : 2 ≤ q) {η L : ℝ} {j : ℕ} (hj : j ∈ ordRetained q η L) :
    Real.exp (-(L - mixedW η L)) ≤ ((q : ℝ) ^ j)⁻¹ := by
  obtain ⟨-, -, h2⟩ := mixed_ordRetained_mem hj
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [← Real.exp_log (pow_pos hq0 j), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
  linarith

/-! ### Frequencies of the indices -/

theorem mixedIdxSet_mem {Zh Oj : Finset ℕ} {K : ℕ} {x : MixedIdx} (hx : x ∈ mixedIdxSet Zh Oj K) :
    (∃ h k, x = .inl (h, k) ∧ h ∈ Zh ∧ k ≠ 0 ∧ ∀ i, |k i| ≤ (K : ℤ)) ∨
      (∃ j c, x = .inr (j, c) ∧ j ∈ Oj ∧ c ≠ 0 ∧ |c| ≤ (K : ℤ)) := by
  unfold mixedIdxSet at hx
  rcases x with ⟨h, k⟩ | ⟨j, c⟩
  · left
    simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_erase] at hx
    refine ⟨h, k, rfl, hx.1, hx.2.1, fun i => ?_⟩
    have := hx.2.2
    simp only [torusBox, Fintype.mem_piFinset, Finset.mem_Icc] at this
    exact abs_le.2 (this i)
  · right
    simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_erase,
      Finset.mem_Icc] at hx
    exact ⟨j, c, rfl, hx.1, hx.2.1, abs_le.2 hx.2.2⟩

/-- The size conditions on the frequencies of one index. -/
theorem mixedIdx_freq_bounds (q : ℕ) (hq : 2 ≤ q) (η L : ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hZh : ∀ h ∈ zeckRetained η L, 3 ≤ h) {x : MixedIdx}
    (hx : x ∈ mixedIdxSet (zeckRetained η L) (ordRetained q η L) K) :
    |MixedMode.freq q (mixedIdxMode x) - mixedIdxTheta q x| ≤
        3 * K * Real.exp (-mixedW η L) ∧
      |mixedIdxTheta q x| ≤ K * Real.exp (-mixedW η L) ∧
      Real.exp (-(L - mixedW η L)) / (2 * K) ≤ |MixedMode.freq q (mixedIdxMode x)| ∧
      |MixedMode.freq q (mixedIdxMode x)| ≤ 3 * K * Real.exp (-mixedW η L) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have he := Real.exp_pos (-mixedW η L)
  rcases mixedIdxSet_mem hx with ⟨h, k, rfl, hh, hk, hkK⟩ | ⟨j, c, rfl, hj, hc, hcK⟩
  · simp only [mixedIdxMode, mixedIdxTheta, sub_zero, abs_zero]
    have hup := mixed_zeck_freq_upper q h (hZh h hh) k hkK
    have hlo := mixed_zeck_freq_lower q h (hZh h hh) k hk hkK
    have h1 := mixed_phi_inv_pow_le hh
    have h2 := mixed_phi_inv_pow_ge hh
    have hup' : |MixedMode.freq q (zeckMode h k)| ≤ 3 * K * Real.exp (-mixedW η L) :=
      hup.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    refine ⟨hup', by positivity, ?_, hup'⟩
    exact le_trans (div_le_div_of_nonneg_right h2 (by positivity)) hlo
  · simp only [mixedIdxMode, mixedIdxTheta, MixedMode.freq, sub_self, abs_zero]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h1 := mixed_q_inv_pow_le hq hj
    have h2 := mixed_q_inv_pow_ge hq hj
    have hcK' : |(c : ℝ)| ≤ K := by exact_mod_cast hcK
    have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    have habs : |(c : ℝ) / (q : ℝ) ^ j| = |(c : ℝ)| * ((q : ℝ) ^ j)⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ j), div_eq_mul_inv]
    have hup : |(c : ℝ) / (q : ℝ) ^ j| ≤ K * Real.exp (-mixedW η L) := by
      rw [habs]; exact mul_le_mul hcK' h1 (by positivity) (by positivity)
    refine ⟨by positivity, hup, ?_, hup.trans (by nlinarith)⟩
    rw [habs]
    calc Real.exp (-(L - mixedW η L)) / (2 * K) ≤ Real.exp (-(L - mixedW η L)) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.exp_pos (-(L - mixedW η L))]
      _ ≤ 1 * ((q : ℝ) ^ j)⁻¹ := by rw [one_mul]; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 (by positivity)

/-! ### Arithmetic single-mode means -/

open Classical in
/-- The arithmetic means of `e(α v_n)` with the completed values `v_n = P(n)⁺`, through Lemma
`cllt:jointminor` and the boundedly many negative inputs. -/
theorem mixed_arith_mean_le (P : Polynomial ℚ) (q : ℕ) (b : Bool) (X : ℝ) (N₀ : ℕ)
    (hN₀ : ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n) (b' : ℤ) (α E : ℝ)
    (h1 : ‖sampleMean b X (fun n => if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
      eR (α * (intEval P n : ℝ)) else 0)‖ ≤ E)
    (h2 : ‖sampleMean b X (fun n => eR (α * (intEval P n : ℝ)))‖ ≤ E) :
    ‖∫ n, ((if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then 1 else 0 : ℝ) : ℂ) *
        eR (((intEval P n).toNat : ℝ) * α) ∂(mixedSampleMeasure b X)‖ ≤
        E + 2 * N₀ / sampleSize b X ∧
      ‖∫ n, eR (((intEval P n).toNat : ℝ) * α) ∂(mixedSampleMeasure b X)‖ ≤
        E + 2 * N₀ / sampleSize b X := by
  have hagree : ∀ n, N₀ ≤ n → (((intEval P n).toNat : ℕ) : ℝ) = (intEval P n : ℝ) := by
    intro n hn
    have := Int.toNat_of_nonneg (hN₀ n hn)
    exact_mod_cast this
  constructor
  · rw [mixed_integral_sampleMeasure_complex]
    have hd := mixed_sampleMean_sub_le b X N₀
      (fun n => ((if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then 1 else 0 : ℝ) : ℂ) *
        eR (((intEval P n).toNat : ℝ) * α))
      (fun n => if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
        eR (α * (intEval P n : ℝ)) else 0)
      (fun n => by split_ifs <;> simp [ost_eR_norm])
      (fun n => by split_ifs <;> simp [ost_eR_norm])
      (fun n hn => by
        beta_reduce
        rw [hagree n hn, mul_comm (intEval P n : ℝ) α]
        split_ifs <;> simp)
    calc _ ≤ ‖sampleMean b X (fun n => if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
            eR (α * (intEval P n : ℝ)) else 0)‖ + 2 * N₀ / sampleSize b X := by
          have := norm_sub_norm_le
            (sampleMean b X (fun n => ((if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then 1 else 0 :
              ℝ) : ℂ) * eR (((intEval P n).toNat : ℝ) * α)))
            (sampleMean b X (fun n => if intEval P n ≡ b' [ZMOD ((q : ℤ) - 1)] then
              eR (α * (intEval P n : ℝ)) else 0))
          linarith
      _ ≤ _ := by linarith
  · rw [mixed_integral_sampleMeasure_complex]
    have hd := mixed_sampleMean_sub_le b X N₀
      (fun n => eR (((intEval P n).toNat : ℝ) * α)) (fun n => eR (α * (intEval P n : ℝ)))
      (fun n => (ost_eR_norm _).le) (fun n => (ost_eR_norm _).le)
      (fun n hn => by beta_reduce; rw [hagree n hn, mul_comm])
    have := norm_sub_norm_le (sampleMean b X (fun n => eR (((intEval P n).toNat : ℝ) * α)))
      (sampleMean b X (fun n => eR (α * (intEval P n : ℝ))))
    linarith

/-! ### The model: measurability and the split of means -/

theorem mixedE0R_split (q J : ℕ) (hq : 1 ≤ q) (α : ℝ → ℝ) (β : ℕ → ℝ)
    (hα : IntegrableOn α (Set.Ico (0 : ℝ) 1)) :
    ∫ s in Set.Ico (0 : ℝ) 1, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), (α s + β V) =
      (∫ s in Set.Ico (0 : ℝ) 1, α s) + ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), β V := by
  have hqJ : ((q : ℝ) ^ J) ≠ 0 := by positivity
  have e : ∀ s, ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), (α s + β V) =
      α s + ((q : ℝ) ^ J)⁻¹ * ∑ V ∈ range (q ^ J), β V := by
    intro s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hqJ, one_mul]
  simp_rw [e]
  rw [integral_add hα (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)),
    setIntegral_const, Measure.real, Real.volume_Ico]
  simp

end GelfondSarnak.LocalLaws
