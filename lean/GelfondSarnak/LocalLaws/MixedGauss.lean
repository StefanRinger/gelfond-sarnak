import GelfondSarnak.LocalLaws.MixedDigits

/-!
# Mixed laws: the central Gaussian approximation (eq. `cllt:jointgauss`)

Paper, Section `cllt:mixed-inversion`: "Truncate to the retained digits. The omitted digits
change the phase by `O(u_* w)`; replacing the full means `μ_zL_z, μ_qL_q` by the retained means
changes it by the same amount. [...] Lemma `a:central-comparison` gives an error `O(u_*L^{-6})`
[...] The model characteristic function [...] equals the centered Gaussian factor [...] up to
`O(u_* w)` [...] in fact with central error `O(u_* w + L^{-5})`."

`mixedCentralGauss_of_comparison` derives `MixedCentralGaussStatement` from the moment
comparison `MixedCentralComparisonStatement` and the model bounds `MixedModelStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets Filter
open scoped BigOperators

/-! ## Auxiliary bounds -/

/-- `|e(x) − 1| ≤ 4π|x|`. -/
theorem mixed_norm_eR_sub_one (x : ℝ) : ‖eR x - 1‖ ≤ 4 * Real.pi * |x| := by
  have hpi := Real.pi_pos
  by_cases h : 2 * Real.pi * |x| ≤ 1
  · have hz : ‖(2 * Real.pi * Complex.I * x : ℂ)‖ = 2 * Real.pi * |x| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
      ring
    have := Complex.norm_exp_sub_one_le (x := (2 * Real.pi * Complex.I * x : ℂ)) (by rw [hz]; exact h)
    rw [hz] at this
    unfold eR
    linarith
  · push_neg at h
    calc ‖eR x - 1‖ ≤ ‖eR x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mixed_norm_eR, norm_one]; norm_num
      _ ≤ 4 * Real.pi * |x| := by linarith

/-- A sample mean of a function bounded by `M` on the sample is at most `M`. -/
theorem mixed_norm_sampleMean_le (b : Bool) {X : ℝ} (hX : 2 ≤ X) (f : ℕ → ℂ) (M : ℝ)
    (hf : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖f n‖ ≤ M) : ‖sampleMean b X f‖ ≤ M := by
  have hB := mixed_sampleSize_pos b hX
  unfold sampleMean
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  rw [inv_mul_le_iff₀ hB]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖((sampleWeight b).value n : ℂ) * f n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (sampleWeight b).value n * M := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mixed_sampleWeight_nonneg b n)]
        exact mul_le_mul_of_nonneg_left (hf n hn) (mixed_sampleWeight_nonneg b n)
    _ = sampleSize b X * M := by rw [← Finset.sum_mul, mixed_sum_sampleWeight]

theorem mixed_sampleProb_nonneg (b : Bool) (X : ℝ) (E : ℕ → Prop) : 0 ≤ sampleProb b X E := by
  classical
  unfold sampleProb sampleMeanR
  apply mul_nonneg (inv_nonneg.mpr (mixed_sampleSize_nonneg b X))
  exact Finset.sum_nonneg fun n _ => mul_nonneg (mixed_sampleWeight_nonneg b n)
    (by by_cases h : E n <;> simp [h])

theorem mixed_sampleProb_le_one (b : Bool) {X : ℝ} (hX : 2 ≤ X) (E : ℕ → Prop) :
    sampleProb b X E ≤ 1 := by
  classical
  have hB := mixed_sampleSize_pos b hX
  unfold sampleProb sampleMeanR
  rw [inv_mul_le_iff₀ hB, mul_one, ← mixed_sum_sampleWeight b X]
  refine Finset.sum_le_sum fun n _ => ?_
  have h := mixed_sampleWeight_nonneg b n
  by_cases hE : E n <;> simp [hE, h]

/-- An integer-valued polynomial is `O(n^s)` at the positive integers. -/
theorem mixed_poly_bound (P : Polynomial ℚ) (hP : IntValuedPos P) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n : ℕ, 1 ≤ n →
      |((intEval P n : ℤ) : ℝ)| ≤ C₀ * (n : ℝ) ^ P.natDegree := by
  refine ⟨1 + ∑ i ∈ Finset.range (P.natDegree + 1), |(mixedRealPoly P).coeff i|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _), fun n hn => ?_⟩
  rw [mixed_intEval_cast_real hP hn, Polynomial.eval_eq_sum_range, mixedRealPoly_natDegree]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.range (P.natDegree + 1),
      |(mixedRealPoly P).coeff i * (n : ℝ) ^ i| ≤
        |(mixedRealPoly P).coeff i| * (n : ℝ) ^ P.natDegree := by
    intro i hi
    rw [abs_mul, abs_pow, Nat.abs_cast]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ (n : ℝ) ^ P.natDegree := by positivity
  nlinarith

/-! ## Truncation of the phase -/

theorem mixedW_ge_one {η L : ℝ} (hη : 0 < η) (hL : 1 ≤ L) : 1 ≤ mixedW η L := by
  rw [mixedW]; exact Real.one_le_rpow hL (by linarith)

theorem mixedW_le {η L : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) (hL : 1 ≤ L) : mixedW η L ≤ L := by
  rw [mixedW]
  calc L ^ (η / 3) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = L := Real.rpow_one L

/-- The truncation of the Zeckendorf sum to the retained digits. -/
theorem mixed_zeck_truncation {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) (L κ : ℝ) (y : ℕ)
    (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hy : Real.log (max (y : ℝ) 1) ≤ L + κ) :
    |(zeckSum y : ℝ) - mixedMuZ * (L / Real.log mixedPhi) -
        ∑ h ∈ zeckRetained η L, ((zeckDigit y (h - 1) : ℝ) - mixedMuZ)| ≤
      1 * (2 * mixedW η L / Real.log mixedPhi + κ / Real.log mixedPhi + 4) +
        mixedMuZ * (2 * mixedW η L / Real.log mixedPhi + 1) := by
  have hc := mixed_log_phi_pos
  have hw1 := mixedW_ge_one hη hL
  have hwL := mixedW_le hη hη4 hL
  set c := Real.log mixedPhi
  set Ly := Real.log (max (y : ℝ) 1) with hLy
  have hLy0 : 0 ≤ Ly := Real.log_nonneg (le_max_right _ _)
  set N := ⌊Ly / c⌋₊ + 3 with hNdef
  have hidx : ∀ i ∈ Nat.zeckendorf y, i < N := by
    intro i hi
    have h1 := mixed_phi_pow_le_of_mem hi
    have h2 : mixedPhi ^ (i - 2) ≤ max (y : ℝ) 1 := h1.trans (le_max_left _ _)
    have h3 : ((i - 2 : ℕ) : ℝ) * c ≤ Ly := by
      rw [hLy, ← Real.log_pow]
      exact Real.log_le_log (pow_pos mixedPhi_pos _) h2
    have h4 : ((i - 2 : ℕ) : ℝ) ≤ Ly / c := by rw [le_div_iff₀ hc]; exact h3
    have h5 : i - 2 ≤ ⌊Ly / c⌋₊ := Nat.le_floor h4
    omega
  have hsum := mixed_zeckSum_eq_sum hidx
  have hzero : ∀ i, N ≤ i → zeckDigit y i = 0 := fun i hi =>
    mixed_zeckDigit_eq_zero fun j hj => lt_of_lt_of_le (hidx j hj) hi
  have hNb : (N : ℝ) ≤ (L + κ) / c + 3 := by
    rw [hNdef]; push_cast
    have : (⌊Ly / c⌋₊ : ℝ) ≤ Ly / c := Nat.floor_le (div_nonneg hLy0 hc.le)
    have : Ly / c ≤ (L + κ) / c := div_le_div_of_nonneg_right hy hc.le
    linarith
  have h := mixed_truncation_real (zeckDigit y) 1 N c (mixedW η L) L κ mixedMuZ hc hw1
    (by linarith) hκ (by unfold mixedMuZ; positivity) (mixed_zeckDigit_le_one y) hzero hNb
  rw [mixed_zeckRetained_eq η L (by linarith) hwL, hsum]
  push_cast at h ⊢
  exact h

/-- The truncation of the base-`q` digit sum to the retained digits. -/
theorem mixed_ord_truncation {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4)
    (L κ : ℝ) (y : ℕ) (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hy : Real.log (max (y : ℝ) 1) ≤ L + κ) :
    |(digitSum q y : ℝ) - mixedMuQ q * (L / Real.log (q : ℝ)) -
        ∑ j ∈ ordRetained q η L, ((ordDigit q y (j - 1) : ℝ) - mixedMuQ q)| ≤
      ((q - 1 : ℕ) : ℝ) * (2 * mixedW η L / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) +
        mixedMuQ q * (2 * mixedW η L / Real.log (q : ℝ) + 1) := by
  have hc := mixed_log_q_pos hq
  have hw1 := mixedW_ge_one hη hL
  have hwL := mixedW_le hη hη4 hL
  set c := Real.log (q : ℝ)
  set Ly := Real.log (max (y : ℝ) 1) with hLy
  have hLy0 : 0 ≤ Ly := Real.log_nonneg (le_max_right _ _)
  set N := Nat.log q y + 1 with hNdef
  have hyN : y < q ^ N := Nat.lt_pow_succ_log_self (by omega) y
  have hsum := mixed_digitSum_eq_sum hq N y hyN
  have hzero : ∀ i, N ≤ i → ordDigit q y i = 0 := fun i hi =>
    mixed_ordDigit_eq_zero (lt_of_lt_of_le hyN (Nat.pow_le_pow_right (by omega) hi))
  have hlog : (Nat.log q y : ℝ) ≤ Ly / c := by
    rcases Nat.eq_zero_or_pos y with h0 | hpos
    · subst h0; simp only [Nat.log_zero_right, Nat.cast_zero]
      exact div_nonneg hLy0 hc.le
    · rw [le_div_iff₀ hc, hLy]
      have hpow : (q : ℝ) ^ Nat.log q y ≤ max (y : ℝ) 1 :=
        (by exact_mod_cast Nat.pow_log_le_self q hpos.ne' : (q : ℝ) ^ Nat.log q y ≤ y).trans
          (le_max_left _ _)
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by positivity) _) hpow
  have hNb : (N : ℝ) ≤ (L + κ) / c + 3 := by
    rw [hNdef]; push_cast
    have : Ly / c ≤ (L + κ) / c := div_le_div_of_nonneg_right hy hc.le
    linarith
  have hμq : 0 ≤ mixedMuQ q := by
    unfold mixedMuQ
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h := mixed_truncation_real (ordDigit q y) (q - 1) N c (mixedW η L) L κ (mixedMuQ q) hc
    hw1 (by linarith) hκ hμq (mixed_ordDigit_le hq y) hzero hNb
  rw [mixed_ordRetained_eq hq η L (by linarith) hwL, hsum]
  push_cast at h ⊢
  exact h

/-- The truncation constant. -/
def mixedTruncConst (q : ℕ) (κ : ℝ) : ℝ :=
  (2 / Real.log mixedPhi + κ / Real.log mixedPhi + 4 + mixedMuZ * (2 / Real.log mixedPhi + 1)) +
    (((q - 1 : ℕ) : ℝ) * (2 / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) +
      mixedMuQ q * (2 / Real.log (q : ℝ) + 1))

/-- Truncation of the phase: `θ z(y) + α s_q(y) = θ μ_z L_z + α μ_q L_q + Z(y) + Δ` with
`|Δ| ≤ K max(|θ|, |α|) w`. -/
theorem mixed_phase_truncation {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4)
    (L κ : ℝ) (y : ℕ) (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hy : Real.log (max (y : ℝ) 1) ≤ L + κ)
    (θ α : ℝ) :
    |θ * (zeckSum y : ℝ) + α * (digitSum q y : ℝ) -
        (θ * mixedMuZ * (L / Real.log mixedPhi) + α * mixedMuQ q * (L / Real.log (q : ℝ))) -
        mixedZ q η L θ α (zeckDigit y) (ordDigit q y)| ≤
      mixedTruncConst q κ * max |θ| |α| * mixedW η L := by
  have hz := mixed_zeck_truncation hη hη4 L κ y hL hκ hy
  have ho := mixed_ord_truncation hq hη hη4 L κ y hL hκ hy
  have hw1 := mixedW_ge_one hη hL
  have hcφ := mixed_log_phi_pos
  have hcq := mixed_log_q_pos hq
  set w := mixedW η L
  set Az := (zeckSum y : ℝ) - mixedMuZ * (L / Real.log mixedPhi) -
        ∑ h ∈ zeckRetained η L, ((zeckDigit y (h - 1) : ℝ) - mixedMuZ)
  set Aq := (digitSum q y : ℝ) - mixedMuQ q * (L / Real.log (q : ℝ)) -
        ∑ j ∈ ordRetained q η L, ((ordDigit q y (j - 1) : ℝ) - mixedMuQ q)
  have heq : θ * (zeckSum y : ℝ) + α * (digitSum q y : ℝ) -
      (θ * mixedMuZ * (L / Real.log mixedPhi) + α * mixedMuQ q * (L / Real.log (q : ℝ))) -
      mixedZ q η L θ α (zeckDigit y) (ordDigit q y) = θ * Az + α * Aq := by
    simp only [Az, Aq, mixedZ]; ring
  rw [heq]
  have hμz : 0 ≤ mixedMuZ := by unfold mixedMuZ; positivity
  have hμq : 0 ≤ mixedMuQ q := by
    unfold mixedMuQ
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq1 : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBz : 1 * (2 * w / Real.log mixedPhi + κ / Real.log mixedPhi + 4) +
      mixedMuZ * (2 * w / Real.log mixedPhi + 1) ≤
      (2 / Real.log mixedPhi + κ / Real.log mixedPhi + 4 +
        mixedMuZ * (2 / Real.log mixedPhi + 1)) * w := by
    have h1 : κ / Real.log mixedPhi ≤ κ / Real.log mixedPhi * w :=
      le_mul_of_one_le_right (by positivity) hw1
    have h2 : 2 * w / Real.log mixedPhi = 2 / Real.log mixedPhi * w := by ring
    nlinarith
  have hBq : ((q - 1 : ℕ) : ℝ) * (2 * w / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) +
      mixedMuQ q * (2 * w / Real.log (q : ℝ) + 1) ≤
      (((q - 1 : ℕ) : ℝ) * (2 / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) +
        mixedMuQ q * (2 / Real.log (q : ℝ) + 1)) * w := by
    have h1 : κ / Real.log (q : ℝ) ≤ κ / Real.log (q : ℝ) * w :=
      le_mul_of_one_le_right (by positivity) hw1
    have h2 : 2 * w / Real.log (q : ℝ) = 2 / Real.log (q : ℝ) * w := by ring
    have h3 : 2 / Real.log (q : ℝ) * w + κ / Real.log (q : ℝ) + 4 ≤
        (2 / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) * w := by nlinarith
    have h4 : 2 / Real.log (q : ℝ) * w + 1 ≤ (2 / Real.log (q : ℝ) + 1) * w := by nlinarith
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 hq1, mul_le_mul_of_nonneg_left h4 hμq]
  have hu1 : |θ| ≤ max |θ| |α| := le_max_left _ _
  have hu2 : |α| ≤ max |θ| |α| := le_max_right _ _
  have hu0 : 0 ≤ max |θ| |α| := le_trans (abs_nonneg _) hu1
  have hz' : |Az| ≤ (2 / Real.log mixedPhi + κ / Real.log mixedPhi + 4 +
        mixedMuZ * (2 / Real.log mixedPhi + 1)) * w := hz.trans hBz
  have ho' : |Aq| ≤ (((q - 1 : ℕ) : ℝ) * (2 / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) +
        mixedMuQ q * (2 / Real.log (q : ℝ) + 1)) * w := ho.trans hBq
  calc |θ * Az + α * Aq| ≤ |θ| * |Az| + |α| * |Aq| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ max |θ| |α| * |Az| + max |θ| |α| * |Aq| := by gcongr
    _ ≤ max |θ| |α| * ((2 / Real.log mixedPhi + κ / Real.log mixedPhi + 4 +
          mixedMuZ * (2 / Real.log mixedPhi + 1)) * w) +
        max |θ| |α| * ((((q - 1 : ℕ) : ℝ) * (2 / Real.log (q : ℝ) + κ / Real.log (q : ℝ) + 4) +
          mixedMuQ q * (2 / Real.log (q : ℝ) + 1)) * w) := by gcongr
    _ = mixedTruncConst q κ * max |θ| |α| * w := by unfold mixedTruncConst; ring

theorem mixed_sampleMean_sub_mul (b : Bool) (X : ℝ) (f g : ℕ → ℂ) (c : ℂ) :
    sampleMean b X f - c * sampleMean b X g = sampleMean b X (fun n => f n - c * g n) := by
  unfold sampleMean
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Paper: eq. `cllt:jointgauss`, strengthened form, from the moment comparison and the model
bounds of Section `cllt:mixed-inversion`. -/
theorem mixedCentralGauss_of_comparison (hC : MixedCentralComparisonStatement)
    (hM : MixedModelStatement) : MixedCentralGaussStatement := by
  intro P hP hdeg hlead q hq primeStarts η hη hη4 Cstar hCstar
  obtain ⟨Cc, Xc, hCc⟩ := hC P hP hdeg hlead q hq primeStarts η hη hη4 Cstar hCstar
  obtain ⟨Cm, Lm, hCm⟩ := hM q hq η hη hη4 Cstar hCstar
  obtain ⟨C₀, hC₀, hpoly⟩ := mixed_poly_bound P hP
  set s := P.natDegree with hs
  set κ := Real.log C₀ with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg hC₀
  set K := mixedTruncConst q κ with hK
  have hLt := mixed_tendsto_L (s := s) hdeg
  have hev : ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ Xc ≤ X ∧ 1 ≤ mixedL s X ∧ Lm ≤ mixedL s X := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Xc,
      hLt.eventually (eventually_ge_atTop 1), hLt.eventually (eventually_ge_atTop Lm)]
      with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  refine ⟨4 * Real.pi * |K| + |Cc| + |Cm|, X₁, fun X hX b θ α hθ hα => ?_⟩
  obtain ⟨hX2, hXc, hL1, hLm⟩ := hX₁ X hX
  set L := mixedL s X with hL
  have hw1 := mixedW_ge_one hη hL1
  set w := mixedW η L
  set u := max |θ| |α| with hu
  have hu0 : 0 ≤ u := le_trans (abs_nonneg _) (le_max_left _ _)
  have hL6 : L ^ (-(6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hL60 : 0 ≤ L ^ (-(6 : ℝ)) := by positivity
  have hL50 : 0 ≤ L ^ (-(5 : ℝ)) := by positivity
  set m := θ * mixedMuZ * mixedLz s X + α * mixedMuQ q * mixedLq q s X with hm
  set Z : ℕ → ℝ := fun n => mixedZ q η L θ α (zeckDigit (intEval P n).toNat)
    (ordDigit q (intEval P n).toNat) with hZ
  -- the truncation on the sample
  have htrunc : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      |θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ) - m - Z n| ≤ K * u * w := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      (Nat.floor_le (by linarith))
    set y := (intEval P n).toNat
    have hy : (y : ℝ) ≤ C₀ * X ^ s := by
      have h1 : (y : ℝ) ≤ |((intEval P n : ℤ) : ℝ)| := by
        rcases le_or_gt 0 (intEval P n) with h | h
        · have : ((y : ℕ) : ℤ) = intEval P n := Int.toNat_of_nonneg h
          rw [show (y : ℝ) = ((intEval P n : ℤ) : ℝ) by exact_mod_cast this]
          exact le_abs_self _
        · have : y = 0 := Int.toNat_eq_zero.mpr h.le
          rw [this, Nat.cast_zero]; exact abs_nonneg _
      refine h1.trans ((hpoly n hn1).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) hnX s
    have hXs : 1 ≤ C₀ * X ^ s := by
      have : 1 ≤ X ^ s := one_le_pow₀ (by linarith)
      nlinarith
    have hylog : Real.log (max (y : ℝ) 1) ≤ L + κ := by
      have hmax : max (y : ℝ) 1 ≤ C₀ * X ^ s := max_le hy hXs
      calc Real.log (max (y : ℝ) 1) ≤ Real.log (C₀ * X ^ s) :=
            Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hmax
        _ = κ + L := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, hκ, hL, mixedL]
        _ = L + κ := by ring
    have h := mixed_phase_truncation hq hη hη4 L κ y hL1 hκ0 hylog θ α
    have hzz : (zeckZ (intEval P n) : ℝ) = (zeckSum y : ℝ) := rfl
    have hoo : (ordZ q (intEval P n) : ℝ) = (digitSum q y : ℝ) := rfl
    rw [hzz, hoo]
    exact h
  -- the three comparisons
  have hcomp := hCc X hXc b θ α hθ hα
  have hmod := (hCm L hLm).2 θ α hθ hα
  set S₂ := sampleMean primeStarts X (fun n =>
    if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then eR (Z n) else 0) with hS₂
  set E₀ := mixedModelMeanC q (zeckModelLength L) (ordModelLength q L)
    (fun δ d => eR (mixedZ q η L θ α δ d)) with hE₀
  set G : ℂ := (Real.exp (-(2 * Real.pi ^ 2 * (mixedVarZ * (L / Real.log mixedPhi) * θ ^ 2 +
    mixedVarQ q * (L / Real.log (q : ℝ)) * α ^ 2))) : ℂ) with hG
  set R := mixedResidueMass P q primeStarts X b with hR
  have hR0 : 0 ≤ R := mixed_sampleProb_nonneg _ _ _
  have hR1 : R ≤ 1 := mixed_sampleProb_le_one _ hX2 _
  have hfirst : ‖sampleMean primeStarts X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) else 0) -
        eR m * S₂‖ ≤ 4 * Real.pi * |K| * u * w := by
    rw [hS₂, mixed_sampleMean_sub_mul]
    apply mixed_norm_sampleMean_le primeStarts hX2
    intro n hn
    split_ifs
    · have hsplit : eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) -
          eR m * eR (Z n) = eR m * eR (Z n) *
            (eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ) - m - Z n) - 1) := by
        rw [mul_sub, mul_one, ← mixed_eR_add, ← mixed_eR_add]
        congr 2; ring
      rw [hsplit, norm_mul, norm_mul, mixed_norm_eR, mixed_norm_eR, one_mul, one_mul]
      refine (mixed_norm_eR_sub_one _).trans ?_
      have := htrunc n hn
      have hK' : K * u * w ≤ |K| * u * w := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hu0
      calc 4 * Real.pi * |θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ) - m - Z n|
          ≤ 4 * Real.pi * (|K| * u * w) := by
            apply mul_le_mul_of_nonneg_left (this.trans hK') (by positivity)
        _ = 4 * Real.pi * |K| * u * w := by ring
    · simp only [mul_zero, sub_zero, norm_zero]
      positivity
  have hsecond : ‖eR m * (S₂ - (R : ℂ) * E₀)‖ ≤ |Cc| * u * w := by
    rw [norm_mul, mixed_norm_eR, one_mul]
    refine hcomp.trans ?_
    calc Cc * u * L ^ (-(6 : ℝ)) ≤ |Cc| * u * L ^ (-(6 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hL60
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hu0
      _ ≤ |Cc| * u * w := by
          apply mul_le_mul_of_nonneg_left (hL6.trans hw1) (by positivity)
  have hthird : ‖eR m * (R : ℂ) * (E₀ - G)‖ ≤ |Cm| * u * w := by
    rw [norm_mul, norm_mul, mixed_norm_eR, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hR0]
    calc R * ‖E₀ - G‖ ≤ 1 * (Cm * u * w) := mul_le_mul hR1 hmod (norm_nonneg _) zero_le_one
      _ ≤ |Cm| * u * w := by
          rw [one_mul]
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hu0
  have htotal : sampleMean primeStarts X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) else 0) -
        (R : ℂ) * eR m * G =
      (sampleMean primeStarts X (fun n =>
        if intEval P n ≡ b [ZMOD ((q : ℤ) - 1)] then
          eR (θ * (zeckZ (intEval P n) : ℝ) + α * (ordZ q (intEval P n) : ℝ)) else 0) -
        eR m * S₂) + eR m * (S₂ - (R : ℂ) * E₀) + eR m * (R : ℂ) * (E₀ - G) := by ring
  change ‖sampleMean primeStarts X _ - (R : ℂ) * eR m * G‖ ≤ _
  rw [htotal]
  calc _ ≤ _ := norm_add₃_le
    _ ≤ 4 * Real.pi * |K| * u * w + |Cc| * u * w + |Cm| * u * w := by gcongr
    _ ≤ (4 * Real.pi * |K| + |Cc| + |Cm|) * (u * w + L ^ (-(5 : ℝ))) := by
        have : 0 ≤ (4 * Real.pi * |K| + |Cc| + |Cm|) * L ^ (-(5 : ℝ)) := by positivity
        nlinarith

end GelfondSarnak.LocalLaws
