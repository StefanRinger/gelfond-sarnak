import GelfondSarnak.LocalLaws.MixedSmoothC
import GelfondSarnak.LocalLaws.ToolsReadoutMain

/-!
# Mixed laws: readout points, modes and phases of one retained digit

Paper, Section `cllt:jointcentral`: "Evaluate the arithmetic digits at `p_h(P(n))` or
`P(n)/q^j mod 1`. The model uses `L_h(x)` of Lemma `cllt:fibonacci-cells` for Haar `x`, and
`V/q^j mod 1` for an independent uniform integer `V`." and Paragraph "Combined modes":
"`u = ∑ (-1)^{h+1}(aF_h - bF_{h+1}) ∈ ℤ`, `S_z ≡ uφ mod 1`".

For a retained Zeckendorf height `h ≥ 3` (digit `δ_{h-1} = d_{h-2}` at `α = 1/φ`) and a
frequency `k ∈ ℤ²` this file proves:
* the readout identities at the arithmetic point `v b_{h-1}` and the model point `s l_{h-1}`;
* `mixed_zeck_phase`: `e(k · v b_{h-1}) = e(v λ)` for the mode `λ = φ^{-h}(a + b/φ)` with
  `a = (-1)^h(k₀ - k₁)`, `b = (-1)^h k₀`; and `e(k · s l_{h-1}) = e(s u)` with
  `u = k₀F_{h-1} + k₁F_h ∈ ℤ`;
* `mixed_zeck_freq_mod`: `λ ≡ u/φ (mod 1)`;
* `mixed_zeckU_ne_zero`: `u ≠ 0` for `0 < ‖k‖_∞ < F_h` (coprimality);
* `mixed_zeck_freq_lower`, `mixed_zeck_freq_upper`: `φ^{-h}/(2K) ≤ |λ| ≤ 3Kφ^{-h}` for
  `0 < ‖k‖_∞ ≤ K` (the quadratic norm bound).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-- The digit readout of the Zeckendorf digit `δ_{h-1}` on `𝕋²`. -/
def mixedZeckRd (h : ℕ) : UnitAddTorus (Fin 2) → ℂ := ostDigitRd fibOneA 1 (h - 2)

/-- The arithmetic readout point `v b_{h-1} mod ℤ²`. -/
def mixedZeckPt (h v : ℕ) : UnitAddTorus (Fin 2) := ostProj ((v : ℝ) • bvec fibOneA (h - 1))

/-- The model readout point `s l_{h-1} mod ℤ²`. -/
def mixedZeckPt0 (h : ℕ) (s : ℝ) : UnitAddTorus (Fin 2) := ostProj (s • lvec fibOneA (h - 1))

/-- The ordinary readout point `v/q^j mod 1`. -/
def mixedOrdPt (q j v : ℕ) : UnitAddTorus (Fin 1) := ostProj (fun _ => (v : ℝ) / (q : ℝ) ^ j)

/-- The mode of the frequency `k` at the Zeckendorf height `h`. -/
def zeckMode (h : ℕ) (k : Fin 2 → ℤ) : MixedMode :=
  .zeck h ((-1) ^ h * (k 0 - k 1)) ((-1) ^ h * k 0)

/-- The model frequency `u = k₀F_{h-1} + k₁F_h`. -/
def zeckU (h : ℕ) (k : Fin 2 → ℤ) : ℤ := k 0 * Nat.fib (h - 1) + k 1 * Nat.fib h

theorem mixed_h_sub (h : ℕ) (hh : 3 ≤ h) : ∃ i, 1 ≤ i ∧ h = i + 2 := ⟨h - 2, by omega, by omega⟩

/-! ### Readout identities -/

theorem mixedZeckRd_measurable (h : ℕ) : Measurable (mixedZeckRd h) := ostDigitRd_measurable _

theorem mixedZeckRd_norm_le (h : ℕ) (hh : 3 ≤ h) (x : UnitAddTorus (Fin 2)) :
    ‖mixedZeckRd h x‖ ≤ 1 :=
  ostDigitRd_norm_le fibOneA_bounded (by omega) x

/-- Paper: the arithmetic readout, `f_h(v b_{h-1}) = δ_{h-1}(v)`. -/
theorem mixed_zeck_read (h : ℕ) (hh : 3 ≤ h) (v : ℕ) :
    mixedZeckRd h (mixedZeckPt h v) = (zeckDigit v (h - 1) : ℂ) := by
  obtain ⟨i, hi, rfl⟩ := mixed_h_sub h hh
  unfold mixedZeckRd mixedZeckPt
  rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega,
    ostDigitRd_read fibOneA_bounded hi v, fib_digit, Nat.cast_one, div_one]
  rfl

/-- Paper: the model readout, `f_h(s l_{h-1}) = δ_{h-1}` of the circle point `s`. -/
theorem mixed_zeck_read0 (h : ℕ) (hh : 3 ≤ h) (s : ℝ) :
    mixedZeckRd h (mixedZeckPt0 h s) = (fibCircDigit (h - 1) s : ℂ) := by
  obtain ⟨i, hi, rfl⟩ := mixed_h_sub h hh
  unfold mixedZeckRd mixedZeckPt0
  rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega, ostDigitRd_proj]
  obtain ⟨M, hM, ⟨n, hn⟩, hF⟩ := ostDigitF_eq fibOneA_bounded hi (s • lvec fibOneA (i + 1))
  rw [hF]
  have h1 := ((cost_cell_tiling fibOneA_bounded hi (Nat.lt_succ_self i)).2 s M hM).1 ⟨n, hn⟩
    i le_rfl (Nat.lt_succ_self i)
  rw [fib_circDigit] at h1
  rw [← h1, Nat.cast_one, div_one]

/-- The ordinary readout, `q g(v/q^j) = d_{j-1}(v)`. -/
theorem mixed_ord_read (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : 1 ≤ j) (v : ℕ) :
    (q : ℂ) * mixedOrdRd q (mixedOrdPt q j v) = (ordDigit q v (j - 1) : ℂ) := by
  unfold mixedOrdPt
  rw [mixedOrdRd_read q hq v j hj]
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  field_simp

/-! ### Phases -/

theorem mixed_zeck_freq_eq (q h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) :
    MixedMode.freq q (zeckMode h k) = ∑ m, (k m : ℝ) * bvec fibOneA (h - 1) m := by
  obtain ⟨i, hi, rfl⟩ := mixed_h_sub h hh
  rw [show i + 2 - 1 = i + 1 by omega, mixed_fib_bvec]
  unfold zeckMode MixedMode.freq
  rw [mixedPhi_eq_goldenRatio, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have key : φ⁻¹ + φ⁻¹ ^ 2 = 1 := by
    rw [mixed_phi_inv_eq]; linear_combination Real.goldenRatio_sq
  rw [← inv_pow, div_eq_mul_inv]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sub]
  generalize φ⁻¹ = r at key ⊢
  linear_combination (((-1 : ℝ) ^ i) * (k 0 : ℝ) * r ^ (i + 1)) * key

/-- Paper: `e(k · v b_{h-1}) = e(v λ)`. -/
theorem mixed_zeck_phase (q h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) (v : ℕ) :
    mFourier k (mixedZeckPt h v) = eR ((v : ℝ) * MixedMode.freq q (zeckMode h k)) := by
  unfold mixedZeckPt
  rw [ost_mFourier_proj, mixed_zeck_freq_eq q h hh, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Paper: `e(k · s l_{h-1}) = e(s u)`. -/
theorem mixed_zeck_phase0 (h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) (s : ℝ) :
    mFourier k (mixedZeckPt0 h s) = eR (s * (zeckU h k : ℝ)) := by
  obtain ⟨i, hi, rfl⟩ := mixed_h_sub h hh
  unfold mixedZeckPt0 zeckU
  rw [ost_mFourier_proj, show i + 2 - 1 = i + 1 by omega, mixed_fib_lvec, Fin.sum_univ_two]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

/-- `e(c · v/q^j) = e(v c/q^j)`. -/
theorem mixed_ord_phase (q j v : ℕ) (c : Fin 1 → ℤ) :
    mFourier c (mixedOrdPt q j v) = eR ((v : ℝ) * MixedMode.freq q (.ord j (c 0))) := by
  unfold mixedOrdPt MixedMode.freq
  rw [ost_mFourier_proj, Fin.sum_univ_one]
  congr 1; ring

/-- Paper: `S_z ≡ uφ ≡ u/φ (mod 1)` for one mode. -/
theorem mixed_zeck_freq_mod (q h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) :
    ∃ n : ℤ, MixedMode.freq q (zeckMode h k) = (zeckU h k : ℝ) * φ⁻¹ + n := by
  obtain ⟨i, hi, rfl⟩ := mixed_h_sub h hh
  obtain ⟨n, hn⟩ := cost_torus_lift (a := fibOneA) (i + 1) 1
  refine ⟨∑ m, k m * n m, ?_⟩
  rw [mixed_zeck_freq_eq q _ hh, show i + 2 - 1 = i + 1 by omega]
  have hb : ∀ m, bvec fibOneA (i + 1) m = φ⁻¹ * lvec fibOneA (i + 1) m + n m := by
    intro m
    have := congrFun hn m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_one, one_mul, mul_one,
      fib_alpha] at this
    linarith
  unfold zeckU
  rw [mixed_fib_lvec] at hb
  rw [Fin.sum_univ_two, hb 0, hb 1, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show i + 2 - 1 = i + 1 by omega]
  push_cast; ring

/-- Paper: "coprimality with `F_h > D₁` on the circle side": `u ≠ 0`. -/
theorem mixed_zeckU_ne_zero (h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) (hk : k ≠ 0)
    (hK : ∀ m, |k m| < (Nat.fib h : ℤ)) : zeckU h k ≠ 0 := by
  intro hU
  unfold zeckU at hU
  have hcop : IsCoprime (Nat.fib h : ℤ) (Nat.fib (h - 1) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    have := Nat.fib_coprime_fib_succ (h - 1)
    rw [show h - 1 + 1 = h by omega] at this
    exact this.symm
  have hdvd : (Nat.fib h : ℤ) ∣ k 0 * Nat.fib (h - 1) := ⟨-k 1, by linarith⟩
  have h0 : k 0 = 0 := Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_right hdvd) (hK 0)
  have hfib : (Nat.fib h : ℤ) ≠ 0 := by
    have := Nat.fib_pos.2 (by omega : 0 < h); exact_mod_cast this.ne'
  have h1 : k 1 = 0 := by
    rw [h0, zero_mul, zero_add] at hU
    exact (mul_eq_zero.1 hU).resolve_right hfib
  apply hk
  funext m; fin_cases m
  · exact h0
  · exact h1

/-! ### The quadratic norm bound -/

theorem mixed_zeck_freq_abs (q h : ℕ) (k : Fin 2 → ℤ) :
    |MixedMode.freq q (zeckMode h k)| = φ⁻¹ ^ h * |(k 0 : ℝ) * φ - k 1| := by
  unfold zeckMode MixedMode.freq
  rw [mixedPhi_eq_goldenRatio]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sub]
  have e : (φ ^ h)⁻¹ * ((-1) ^ h * ((k 0 : ℝ) - k 1) + (-1) ^ h * (k 0 : ℝ) / φ) =
      (-1) ^ h * (φ⁻¹ ^ h * ((k 0 : ℝ) * φ - k 1)) := by
    rw [← inv_pow]
    have : (k 0 : ℝ) * φ = k 0 + k 0 * φ⁻¹ := by
      have h := mixed_phi_inv_add_one
      linear_combination (-(k 0 : ℝ)) * h
    rw [this]; ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_pos (pow_pos mixed_r_pos h)]

theorem mixed_norm_form_ne_zero (k : Fin 2 → ℤ) (hk : k ≠ 0) :
    ((k 0 : ℝ) * φ - k 1) * ((k 0 : ℝ) * ψ - k 1) ≠ 0 := by
  intro h0
  rcases mul_eq_zero.1 h0 with h | h
  · by_cases hk0 : k 0 = 0
    · rw [hk0] at h; simp at h
      exact hk (by funext m; fin_cases m <;> simp [hk0, h])
    · have : φ = (k 1 : ℝ) / (k 0 : ℝ) := by
        rw [eq_div_iff (by exact_mod_cast hk0)]; linarith
      exact Real.goldenRatio_irrational.ne_rational (k 1) (k 0) this
  · by_cases hk0 : k 0 = 0
    · rw [hk0] at h; simp at h
      exact hk (by funext m; fin_cases m <;> simp [hk0, h])
    · have : ψ = (k 1 : ℝ) / (k 0 : ℝ) := by
        rw [eq_div_iff (by exact_mod_cast hk0)]; linarith
      exact Real.goldenConj_irrational.ne_rational (k 1) (k 0) this

theorem mixed_norm_form_int (k : Fin 2 → ℤ) :
    ((k 0 : ℝ) * φ - k 1) * ((k 0 : ℝ) * ψ - k 1) =
      ((k 1 ^ 2 - k 0 * k 1 - k 0 ^ 2 : ℤ) : ℝ) := by
  push_cast
  have h1 : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
  have h2 : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
  linear_combination ((k 0 : ℝ) ^ 2) * h1 - ((k 0 : ℝ) * k 1) * h2

/-- Paper: the quadratic norm bound, `|k₀φ - k₁| ≥ 1/(2K)`. -/
theorem mixed_norm_form_lower (k : Fin 2 → ℤ) (hk : k ≠ 0) {K : ℕ} (hK : ∀ m, |k m| ≤ (K : ℤ)) :
    1 / (2 * (K : ℝ)) ≤ |(k 0 : ℝ) * φ - k 1| := by
  have hne := mixed_norm_form_ne_zero k hk
  have hint := mixed_norm_form_int k
  have hK0 : ∀ m, |(k m : ℝ)| ≤ K := fun m => by exact_mod_cast hK m
  have hKpos : (0 : ℝ) < K := by
    by_contra hcon
    push Not at hcon
    apply hk; funext m
    have := (hK0 m).trans hcon
    have : (k m : ℝ) = 0 := abs_nonpos_iff.1 this
    exact_mod_cast this
  have h1 : (1 : ℝ) ≤ |((k 0 : ℝ) * φ - k 1) * ((k 0 : ℝ) * ψ - k 1)| := by
    rw [hint]
    have : (k 1 ^ 2 - k 0 * k 1 - k 0 ^ 2 : ℤ) ≠ 0 := by
      intro h; apply hne; rw [hint, h, Int.cast_zero]
    exact_mod_cast Int.one_le_abs this
  have h2 : |(k 0 : ℝ) * ψ - k 1| ≤ 2 * K := by
    have hψ : |ψ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]
    calc |(k 0 : ℝ) * ψ - k 1| ≤ |(k 0 : ℝ)| * |ψ| + |(k 1 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ K * 1 + K := by gcongr; exact hK0 0; exact hK0 1
      _ = 2 * K := by ring
  rw [abs_mul] at h1
  have h3 : 0 < |(k 0 : ℝ) * ψ - k 1| := by
    rcases eq_or_ne |(k 0 : ℝ) * ψ - k 1| 0 with h | h
    · rw [h, mul_zero] at h1; linarith
    · exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg ((k 0 : ℝ) * φ - k 1)]

theorem mixed_norm_form_upper (k : Fin 2 → ℤ) {K : ℕ} (hK : ∀ m, |k m| ≤ (K : ℤ)) :
    |(k 0 : ℝ) * φ - k 1| ≤ 3 * K := by
  have hK0 : ∀ m, |(k m : ℝ)| ≤ K := fun m => by exact_mod_cast hK m
  have hφ := Real.goldenRatio_lt_two
  have hφ0 := Real.goldenRatio_pos
  calc |(k 0 : ℝ) * φ - k 1| ≤ |(k 0 : ℝ)| * φ + |(k 1 : ℝ)| := by
        rw [← abs_of_pos hφ0, ← abs_mul, abs_of_pos hφ0]; exact abs_sub _ _
    _ ≤ K * 2 + K := by
        have := mul_le_mul (hK0 0) hφ.le hφ0.le (Nat.cast_nonneg K)
        linarith [hK0 1]
    _ = 3 * K := by ring

theorem mixed_zeck_freq_lower (q h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) (hk : k ≠ 0) {K : ℕ}
    (hK : ∀ m, |k m| ≤ (K : ℤ)) :
    φ⁻¹ ^ h / (2 * (K : ℝ)) ≤ |MixedMode.freq q (zeckMode h k)| := by
  rw [mixed_zeck_freq_abs q h, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (mixed_norm_form_lower k hk hK) (pow_pos mixed_r_pos h).le

theorem mixed_zeck_freq_upper (q h : ℕ) (hh : 3 ≤ h) (k : Fin 2 → ℤ) {K : ℕ}
    (hK : ∀ m, |k m| ≤ (K : ℤ)) :
    |MixedMode.freq q (zeckMode h k)| ≤ 3 * K * φ⁻¹ ^ h := by
  rw [mixed_zeck_freq_abs q h, mul_comm]
  exact mul_le_mul_of_nonneg_right (mixed_norm_form_upper k hK) (pow_pos mixed_r_pos h).le

/-! ### The model integrals -/

theorem mixed_integral_eR_int (n : ℤ) :
    ∫ s in Set.Ico (0 : ℝ) 1, eR (s * (n : ℝ)) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero]
    have e0 : eR 0 = 1 := by unfold eR; simp
    rw [e0, setIntegral_const, Measure.real, Real.volume_Ico]; simp
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hc : (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hn
    have : (fun s : ℝ => eR (s * (n : ℝ))) =
        fun s : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I) * s) := by
      funext s; unfold eR; congr 1; push_cast; ring
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I * ((1 : ℝ) : ℂ) =
        n * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1]
    simp

end GelfondSarnak.LocalLaws
