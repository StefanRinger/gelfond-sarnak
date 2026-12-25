import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszUnitRenormalization

/-!
# Slow variation of the mean from the renormalization at one frequency

Matomäki–Radziwiłł, arXiv:2007.04290v1, proof of Theorem 1.7 (main term `x^{it₀}·X⁻¹∑f(n)n^{−it₀}`):
near the minimizing frequency the partial sums `Φ(k) = ∑_{n≤k} g(n)` of `g = f·n^{−it₀}` are
regularly varying. `LambertDigits` proves the renormalization
`∑_{n≤k} g(n)n^{−iu} ≈ k^{−iu}(1 − iu)⁻¹Φ(k)` (`mrt_band_near_renormalization`); here the case
`u = 1` alone gives `|Φ(k)/k − Φ(N)/N| ≤ 8ε + 2/N` on `[N, 2N]` (a discrete Gronwall argument:
`Φ(k)/k − (1 + i)k^{i−1}E(k)` changes by `O(ε/N + 1/k²)` per step, `E` the renormalization error).

* `rv_weight_step`, `rv_error_factor`: the two one-step estimates;
* `rv_alg`: the exact one-step identity;
* `regVar_of_renorm`: the slow variation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

theorem rv_pp_inv (x : ℝ) :
    (halaszPowerPhase 1 x)⁻¹ = Complex.exp (((Real.log x : ℝ) : ℂ) * Complex.I) := by
  unfold halaszPowerPhase
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem rv_pp_zero (x : ℝ) : halaszPowerPhase 0 x = 1 := by
  simp [halaszPowerPhase]

theorem rv_exp_diff (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have he : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [Real.norm_eq_abs] at this

theorem rv_log_step {j : ℕ} (hj : 1 ≤ j) :
    1 / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log j ∧
      Real.log ((j : ℝ) + 1) - Real.log j ≤ 1 / (j : ℝ) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hq : 0 < ((j : ℝ) + 1) / j := by positivity
  rw [← Real.log_div (by positivity) hj0.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - (((j : ℝ) + 1) / j)⁻¹ = 1 / ((j : ℝ) + 1) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos hq
    have e : ((j : ℝ) + 1) / j - 1 = 1 / (j : ℝ) := by field_simp; ring
    linarith

/-- The weight `w(j) = p(j)⁻¹/j` changes by at most `2/(j(j+1))`. -/
theorem rv_weight_step {j : ℕ} (hj : 1 ≤ j) :
    ‖(halaszPowerPhase 1 j)⁻¹ / (j : ℂ) - (halaszPowerPhase 1 ((j + 1 : ℕ) : ℝ))⁻¹ /
      ((j + 1 : ℕ) : ℂ)‖ ≤ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨hl1, hl2⟩ := rv_log_step hj
  rw [rv_pp_inv, rv_pp_inv]
  set e₁ := Complex.exp (((Real.log j : ℝ) : ℂ) * Complex.I)
  set e₂ := Complex.exp (((Real.log ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
  have hn₁ : ‖e₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hd : ‖e₁ - e₂‖ ≤ 1 / (j : ℝ) := by
    refine (rv_exp_diff _ _).trans ?_
    push_cast
    have hp : 0 < 1 / ((j : ℝ) + 1) := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hl2
  have he : e₁ / (j : ℂ) - e₂ / ((j + 1 : ℕ) : ℂ) =
      e₁ * (((1 / (j : ℝ) - 1 / ((j : ℝ) + 1) : ℝ) : ℂ)) + (e₁ - e₂) * ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hn₁, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hj0 (by linarith)),
    abs_of_pos (by positivity)]
  have h1 : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    field_simp; ring
  have h2 : ‖e₁ - e₂‖ * (1 / ((j : ℝ) + 1)) ≤ 1 / (j : ℝ) * (1 / ((j : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hd (by positivity)
  have h3 : 1 / (j : ℝ) * (1 / ((j : ℝ) + 1)) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    field_simp
  have h4 : 2 / ((j : ℝ) * ((j : ℝ) + 1)) =
      1 / ((j : ℝ) * ((j : ℝ) + 1)) + 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by ring
  linarith

/-- The one-step error factor: `|1/j + i(q/p − 1)| ≤ 1/(j(j+1)) + 1/j²`, where
`q/p = (j+1)^i j^{−i}`. -/
theorem rv_error_factor {j : ℕ} (hj : 1 ≤ j) :
    ‖(1 / (j : ℂ)) + Complex.I * (halaszPowerPhase 1 j * (halaszPowerPhase 1 ((j + 1 : ℕ) : ℝ))⁻¹ - 1)‖ ≤
      1 / ((j : ℝ) * ((j : ℝ) + 1)) + 1 / (j : ℝ) ^ 2 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨hl1, hl2⟩ := rv_log_step hj
  set ℓ := Real.log ((j : ℝ) + 1) - Real.log j with hℓ
  have hq : halaszPowerPhase 1 j * (halaszPowerPhase 1 ((j + 1 : ℕ) : ℝ))⁻¹ =
      Complex.exp ((ℓ : ℂ) * Complex.I) := by
    rw [rv_pp_inv]
    unfold halaszPowerPhase
    rw [← Complex.exp_add]
    congr 1
    rw [hℓ]
    push_cast
    ring
  rw [hq]
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hl1
  have hℓ1 : ℓ ≤ 1 := hl2.trans (by rw [div_le_one hj0]; exact_mod_cast hj)
  have he : (1 / (j : ℂ)) + Complex.I * (Complex.exp ((ℓ : ℂ) * Complex.I) - 1) =
      (((1 / (j : ℝ) - ℓ : ℝ)) : ℂ) +
        Complex.I * (Complex.exp ((ℓ : ℂ) * Complex.I) - 1 - (ℓ : ℂ) * Complex.I) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
  have hx : ‖(ℓ : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ0]
    exact hℓ1
  have h2 := Complex.norm_exp_sub_one_sub_id_le hx
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hℓ0] at h2
  have h1 : |1 / (j : ℝ) - ℓ| ≤ 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    rw [abs_of_nonneg (by linarith)]
    have : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by field_simp; ring
    linarith
  have h3 : ℓ ^ 2 ≤ 1 / (j : ℝ) ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ hℓ0 hl2 2
  linarith

/-- The algebra of one step. -/
theorem rv_alg (a g s p q K : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (hK : K ≠ 0) (hK1 : K + 1 ≠ 0) :
    ((a + g) / (K + 1) - (1 + Complex.I) * ((p⁻¹ / (K + 1)) *
        ((s + g * p) - (p / ((1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I)) * (a + g)))) -
      (a / K - (1 + Complex.I) * ((q⁻¹ / K) *
        (s - (q / ((1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I)) * a))) =
    (1 + Complex.I) * (q⁻¹ / K - p⁻¹ / (K + 1)) *
        (s - (q / ((1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I)) * a) -
      (a / (K + 1)) * (1 / K + Complex.I * (q * p⁻¹ - 1)) := by
  have hc : (1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I = 1 - Complex.I := by push_cast; ring
  rw [hc]
  have hc0 : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Slow variation of `Φ(k)/k` on `[N, 2N]` from the renormalization at `u = 1`
(error `εk`). -/
theorem regVar_of_renorm (G : ℕ → ℂ) (hG : ∀ n, 1 ≤ n → ‖G n‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hren : ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean G 1 k -
      (halaszPowerPhase 1 k / ((1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I)) * halaszPhaseMean G 0 k‖ ≤
        ε * k) :
    ∀ k ∈ Icc N (2 * N), ‖halaszPhaseMean G 0 k / (k : ℂ) - halaszPhaseMean G 0 N / (N : ℂ)‖ ≤
      8 * ε + 2 / N := by
  set c : ℂ := (1 : ℂ) + (-(1 : ℝ) : ℂ) * Complex.I with hc
  set Φ : ℕ → ℂ := fun j => halaszPhaseMean G 0 j with hΦ
  set S : ℕ → ℂ := fun j => halaszPhaseMean G 1 j with hS
  set p : ℕ → ℂ := fun j => halaszPowerPhase 1 (j : ℝ) with hpd
  set E : ℕ → ℂ := fun j => S j - (p j / c) * Φ j with hE
  set w : ℕ → ℂ := fun j => (p j)⁻¹ / (j : ℂ) with hw
  set D : ℕ → ℂ := fun j => Φ j / (j : ℂ) - (1 + Complex.I) * (w j * E j) with hD
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : ∀ j, p j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hpn : ∀ j, ‖(p j)⁻¹‖ = 1 := fun j => by
    rw [norm_inv]; simp [hpd, halasz_power_phase_norm]
  have hΦb : ∀ j, ‖Φ j‖ ≤ j := fun j => by
    simp only [hΦ, halaszPhaseMean, rv_pp_zero, mul_one]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Icc 1 j, ‖G n‖ ≤ ∑ _n ∈ Icc 1 j, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => hG n (Finset.mem_Icc.mp hn).1
      _ = j := by simp
  have hEb : ∀ j ∈ Icc N (2 * N), ‖E j‖ ≤ ε * j := fun j hj => hren j hj
  have hwn : ∀ j, 1 ≤ j → ‖w j‖ = 1 / (j : ℝ) := fun j hj => by
    simp only [hw]
    rw [norm_div, hpn, Complex.norm_natCast]
  have h1I : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    simp; norm_num
  have hΦs : ∀ j, Φ (j + 1) = Φ j + G (j + 1) := fun j => by
    simp only [hΦ, halaszPhaseMean, rv_pp_zero, mul_one]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hSs : ∀ j, S (j + 1) = S j + G (j + 1) * p (j + 1) := fun j => by
    simp only [hS, halaszPhaseMean, hpd]
    rw [Finset.sum_Icc_succ_top (by omega)]
  -- one step
  have hstep : ∀ j, N ≤ j → j + 1 ≤ 2 * N →
      ‖D (j + 1) - D j‖ ≤ 4 * ε / N + 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
    intro j hj hj2
    have hj1 : 1 ≤ j := hN.trans hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
    have hK : (j : ℂ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hK1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (show j + 1 ≠ 0 by omega)
    have hcast : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
    have hid : D (j + 1) - D j = (1 + Complex.I) * (w j - w (j + 1)) * E j -
        (Φ j / ((j : ℂ) + 1)) * (1 / (j : ℂ) + Complex.I * (p j * (p (j + 1))⁻¹ - 1)) := by
      simp only [hD, hE, hw]
      rw [hΦs, hSs, hcast]
      exact rv_alg (Φ j) (G (j + 1)) (S j) (p (j + 1)) (p j) (j : ℂ) (hp0 _) (hp0 _) hK hK1
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    have hwst := rv_weight_step hj1
    have hEj := hEb j (Finset.mem_Icc.mpr ⟨hj, by omega⟩)
    have t1 : ‖(1 + Complex.I) * (w j - w (j + 1)) * E j‖ ≤ 4 * ε / N := by
      rw [norm_mul, norm_mul]
      have hw' : ‖w j - w (j + 1)‖ ≤ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
        simpa only [hw, hpd] using hwst
      calc ‖1 + Complex.I‖ * ‖w j - w (j + 1)‖ * ‖E j‖
          ≤ 2 * (2 / ((j : ℝ) * ((j : ℝ) + 1))) * (ε * j) := by gcongr
        _ = 4 * ε / ((j : ℝ) + 1) := by field_simp; ring
        _ ≤ 4 * ε / N := by
          apply div_le_div_of_nonneg_left (by positivity) hN0
          have : (N : ℝ) ≤ j := by exact_mod_cast hj
          linarith
    have t2 : ‖(Φ j / ((j : ℂ) + 1)) * (1 / (j : ℂ) + Complex.I * (p j * (p (j + 1))⁻¹ - 1))‖ ≤
        2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
      rw [norm_mul, norm_div]
      have hf := rv_error_factor hj1
      have hn1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
        rw [← hcast, Complex.norm_natCast]; push_cast; ring
      rw [hn1]
      have hf' : ‖1 / (j : ℂ) + Complex.I * (p j * (p (j + 1))⁻¹ - 1)‖ ≤
          1 / ((j : ℝ) * ((j : ℝ) + 1)) + 1 / (j : ℝ) ^ 2 := by
        simpa only [hpd] using hf
      calc ‖Φ j‖ / ((j : ℝ) + 1) * ‖1 / (j : ℂ) + Complex.I * (p j * (p (j + 1))⁻¹ - 1)‖
          ≤ (j : ℝ) / ((j : ℝ) + 1) * (1 / ((j : ℝ) * ((j : ℝ) + 1)) + 1 / (j : ℝ) ^ 2) := by
            gcongr
            exact hΦb j
        _ = 1 / ((j : ℝ) + 1) ^ 2 + 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by field_simp
        _ ≤ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
          have e : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
            field_simp; ring
          rw [e]
          have : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / ((j : ℝ) * ((j : ℝ) + 1)) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
    linarith
  -- induction
  have hind : ∀ i, i ≤ N → ‖D (N + i) - D N‖ ≤
      4 * ε * i / N + 2 * (1 / (N : ℝ) - 1 / ((N + i : ℕ) : ℝ)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep (N + i) (by omega) (by omega)
      have e : N + (i + 1) = N + i + 1 := by ring
      rw [e]
      calc ‖D (N + i + 1) - D N‖ ≤ ‖D (N + i + 1) - D (N + i)‖ + ‖D (N + i) - D N‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
        _ ≤ _ := by
          refine (add_le_add h2 h1).trans (le_of_eq ?_)
          push_cast
          ring
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  obtain ⟨i, rfl⟩ : ∃ i, k = N + i := ⟨k - N, by omega⟩
  have hi := hind i (by omega)
  have hRk : Φ (N + i) / ((N + i : ℕ) : ℂ) = D (N + i) + (1 + Complex.I) * (w (N + i) * E (N + i)) := by
    simp only [hD]; ring
  have hRN : Φ N / (N : ℂ) = D N + (1 + Complex.I) * (w N * E N) := by
    simp only [hD]; ring
  have hwE : ∀ j ∈ Icc N (2 * N), ‖(1 + Complex.I) * (w j * E j)‖ ≤ 2 * ε := fun j hj => by
    have hj1 : 1 ≤ j := hN.trans (Finset.mem_Icc.mp hj).1
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [norm_mul, norm_mul, hwn j hj1]
    calc ‖1 + Complex.I‖ * (1 / (j : ℝ) * ‖E j‖) ≤ 2 * (1 / (j : ℝ) * (ε * j)) := by
          gcongr; exact hEb j hj
      _ = 2 * ε := by field_simp
  change ‖Φ (N + i) / ((N + i : ℕ) : ℂ) - Φ N / (N : ℂ)‖ ≤ _
  rw [hRk, hRN]
  have e1 := hwE (N + i) hk
  have e2 := hwE N (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hiN : 4 * ε * i / N ≤ 4 * ε := by
    rw [div_le_iff₀ hN0]
    have : (i : ℝ) ≤ N := by exact_mod_cast (show i ≤ N by omega)
    nlinarith
  have hpos : 0 ≤ 1 / ((N + i : ℕ) : ℝ) := by positivity
  calc ‖D (N + i) + (1 + Complex.I) * (w (N + i) * E (N + i)) - (D N + (1 + Complex.I) * (w N * E N))‖
      ≤ ‖D (N + i) - D N‖ + ‖(1 + Complex.I) * (w (N + i) * E (N + i))‖ +
          ‖(1 + Complex.I) * (w N * E N)‖ := by
        have e : D (N + i) + (1 + Complex.I) * (w (N + i) * E (N + i)) -
            (D N + (1 + Complex.I) * (w N * E N)) = (D (N + i) - D N) +
              (1 + Complex.I) * (w (N + i) * E (N + i)) - (1 + Complex.I) * (w N * E N) := by ring
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 8 * ε + 2 / N := by
        have : 2 * (1 / (N : ℝ) - 1 / ((N + i : ℕ) : ℝ)) ≤ 2 / N := by
          have : 2 * (1 / (N : ℝ)) = 2 / N := by ring
          linarith
        linarith

end

end GelfondSarnak.Morphic
