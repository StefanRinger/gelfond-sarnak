import GelfondSarnak.LocalLaws.MixedMomentsI

/-!
# Mixed laws: the numerical conditions of Lemma `cllt:jointmom`

Paper, Section `cllt:jointcentral` ("Use `D₁ = ⌊exp((log L)³)⌋` [...] Both bounds fit the mass
assumption of Lemma `cllt:sparse` for large `X`") and the proof of Lemma `cllt:jointmom`. The box
size is `K = ⌊D₁/2⌋`, so that the coefficients of the smoothed modes satisfy eq.
`cllt:jointmodes`. All conditions of `mixed_moment_good` follow from a few size conditions on
`ℓ = log L` and `w = L^{η/3}`, which hold for large `L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter Topology GelfondSarnak.PisotNumeration

/-! ### The box size -/

theorem mixed_box_size {L : ℝ} (hℓ : 3 ≤ Real.log L) :
    2 ≤ mixedD1 L / 2 ∧ 2 * (mixedD1 L / 2) ≤ mixedD1 L ∧
      ((mixedD1 L / 2 : ℕ) : ℝ) ≤ Real.exp (Real.log L ^ 3) / 2 ∧
      Real.exp (Real.log L ^ 3 / 2) ≤ ((mixedD1 L / 2 : ℕ) : ℝ) := by
  set ℓ := Real.log L
  set y := Real.exp (ℓ ^ 3)
  set z := Real.exp (ℓ ^ 3 / 2)
  have hyz : y = z ^ 2 := by
    simp only [y, z]; rw [sq, ← Real.exp_add]; ring_nf
  have hℓ3 : 27 ≤ ℓ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hℓ 3; norm_num at this; linarith
  have hz : 14 ≤ z := by have := Real.add_one_le_exp (ℓ ^ 3 / 2); simp only [z]; linarith
  have hnd : mixedD1 L = ⌊y⌋₊ := rfl
  have hn : y < ((mixedD1 L : ℕ) : ℝ) + 1 := by rw [hnd]; exact Nat.lt_floor_add_one y
  have hn' : ((mixedD1 L : ℕ) : ℝ) ≤ y := by rw [hnd]; exact Nat.floor_le (Real.exp_pos _).le
  have hdm := Nat.div_add_mod (mixedD1 L) 2
  have hm2 : mixedD1 L % 2 ≤ 1 := by omega
  have hle := Nat.mul_div_le (mixedD1 L) 2
  generalize mixedD1 L = n at hn hn' hdm hm2 hle ⊢
  have h2K : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 1 ≥ n := by
    have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have h1 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm2
    linarith
  have h2K' : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
  have hlo : z ≤ ((n / 2 : ℕ) : ℝ) := by nlinarith
  refine ⟨?_, hle, by linarith, hlo⟩
  have : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by linarith
  exact_mod_cast this

theorem mixed_box_neg_pow {L : ℝ} {K : ℕ} (hK : Real.exp (Real.log L ^ 3 / 2) ≤ (K : ℝ)) :
    (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(Real.log L ^ 3 / 16)) := by
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hK (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.exp_mul]; ring_nf

/-! ### The mass conditions -/

theorem mixed_mass_conditions (q : ℕ) {L : ℝ} (hℓ : 44 + 16 * (q : ℝ) ≤ Real.log L) {K : ℕ}
    (hK : (K : ℝ) ≤ Real.exp (Real.log L ^ 3) / 2) :
    8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2) ≤
        Real.log L ^ 10 ∧
      q * (4 * (1 + Real.log (K + 1))) ≤ Real.log L ^ 10 := by
  set ℓ := Real.log L
  set y := Real.exp (ℓ ^ 3)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hℓ1 : 44 ≤ ℓ := by linarith
  have hℓ3 : 1 ≤ ℓ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hℓ1 3; norm_num at this; linarith
  have hy : 2 ≤ y := by have := Real.add_one_le_exp (ℓ ^ 3); simp only [y]; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hlogy : Real.log y = ℓ ^ 3 := Real.log_exp _
  have hlog5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  constructor
  · have h1 : Real.log (4 * K + 3) ≤ Real.log 5 + ℓ ^ 3 := by
      rw [← hlogy, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : 0 ≤ Real.log (4 * K + 3) := Real.log_nonneg (by linarith)
    have h3 : 2 * (1 + Real.log (4 * K + 3)) ≤ 8 * ℓ ^ 3 := by linarith
    have h4 : (2 * (1 + Real.log (4 * K + 3))) ^ 2 ≤ (8 * ℓ ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h3 2
    have h5 : (3748096 : ℝ) ≤ ℓ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hℓ1 4; norm_num at this; linarith
    have h6 : (0 : ℝ) ≤ ℓ ^ 6 := by positivity
    calc 8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2)
        ≤ 8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (8 * ℓ ^ 3) ^ 2) := by gcongr
      _ = 3442688 * ℓ ^ 6 := by push_cast; ring
      _ ≤ ℓ ^ 4 * ℓ ^ 6 := by nlinarith
      _ = ℓ ^ 10 := by ring
  · have h1 : Real.log (K + 1) ≤ ℓ ^ 3 := by
      rw [← hlogy]; exact Real.log_le_log (by positivity) (by linarith)
    have h7 : ℓ ≤ ℓ ^ 7 := by
      have : (1 : ℝ) ≤ ℓ ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    calc (q : ℝ) * (4 * (1 + Real.log (K + 1))) ≤ q * (4 * (1 + ℓ ^ 3)) := by gcongr
      _ ≤ 8 * q * ℓ ^ 3 := by nlinarith
      _ ≤ ℓ ^ 7 * ℓ ^ 3 := by
          have : 8 * (q : ℝ) ≤ ℓ ^ 7 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = ℓ ^ 10 := by ring

/-! ### The retained heights -/

theorem mixed_log_phi_lt_one : Real.log mixedPhi < 1 := by
  rw [mixedPhi_eq_goldenRatio, Real.log_lt_iff_lt_exp Real.goldenRatio_pos]
  have := Real.add_one_le_exp 1
  linarith [Real.goldenRatio_lt_two]

theorem mixed_retained_conditions (q : ℕ) (hq : 2 ≤ q) (η L : ℝ) (K : ℕ)
    (hw : 2 ≤ mixedW η L) (hK : (K : ℝ) ≤ Real.exp (mixedW η L) / 4) :
    (∀ h ∈ zeckRetained η L, 3 ≤ h ∧ (K : ℤ) < Nat.fib h) ∧
      (∀ j ∈ ordRetained q η L, 1 ≤ j ∧ (K : ℤ) < (q : ℤ) ^ j) := by
  have hlφ := mixed_log_phi_pos
  have hlφ1 := mixed_log_phi_lt_one
  have hew := Real.exp_pos (mixedW η L)
  constructor
  · intro h hh
    obtain ⟨-, h1, -⟩ := mixed_zeckRetained_mem hh
    have h3 : 3 ≤ h := by
      by_contra hcon
      have : (h : ℝ) ≤ 2 := by exact_mod_cast (by omega : h ≤ 2)
      nlinarith
    refine ⟨h3, ?_⟩
    have hφh : Real.exp (mixedW η L) ≤ mixedPhi ^ h := by
      rw [← Real.exp_log (pow_pos (by rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_pos) h),
        Real.log_pow]
      exact Real.exp_le_exp.2 h1
    have hfib := mixed_phi_pow_le_fib (h - 2)
    rw [show h - 2 + 2 = h by omega] at hfib
    have hsplit : mixedPhi ^ h = mixedPhi ^ (h - 2) * mixedPhi ^ 2 := by
      rw [← pow_add, show h - 2 + 2 = h by omega]
    have hφ2 : mixedPhi ^ 2 < 3 := by
      rw [mixedPhi_eq_goldenRatio, Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
    have hpos : 0 < mixedPhi ^ (h - 2) :=
      pow_pos (by rw [mixedPhi_eq_goldenRatio]; exact Real.goldenRatio_pos) _
    have : (K : ℝ) < Nat.fib h := by
      have : Real.exp (mixedW η L) < 3 * mixedPhi ^ (h - 2) := by nlinarith
      linarith
    exact_mod_cast this
  · intro j hj
    obtain ⟨-, h1, -⟩ := mixed_ordRetained_mem hj
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have h1j : 1 ≤ j := by
      by_contra hcon
      have : j = 0 := by omega
      subst this
      simp at h1
      linarith
    refine ⟨h1j, ?_⟩
    have hqj : Real.exp (mixedW η L) ≤ (q : ℝ) ^ j := by
      rw [← Real.exp_log (pow_pos (by exact_mod_cast (by omega : 0 < q)) j), Real.log_pow]
      exact Real.exp_le_exp.2 h1
    have : (K : ℝ) < (q : ℝ) ^ j := by linarith
    exact_mod_cast this

/-- The size conditions on `t K e^{-w}`. -/
theorem mixed_size_conditions (t K C₀ ℓ y w : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ C₀ * ℓ) (hK0 : 0 ≤ K)
    (hK : K ≤ y / 2) (hC : 0 ≤ C₀ * ℓ) (hy : 0 < y) (hw0 : 0 ≤ w)
    (hmain : 16 * (C₀ * ℓ + 1) * y ≤ Real.exp (w / 2)) :
    2 * K ≤ Real.exp (w / 2) ∧ 3 * t * K * Real.exp (-w) ≤ Real.exp (-(w / 2)) ∧
      4 * t * K * Real.exp (-w) < 1 / 4 ∧ K ≤ Real.exp w / 4 := by
  have he2 := Real.exp_pos (w / 2)
  have hsplit : Real.exp w = Real.exp (w / 2) * Real.exp (w / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hneg : Real.exp (-w) * Real.exp (w / 2) = Real.exp (-(w / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hew1 : 1 ≤ Real.exp (w / 2) := Real.one_le_exp (by linarith)
  have hem := Real.exp_pos (-w)
  have hinv : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  have htK : t * K ≤ C₀ * ℓ * (y / 2) := mul_le_mul ht hK hK0 hC
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · have : 3 * t * K ≤ Real.exp (w / 2) := by nlinarith
    calc 3 * t * K * Real.exp (-w) ≤ Real.exp (w / 2) * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right this hem.le
      _ = _ := by rw [mul_comm, hneg]
  · have h16 : 16 * (t * K) < Real.exp w := by nlinarith
    have : 16 * (t * K) * Real.exp (-w) < Real.exp w * Real.exp (-w) :=
      mul_lt_mul_of_pos_right h16 hem
    rw [mul_comm (Real.exp w), hinv] at this
    linarith
  · nlinarith

/-! ### The error algebra -/

theorem mixed_err_bound (q Nz No K : ℕ) (C₁ C₂ B₂ C₃ B₃ C₄ ηA ew δ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB₂ : 1 ≤ B₂) (hC₃ : 0 ≤ C₃) (hB₃ : 1 ≤ B₃) (hC₄ : 0 ≤ C₄)
    (hk8 : (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ) (hK2 : (K : ℝ) ^ 2 * ηA ≤ δ) (hK1 : (K : ℝ) * ηA ≤ δ)
    (hew : ew ≤ δ) (hk80 : 0 ≤ (K : ℝ) ^ (-(1 / 8 : ℝ))) (hK20 : 0 ≤ (K : ℝ) ^ 2 * ηA)
    (hK10 : 0 ≤ (K : ℝ) * ηA) :
    mixedErrX q Nz No K C₁ C₂ B₂ ηA ew + mixedErr0 q Nz No K C₃ B₃ C₄ ew ≤
      (C₂ * (B₂ + 1) + C₃ * B₃ + 6 + q * (C₁ * (2 * q + 1) + 2 * q * C₄)) *
        ((Nz : ℝ) + No) * δ := by
  unfold mixedErrX mixedErr0
  have hz : (0 : ℝ) ≤ Nz := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ No := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have e1 : C₂ * (B₂ * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * ηA) ≤ C₂ * (B₂ + 1) * δ := by
    have : B₂ * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ B₂ * δ := mul_le_mul_of_nonneg_left hk8 (by linarith)
    nlinarith
  have e2 : C₁ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) + K * ηA) ≤ C₁ * (2 * q + 1) * δ := by
    have : 2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * q * δ :=
      mul_le_mul_of_nonneg_left hk8 (by positivity)
    nlinarith
  have e3 : C₃ * (B₃ * (K : ℝ) ^ (-(1 / 8 : ℝ))) ≤ C₃ * B₃ * δ := by
    have : B₃ * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ B₃ * δ := mul_le_mul_of_nonneg_left hk8 (by linarith)
    nlinarith
  have e4 : C₄ * (2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ))) ≤ 2 * q * C₄ * δ := by
    have : 2 * q * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * q * δ :=
      mul_le_mul_of_nonneg_left hk8 (by positivity)
    nlinarith
  have f1 := mul_le_mul_of_nonneg_left e1 hz
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 ho) hq
  have f3 := mul_le_mul_of_nonneg_left e3 hz
  have f4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 ho) hq
  have f5 := mul_le_mul_of_nonneg_left (show 3 * ew ≤ 3 * δ by linarith) hz
  have hδ : 0 ≤ δ := hk80.trans hk8
  have g1 : (0 : ℝ) ≤ C₃ * B₃ * δ * No := by
    have := mul_nonneg (mul_nonneg hC₃ (by linarith : (0 : ℝ) ≤ B₃)) hδ; positivity
  have g2 : (0 : ℝ) ≤ C₂ * (B₂ + 1) * δ * No := by
    have := mul_nonneg (mul_nonneg hC₂ (by linarith : (0 : ℝ) ≤ B₂ + 1)) hδ; positivity
  have g3 : (0 : ℝ) ≤ q * (C₁ * (2 * q + 1) + 2 * q * C₄) * δ * Nz := by positivity
  have g4 : (0 : ℝ) ≤ 6 * δ * No := by positivity
  nlinarith

theorem mixed_err_total (t : ℕ) (ht : 1 ≤ t) (A εsum M M' δ ηA Λ Sℓ : ℝ) (hA0 : 0 ≤ A)
    (hAΛ : A ≤ Λ) (hΛ1 : 1 ≤ Λ) (hε0 : 0 ≤ εsum) (hε : εsum ≤ M * δ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (htM : t * M ≤ M' * Λ) (hηA0 : 0 ≤ ηA) (hηA : ηA ≤ δ) (hS0 : 0 ≤ Sℓ) (hSΛ : Sℓ ≤ Λ) :
    t * A ^ (t - 1) * εsum + ηA * Sℓ ^ t ≤ (M' + 1) * Λ ^ (t + 1) * δ := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hp1 : A ^ (t - 1) ≤ Λ ^ (t - 1) := pow_le_pow_left₀ hA0 hAΛ _
  have hp2 : Sℓ ^ t ≤ Λ ^ t := pow_le_pow_left₀ hS0 hSΛ _
  have hpt : Λ ^ t ≤ Λ ^ (t + 1) := pow_le_pow_right₀ hΛ1 (by omega)
  have hsplit : Λ ^ t = Λ * Λ ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hM'0 : 0 ≤ M' * Λ := (mul_nonneg ht0 hM).trans htM
  have hM' : 0 ≤ M' := by
    rcases eq_or_lt_of_le hΛ0 with h | h
    · linarith
    · exact nonneg_of_mul_nonneg_left hM'0 h
  have h1 : t * A ^ (t - 1) * εsum ≤ M' * Λ ^ (t + 1) * δ := by
    calc t * A ^ (t - 1) * εsum ≤ t * Λ ^ (t - 1) * (M * δ) := by
          have := pow_nonneg hA0 (t - 1)
          gcongr
      _ = (t * M) * Λ ^ (t - 1) * δ := by ring
      _ ≤ (M' * Λ) * Λ ^ (t - 1) * δ := by
          have := pow_nonneg hΛ0 (t - 1)
          gcongr
      _ = M' * Λ ^ t * δ := by rw [hsplit]; ring
      _ ≤ M' * Λ ^ (t + 1) * δ := by gcongr
  have h2 : ηA * Sℓ ^ t ≤ Λ ^ (t + 1) * δ := by
    calc ηA * Sℓ ^ t ≤ δ * Λ ^ t := mul_le_mul hηA hp2 (pow_nonneg hS0 t) hδ
      _ ≤ δ * Λ ^ (t + 1) := mul_le_mul_of_nonneg_left hpt hδ
      _ = Λ ^ (t + 1) * δ := by ring
  nlinarith

theorem mixed_pow_le_exp (t : ℕ) (Λ C₀ ℓ : ℝ) (hΛ : 1 ≤ Λ) (ht : (t : ℝ) ≤ C₀ * ℓ) :
    Λ ^ (t + 1) ≤ Real.exp ((C₀ * ℓ + 1) * Real.log Λ) := by
  rw [← Real.exp_log (pow_pos (by linarith) (t + 1)), Real.log_pow]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hΛ))
  push_cast; linarith

/-! ### Eventual size conditions -/

theorem mixed_ev_logcube (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ 3 ≤ ε * L ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hβ).bound hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hL
  exact hL

theorem mixed_ev_poly (a b c : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, a + b * ℓ + c * ℓ ^ 2 ≤ ℓ ^ 3 / 16 := by
  filter_upwards [eventually_ge_atTop (16 * (|a| + |b| + |c|) + 1)] with ℓ hℓ
  have h1 : 1 ≤ ℓ := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; linarith
  have ha : a ≤ |a| * ℓ ^ 2 := by
    have : 1 ≤ ℓ ^ 2 := one_le_pow₀ h1
    nlinarith [le_abs_self a, abs_nonneg a]
  have hb : b * ℓ ≤ |b| * ℓ ^ 2 := by
    have : ℓ ≤ ℓ ^ 2 := by nlinarith
    nlinarith [le_abs_self b, abs_nonneg b]
  have hc : c * ℓ ^ 2 ≤ |c| * ℓ ^ 2 := by
    nlinarith [le_abs_self c, sq_nonneg ℓ]
  have : (|a| + |b| + |c|) * ℓ ^ 2 ≤ ℓ ^ 3 / 16 := by
    have : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
    nlinarith
  linarith

theorem mixed_ev_w (η M : ℝ) (hη : 0 < η) : ∀ᶠ L : ℝ in atTop, M ≤ mixedW η L :=
  (tendsto_rpow_atTop (by positivity : 0 < η / 3)).eventually_ge_atTop M

end GelfondSarnak.LocalLaws
