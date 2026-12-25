import GelfondSarnak.LocalLaws.MixedLargeQSTypeID

/-!
# Mixed character bounds, case Q, Type I: the scale conditions

Paper, Appendix `pisot-laws.tex`, proof of `cllt:jointlarge`, case Q, Type I
(`N = Y^{ζ₁}`, `Y = X/m₁ ≥ X^{3/4}`): the size conditions of `mixedQ_typeI_long` hold for
large `Y`.

* `mixedQ_typeI_params`: the arithmetic of `ζ₁ = K^{-12}`, `L_*`, `c'`;
* `mixedQ_typeI_Nev`: the conditions at the scale `N` alone;
* `mixedQ_typeI_Yev`: the remaining eventual conditions in `Y`;
* `mixedQ_Zb_le`, `mixedQ_sizes_bud`, `mixedQ_sizes_win`, `mixedQ_sizes_gb`: the mixed size
  conditions of `mixedQ_typeI_long`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

/-- `10^8 (s+1) ≤ K = mixedK 1 (s+1)`. -/
theorem mixedQ_K_ge_lin (s : ℕ) : (10 ^ 8 : ℝ) * ((s : ℝ) + 1) ≤ mixedK 1 (s + 1) := by
  have h := mixedQ_K_arc s
  have h1 : 10 ^ 8 * (s + 1) ≤ 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s := by
    have a : s + 1 ≤ (s + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    have b : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
    calc 10 ^ 8 * (s + 1) = 10 ^ 8 * (s + 1) * 1 := by ring
      _ ≤ 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s := by gcongr
  exact_mod_cast h1.trans h

/-- `ζ₁ K^{11} = 1/K`. -/
theorem mixedQ_zeta_K11 (s : ℕ) :
    mixedQZeta1 s * (mixedK 1 (s + 1) : ℝ) ^ 11 = 1 / (mixedK 1 (s + 1) : ℝ) := by
  have hK : (0 : ℝ) < mixedK 1 (s + 1) := by linarith [mixedQ_K_ge s]
  unfold mixedQZeta1
  field_simp

/-- The arithmetic of the exponents of Type I. -/
theorem mixedQ_typeI_params {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 20000) :
    mixedQZeta1 s * (mixedK 1 (s + 1) : ℝ) ^ 11 ≤ 1 - costsCut s ∧
    mixedQZeta1 s * ((mixedK 1 (s + 1) : ℝ) + s + 6 + (mixedK 1 (s + 1) : ℝ) ^ 11) < 1 / 4 ∧
    mixedQZeta1 s * ((s : ℝ) + 4) ≤ s - 1 / 100 ∧
    4 * (s : ℝ) / 3 < mixedQZeta1 s * mixedQLstar s ∧
    mixedQZeta1 s * (1 / 2000 + 5 * ε) + s - 1 / 100 <
      (1 - costsCut s) * ((s : ℝ) - mixedQZeta1 s) ∧
    mixedQZeta1 s < 1 / 400 := by
  have hK := mixedQ_K_ge_lin s
  set K : ℝ := (mixedK 1 (s + 1) : ℝ) with hKdef
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hK1 : 1 ≤ K := by nlinarith
  have hK0 : 0 < K := by linarith
  have hζK := mixedQ_zeta_K11 s
  rw [← hKdef] at hζK
  have hζ0 := mixedQZeta1_pos s
  have hK11 : K ≤ K ^ 11 := le_self_pow₀ hK1 (by norm_num)
  have h1K : 1 / K ≤ 1 / 10 ^ 8 := by
    rw [div_le_div_iff₀ hK0 (by norm_num)]; nlinarith
  have hζK1 : mixedQZeta1 s * K ≤ 1 / K := by
    rw [← hζK]; exact mul_le_mul_of_nonneg_left hK11 hζ0.le
  have hζ1 : mixedQZeta1 s ≤ 1 / K := by
    have : mixedQZeta1 s ≤ mixedQZeta1 s * K := le_mul_of_one_le_right hζ0.le hK1
    linarith
  have hc1 := costsCut_le s
  have hc0 := costsCut_pos s
  have hcs := costs_cut_s s
  have hζ400 : mixedQZeta1 s < 1 / 400 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hζ400⟩
  · rw [hζK]; linarith
  · have hsK : (s : ℝ) + 6 ≤ K := by nlinarith
    have : mixedQZeta1 s * (K + s + 6 + K ^ 11) ≤ mixedQZeta1 s * (3 * K ^ 11) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ0.le
    nlinarith
  · have hsK : (s : ℝ) + 4 ≤ K := by nlinarith
    have : mixedQZeta1 s * ((s : ℝ) + 4) ≤ mixedQZeta1 s * K :=
      mul_le_mul_of_nonneg_left hsK hζ0.le
    linarith
  · have hL : 2 * ((s : ℝ) + 2) / mixedQZeta1 s + 3 ≤ mixedQLstar s := by
      unfold mixedQLstar; linarith [le_max_left (2 * ((s : ℝ) + 2) / mixedQZeta1 s)
        (((s : ℝ) + 3) / (mixedQBexp s * mixedQZeta2 s))]
    have : 2 * ((s : ℝ) + 2) ≤ mixedQZeta1 s * mixedQLstar s := by
      have h := mul_le_mul_of_nonneg_left hL hζ0.le
      rw [mul_add, mul_div_cancel₀ _ hζ0.ne'] at h
      linarith
    linarith
  · nlinarith

/-- The conditions of Type I at the scale `N` alone. -/
theorem mixedQ_typeI_Nev {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) (s : ℕ)
    (Bp As lc Ca Csl L₀ N₀ K11 : ℝ) (hK11 : 0 < K11) :
    ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ N : ℝ, N₁ ≤ N →
      MixedQScaleOK q ε N ∧ (2 : ℝ) < mixedQRadix q ε N ∧
      2 * Csl ≤ (mixedQRadix q ε N : ℝ) ^ 9 ∧ Bp ≤ N ∧ 2 * Bp ≤ N ^ (24 / 100 : ℝ) ∧
      4 ≤ N ^ (99 / 1000 : ℝ) ∧ N ^ (1 / 1000 : ℝ) + 1 ≤ N ^ (1 / 20 : ℝ) ∧
      lc ≤ N ^ (1 / 2000 : ℝ) ∧ ((s : ℝ) + 1) ^ 4 * Ca * 48 ^ s ≤ N ∧ 8 * Bp * As ≤ N ∧
      L₀ ≤ N ^ K11 ∧ N₀ ≤ N := by
  obtain ⟨Ns, hNs⟩ := mixedQ_scale hq hε (max 3 (2 * Csl))
    (le_trans (by norm_num) (le_max_left _ _))
  have ev : ∀ (C p : ℝ), 0 < p → ∀ᶠ N : ℝ in atTop, C ≤ N ^ p := fun C p hp => by
    filter_upwards [csamp_ev_mul_le C hp] with N hN
    rwa [Real.rpow_zero, mul_one] at hN
  have e7 := csamp_ev_mul_le 2 (show (1 / 1000 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((ev Bp 1 one_pos).and ((ev (2 * Bp) (24 / 100) (by norm_num)).and
      ((ev 4 (99 / 1000) (by norm_num)).and (e7.and ((ev lc (1 / 2000) (by norm_num)).and
      ((ev (((s : ℝ) + 1) ^ 4 * Ca * 48 ^ s) 1 one_pos).and
      ((ev (8 * Bp * As) 1 one_pos).and (ev L₀ K11 hK11))))))))
  refine ⟨max (max N₂ Ns) (max N₀ 1), le_trans (le_max_right _ _) (le_max_right _ _),
    fun N hN => ?_⟩
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNs' : Ns ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hN₂ N hN2
  obtain ⟨hNgt, hQX, hqN⟩ := hNs N hNs'
  have hQ3 : (3 : ℝ) ≤ mixedQRadix q ε N := le_trans (le_max_left _ _) hQX
  have hQC : 2 * Csl ≤ mixedQRadix q ε N := le_trans (le_max_right _ _) hQX
  rw [Real.rpow_one] at h1 h6 h7
  refine ⟨mixedQ_scaleOK hq hε hNgt (by linarith) hqN, by linarith, ?_, h1, h2, h3, ?_, h5, h6,
    h7, h8, hN0⟩
  · exact hQC.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have : 1 ≤ N ^ (1 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    linarith

/-- The eventual conditions of Type I in `Y`. -/
theorem mixedQ_typeI_Yev (ζE Lz s₄ C₂ C₃ p₃ q₃ x₀ : ℝ) (h1 : ζE < 1 / 4) (h2 : s₄ < Lz)
    (h3 : p₃ < q₃) :
    ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
      4 * Y ^ ζE ≤ Y ^ (1 / 4 : ℝ) ∧ C₂ * Y ^ s₄ ≤ Y ^ Lz ∧ C₃ * Y ^ p₃ ≤ Y ^ q₃ ∧ x₀ ≤ Y := by
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp ((csamp_ev_mul_le 4 h1).and
    ((csamp_ev_mul_le C₂ h2).and ((csamp_ev_mul_le C₃ h3).and (eventually_ge_atTop x₀))))
  exact ⟨max Y₂ 1, le_max_right _ _, fun Y hY => hY₂ Y (le_trans (le_max_left _ _) hY)⟩

/-- The step bound `Z_b = N² + N N^{s+2} (N^{K^{11}} + 1) N` against one power of `N`. -/
theorem mixedQ_Zb_le {N : ℝ} (hN : 1 ≤ N) (s K K11 : ℝ) (hs : 0 ≤ s) (hK11 : 0 ≤ K11) :
    N ^ 2 + N * N ^ (s + 2) * (N ^ K11 + 1) * N + 1 ≤ 4 * N ^ (s + 4 + K11) ∧
    N ^ K * (N ^ 2 + N * N ^ (s + 2) * (N ^ K11 + 1) * N) ≤ 3 * N ^ (K + s + 4 + K11) := by
  have hN0 : 0 < N := by linarith
  have e1 : N * N ^ (s + 2) * N = N ^ (s + 4) := by
    rw [show s + 4 = 1 + (s + 2) + 1 by ring, Real.rpow_add hN0 (1 + (s + 2)) 1,
      Real.rpow_add hN0 1 (s + 2), Real.rpow_one]
  have e2 : N ^ (s + 4) * N ^ K11 = N ^ (s + 4 + K11) := (Real.rpow_add hN0 _ _).symm
  have e3 : N * N ^ (s + 2) * (N ^ K11 + 1) * N = N ^ (s + 4 + K11) + N ^ (s + 4) := by
    rw [← e2, ← e1]; ring
  have hA : N ^ (s + 4) ≤ N ^ (s + 4 + K11) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hB : N ^ 2 ≤ N ^ (s + 4 + K11) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  have hC : 1 ≤ N ^ (s + 4 + K11) := Real.one_le_rpow hN (by linarith)
  rw [e3]
  refine ⟨by linarith, ?_⟩
  rw [show K + s + 4 + K11 = K + (s + 4 + K11) by ring, Real.rpow_add hN0 K (s + 4 + K11)]
  have : 0 ≤ N ^ K := by positivity
  nlinarith

/-- The budget conditions `eL, eNY, ebud, eZ` of `mixedQ_typeI_long` and the bound of its
high-word error term. -/
theorem mixedQ_sizes_bud {N Y ζ K K11 c' Q C : ℝ} (s : ℝ) (hY : 1 ≤ Y) (hNY : N = Y ^ ζ)
    (hζ : 0 < ζ) (hζK : ζ * K11 ≤ 1 - c') (hζ2 : 2 * ζ ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hK11 : 0 ≤ K11) (hev : 4 * Y ^ (ζ * (K + s + 6 + K11)) ≤ Y ^ (1 / 4 : ℝ))
    (hQ : Q ≤ N) (hQ1 : 1 ≤ Q) (hC : 0 ≤ C) :
    N ^ K11 ≤ Y ^ (1 - c') ∧ N ^ 2 ≤ Y ∧
    N ^ K * (N ^ 2 + N * N ^ (s + 2) * (N ^ K11 + 1) * N) ≤ N ^ (-2 : ℝ) * Y ∧
    N ^ 2 + N * N ^ (s + 2) * (N ^ K11 + 1) * N + 1 ≤ Y ∧
    N ^ K * (N ^ 2 + N * N ^ (s + 2) * (N ^ K11 + 1) * N) *
      (C * Q * Y ^ (1 / 100 : ℝ) + 5) / Y ≤ (C + 5) * Y ^ (-(1 / 2 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hNY]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hpow : ∀ a : ℝ, N ^ a = Y ^ (ζ * a) := fun a => by
    rw [hNY, ← Real.rpow_mul hY0.le]
  obtain ⟨hZ1, hZ2⟩ := mixedQ_Zb_le hN1 s K K11 hs hK11
  have hW : 4 * N ^ (K + s + 6 + K11) ≤ Y ^ (1 / 4 : ℝ) := by rw [hpow]; exact hev
  have hY4 : Y ^ (1 / 4 : ℝ) ≤ Y := by
    calc Y ^ (1 / 4 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = Y := Real.rpow_one Y
  have hW0 : 0 ≤ N ^ (K + s + 6 + K11) := by positivity
  have e2 : N ^ (K + s + 4 + K11) = N ^ (K + s + 6 + K11) * N ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hNm2 : 0 < N ^ (-2 : ℝ) := by positivity
  have hNm2N : N ^ (-2 : ℝ) * N ≤ 1 := by
    rw [show N ^ (-2 : ℝ) * N = N ^ (-1 : ℝ) by
      rw [show (-1 : ℝ) = -2 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le hY hζK
  · have : N ^ 2 = Y ^ (ζ * 2) := by rw [← hpow, ← Real.rpow_natCast]; norm_num
    rw [this]
    calc Y ^ (ζ * 2) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one Y
  · rw [e2] at hZ2
    have h3 : 3 * N ^ (K + s + 6 + K11) ≤ Y := by linarith
    calc _ ≤ 3 * (N ^ (K + s + 6 + K11) * N ^ (-2 : ℝ)) := hZ2
      _ = (3 * N ^ (K + s + 6 + K11)) * N ^ (-2 : ℝ) := by ring
      _ ≤ Y * N ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right h3 hNm2.le
      _ = N ^ (-2 : ℝ) * Y := by ring
  · have : N ^ (s + 4 + K11) ≤ N ^ (K + s + 6 + K11) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  · rw [e2] at hZ2
    obtain ⟨T, hT⟩ : ∃ T, T = N ^ K * (N ^ 2 + N * N ^ (s + 2) * (N ^ K11 + 1) * N) := ⟨_, rfl⟩
    rw [← hT] at hZ2 ⊢
    have hT0 : 0 ≤ T := by
      rw [hT]
      have : 0 ≤ N ^ (s + 2) := by positivity
      have : 0 ≤ N ^ K11 := by positivity
      positivity
    have hYc : 1 ≤ Y ^ (1 / 100 : ℝ) := Real.one_le_rpow hY (by norm_num)
    have hTN : T * N ≤ 3 * N ^ (K + s + 6 + K11) := by
      calc T * N ≤ 3 * (N ^ (K + s + 6 + K11) * N ^ (-2 : ℝ)) * N :=
            mul_le_mul_of_nonneg_right hZ2 hN0.le
        _ = 3 * N ^ (K + s + 6 + K11) * (N ^ (-2 : ℝ) * N) := by ring
        _ ≤ 3 * N ^ (K + s + 6 + K11) * 1 := mul_le_mul_of_nonneg_left hNm2N (by positivity)
        _ = 3 * N ^ (K + s + 6 + K11) := mul_one _
    have h1 : C * Q * Y ^ (1 / 100 : ℝ) + 5 ≤ (C + 5) * N * Y ^ (1 / 100 : ℝ) := by
      have a : C * Q ≤ C * N := mul_le_mul_of_nonneg_left hQ hC
      have b : (5 : ℝ) ≤ 5 * N * Y ^ (1 / 100 : ℝ) := by
        have : (1 : ℝ) ≤ N * Y ^ (1 / 100 : ℝ) := one_le_mul_of_one_le_of_one_le hN1 hYc
        linarith
      have c : C * Q * Y ^ (1 / 100 : ℝ) ≤ C * N * Y ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right a (by positivity)
      linarith
    have h2 : T * (C * Q * Y ^ (1 / 100 : ℝ) + 5) ≤
        (C + 5) * Y ^ (1 / 4 : ℝ) * Y ^ (1 / 100 : ℝ) := by
      calc T * (C * Q * Y ^ (1 / 100 : ℝ) + 5) ≤ T * ((C + 5) * N * Y ^ (1 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hT0
        _ = (C + 5) * (T * N) * Y ^ (1 / 100 : ℝ) := by ring
        _ ≤ (C + 5) * Y ^ (1 / 4 : ℝ) * Y ^ (1 / 100 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : Y ^ (1 / 4 : ℝ) * Y ^ (1 / 100 : ℝ) / Y = Y ^ (-(74 / 100 : ℝ)) := by
      rw [← Real.rpow_add hY0, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hY0]
      norm_num
    have h4 : Y ^ (-(74 / 100 : ℝ)) ≤ Y ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    calc T * (C * Q * Y ^ (1 / 100 : ℝ) + 5) / Y ≤
          (C + 5) * Y ^ (1 / 4 : ℝ) * Y ^ (1 / 100 : ℝ) / Y :=
          div_le_div_of_nonneg_right h2 hY0.le
      _ = (C + 5) * (Y ^ (1 / 4 : ℝ) * Y ^ (1 / 100 : ℝ) / Y) := by ring
      _ = (C + 5) * Y ^ (-(74 / 100 : ℝ)) := by rw [e3]
      _ ≤ (C + 5) * Y ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h4 (by linarith)

/-- The window conditions `eHJ, eJJ, ecov` of `mixedQ_typeI_long`. -/
theorem mixedQ_sizes_win {N Y X ζ Lstar Q CR : ℝ} (s : ℕ) (hY : 1 ≤ Y) (hNY : N = Y ^ ζ)
    (hζ : 0 < ζ) (hYX : Y ≤ X) (hXY : X ≤ Y ^ (4 / 3 : ℝ)) (hQ : Q ≤ N) (hQ0 : 0 ≤ Q)
    (hζs : ζ * ((s : ℝ) + 4) ≤ s - 1 / 100) (hL : 4 * (s : ℝ) / 3 ≤ ζ * Lstar)
    (hCR : 0 ≤ CR) (hev : (CR * 2 ^ s + 1) * Y ^ (4 * (s : ℝ) / 3) ≤ Y ^ (ζ * Lstar)) :
    Q * N ^ ((s : ℝ) + 3) ≤ X ^ s * Y ^ (-(1 / 100 : ℝ)) ∧
    X ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ N ^ Lstar ∧ CR * (2 * X) ^ s < N ^ Lstar := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hNY]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hpow : ∀ a : ℝ, N ^ a = Y ^ (ζ * a) := fun a => by
    rw [hNY, ← Real.rpow_mul hY0.le]
  have hXs : X ^ s ≤ Y ^ (4 * (s : ℝ) / 3) := by
    calc X ^ s ≤ (Y ^ (4 / 3 : ℝ)) ^ s := pow_le_pow_left₀ (by linarith) hXY s
      _ = Y ^ (4 * (s : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
  have hYs : Y ^ (4 * (s : ℝ) / 3) ≤ N ^ Lstar := by
    rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le hY hL
  have hY100 : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hY100' : 0 < Y ^ (-(1 / 100 : ℝ)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Q * N ^ ((s : ℝ) + 3) ≤ N ^ ((s : ℝ) + 4) := by
      rw [show (s : ℝ) + 4 = 1 + ((s : ℝ) + 3) by ring, Real.rpow_add hN0 1 ((s : ℝ) + 3),
        Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hQ (by positivity)
    have h2 : N ^ ((s : ℝ) + 4) ≤ Y ^ ((s : ℝ) - 1 / 100) := by
      rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le hY hζs
    have h3 : Y ^ ((s : ℝ) - 1 / 100) = Y ^ s * Y ^ (-(1 / 100 : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hY0, Real.rpow_natCast]
    have h4 : Y ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ X ^ s * Y ^ (-(1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY0.le hYX s) hY100'.le
    linarith
  · have : X ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ X ^ s := by
      have : 0 ≤ X ^ s := pow_nonneg (by linarith) s
      nlinarith
    linarith
  · have hY43 : 0 < Y ^ (4 * (s : ℝ) / 3) := by positivity
    have h1 : CR * (2 * X) ^ s ≤ CR * 2 ^ s * Y ^ (4 * (s : ℝ) / 3) := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hXs (by positivity)
    have h2 : (CR * 2 ^ s + 1) * Y ^ (4 * (s : ℝ) / 3) ≤ N ^ Lstar := by
      rw [hpow]; exact hev
    nlinarith

/-- The grid conditions `egb1, egb2` of `mixedQ_typeI_long` (`η = ζ₁`). -/
theorem mixedQ_sizes_gb {N Y X ζ ε Q lc Bp c' : ℝ} (s m₁ : ℕ) (hY : 1 ≤ Y) (hNY : N = Y ^ ζ)
    (hζ : 0 < ζ) (hXY : X = m₁ * Y) (hs : 1 ≤ s) (hQ1 : 1 ≤ Q) (hQε : Q ≤ N ^ ε)
    (hε : 0 < ε) (hε4 : 4 * ε ≤ 1) (hlc0 : 0 ≤ lc) (elc : lc ≤ N ^ (1 / 2000 : ℝ))
    (ems : (m₁ : ℝ) ^ s ≤ N ^ (1 / 2000 : ℝ)) (hBp : 0 ≤ Bp)
    (hev : 8 * Bp * Y ^ (ζ * (1 / 2000 + 5 * ε) + s - 1 / 100) ≤ Y ^ ((1 - c') * ((s : ℝ) - ζ))) :
    2 * Q ^ 5 * (lc * (m₁ : ℝ) ^ s) * Y ^ ζ ≤ 4 * N ^ ((s : ℝ) + 3) * Q ∧
    8 * (X ^ s * Y ^ (-(1 / 100 : ℝ))) * Q ^ 5 * Bp ≤ Y ^ ((1 - c') * ((s : ℝ) - ζ)) := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hNY]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hpow : ∀ a : ℝ, N ^ a = Y ^ (ζ * a) := fun a => by
    rw [hNY, ← Real.rpow_mul hY0.le]
  have hQ0 : 0 ≤ Q := by linarith
  have hQ4 : Q ^ 4 ≤ N := by
    calc Q ^ 4 ≤ (N ^ ε) ^ 4 := pow_le_pow_left₀ hQ0 hQε 4
      _ = N ^ (ε * 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one N
  have hms0 : 0 ≤ (m₁ : ℝ) ^ s := by positivity
  refine ⟨?_, ?_⟩
  · have hYζ : Y ^ ζ = N := hNY.symm
    rw [hYζ]
    have h1 : lc * (m₁ : ℝ) ^ s ≤ N ^ (1 / 1000 : ℝ) := by
      have := mul_le_mul elc ems hms0 (by positivity)
      rwa [← Real.rpow_add hN0, show (1 / 2000 : ℝ) + 1 / 2000 = 1 / 1000 by norm_num] at this
    have h2 : N ^ (1 / 1000 : ℝ) * N * N ≤ 2 * N ^ ((s : ℝ) + 3) := by
      have e : N ^ (1 / 1000 : ℝ) * N * N = N ^ ((1 / 1000 : ℝ) + 1 + 1) := by
        rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
      rw [e]
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have : N ^ ((1 / 1000 : ℝ) + 1 + 1) ≤ N ^ ((s : ℝ) + 3) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have : 0 ≤ N ^ ((s : ℝ) + 3) := by positivity
      linarith
    calc 2 * Q ^ 5 * (lc * (m₁ : ℝ) ^ s) * N = 2 * Q * (Q ^ 4 * (lc * (m₁ : ℝ) ^ s) * N) := by
          ring
      _ ≤ 2 * Q * (N * N ^ (1 / 1000 : ℝ) * N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hN0.le
          exact mul_le_mul hQ4 h1 (by positivity) hN0.le
      _ = 2 * Q * (N ^ (1 / 1000 : ℝ) * N * N) := by ring
      _ ≤ 2 * Q * (2 * N ^ ((s : ℝ) + 3)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * N ^ ((s : ℝ) + 3) * Q := by ring
  · have hXs : X ^ s ≤ N ^ (1 / 2000 : ℝ) * Y ^ s := by
      rw [hXY, mul_pow]; exact mul_le_mul_of_nonneg_right ems (by positivity)
    have hQ5 : Q ^ 5 ≤ N ^ (5 * ε) := by
      calc Q ^ 5 ≤ (N ^ ε) ^ 5 := pow_le_pow_left₀ hQ0 hQε 5
        _ = N ^ (5 * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
    have e : N ^ (1 / 2000 : ℝ) * Y ^ s * Y ^ (-(1 / 100 : ℝ)) * N ^ (5 * ε) =
        Y ^ (ζ * (1 / 2000 + 5 * ε) + s - 1 / 100) := by
      rw [hpow, hpow, ← Real.rpow_natCast, ← Real.rpow_add hY0, ← Real.rpow_add hY0,
        ← Real.rpow_add hY0]
      ring_nf
    have hY100 : 0 < Y ^ (-(1 / 100 : ℝ)) := by positivity
    calc 8 * (X ^ s * Y ^ (-(1 / 100 : ℝ))) * Q ^ 5 * Bp =
          8 * Bp * (X ^ s * Y ^ (-(1 / 100 : ℝ)) * Q ^ 5) := by ring
      _ ≤ 8 * Bp * (N ^ (1 / 2000 : ℝ) * Y ^ s * Y ^ (-(1 / 100 : ℝ)) * N ^ (5 * ε)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hQ5 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hXs hY100.le
      _ = 8 * Bp * Y ^ (ζ * (1 / 2000 + 5 * ε) + s - 1 / 100) := by rw [e]
      _ ≤ _ := hev

end GelfondSarnak.LocalLaws
