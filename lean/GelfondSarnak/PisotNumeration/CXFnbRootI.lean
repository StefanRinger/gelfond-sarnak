import GelfondSarnak.PisotNumeration.CXFnbTarget

/-!
# The root test with the negative target in Type I

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests": "Use the
physical lift `α_* = β^{-R_{*,-}} ω`. Multiply a near-integer relation by `B_0` before replacing
a negative-height lift by its stable representative; the added coefficient is integral. An upper
row has size `O(N^{-1+υ})` in that representative, while the target lies between `N^{-.23}` and
`N^{-.17}`. In Type I, `m_1^s ≤ N^{1/1000}` preserves domination without wrap."

Here the leading coefficient is `C = a_s m^s / B_p`; after multiplication by `B_p` the tested
number is `a_s m^s (U + φ_{j_*}(ℓ))` modulo `ℤ` (`cxfnb_circle_ge`), with the upper term `U`
(`|U| ≤ N^{-1/2}`) and the target term `φ_{j_*}(ℓ)` between `N^{-.22}` and `N^{-.18}`.

* `cxfnb_root_core`: the arithmetic of this domination.
* `cxfnb_root_typeI`: every sampled datum of Type I passes `CXFnwRootTest` once `υ ≤ υ₀`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The domination of the target term in Type I, after clearing the denominator `B_p`. -/
theorem cxfnb_root_core {Bp : ℕ} (hBp : 0 < Bp) {N : ℝ} (hN1 : 1 ≤ N) (A : ℤ) (hA : A ≠ 0)
    (hAN : |(A : ℝ)| ≤ Bp * N ^ (2 / 1000 : ℝ)) (U φ : ℝ) (n : ℤ)
    (hU : |U| ≤ N ^ (-(1 / 2 : ℝ))) (hφl : N ^ (-(22 / 100 : ℝ)) ≤ |φ|)
    (hφu : |φ| ≤ N ^ (-(18 / 100 : ℝ)))
    (e1 : 4 * (Bp : ℝ) * N ^ (2 / 1000 + -(18 / 100) : ℝ) ≤ 1)
    (e2 : 2 * (Bp : ℝ) * N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(22 / 100 : ℝ))) :
    N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((A : ℝ) / Bp * U + (A : ℝ) / Bp * (φ - n)) := by
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hB1 : (1 : ℝ) ≤ Bp := by exact_mod_cast hBp
  have hN0 : 0 < N := by linarith
  have h := cxfnb_circle_ge hBp A A n U φ
  have hA1 : (1 : ℝ) ≤ |(A : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
  have h12 : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(22 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h18 : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(18 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hlo : N ^ (-(22 / 100 : ℝ)) / 2 ≤ |φ + U| := by
    have := abs_sub_abs_le_abs_sub φ (-U)
    rw [abs_neg, sub_neg_eq_add] at this
    have : 2 * N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(22 / 100 : ℝ)) := by nlinarith
    linarith
  have hup : |φ + U| ≤ 2 * N ^ (-(18 / 100 : ℝ)) := by
    have := abs_add_le φ U; linarith
  have e : (A : ℝ) * φ + (A : ℝ) * U = (A : ℝ) * (φ + U) := by ring
  rw [e] at h
  have hsmall : |(A : ℝ) * (φ + U)| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |(A : ℝ)| * |φ + U| ≤ (Bp * N ^ (2 / 1000 : ℝ)) * (2 * N ^ (-(18 / 100 : ℝ))) :=
          mul_le_mul hAN hup (abs_nonneg _) (by positivity)
      _ = 2 * Bp * N ^ (2 / 1000 + -(18 / 100) : ℝ) := by rw [Real.rpow_add hN0]; ring
      _ ≤ 1 / 2 := by linarith
  rw [GelfondSarnak.TestGeometry.circleNorm_eq_abs_of_abs_le_half hsmall, abs_mul] at h
  have h3 : N ^ (-(22 / 100 : ℝ)) / 2 ≤ |(A : ℝ)| * |φ + U| :=
    hlo.trans (le_mul_of_one_le_left (abs_nonneg _) hA1)
  have h4 : N ^ (-(22 / 100 : ℝ)) / (2 * Bp) ≤ |(A : ℝ)| * |φ + U| / Bp := by
    rw [div_le_div_iff₀ (by positivity) hB0]; nlinarith
  have h5 : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(22 / 100 : ℝ)) / (2 * Bp) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- Paper: c:negative-window, "Arithmetic root and slope tests", Type I: with `υ ≤ υ₀`
(`υ₀` from `cxfnb_target_lower`), every sampled datum of one group with `|a_s| ≤ B_p N^{1/1000}`
and `|m|^s ≤ N^{1/1000}` passes the root test with the negative target, at the positive and
the negative upper labels. -/
theorem cxfnb_root_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β) :
    ∃ υ₀ : ℝ, 0 < υ₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∀ Bp : ℕ, 0 < Bp →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ sh : CSampLocalShape β, sh.ng = 1 → sh.υ ≤ υ₀ →
        (dimP β : ℝ) * sh.υ ≤ 1 / 100 → ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        |(pp.a sh.s : ℝ)| ≤ Bp * N ^ (1 / 1000 : ℝ) →
        |(pp.mm sh.g₀ : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ) →
        ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u), CXFnwRootTest sh ε N (csmp2Datum pp y u hu) := by
  obtain ⟨υ₀, hυ₀, hlow⟩ := cxfnb_target_lower hP hd hF
  refine ⟨υ₀, hυ₀, fun ε hε hε1 Bp hBp => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hlow ε hε hε1
  obtain ⟨N₂, hN₂⟩ := cxfnb_target_upper hP hd hε hε1
  obtain ⟨N₃, -, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₄, -, hrho⟩ := cnegS_rho_pow_le hP hd hε
  obtain ⟨cT, CT, hcT, hCT, hTD⟩ := calg_trace_dual_real (β := β)
  have hM0 := cnegS_dualM_nonneg (β := β)
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have ev := (eventually_ge_atTop (max (max N₁ N₂) (max (max N₃ N₄) 1))).and <|
    (csamp_ev_mul_le (4 * (Bp : ℝ)) (p := (2 / 1000 + -(18 / 100) : ℝ)) (q := 0)
      (by norm_num)).and <|
    (csamp_ev_mul_le (2 * (Bp : ℝ)) (p := (-(1 / 2) : ℝ)) (q := -(22 / 100))
      (by norm_num)).and <|
    (csamp_ev_mul_le CT (p := (1 / 100 + -1 : ℝ)) (q := -(1 / 2)) (by norm_num)).and
    (csamp_ev_mul_le (cnegSDualM β) (p := (1 / 100 + -1 : ℝ)) (q := -(1 / 2)) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hng hυ0 hdυ pp hpB hasz hmms y u hu => ?_⟩
  obtain ⟨hNm, e1, e2, e3, e4⟩ := hN₀ N hN
  rw [Real.rpow_zero] at e1
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNm
  have hNN₃ : N₃ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hNm
  have hNN₄ : N₄ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hNm
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNm
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, hHW, -⟩ := hpow N hNN₃
  have hd1 : (1 : ℝ) ≤ dimP β := by exact_mod_cast (show 1 ≤ dimP β by omega)
  have hυ100 : sh.υ ≤ 1 / 100 := by nlinarith [sh.υ_pos]
  -- the leading coefficient `A / B_p`
  set A : ℤ := pp.a sh.s * pp.mm sh.g₀ ^ sh.s with hAdef
  have hA0 : A ≠ 0 := mul_ne_zero pp.lead_ne (pow_ne_zero _ (pp.mm_ne _))
  have hAN : |(A : ℝ)| ≤ Bp * N ^ (2 / 1000 : ℝ) := by
    rw [hAdef]; push_cast
    rw [abs_mul, abs_pow]
    calc |(pp.a sh.s : ℝ)| * |(pp.mm sh.g₀ : ℝ)| ^ sh.s
        ≤ (Bp * N ^ (1 / 1000 : ℝ)) * N ^ (1 / 1000 : ℝ) :=
          mul_le_mul hasz hmms (by positivity) (by positivity)
      _ = Bp * N ^ (2 / 1000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN0]; norm_num
  have hlead : ∀ i, (csmp2Datum pp y u hu).lead i = (A : ℝ) / Bp := by
    intro i
    have hi : i = sh.g₀ := Fin.ext (by have := i.2; have := sh.g₀.2; omega)
    subst hi
    change (pp.a sh.s : ℝ) / pp.Bp * (pp.mm sh.g₀ : ℝ) ^ sh.s = _
    rw [hpB, hAdef]; push_cast; ring
  -- the common core
  have core : ∀ (k ℓ : Fin (dimP β) → ℤ) (U : ℝ), |U| ≤ N ^ (-(1 / 2 : ℝ)) → ℓ ≠ 0 →
      (∀ m, |(ℓ m : ℝ)| ≤ N ^ sh.υ) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm ((A : ℝ) / Bp * U + (A : ℝ) / Bp *
        ((cnegFreq β ℓ (cxfnwStar β ε N)).re -
          ((ℓ ᵥ* (calgA β ^ cxfnwStar β ε N)) (calgIdx0 β) : ℤ))) := by
    intro k ℓ U hU hℓ0 hℓ
    have hℓn : ‖ℓ‖ ≤ N ^ sh.υ := csmp3_norm_le (by positivity) hℓ
    have hℓ1 : (‖ℓ‖ : ℝ) ≤ N ^ υ₀ := hℓn.trans (Real.rpow_le_rpow_of_exponent_le hN1 hυ0)
    have hℓ2 : (‖ℓ‖ : ℝ) ≤ N ^ (1 / 100 : ℝ) :=
      hℓn.trans (Real.rpow_le_rpow_of_exponent_le hN1 hυ100)
    exact cxfnb_root_core hBp hN1 A hA0 hAN U _ _ hU (hN₁ N hNN₁ ℓ hℓ0 hℓ1) (hN₂ N hNN₂ ℓ hℓ2)
      e1 e2
  constructor
  · -- positive labels
    intro i r hr _ k hk ℓ hℓ0 hℓ
    rw [hlead i, hlead sh.g₀, cxfnb_cupRow_pos, cxfnb_cupRow_negPt]
    simp only [Nat.cast_one, one_pow, one_mul]
    have hkn : ‖k‖ ≤ N ^ (1 / 100 : ℝ) := (csmp3_norm_le (by positivity) hk).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 hυ100)
    have hb : N ≤ β ^ ((r + 1) * csampW β ε N) :=
      hHW.trans (pow_le_pow_right₀ hP.2.1.le (Nat.mul_le_mul_right _ (by omega)))
    have hU : |-(1 / β ^ ((r + 1) * csampW β ε N)) * xiF β k| ≤ N ^ (-(1 / 2 : ℝ)) := by
      have hpos : 0 < β ^ ((r + 1) * csampW β ε N) := pow_pos (by linarith [hP.2.1]) _
      rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hpos]
      have h1 : |xiF β k| ≤ CT * N ^ (1 / 100 : ℝ) :=
        (hTD k).1.trans (mul_le_mul_of_nonneg_left hkn hCT.le)
      calc 1 / β ^ ((r + 1) * csampW β ε N) * |xiF β k|
          ≤ 1 / N * (CT * N ^ (1 / 100 : ℝ)) :=
            mul_le_mul (one_div_le_one_div_of_le hN0 hb) h1 (abs_nonneg _) (by positivity)
        _ = CT * N ^ (1 / 100 + -1 : ℝ) := by
            rw [Real.rpow_add hN0, Real.rpow_neg_one]; field_simp
        _ ≤ N ^ (-(1 / 2 : ℝ)) := e3
    have := core k ℓ _ hU hℓ0 hℓ
    convert this using 2
  · -- negative labels
    intro i r hr _ k hk ℓ hℓ0 hℓ
    rw [hlead i, hlead sh.g₀, cxfnb_cupRow_neg, cxfnb_cupRow_negPt]
    simp only [Nat.cast_one, one_pow, one_mul]
    have hkn : ‖k‖ ≤ N ^ (1 / 100 : ℝ) := (csmp3_norm_le (by positivity) hk).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 hυ100)
    have hU : |(cnegFreq β k ((r - 1) * csampW β ε N)).re| ≤ N ^ (-(1 / 2 : ℝ)) := by
      have hρ0 := (csep_rho_pos hP hd).le
      have hρ1 := (csep_rho_lt_one hP hd).le
      have h1 := Complex.abs_re_le_norm (cnegFreq β k ((r - 1) * csampW β ε N))
      have h2 := cnegS_freq_upper hP hd k ((r - 1) * csampW β ε N)
      have h3 : csampRho β ^ ((r - 1) * csampW β ε N) ≤
          csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) :=
        pow_le_pow_of_le_one hρ0 hρ1 (Nat.mul_le_mul_right _ (by omega))
      have h4 := hrho N hNN₄
      calc |(cnegFreq β k ((r - 1) * csampW β ε N)).re|
          ≤ ‖k‖ * cnegSDualM β * csampRho β ^ ((r - 1) * csampW β ε N) := h1.trans h2
        _ ≤ N ^ (1 / 100 : ℝ) * cnegSDualM β * N ^ (-1 : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hkn hM0) (h3.trans h4)
              (pow_nonneg hρ0 _) (by positivity)
        _ = cnegSDualM β * N ^ (1 / 100 + -1 : ℝ) := by rw [Real.rpow_add hN0]; ring
        _ ≤ N ^ (-(1 / 2 : ℝ)) := e4
    exact core k ℓ _ hU hℓ0 hℓ

end GelfondSarnak.PisotNumeration
