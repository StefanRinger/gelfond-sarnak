import GelfondSarnak.PisotNumeration.CNegSCell
import GelfondSarnak.PisotNumeration.CSmp3RootI

/-!
# Case (B) sampling: the root test at the negative labels in Type I

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), "the root test": at a negative
label `b = −(r−1)W`, `r ≥ H_-`, the row `k q_b(1) = φ_{(r−1)W}(k)` (`cnegS_cupRow_upV`) is at most
`|k| ρ^{(H_- −1)W} ≤ |k| N^{-1}` (`cnegS_rho_pow_le`), so in Type I (multiplier `≤ N^{1/100}`)
the sum is small and the target term `ℓ α_*` dominates, as at the positive labels
(`cnegS_root_typeI`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Finset Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `k · q_{−j}(1) = φ_j(k)`. -/
theorem cnegS_cupRow_upV (k : Fin (dimP β) → ℤ) (j : ℕ) :
    cupRow k (cnegUpV β j) = (cnegFreq β k j).re := by
  have h := cnegS_upV_eq (β := β) 1 j
  simp only [Int.cast_one, one_mul] at h
  have hc : cupRow k (cnegUpV β j) = dotR k (cnegUpV β j) := rfl
  rw [hc, show cnegUpV β j = fun m => cnegUpV β j m from rfl, h]
  have hsplit : dotR k (fun m => cnegPt β j 1 m + (cnegSIntPart (β := β) 1 j m : ℝ)) =
      dotR k (cnegPt β j 1) + dotR k (fun m => (cnegSIntPart (β := β) 1 j m : ℝ)) := by
    unfold dotR; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  rw [hsplit, cnegS_dot_negPt]
  have hint : dotR k (fun m => (cnegSIntPart (β := β) 1 j m : ℝ)) =
      ((k ᵥ* (calgA β ^ j)) (calgIdx0 β) : ℝ) := by
    unfold dotR cnegSIntPart
    have e : (∑ m, (k m : ℝ) * ((calgA β ^ j *ᵥ fun m => if m = calgIdx0 β then (1 : ℤ) else 0) m
        : ℝ)) = ((k ⬝ᵥ (calgA β ^ j *ᵥ fun m => if m = calgIdx0 β then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      unfold dotProduct; push_cast; rfl
    rw [e, dotProduct_mulVec]
    congr 1
    unfold dotProduct
    rw [Finset.sum_eq_single (calgIdx0 β)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hint]
  ring

/-- Paper, c:pisot-lower: `ρ^{(H_- − 1)W} ≤ N^{−1}`. -/
theorem cnegS_rho_pow_le (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) ≤ N ^ (-1 : ℝ) := by
  obtain ⟨N₀, hN₀1, hpow⟩ := csmp3_pow_facts hP hε 0
  refine ⟨N₀, hN₀1, fun N hN => ?_⟩
  obtain ⟨-, -, -, -, -, hQ1, -, -⟩ := hpow N hN
  have hβ : 1 < β := hP.2.1
  have hb0 : 0 < β := by linarith
  have hN0 : 0 < N := by linarith
  have hρ0 := csep_rho_pos hP hd
  have hν := csep_nu_pos hP hd
  set Q := csampQ β ε N with hQ
  set W := csampW β ε N with hW
  set ν := csampNu β with hνd
  set H := cnegHm β ε N with hH
  have hQ0 : 0 < Q := by linarith
  -- ρ = β^{−ν}
  have hρ : csampRho β = β ^ (-ν) := by
    rw [hνd, csampNu, Real.rpow_neg hb0.le, Real.rpow_logb hb0 hβ.ne' (by positivity)]
    field_simp
  have hpow1 : csampRho β ^ ((H - 1) * W) = Q ^ (-(ν * ((H - 1 : ℕ) : ℝ))) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, hQ, csampQ, ← Real.rpow_natCast β W,
      ← Real.rpow_mul hb0.le]
    congr 1
    push_cast
    ring
  have hlog : Real.logb Q N ≤ ν * ((H - 1 : ℕ) : ℝ) := by
    have h1 : Real.logb Q N / ν ≤ ((H - 1 : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (Real.logb Q N / ν)
      have : ((H - 1 : ℕ) : ℝ) = (⌈Real.logb Q N / ν⌉₊ : ℝ) + 2 := by
        rw [hH, cnegHm]; push_cast [show ⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ + 3 - 1 =
          ⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ + 2 by omega]; ring
      rw [this]; linarith
    rw [div_le_iff₀ hν] at h1
    linarith
  rw [hpow1]
  calc Q ^ (-(ν * ((H - 1 : ℕ) : ℝ))) ≤ Q ^ (-Real.logb Q N) :=
        Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith)
    _ = N ^ (-1 : ℝ) := by
        rw [Real.rpow_neg hQ0.le, Real.rpow_logb hQ0 hQ1.ne' hN0, Real.rpow_neg_one]

/-- Paper: c:arithmetic-sampling, case (B): the root test at the negative labels in Type I
(one group, multiplier `λ` with `λ_min ≤ |λ| ≤ N^{1/100}`). -/
theorem cnegS_root_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) {lmin : ℝ} (hl : 0 < lmin) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ sh : CSampLocalShape β, sh.ng = 1 →
      (dimP β : ℝ) * sh.υ ≤ 1 / 100 → ∀ D : CSampLocalDatum sh,
        lmin ≤ |D.lead sh.g₀| → |D.lead sh.g₀| ≤ N ^ (1 / 100 : ℝ) →
        CNegRootTest sh ε N D := by
  have hc1 : ((1 : Fld β) : ℝ) ≠ 0 := by simp
  obtain ⟨N₁, hN₁1, hΛ⟩ := csmp3_Lambda_bounds hP hc1 hε hε1
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₃, -, hrho⟩ := cnegS_rho_pow_le hP hd hε
  have hM0 := cnegS_dualM_nonneg (β := β)
  have ev := (eventually_ge_atTop (max (max N₁ N₂) N₃)).and <|
    (csamp_ev_mul_le (2 / lmin) (p := -(1 / 2 : ℝ)) (q := -(1 / 4)) (by norm_num)).and <|
    (csamp_ev_mul_le 3 (p := 1 / 100 + -(1 / 6 : ℝ)) (q := 0) (by norm_num)).and
    (csamp_ev_mul_le (2 * (cnegSDualM β + 1) / lmin) (p := 1 / 100 + 1 / 100 + -1)
      (q := -(1 / 4)) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hng hdυ D hl1 hl2 => ?_⟩
  obtain ⟨hNm, e1, e2, e3⟩ := hN₀ N hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNm
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNm
  have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) hNm
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, hHW, -⟩ := hpow N hN2
  have hρ0 := (csep_rho_pos hP hd).le
  have hρ1 := (csep_rho_lt_one hP hd).le
  intro i r hr _ k hk ℓ hℓ0 hℓ
  have hi : i = sh.g₀ := Fin.ext (by have := i.2; have := sh.g₀.2; omega)
  subst hi
  -- the target term
  obtain ⟨hlo, hup⟩ := hΛ N hN1 sh.υ sh.υ_pos.le hdυ _ hHW 0 le_rfl zero_le_one k ℓ hk hℓ0 hℓ
  set T := (-(1 / ((1 : Fld β) : ℝ)) / β ^ csampRstar β ε N) * xiF β ℓ with hT
  have hT' : T + 0 * ((-(1 / ((1 : Fld β) : ℝ)) / β ^ (csampH β ε N * csampW β ε N)) *
      xiF β k) = T := by ring
  rw [hT'] at hlo hup
  -- the negative-label term
  set φ := (cnegFreq β k ((r - 1) * csampW β ε N)).re with hφ
  have hkn : ‖k‖ ≤ N ^ sh.υ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
    rw [Int.norm_eq_abs]; exact hk m
  have hφb : |φ| ≤ N ^ sh.υ * cnegSDualM β * N ^ (-1 : ℝ) := by
    have h1 : |φ| ≤ ‖cnegFreq β k ((r - 1) * csampW β ε N)‖ := Complex.abs_re_le_norm _
    have h2 := cnegS_freq_upper hP hd k ((r - 1) * csampW β ε N)
    have h3 : csampRho β ^ ((r - 1) * csampW β ε N) ≤
        csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) :=
      pow_le_pow_of_le_one hρ0 hρ1 (Nat.mul_le_mul_right _ (by omega))
    have h4 := hrho N hN3
    calc |φ| ≤ ‖k‖ * cnegSDualM β * csampRho β ^ ((r - 1) * csampW β ε N) := h1.trans h2
      _ ≤ N ^ sh.υ * cnegSDualM β * N ^ (-1 : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hkn hM0) (h3.trans h4) (by positivity)
            (by positivity)
  have hυ1 : N ^ sh.υ ≤ N ^ (1 / 100 : ℝ) := by
    have : sh.υ ≤ 1 / 100 := by
      have hd1 : (1 : ℝ) ≤ dimP β := by exact_mod_cast (show 1 ≤ dimP β by omega)
      nlinarith [sh.υ_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) this
  -- the expression
  have hexpr : ((1 : ℕ) : ℝ) ^ sh.s * (cupRow k (fun m => D.lead sh.g₀ *
      cnegUpV β ((r - 1) * csampW β ε N) m) + cupRow ℓ (fun m => D.lead sh.g₀ *
        csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1 m)) =
      D.lead sh.g₀ * T + D.lead sh.g₀ * φ := by
    have h1 : cupRow k (fun m => D.lead sh.g₀ * cnegUpV β ((r - 1) * csampW β ε N) m) =
        D.lead sh.g₀ * φ := by
      rw [hφ, ← cnegS_cupRow_upV]
      unfold cupRow; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [h1, csmp3_cupRow_pt, hT]
    simp only [Nat.cast_one, one_pow, one_mul]
    ring
  rw [hexpr]
  have hlead0 : 0 ≤ |D.lead sh.g₀| := abs_nonneg _
  have hsmallφ : |D.lead sh.g₀ * φ| ≤ lmin * N ^ (-(1 / 4 : ℝ)) / 2 := by
    rw [abs_mul]
    calc |D.lead sh.g₀| * |φ| ≤ N ^ (1 / 100 : ℝ) * (N ^ (1 / 100 : ℝ) * cnegSDualM β *
          N ^ (-1 : ℝ)) := by
          refine mul_le_mul hl2 (hφb.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hυ1 hM0) (by positivity)
      _ = cnegSDualM β * N ^ (1 / 100 + 1 / 100 + -1 : ℝ) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring
      _ ≤ (cnegSDualM β + 1) * N ^ (1 / 100 + 1 / 100 + -1 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ lmin * N ^ (-(1 / 4 : ℝ)) / 2 := by
          have h1 : 2 * (cnegSDualM β + 1) / lmin * N ^ (1 / 100 + 1 / 100 + -1 : ℝ) * lmin =
              2 * ((cnegSDualM β + 1) * N ^ (1 / 100 + 1 / 100 + -1 : ℝ)) := by
            field_simp
          nlinarith [mul_le_mul_of_nonneg_right e3 hl.le]
  have hTlo : lmin * N ^ (-(1 / 4 : ℝ)) ≤ |D.lead sh.g₀ * T| := by
    rw [abs_mul]; exact mul_le_mul hl1 hlo (by positivity) hlead0
  have hTup : |D.lead sh.g₀ * T| ≤ N ^ (1 / 100 + -(1 / 6) : ℝ) := by
    rw [abs_mul, Real.rpow_add hN0]
    exact mul_le_mul hl2 hup (abs_nonneg _) (by positivity)
  have hlmin : lmin * N ^ (-(1 / 4 : ℝ)) ≤ N ^ (1 / 100 + -(1 / 6) : ℝ) := hTlo.trans hTup
  have hE1 : |D.lead sh.g₀ * T + D.lead sh.g₀ * φ| ≤ 1 / 2 := by
    have := abs_add_le (D.lead sh.g₀ * T) (D.lead sh.g₀ * φ)
    rw [Real.rpow_zero] at e2
    linarith
  rw [GelfondSarnak.TestGeometry.circleNorm_eq_abs_of_abs_le_half hE1]
  have hE2 : |D.lead sh.g₀ * T| - |D.lead sh.g₀ * φ| ≤
      |D.lead sh.g₀ * T + D.lead sh.g₀ * φ| := by
    have := abs_sub_abs_le_abs_sub (D.lead sh.g₀ * T) (-(D.lead sh.g₀ * φ))
    rwa [abs_neg, sub_neg_eq_add] at this
  have h2 : N ^ (-(1 / 2 : ℝ)) ≤ lmin * N ^ (-(1 / 4 : ℝ)) / 2 := by
    have : 2 / lmin * N ^ (-(1 / 2 : ℝ)) * lmin = 2 * N ^ (-(1 / 2 : ℝ)) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right e1 hl.le]
  linarith

end GelfondSarnak.PisotNumeration
