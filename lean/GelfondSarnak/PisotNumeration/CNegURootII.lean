import GelfondSarnak.PisotNumeration.CSmp3RootII
import GelfondSarnak.PisotNumeration.CNegSRootI

/-!
# Case (B) sampling: the root test at the negative labels in Type II

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), Type II (`g = 2`, multipliers
`m_i = B_m + n_i`): the analogue of `csmp3_root_typeII` at the negative upper labels
`b = −(r−1)W`, `H_- ≤ r ≤ m`. The tested number is
`X = λ_2 T(ℓ) + λ_i φ_{(r−1)W}(k)` with `T(ℓ) = ℓ α_*(1)` (`csmp3_Lambda_bounds`) and the
negative frequency `φ_j(k) = k q_{−j}(1)` (`cnegS_cupRow_upV`), which is at most
`N^υ · M_dual · N^{−1}` (`cnegS_freq_upper`, `cnegS_rho_pow_le`). For the distinguished group
`X = A_0 (T + φ) m_2^s`, otherwise `X = A_0 T m_2^s + A_0 m_1^s φ`; in both cases the monomial
count `csmp3_monomial_count` in `m_2` applies, and all but `M² N^{−κ_s/4}` pairs pass.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter GelfondSarnak.Parameters

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The root test at the negative labels for two groups with leading coefficients `λ`,
distinguished group `1`. -/
def cnegU4RootPairN (s : ℕ) (ε N υ Lstar : ℝ) (lam : Fin 2 → ℝ) : Prop :=
  ∀ (i : Fin 2) (r : ℕ), cnegHm β ε N ≤ r → r ≤ csampUpperCount β Lstar ε N →
    CUpRootTest s 1 N υ (fun m => lam i * cnegUpV β ((r - 1) * csampW β ε N) m)
      (fun m => lam 1 * csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1 m)

/-- The pair form of the negative root test gives `CNegRootTest` for two groups. -/
theorem cnegU4_rootTest_of_pair {sh : CSampLocalShape β} (ε N : ℝ)
    (hng : sh.ng = 2) (D : CSampLocalDatum sh) (lam : Fin 2 → ℝ)
    (hlead : ∀ i : Fin sh.ng, D.lead i = lam ⟨i.val, by omega⟩)
    (h : cnegU4RootPairN (β := β) sh.s ε N sh.υ sh.Lstar lam) :
    CNegRootTest sh ε N D := by
  intro i r hr hrm
  have hg : (⟨sh.g₀.val, by omega⟩ : Fin 2) = 1 := Fin.ext (by
    have := sh.g₀_last; simp; omega)
  rw [hlead i, hlead sh.g₀, hg]
  exact h _ r hr hrm

/-- The tested number at a negative label. -/
theorem cnegU4_root_exprN (lam₁ lam₂ : ℝ) (j b' s : ℕ) (k ℓ : Fin (dimP β) → ℤ) :
    ((1 : ℕ) : ℝ) ^ s * (cupRow k (fun m => lam₁ * cnegUpV β j m) +
      cupRow ℓ (fun m => lam₂ * csampPt β ((1 : Fld β) : ℝ) b' 1 m)) =
      lam₂ * ((-(1 / ((1 : Fld β) : ℝ)) / β ^ b') * xiF β ℓ) +
        lam₁ * (cnegFreq β k j).re := by
  have h1 : cupRow k (fun m => lam₁ * cnegUpV β j m) = lam₁ * (cnegFreq β k j).re := by
    rw [← cnegS_cupRow_upV]
    unfold cupRow; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  rw [h1, csmp3_cupRow_pt]
  simp only [Nat.cast_one, one_pow, one_mul]
  ring

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), the root test at the negative labels in Type II:
all but `M² N^{−κ_s/4}` of the multiplier pairs pass. -/
theorem cnegU4_root_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) {A0 : ℝ} (hA0 : A0 ≠ 0) {s : ℕ} (hs : 1 ≤ s) (Lstar : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → (dimP β : ℝ) * υ ≤ csmp3Kappa s / 8 →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ cnegU4RootPairN (β := β) s ε N υ Lstar
            (fun i => A0 * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s))).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s / 4)) := by
  classical
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  set κ := csmp3Kappa s with hκdef
  have hA : 0 < |A0| := abs_pos.mpr hA0
  have hc1 : ((1 : Fld β) : ℝ) ≠ 0 := by simp
  obtain ⟨N₁, hN₁1, hΛ⟩ := csmp3_Lambda_bounds hP hc1 hε hε1
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₃, -, hcnt⟩ := csmp3_monomial_count hs
  obtain ⟨N₄, -, hrho⟩ := cnegS_rho_pow_le hP hd hε
  have hM0 := cnegS_dualM_nonneg (β := β)
  have ev := (eventually_ge_atTop (max (max N₁ N₂) (max N₃ N₄))).and <|
    (csamp_ev_mul_le (2 / |A0|) (p := -(1 / 3 : ℝ)) (q := -(1 / 4)) (by norm_num)).and <|
    (csamp_ev_mul_le (2 * |A0|) (p := -(1 / 6 : ℝ)) (q := -(1 / 7)) (by norm_num)).and <|
    (csamp_ev_mul_le (2 * (cnegSDualM β + 1)) (p := (1 / 100 + -1 : ℝ)) (q := -(1 / 4))
      (by norm_num)).and
    (csmp3_ev_log hP.2.1 (20 * 9 ^ dimP β * (|Lstar| + 1)) (a := κ / 2) (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN υ hυ hdυ M hM Bm => ?_⟩
  obtain ⟨hNm, e1, e2, e4, e3⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNm
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNm
  have hNN₄ : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, hW1, hHW, -, -, -, -, -⟩ := hpow N hNN₂
  have hdυ' : (dimP β : ℝ) * υ ≤ 1 / 100 := by
    have : κ / 8 ≤ 1 / 100 := by linarith
    linarith
  have hυ1 : N ^ υ ≤ N ^ (1 / 100 : ℝ) := by
    have : υ ≤ 1 / 100 := by
      have hd1 : (1 : ℝ) ≤ dimP β := by exact_mod_cast (show 1 ≤ dimP β by omega)
      nlinarith
    exact Real.rpow_le_rpow_of_exponent_le hN1 this
  have hρ0 := (csep_rho_pos hP hd).le
  have hρ1 := (csep_rho_lt_one hP hd).le
  set W := csampW β ε N
  set H := csampH β ε N
  set Hm := cnegHm β ε N
  set mU := csampUpperCount β Lstar ε N
  set Rs := csampRstar β ε N
  set Bx := Fintype.piFinset (fun _ : Fin (dimP β) => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx
  set T := (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc Hm mU ×ˢ (Bx ×ˢ Bx)) with hT
  set lam : ℕ × ℕ → Fin 2 → ℝ := fun n i => A0 * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s with hlam
  set X : (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) → ℕ × ℕ → ℝ :=
    fun τ n => lam n 1 * ((-(1 / ((1 : Fld β) : ℝ)) / β ^ Rs) * xiF β τ.2.2.2) +
      lam n τ.1 * (cnegFreq β τ.2.2.1 ((τ.2.1 - 1) * W)).re with hX
  set Bad := fun τ : Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ) =>
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      τ.2.2.2 ≠ 0 ∧ circleNorm (X τ n) < N ^ (-(1 / 2 : ℝ))) with hBad
  -- step 1: the bad pairs lie in the union of the test sets
  have hsub : ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      ¬ cnegU4RootPairN (β := β) s ε N υ Lstar (lam n)) ⊆ T.biUnion Bad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnM, hn⟩ := hn
    unfold cnegU4RootPairN CUpRootTest at hn
    push Not at hn
    obtain ⟨i, r, hr, hrm, k, hk, ℓ, hℓ0, hℓ, hlt⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨(i, r, k, ℓ), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, ⟨hr, hrm⟩, csmp3_mem_box hk, csmp3_mem_box hℓ⟩
    · rw [hBad, Finset.mem_filter]
      refine ⟨hnM, hℓ0, ?_⟩
      rw [cnegU4_root_exprN] at hlt
      exact hlt
  -- step 2: each test set is small
  have hone : ∀ τ ∈ T, ((Bad τ).card : ℝ) ≤ M * (10 * M * N ^ (-κ)) := by
    intro τ hτ
    obtain ⟨i, r, k, ℓ⟩ := τ
    rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc] at hτ
    obtain ⟨-, ⟨hr1, -⟩, hk, hℓ⟩ := hτ
    have hr1' : Hm ≤ r := hr1
    by_cases hℓ0 : ℓ = 0
    · have : Bad (i, r, k, ℓ) = ∅ := by
        rw [hBad, Finset.filter_eq_empty_iff]
        intro n _ h; exact h.1 hℓ0
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    have hkb : ∀ m, |(k m : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hk
    have hℓb : ∀ m, |(ℓ m : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hℓ
    -- the target term
    obtain ⟨hlo, hup⟩ := hΛ N hNN₁ υ hυ hdυ' _ hHW 0 le_rfl zero_le_one k ℓ hkb hℓ0 hℓb
    set T0 := (-(1 / ((1 : Fld β) : ℝ)) / β ^ Rs) * xiF β ℓ with hT0
    have hT' : T0 + 0 * ((-(1 / ((1 : Fld β) : ℝ)) / β ^ (H * W)) * xiF β k) = T0 := by ring
    rw [hT'] at hlo hup
    -- the negative-label term
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = (cnegFreq β k ((r - 1) * W)).re := ⟨_, rfl⟩
    have hkn : ‖k‖ ≤ N ^ υ := csmp3_norm_le (by positivity) hkb
    have hφb : |φ| ≤ N ^ (-(1 / 4 : ℝ)) / 2 := by
      have h1 : |φ| ≤ ‖cnegFreq β k ((r - 1) * W)‖ := hφ ▸ Complex.abs_re_le_norm _
      have h2 := cnegS_freq_upper hP hd k ((r - 1) * W)
      have h3 : csampRho β ^ ((r - 1) * W) ≤ csampRho β ^ ((Hm - 1) * W) :=
        pow_le_pow_of_le_one hρ0 hρ1 (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hr1' 1))
      have h4 := hrho N hNN₄
      calc |φ| ≤ ‖k‖ * cnegSDualM β * csampRho β ^ ((r - 1) * W) := h1.trans h2
        _ ≤ N ^ (1 / 100 : ℝ) * (cnegSDualM β + 1) * N ^ (-1 : ℝ) := by
            refine mul_le_mul (mul_le_mul (hkn.trans hυ1) (by linarith) hM0 (by positivity))
              (h3.trans h4) (by positivity) (by positivity)
        _ = (cnegSDualM β + 1) * N ^ (1 / 100 + -1 : ℝ) := by rw [← hNa]; ring
        _ ≤ N ^ (-(1 / 4 : ℝ)) / 2 := by linarith only [e4]
    -- the fibre bound
    have hfib : ∀ n₁ : ℕ, ((((Finset.range M).filter (fun n₂ : ℕ =>
        circleNorm (X (i, r, k, ℓ) (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        10 * M * N ^ (-κ)) := by
      intro n₁
      have hp4 : 0 ≤ N ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hN0.le _
      have hp6 : 0 ≤ N ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg hN0.le _
      have hlo' : N ^ (-(1 / 3 : ℝ)) ≤ |A0| * (N ^ (-(1 / 4 : ℝ)) / 2) := by
        have h1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ |A0| / 2 by positivity)
        have e : |A0| / 2 * (2 / |A0| * N ^ (-(1 / 3 : ℝ))) = N ^ (-(1 / 3 : ℝ)) := by
          field_simp
        calc N ^ (-(1 / 3 : ℝ)) = |A0| / 2 * (2 / |A0| * N ^ (-(1 / 3 : ℝ))) := e.symm
          _ ≤ |A0| / 2 * N ^ (-(1 / 4 : ℝ)) := h1
          _ = |A0| * (N ^ (-(1 / 4 : ℝ)) / 2) := by ring
      have hup' : |A0| * (2 * N ^ (-(1 / 6 : ℝ))) ≤ N ^ (-(1 / 7 : ℝ)) := by
        calc |A0| * (2 * N ^ (-(1 / 6 : ℝ))) = 2 * |A0| * N ^ (-(1 / 6 : ℝ)) := by ring
          _ ≤ _ := e2
      have h46 : N ^ (-(1 / 4 : ℝ)) ≤ N ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hm1 : ∀ n₂ : ℕ, lam (n₁, n₂) 1 = A0 * ((Bm + n₂ : ℤ) : ℝ) ^ s := fun n₂ => by
        simp [hlam, csmp2Mult]
      have hm0 : ∀ n₂ : ℕ, lam (n₁, n₂) 0 = A0 * ((Bm + n₁ : ℤ) : ℝ) ^ s := fun n₂ => by
        simp [hlam, csmp2Mult]
      have hXe : ∀ (i' : Fin 2) (n₂ : ℕ), X (i', r, k, ℓ) (n₁, n₂) =
          lam (n₁, n₂) 1 * T0 + lam (n₁, n₂) i' * φ := fun i' n₂ => by rw [hφ]
      have key : ∃ a c₀ : ℝ, N ^ (-(1 / 3 : ℝ)) ≤ |a| ∧ |a| ≤ N ^ (-(1 / 7 : ℝ)) ∧
          ∀ n₂ : ℕ, X (i, r, k, ℓ) (n₁, n₂) = a * ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀ := by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · refine ⟨A0 * T0, A0 * ((Bm + n₁ : ℤ) : ℝ) ^ s * φ, ?_, ?_, fun n₂ => ?_⟩
          · rw [abs_mul]
            exact hlo'.trans (mul_le_mul_of_nonneg_left (by linarith only [hlo, hp4]) hA.le)
          · rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left (by linarith only [hup, hp6]) hA.le).trans hup'
          · rw [hXe, hm1, hm0]; ring
        · have hlo2 : N ^ (-(1 / 4 : ℝ)) / 2 ≤ |T0 + φ| := by
            have := abs_sub_abs_le_abs_sub T0 (-φ)
            rw [abs_neg, sub_neg_eq_add] at this
            linarith only [this, hlo, hφb]
          have hup2 : |T0 + φ| ≤ 2 * N ^ (-(1 / 6 : ℝ)) := by
            have := abs_add_le T0 φ
            linarith only [this, hup, hφb, h46, hp4]
          refine ⟨A0 * (T0 + φ), 0, ?_, ?_, fun n₂ => ?_⟩
          · rw [abs_mul]
            exact hlo'.trans (mul_le_mul_of_nonneg_left hlo2 hA.le)
          · rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left hup2 hA.le).trans hup'
          · rw [hXe, hm1]; ring
      obtain ⟨a, c₀, ha1, ha2, hXe⟩ := key
      rw [Finset.filter_congr (fun n₂ _ => by rw [hXe n₂])]
      exact hcnt N hNN₃ a c₀ ha1 ha2 M hM Bm
    have hle : Bad (i, r, k, ℓ) ⊆ ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
        circleNorm (X (i, r, k, ℓ) n) < N ^ (-(1 / 2 : ℝ))) := by
      intro n hn
      rw [hBad, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      exact ⟨hn.1, hn.2.2⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hle)).trans ?_
    rw [csmp3_card_filter_prod, Nat.cast_sum]
    calc ∑ a ∈ Finset.range M, ((((Finset.range M).filter (fun b : ℕ =>
          circleNorm (X (i, r, k, ℓ) (a, b)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ))
        ≤ ∑ _a ∈ Finset.range M, 10 * M * N ^ (-κ) := Finset.sum_le_sum fun a _ => hfib a
      _ = M * (10 * M * N ^ (-κ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- step 3: the number of tests
  have hTcard : (T.card : ℝ) ≤ 2 * ((|Lstar| + 1) * (Real.logb β N + 2)) *
      (9 ^ dimP β * N ^ (κ / 4)) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Nat.card_Icc]
    have hU : ((mU + 1 - Hm : ℕ) : ℝ) ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
      have h1 : ((mU + 1 - Hm : ℕ) : ℝ) ≤ mU + 1 := by
        have : mU + 1 - Hm ≤ mU + 1 := Nat.sub_le _ _
        exact_mod_cast this
      have hlogQ := csmp3_logb_Q hP (ε := ε) (N := N) hW1
      have hl0 : 0 ≤ Real.logb β N := Real.logb_nonneg hP.2.1 hN1
      have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW1
      have hq0 : 0 ≤ Real.logb (csampQ β ε N) N := by rw [hlogQ]; positivity
      have hq : Real.logb (csampQ β ε N) N ≤ Real.logb β N := by
        rw [hlogQ, div_le_iff₀ (by positivity)]; nlinarith
      have h2 : (mU : ℝ) ≤ |Lstar| * Real.logb β N + 1 := by
        have h3 : (mU : ℝ) ≤ ⌈|Lstar * Real.logb (csampQ β ε N) N|⌉₊ := by
          exact_mod_cast Nat.ceil_mono (le_abs_self _)
        have h4 := Nat.ceil_lt_add_one (abs_nonneg (Lstar * Real.logb (csampQ β ε N) N))
        rw [abs_mul, abs_of_nonneg hq0] at h4
        have h5 : |Lstar| * Real.logb (csampQ β ε N) N ≤ |Lstar| * Real.logb β N :=
          mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        rw [abs_mul, abs_of_nonneg hq0] at h3
        linarith
      nlinarith [abs_nonneg Lstar]
    have hB : (Bx.card : ℝ) * Bx.card ≤ 9 ^ dimP β * N ^ (κ / 4) := by
      have hb := csmp3_box_card (n := dimP β) (X := N ^ υ) (Real.one_le_rpow hN1 hυ)
      have hb0 : (0 : ℝ) ≤ Bx.card := Nat.cast_nonneg _
      calc (Bx.card : ℝ) * Bx.card ≤ (3 * N ^ υ) ^ dimP β * (3 * N ^ υ) ^ dimP β :=
            mul_le_mul hb hb hb0 (by positivity)
        _ = 9 ^ dimP β * N ^ (2 * ((dimP β : ℝ) * υ)) := by
            rw [← mul_pow, show (3 * N ^ υ) * (3 * N ^ υ) = 9 * N ^ (2 * υ) by
              rw [show (2 : ℝ) * υ = υ + υ by ring, ← hNa]; ring, mul_pow,
              ← Real.rpow_natCast (N ^ (2 * υ)), ← Real.rpow_mul hN0.le]
            ring_nf
        _ ≤ 9 ^ dimP β * N ^ (κ / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (by positivity)
    have hU0 : (0 : ℝ) ≤ ((mU + 1 - Hm : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL0 : 0 ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
      have := Real.logb_nonneg hP.2.1 hN1; positivity
    refine le_trans (le_of_eq (by simp only [Nat.cast_mul, Nat.cast_ofNat] :
      _ = (2 : ℝ) * (((mU + 1 - Hm : ℕ) : ℝ) * ((Bx.card : ℝ) * Bx.card)))) ?_
    calc (2 : ℝ) * (((mU + 1 - Hm : ℕ) : ℝ) * ((Bx.card : ℝ) * Bx.card))
        ≤ 2 * (((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4))) := by
          gcongr
      _ = _ := by ring
  -- conclusion
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hM0' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hfinal : 2 * ((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4)) *
      (10 * N ^ (-κ)) ≤ N ^ (-(κ / 4)) := by
    have h1 : 2 * ((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4)) *
        (10 * N ^ (-κ)) = (20 * 9 ^ dimP β * (|Lstar| + 1)) * (Real.logb β N + 2) *
          (N ^ (κ / 4) * N ^ (-κ)) := by ring
    rw [h1, hNa]
    calc 20 * 9 ^ dimP β * (|Lstar| + 1) * (Real.logb β N + 2) * N ^ (κ / 4 + -κ)
        ≤ N ^ (κ / 2) * N ^ (κ / 4 + -κ) := by
          gcongr
      _ = N ^ (-(κ / 4)) := by rw [hNa]; ring_nf
  calc (T.card : ℝ) * (M * (10 * M * N ^ (-κ))) =
        (T.card : ℝ) * (10 * N ^ (-κ)) * (M : ℝ) ^ 2 := by ring
    _ ≤ 2 * ((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4)) *
        (10 * N ^ (-κ)) * (M : ℝ) ^ 2 := by gcongr
    _ ≤ N ^ (-(κ / 4)) * (M : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) ^ 2 * N ^ (-(κ / 4)) := by ring

end GelfondSarnak.PisotNumeration
