import GelfondSarnak.PisotNumeration.CXFnbRootI

/-!
# The root test with the negative target in Type II

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests": "In Type II vary
the target multiplier … Distance `N^{-.49}` after multiplication by `B_0` implies `N^{-1/2}`
beforehand. The `O(N^{2dυ})` tests exclude a power-small proportion of pairs."

For multipliers `m_i = B_m + n_i` and leading coefficients `λ_i = (a/B_p) m_i^s`, a failure of a
test at the label with upper term `U` and the target term `φ = φ_{j_*}(ℓ)` gives, after
multiplication by `B_p` (`cxfnb_circle_ge`), `‖α m_2^s + c₀‖ < B_p N^{-1/2} = N'^{-1/2}` with
`N' = N/B_p²`, `α = aφ` (if `i = 1`) or `α = a(φ + U)` (if `i = 2`), and
`N^{-.22}/2 ≤ |α| ≤ 2|a| N^{-.18}`; the monomial count `csmp3_monomial_count` at `N'` bounds the
number of `n_2` by `10 M N'^{-κ_s}`.

* `cxfnb_pair_count`: the count for an arbitrary finite family of tests;
* `cxfnbRootPair`, `cxfnb_rootTest_of_pair`: the root test for two groups with given leading
  coefficients, and its transfer to `CXFnwRootTest`;
* `cxfnb_root_typeII`: all but `M² N^{-κ_s/4}` of the pairs pass, once `υ ≤ υ₀`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Finset Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem cxfnb_rpow_div_sq {N B : ℝ} (hN : 0 ≤ N) (hB : 0 < B) (x : ℝ) :
    (N / B ^ 2) ^ x = N ^ x * B ^ (-(2 * x)) := by
  rw [Real.div_rpow hN (by positivity), ← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le,
    Real.rpow_neg hB.le, div_eq_mul_inv]
  norm_num

open Classical in
/-- The pair count for a finite family of root tests with the negative target. -/
theorem cxfnb_pair_count {s : ℕ} (hs : 1 ≤ s) {a : ℤ} (ha : a ≠ 0) {Bp : ℕ} (hBp : 0 < Bp) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ {τ : Type} (T : Finset τ) (gi : τ → Fin 2)
      (U φ : τ → ℝ) (nn : τ → ℤ), (∀ t ∈ T, |U t| ≤ N ^ (-(1 / 2 : ℝ))) →
      (∀ t ∈ T, N ^ (-(22 / 100 : ℝ)) ≤ |φ t|) → (∀ t ∈ T, |φ t| ≤ N ^ (-(18 / 100 : ℝ))) →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n => ∃ t ∈ T,
          circleNorm ((a : ℝ) / Bp * ((csmp2Mult Bm n (gi t) : ℤ) : ℝ) ^ s * U t +
            (a : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * (φ t - nn t)) <
              N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
          T.card * (M * (10 * M * ((Bp : ℝ) ^ 2 * N ^ (-csmp3Kappa s)))) := by
  obtain ⟨N₃, hN₃1, hcnt⟩ := csmp3_monomial_count hs
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hB1 : (1 : ℝ) ≤ Bp := by exact_mod_cast hBp
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  have ev := (eventually_ge_atTop (max (N₃ * (Bp : ℝ) ^ 2) 1)).and <|
    (csamp_ev_mul_le (2 * (Bp : ℝ) ^ (2 / 3 : ℝ)) (p := (-(1 / 3) : ℝ)) (q := -(22 / 100))
      (by norm_num)).and <|
    (csamp_ev_mul_le (2 * |(a : ℝ)|) (p := (-(18 / 100) : ℝ)) (q := -(1 / 7)) (by norm_num)).and
    (csamp_ev_mul_le 2 (p := (-(1 / 2) : ℝ)) (q := -(22 / 100)) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN τ T gi U φ nn hU hφl hφu M hM Bm => ?_⟩
  obtain ⟨hNm, e1, e2, e3⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hNm
  have hN0 : 0 < N := by linarith
  set N' : ℝ := N / (Bp : ℝ) ^ 2 with hN'
  have hN'N₃ : N₃ ≤ N' := by
    rw [hN', le_div_iff₀ (by positivity)]; exact le_trans (le_max_left _ _) hNm
  have hN'le : N' ≤ N := div_le_self hN0.le (one_le_pow₀ hB1)
  have hN'0 : 0 ≤ N' := by positivity
  have hM' : N' ^ (2 : ℝ) ≤ M := (Real.rpow_le_rpow hN'0 hN'le (by norm_num)).trans hM
  have hthr : N' ^ (-(1 / 2 : ℝ)) = Bp * N ^ (-(1 / 2 : ℝ)) := by
    rw [hN', cxfnb_rpow_div_sq hN0.le hB0]; norm_num; ring
  have hlo3 : N' ^ (-(1 / 3 : ℝ)) ≤ N ^ (-(22 / 100 : ℝ)) / 2 := by
    rw [hN', cxfnb_rpow_div_sq hN0.le hB0]
    have : (Bp : ℝ) ^ (-(2 * -(1 / 3 : ℝ))) = (Bp : ℝ) ^ (2 / 3 : ℝ) := by norm_num
    rw [this]; linarith
  have hup7 : N ^ (-(1 / 7 : ℝ)) ≤ N' ^ (-(1 / 7 : ℝ)) := by
    rw [hN', cxfnb_rpow_div_sq hN0.le hB0]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB1 (by norm_num))
  have hκB : N' ^ (-csmp3Kappa s) ≤ (Bp : ℝ) ^ 2 * N ^ (-csmp3Kappa s) := by
    rw [hN', cxfnb_rpow_div_sq hN0.le hB0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show -(2 * -csmp3Kappa s) = 2 * csmp3Kappa s by ring,
      show ((Bp : ℝ)) ^ 2 = (Bp : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast; linarith)
  -- the union over the tests
  set E : τ → ℕ × ℕ → ℝ := fun t n =>
    (a : ℝ) / Bp * ((csmp2Mult Bm n (gi t) : ℤ) : ℝ) ^ s * U t +
      (a : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * (φ t - nn t) with hE
  set Bad : τ → Finset (ℕ × ℕ) := fun t => ((Finset.range M) ×ˢ (Finset.range M)).filter
    (fun n => circleNorm (E t n) < N ^ (-(1 / 2 : ℝ))) with hBad
  have hsub : ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n => ∃ t ∈ T,
      circleNorm (E t n) < N ^ (-(1 / 2 : ℝ))) ⊆ T.biUnion Bad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnM, t, ht, hlt⟩ := hn
    rw [Finset.mem_biUnion]
    exact ⟨t, ht, Finset.mem_filter.mpr ⟨hnM, hlt⟩⟩
  have hone : ∀ t ∈ T, ((Bad t).card : ℝ) ≤ M * (10 * M * ((Bp : ℝ) ^ 2 * N ^ (-csmp3Kappa s))) := by
    intro t ht
    have hfib : ∀ n₁ : ℕ, ((((Finset.range M).filter (fun n₂ : ℕ =>
        circleNorm (E t (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        10 * M * N' ^ (-csmp3Kappa s)) := by
      intro n₁
      have key : ∃ α c₀ : ℝ, N' ^ (-(1 / 3 : ℝ)) ≤ |α| ∧ |α| ≤ N' ^ (-(1 / 7 : ℝ)) ∧
          ∀ n₂ : ℕ, circleNorm (E t (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)) →
            circleNorm (α * ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀) < N' ^ (-(1 / 2 : ℝ)) := by
        have hb : ∀ n₂ : ℕ, circleNorm (E t (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)) →
            circleNorm (((a * csmp2Mult Bm (n₁, n₂) 1 ^ s : ℤ) : ℝ) * φ t +
              ((a * csmp2Mult Bm (n₁, n₂) (gi t) ^ s : ℤ) : ℝ) * U t) <
              N' ^ (-(1 / 2 : ℝ)) := by
          intro n₂ hlt
          have h := cxfnb_circle_ge hBp (a * csmp2Mult Bm (n₁, n₂) (gi t) ^ s)
            (a * csmp2Mult Bm (n₁, n₂) 1 ^ s) (nn t) (U t) (φ t)
          have he2 : ((a * csmp2Mult Bm (n₁, n₂) (gi t) ^ s : ℤ) : ℝ) / Bp * U t +
              ((a * csmp2Mult Bm (n₁, n₂) 1 ^ s : ℤ) : ℝ) / Bp * (φ t - nn t) =
                E t (n₁, n₂) := by
            rw [hE]; push_cast; ring
          rw [he2, div_le_iff₀ hB0] at h
          rw [hthr]
          nlinarith
        have hφl' := hφl t ht
        have hφu' := hφu t ht
        have hU' := hU t ht
        have h12 : N ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(18 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
        have hpos22 : 0 < N ^ (-(22 / 100 : ℝ)) := by positivity
        have hpos18 : 0 ≤ N ^ (-(18 / 100 : ℝ)) := by positivity
        rcases h01 (gi t) with hg | hg
        · refine ⟨(a : ℝ) * φ t, (a : ℝ) * ((Bm + n₁ : ℤ) : ℝ) ^ s * U t, ?_, ?_, fun n₂ h => ?_⟩
          · rw [abs_mul]
            have : |φ t| ≤ |(a : ℝ)| * |φ t| := le_mul_of_one_le_left (abs_nonneg _) ha1
            linarith
          · rw [abs_mul]
            have h1 : |(a : ℝ)| * |φ t| ≤ |(a : ℝ)| * N ^ (-(18 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hφu' (abs_nonneg _)
            have h2 : 0 ≤ |(a : ℝ)| * N ^ (-(18 / 100 : ℝ)) := by positivity
            linarith
          · have := hb n₂ h
            rw [hg] at this
            have e : (a : ℝ) * φ t * ((Bm + n₂ : ℤ) : ℝ) ^ s + (a : ℝ) * ((Bm + n₁ : ℤ) : ℝ) ^ s * U t
                = ((a * csmp2Mult Bm (n₁, n₂) 1 ^ s : ℤ) : ℝ) * φ t +
                  ((a * csmp2Mult Bm (n₁, n₂) 0 ^ s : ℤ) : ℝ) * U t := by
              simp only [csmp2Mult, Matrix.cons_val_zero, Matrix.cons_val_one]
              push_cast; ring
            rw [e]; exact this
        · refine ⟨(a : ℝ) * (φ t + U t), 0, ?_, ?_, fun n₂ h => ?_⟩
          · rw [abs_mul]
            have h1 : N ^ (-(22 / 100 : ℝ)) / 2 ≤ |φ t + U t| := by
              have := abs_sub_abs_le_abs_sub (φ t) (-U t)
              rw [abs_neg, sub_neg_eq_add] at this
              linarith
            have : |φ t + U t| ≤ |(a : ℝ)| * |φ t + U t| :=
              le_mul_of_one_le_left (abs_nonneg _) ha1
            linarith
          · rw [abs_mul]
            have h1 : |φ t + U t| ≤ 2 * N ^ (-(18 / 100 : ℝ)) := by
              have := abs_add_le (φ t) (U t); linarith
            have : |(a : ℝ)| * |φ t + U t| ≤ |(a : ℝ)| * (2 * N ^ (-(18 / 100 : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            linarith
          · have := hb n₂ h
            rw [hg] at this
            have e : (a : ℝ) * (φ t + U t) * ((Bm + n₂ : ℤ) : ℝ) ^ s + 0
                = ((a * csmp2Mult Bm (n₁, n₂) 1 ^ s : ℤ) : ℝ) * φ t +
                  ((a * csmp2Mult Bm (n₁, n₂) 1 ^ s : ℤ) : ℝ) * U t := by
              simp only [csmp2Mult, Matrix.cons_val_zero, Matrix.cons_val_one]
              push_cast; ring
            rw [e]; exact this
      obtain ⟨α, c₀, hα1, hα2, himp⟩ := key
      refine le_trans ?_ (hcnt N' hN'N₃ α c₀ hα1 hα2 M hM' Bm)
      have hsub2 : (Finset.range M).filter (fun n₂ : ℕ =>
          circleNorm (E t (n₁, n₂)) < N ^ (-(1 / 2 : ℝ))) ⊆ (Finset.range M).filter
          (fun n₂ : ℕ => circleNorm (α * ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀) < N' ^ (-(1 / 2 : ℝ))) :=
        fun n₂ hn₂ => by
          rw [Finset.mem_filter] at hn₂ ⊢
          exact ⟨hn₂.1, himp n₂ hn₂.2⟩
      exact_mod_cast Finset.card_le_card hsub2
    rw [hBad, csmp3_card_filter_prod, Nat.cast_sum]
    calc ∑ x ∈ Finset.range M, ((((Finset.range M).filter (fun b : ℕ =>
          circleNorm (E t (x, b)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ))
        ≤ ∑ _x ∈ Finset.range M, 10 * M * N' ^ (-csmp3Kappa s) :=
          Finset.sum_le_sum fun x _ => hfib x
      _ = M * (10 * M * N' ^ (-csmp3Kappa s)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ M * (10 * M * ((Bp : ℝ) ^ 2 * N ^ (-csmp3Kappa s))) := by gcongr
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul]

variable (β) in
/-- The root test with the negative target for two groups with leading coefficients `λ`
(distinguished group `1`), at the positive and at the negative upper labels. -/
def cxfnbRootPair (s : ℕ) (ε N υ Lstar : ℝ) (lam : Fin 2 → ℝ) : Prop :=
  (∀ (i : Fin 2) (r : ℕ), csampH β ε N < r → r ≤ csampUpperCount β Lstar ε N →
    CUpRootTest s 1 N υ
      (fun m => lam i * csampPt β ((1 : Fld β) : ℝ) ((r + 1) * csampW β ε N) 1 m)
      (fun m => lam 1 * cnegPt β (cxfnwStar β ε N) 1 m)) ∧
  ∀ (i : Fin 2) (r : ℕ), cnegHm β ε N ≤ r → r ≤ csampUpperCount β Lstar ε N →
    CUpRootTest s 1 N υ (fun m => lam i * cnegUpV β ((r - 1) * csampW β ε N) m)
      (fun m => lam 1 * cnegPt β (cxfnwStar β ε N) 1 m)

/-- The pair form of the root test gives `CXFnwRootTest` for two groups. -/
theorem cxfnb_rootTest_of_pair {sh : CSampLocalShape β} (ε N : ℝ)
    (hng : sh.ng = 2) (D : CSampLocalDatum sh) (lam : Fin 2 → ℝ)
    (hlead : ∀ i : Fin sh.ng, D.lead i = lam ⟨i.val, by omega⟩)
    (h : cxfnbRootPair β sh.s ε N sh.υ sh.Lstar lam) :
    CXFnwRootTest sh ε N D := by
  have hg : (⟨sh.g₀.val, by omega⟩ : Fin 2) = 1 := Fin.ext (by
    have := sh.g₀_last; simp; omega)
  refine ⟨fun i r hr hrm => ?_, fun i r hr hrm => ?_⟩
  · rw [hlead i, hlead sh.g₀, hg]; exact h.1 _ r hr hrm
  · rw [hlead i, hlead sh.g₀, hg]; exact h.2 _ r hr hrm

/-- `m + 1 ≤ (|L_*| + 1)(log_β N + 2)` for the number `m` of upper labels. -/
theorem cxfnb_upper_count_le (hP : IsPisot β) {ε N : ℝ} (Lstar : ℝ) (hN1 : 1 ≤ N)
    (hW1 : 1 ≤ csampW β ε N) :
    (csampUpperCount β Lstar ε N : ℝ) + 1 ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
  set mU := csampUpperCount β Lstar ε N
  have hlogQ := csmp3_logb_Q hP (ε := ε) (N := N) hW1
  have hl0 : 0 ≤ Real.logb β N := Real.logb_nonneg hP.2.1 hN1
  have hWr : (1 : ℝ) ≤ csampW β ε N := by exact_mod_cast hW1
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

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: c:negative-window, "Arithmetic root and slope tests", Type II: with `υ ≤ υ₀`
(`υ₀` from `cxfnb_target_lower`), for multipliers `m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`,
`M ≥ N²`, and leading coefficients `(a/B_p) m_i^s`, all but `M² N^{-κ_s/4}` pairs pass the root
test with the negative target at the positive and the negative upper labels. -/
theorem cxfnb_root_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) (hF : CXFnbFreq β) :
    ∃ υ₀ : ℝ, 0 < υ₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∀ (a : ℤ) (Bp : ℕ), a ≠ 0 → 0 < Bp →
    ∀ (s : ℕ), 1 ≤ s → ∀ Lstar : ℝ,
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → υ ≤ υ₀ →
      (dimP β : ℝ) * υ ≤ csmp3Kappa s / 8 → ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ cxfnbRootPair β s ε N υ Lstar
            (fun i => (a : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s))).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s / 4)) := by
  obtain ⟨υ₀, hυ₀, hlow⟩ := cxfnb_target_lower hP hd hF
  refine ⟨υ₀, hυ₀, fun ε hε hε1 a Bp ha hBp s hs Lstar => ?_⟩
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  set κ := csmp3Kappa s with hκdef
  obtain ⟨N₁, hN₁⟩ := hlow ε hε hε1
  obtain ⟨N₂, hN₂⟩ := cxfnb_target_upper hP hd hε hε1
  obtain ⟨N₃, -, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₄, -, hrho⟩ := cnegS_rho_pow_le hP hd hε
  obtain ⟨N₅, hcnt⟩ := cxfnb_pair_count hs ha hBp
  obtain ⟨cT, CT, hcT, hCT, hTD⟩ := calg_trace_dual_real (β := β)
  have hM0 := cnegS_dualM_nonneg (β := β)
  have ev := (eventually_ge_atTop (max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 1))).and <|
    (csamp_ev_mul_le CT (p := (1 / 100 + -1 : ℝ)) (q := -(1 / 2)) (by norm_num)).and <|
    (csamp_ev_mul_le (cnegSDualM β) (p := (1 / 100 + -1 : ℝ)) (q := -(1 / 2))
      (by norm_num)).and
    (csmp3_ev_log hP.2.1 (40 * 9 ^ dimP β * (|Lstar| + 1) * (Bp : ℝ) ^ 2) (a := κ / 2)
      (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN υ hυ hυυ₀ hdυ M hM Bm => ?_⟩
  obtain ⟨hNm, e3, e4, elog⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hNm
  have hNN₂ : N₂ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hNm
  have hNN₃ : N₃ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hNm
  have hNN₄ : N₄ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hNm
  have hNN₅ : N₅ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNm
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNm
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, hW1, hHW, -⟩ := hpow N hNN₃
  have hd1 : (1 : ℝ) ≤ dimP β := by exact_mod_cast (show 1 ≤ dimP β by omega)
  have hυ100 : υ ≤ 1 / 100 := by
    have : κ / 8 ≤ 1 / 100 := by linarith
    nlinarith
  have hρ0 := (csep_rho_pos hP hd).le
  have hρ1 := (csep_rho_lt_one hP hd).le
  set W := csampW β ε N with hWdef
  set H := csampH β ε N with hHdef
  set Hm := cnegHm β ε N with hHmdef
  set mU := csampUpperCount β Lstar ε N with hmUdef
  set j := cxfnwStar β ε N with hjdef
  set Bx := Fintype.piFinset (fun _ : Fin (dimP β) => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx
  set Bx' := Bx.filter (· ≠ 0) with hBx'
  set Tp := (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Ioc H mU ×ˢ (Bx ×ˢ Bx')) with hTp
  set Tn := (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc Hm mU ×ˢ (Bx ×ˢ Bx')) with hTn
  set T := Tp.disjSum Tn with hT
  set gi : (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) ⊕
      (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) → Fin 2 :=
    Sum.elim (fun t => t.1) (fun t => t.1) with hgi
  set U : (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) ⊕
      (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) → ℝ :=
    Sum.elim (fun t => -(1 / β ^ ((t.2.1 + 1) * W)) * xiF β t.2.2.1)
      (fun t => (cnegFreq β t.2.2.1 ((t.2.1 - 1) * W)).re) with hU
  set φ : (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) ⊕
      (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) → ℝ :=
    Sum.elim (fun t => (cnegFreq β t.2.2.2 j).re) (fun t => (cnegFreq β t.2.2.2 j).re) with hφ
  set nn : (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) ⊕
      (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) → ℤ :=
    Sum.elim (fun t => (t.2.2.2 ᵥ* (calgA β ^ j)) (calgIdx0 β))
      (fun t => (t.2.2.2 ᵥ* (calgA β ^ j)) (calgIdx0 β)) with hnn
  -- the bounds on the tests
  have hkb : ∀ k ∈ Bx, ‖k‖ ≤ N ^ (1 / 100 : ℝ) := fun k hk =>
    (csmp3_norm_le (by positivity) (csmp3_box_coord (by positivity) hk)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 hυ100)
  have hφb : ∀ t ∈ T, N ^ (-(22 / 100 : ℝ)) ≤ |φ t| ∧ |φ t| ≤ N ^ (-(18 / 100 : ℝ)) := by
    have key : ∀ ℓ ∈ Bx', N ^ (-(22 / 100 : ℝ)) ≤ |(cnegFreq β ℓ j).re| ∧
        |(cnegFreq β ℓ j).re| ≤ N ^ (-(18 / 100 : ℝ)) := by
      intro ℓ hℓ
      rw [hBx', Finset.mem_filter] at hℓ
      have hℓn : ‖ℓ‖ ≤ N ^ υ := csmp3_norm_le (by positivity) (csmp3_box_coord (by positivity) hℓ.1)
      exact ⟨hN₁ N hNN₁ ℓ hℓ.2 (hℓn.trans (Real.rpow_le_rpow_of_exponent_le hN1 hυυ₀)),
        hN₂ N hNN₂ ℓ (hkb ℓ hℓ.1)⟩
    intro t ht
    rw [hT, Finset.mem_disjSum] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · rw [hTp, Finset.mem_product, Finset.mem_product, Finset.mem_product] at ht'
      exact key _ ht'.2.2.2
    · rw [hTn, Finset.mem_product, Finset.mem_product, Finset.mem_product] at ht'
      exact key _ ht'.2.2.2
  have hUb : ∀ t ∈ T, |U t| ≤ N ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    rw [hT, Finset.mem_disjSum] at ht
    rcases ht with ⟨⟨i, r, k, ℓ⟩, ht', rfl⟩ | ⟨⟨i, r, k, ℓ⟩, ht', rfl⟩
    · rw [hTp, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Ioc]
        at ht'
      dsimp only at ht'
      obtain ⟨-, ⟨hr, -⟩, hk, -⟩ := ht'
      have hb : N ≤ β ^ ((r + 1) * W) :=
        hHW.trans (pow_le_pow_right₀ hP.2.1.le (Nat.mul_le_mul_right _ (by omega)))
      have hpos : 0 < β ^ ((r + 1) * W) := pow_pos (by linarith [hP.2.1]) _
      show |-(1 / β ^ ((r + 1) * W)) * xiF β k| ≤ N ^ (-(1 / 2 : ℝ))
      rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hpos]
      have h1 : |xiF β k| ≤ CT * N ^ (1 / 100 : ℝ) :=
        (hTD k).1.trans (mul_le_mul_of_nonneg_left (hkb k hk) hCT.le)
      calc 1 / β ^ ((r + 1) * W) * |xiF β k|
          ≤ 1 / N * (CT * N ^ (1 / 100 : ℝ)) :=
            mul_le_mul (one_div_le_one_div_of_le hN0 hb) h1 (abs_nonneg _) (by positivity)
        _ = CT * N ^ (1 / 100 + -1 : ℝ) := by
            rw [Real.rpow_add hN0, Real.rpow_neg_one]; field_simp
        _ ≤ N ^ (-(1 / 2 : ℝ)) := e3
    · rw [hTn, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc]
        at ht'
      dsimp only at ht'
      obtain ⟨-, ⟨hr, -⟩, hk, -⟩ := ht'
      show |(cnegFreq β k ((r - 1) * W)).re| ≤ N ^ (-(1 / 2 : ℝ))
      have h1 := Complex.abs_re_le_norm (cnegFreq β k ((r - 1) * W))
      have h2 := cnegS_freq_upper hP hd k ((r - 1) * W)
      have h3 : csampRho β ^ ((r - 1) * W) ≤ csampRho β ^ ((Hm - 1) * W) :=
        pow_le_pow_of_le_one hρ0 hρ1 (Nat.mul_le_mul_right _ (by omega))
      have h4 := hrho N hNN₄
      calc |(cnegFreq β k ((r - 1) * W)).re|
          ≤ ‖k‖ * cnegSDualM β * csampRho β ^ ((r - 1) * W) := h1.trans h2
        _ ≤ N ^ (1 / 100 : ℝ) * cnegSDualM β * N ^ (-1 : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hkb k hk) hM0) (h3.trans h4)
              (pow_nonneg hρ0 _) (by positivity)
        _ = cnegSDualM β * N ^ (1 / 100 + -1 : ℝ) := by rw [Real.rpow_add hN0]; ring
        _ ≤ N ^ (-(1 / 2 : ℝ)) := e4
  -- step 1: the bad pairs fail one of the tests
  have hsub : ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      ¬ cxfnbRootPair β s ε N υ Lstar
        (fun i => (a : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s)) ⊆
      ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n => ∃ t ∈ T,
        circleNorm ((a : ℝ) / Bp * ((csmp2Mult Bm n (gi t) : ℤ) : ℝ) ^ s * U t +
          (a : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * (φ t - nn t)) <
            N ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hnM, hn⟩ := hn
    refine ⟨hnM, ?_⟩
    unfold cxfnbRootPair CUpRootTest at hn
    rw [not_and_or] at hn
    rcases hn with hn | hn
    · push Not at hn
      obtain ⟨i, r, hr, hrm, k, hk, ℓ, hℓ0, hℓ, hlt⟩ := hn
      refine ⟨Sum.inl (i, r, k, ℓ), ?_, ?_⟩
      · rw [hT, Finset.mem_disjSum]
        left
        refine ⟨_, ?_, rfl⟩
        rw [hTp, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Ioc]
        exact ⟨Finset.mem_univ _, ⟨hr, hrm⟩, csmp3_mem_box hk,
          Finset.mem_filter.mpr ⟨csmp3_mem_box hℓ, hℓ0⟩⟩
      · rw [cxfnb_cupRow_pos, cxfnb_cupRow_negPt] at hlt
        simp only [Nat.cast_one, one_pow, one_mul] at hlt
        exact hlt
    · push Not at hn
      obtain ⟨i, r, hr, hrm, k, hk, ℓ, hℓ0, hℓ, hlt⟩ := hn
      refine ⟨Sum.inr (i, r, k, ℓ), ?_, ?_⟩
      · rw [hT, Finset.mem_disjSum]
        right
        refine ⟨_, ?_, rfl⟩
        rw [hTn, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Finset.mem_univ _, ⟨hr, hrm⟩, csmp3_mem_box hk,
          Finset.mem_filter.mpr ⟨csmp3_mem_box hℓ, hℓ0⟩⟩
      · rw [cxfnb_cupRow_neg, cxfnb_cupRow_negPt] at hlt
        simp only [Nat.cast_one, one_pow, one_mul] at hlt
        exact hlt
  -- step 2: the count
  have hc := hcnt N hNN₅ T gi U φ nn hUb (fun t ht => (hφb t ht).1) (fun t ht => (hφb t ht).2)
    M hM Bm
  -- step 3: the number of tests
  have hTcard : (T.card : ℝ) ≤ 4 * ((|Lstar| + 1) * (Real.logb β N + 2)) *
      (9 ^ dimP β * N ^ (κ / 4)) := by
    have hmU := cxfnb_upper_count_le hP Lstar hN1 hW1
    have hB : (Bx.card : ℝ) * Bx'.card ≤ 9 ^ dimP β * N ^ (κ / 4) := by
      have hb := csmp3_box_card (n := dimP β) (X := N ^ υ) (Real.one_le_rpow hN1 hυ)
      have hb' : (Bx'.card : ℝ) ≤ Bx.card := by exact_mod_cast Finset.card_filter_le _ _
      have hb0 : (0 : ℝ) ≤ Bx'.card := Nat.cast_nonneg _
      calc (Bx.card : ℝ) * Bx'.card ≤ (3 * N ^ υ) ^ dimP β * (3 * N ^ υ) ^ dimP β :=
            mul_le_mul hb (hb'.trans hb) hb0 (by positivity)
        _ = 9 ^ dimP β * N ^ (2 * ((dimP β : ℝ) * υ)) := by
            rw [← mul_pow, show (3 * N ^ υ) * (3 * N ^ υ) = 9 * N ^ (2 * υ) by
              rw [show (2 : ℝ) * υ = υ + υ by ring, ← hNa]; ring, mul_pow,
              ← Real.rpow_natCast (N ^ (2 * υ)), ← Real.rpow_mul hN0.le]
            ring_nf
        _ ≤ 9 ^ dimP β * N ^ (κ / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (by positivity)
    have hL0 : 0 ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
      have := Real.logb_nonneg hP.2.1 hN1; positivity
    have hp : (Tp.card : ℝ) ≤ 2 * (((|Lstar| + 1) * (Real.logb β N + 2)) *
        (9 ^ dimP β * N ^ (κ / 4))) := by
      rw [hTp, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Nat.card_Ioc]
      push_cast
      have h1 : ((mU - H : ℕ) : ℝ) ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
        have : ((mU - H : ℕ) : ℝ) ≤ mU := by exact_mod_cast Nat.sub_le _ _
        linarith
      have h0 : (0 : ℝ) ≤ ((mU - H : ℕ) : ℝ) := Nat.cast_nonneg _
      gcongr
    have hn : (Tn.card : ℝ) ≤ 2 * (((|Lstar| + 1) * (Real.logb β N + 2)) *
        (9 ^ dimP β * N ^ (κ / 4))) := by
      rw [hTn, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Nat.card_Icc]
      push_cast
      have h1 : ((mU + 1 - Hm : ℕ) : ℝ) ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
        have : ((mU + 1 - Hm : ℕ) : ℝ) ≤ mU + 1 := by
          have : mU + 1 - Hm ≤ mU + 1 := Nat.sub_le _ _
          exact_mod_cast this
        linarith
      have h0 : (0 : ℝ) ≤ ((mU + 1 - Hm : ℕ) : ℝ) := Nat.cast_nonneg _
      gcongr
    rw [hT, Finset.card_disjSum]
    push_cast
    linarith
  -- conclusion
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hc.trans ?_)
  have hM0' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hfinal : 4 * ((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4)) *
      (10 * ((Bp : ℝ) ^ 2 * N ^ (-κ))) ≤ N ^ (-(κ / 4)) := by
    have h1 : 4 * ((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4)) *
        (10 * ((Bp : ℝ) ^ 2 * N ^ (-κ))) = (40 * 9 ^ dimP β * (|Lstar| + 1) * (Bp : ℝ) ^ 2) *
          (Real.logb β N + 2) * (N ^ (κ / 4) * N ^ (-κ)) := by ring
    rw [h1, hNa]
    calc 40 * 9 ^ dimP β * (|Lstar| + 1) * (Bp : ℝ) ^ 2 * (Real.logb β N + 2) *
          N ^ (κ / 4 + -κ)
        ≤ N ^ (κ / 2) * N ^ (κ / 4 + -κ) := by gcongr
      _ = N ^ (-(κ / 4)) := by rw [hNa]; ring_nf
  calc (T.card : ℝ) * (M * (10 * M * ((Bp : ℝ) ^ 2 * N ^ (-κ)))) =
        (T.card : ℝ) * (10 * ((Bp : ℝ) ^ 2 * N ^ (-κ))) * (M : ℝ) ^ 2 := by ring
    _ ≤ 4 * ((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4)) *
        (10 * ((Bp : ℝ) ^ 2 * N ^ (-κ))) * (M : ℝ) ^ 2 := by gcongr
    _ ≤ N ^ (-(κ / 4)) * (M : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) ^ 2 * N ^ (-(κ / 4)) := by ring

end GelfondSarnak.PisotNumeration
