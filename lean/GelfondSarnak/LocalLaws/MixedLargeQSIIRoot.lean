import GelfondSarnak.LocalLaws.MixedLargeQSParams

/-!
# Case Q, Type II: the root tests with an explicit exponent

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Root tests at all
upper windows", case Q, Type II.

`MixedQRootTypeIIStatement` gives the root exponent `κ` only existentially, but
the constants of case Q fix the root exponent `υ = mixedQUps s ≤ κ_s/8`
(`mixedQUps_le_kappa`). We therefore restate the counting form with the explicit exponents
`υ ≤ κ_s/8` and bad proportion `N^{-κ_s/4}` (`κ_s = csmp3Kappa s`), with the number `nL` of
labels chosen after `ε` (in the sampling the number of labels of the frame depends on `ε`).

The proof uses the size estimate `mixedQ_typeII_coef_sizes` and the root expression
`mixedQ_typeII_expr` of `MixedLargeQRootII.lean`, with the counting structure of
`mixeds_root_typeII` (`MixedLargeSRoot.lean`).

* `mixedQII_root_count`: the counting form with explicit exponents.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Parameters Filter

open Classical in
/-- Paper: `cllt:jointroot`, case Q, Type II (reference group `g = 2`, index `1`,
`ξ = 1/T_*`), counting form with explicit exponents: for `υ ≤ κ_s/8`, multipliers
`m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`, `M ≥ N²`, and at most `nL` upper label vectors `w_b`
with `R_0^s |k · w_b| ≤ N^{-6/10}` for `|k| ≤ N^υ`, at most `M² N^{-κ_s/4}` pairs fail one of
the root tests. -/
theorem mixedQII_root_count (s : ℕ) (hs : 1 ≤ s) (A₀ : ℝ) (hA₀ : 0 < A₀) (q : ℕ) (hq : 2 ≤ q)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (nL : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → υ ≤ csmp3Kappa s / 8 →
    ∀ (Lb : Type) [Fintype Lb], Fintype.card Lb ≤ nL → ∀ w : Lb → Fin 2 → ℝ,
      (∀ b (k : Fin 2 → ℤ), (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
        (mixedQR0 q s ε N : ℝ) ^ s * |cupRow k (w b)| ≤ N ^ (-(6 / 10 : ℝ))) →
    ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ, 1 ≤ Bm →
      (((Finset.range M ×ˢ Finset.range M).filter (fun n => ¬ ∀ (i : Fin 2) (b : Lb),
        CUpRootTest s (mixedQR0 q s ε N) N υ
          (fun m => A₀ * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s * w b m)
          (fun _ : Fin 1 => A₀ * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s /
            (mixedQTstar q s ε N : ℝ)))).card : ℝ) ≤
        (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s / 4)) := by
  classical
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  set κ := csmp3Kappa s with hκdef
  obtain ⟨Ns, hNs⟩ := mixedQ_scale hq hε 2 (by norm_num)
  obtain ⟨N₃, -, hcnt⟩ := csmp3_monomial_count hs
  have ev := (eventually_ge_atTop (max Ns N₃)).and <|
    (csamp_ev_mul_le (2 / A₀) (p := -(1 / 3 : ℝ)) (q := -(26 / 100)) (by norm_num)).and <|
    (csamp_ev_mul_le (2 * A₀) (p := -(19 / 100 : ℝ)) (q := -(1 / 7)) (by norm_num)).and <|
    (eventually_constant_le_rpow (by norm_num : (0 : ℝ) < 34 / 100) 2).and
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 3 * κ / 8) (540 * (nL : ℝ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN υ hυ hυκ Lb _ hLb w hw M hM Bm _ => ?_⟩
  obtain ⟨hNm, e1, e2, e34, eL⟩ := hN₀ N hN
  obtain ⟨hN1', hQ2, hqN⟩ := hNs N (le_trans (le_max_left _ _) hNm)
  have hok : MixedQScaleOK q ε N := mixedQ_scaleOK hq hε hN1' (by linarith) hqN
  have hNN₃ : N₃ ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := hN1'.le
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  have hυ100 : υ ≤ 1 / 100 := by linarith
  set Bx2 := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx2
  set Bx1 := Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx1
  set T := (Finset.univ : Finset (Fin 2)) ×ˢ ((Finset.univ : Finset Lb) ×ˢ (Bx2 ×ˢ Bx1))
    with hT
  set X : (Fin 2 × Lb × (Fin 2 → ℤ) × (Fin 1 → ℤ)) → ℕ × ℕ → ℝ :=
    fun τ n => (mixedQR0 q s ε N : ℝ) ^ s *
      (cupRow τ.2.2.1 (fun m => A₀ * ((csmp2Mult Bm n τ.1 : ℤ) : ℝ) ^ s * w τ.2.1 m) +
        cupRow τ.2.2.2 (fun _ : Fin 1 => A₀ * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s /
          (mixedQTstar q s ε N : ℝ))) with hX
  set Bad := fun τ : Fin 2 × Lb × (Fin 2 → ℤ) × (Fin 1 → ℤ) =>
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      τ.2.2.2 ≠ 0 ∧ circleNorm (X τ n) < N ^ (-(1 / 2 : ℝ))) with hBad
  -- step 1: the bad pairs lie in the union of the test sets
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := T.biUnion Bad) ?_)) ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnM, hn⟩ := hn
    unfold CUpRootTest at hn
    push Not at hn
    obtain ⟨i, b, k, hk, ℓ, hℓ0, hℓ, hlt⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨(i, b, k, ℓ), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, csmp3_mem_box hk, csmp3_mem_box hℓ⟩
    · rw [hBad, Finset.mem_filter]
      exact ⟨hnM, hℓ0, hlt⟩
  -- step 2: each test set is small
  have hone : ∀ τ ∈ T, ((Bad τ).card : ℝ) ≤ M * (10 * M * N ^ (-κ)) := by
    intro τ hτ
    obtain ⟨i, b, k, ℓ⟩ := τ
    rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hτ
    obtain ⟨-, -, hk, hℓ⟩ := hτ
    by_cases hℓ0 : ℓ = 0
    · have : Bad (i, b, k, ℓ) = ∅ := by
        rw [hBad, Finset.filter_eq_empty_iff]
        intro n _ h; exact h.1 hℓ0
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    have hℓ00 : ℓ 0 ≠ 0 := by
      intro h; apply hℓ0; funext m; rw [Subsingleton.elim m 0, h]; rfl
    have hkb : ∀ m, |(k m : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hk
    have hℓb : |((ℓ 0 : ℤ) : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hℓ 0
    have hy' : |(mixedQR0 q s ε N : ℝ) ^ s * cupRow k (w b)| ≤ N ^ (-(6 / 10 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact hw b k hkb
    -- the fibre bound
    have hfib : ∀ n₁ : ℕ, ((((Finset.range M).filter (fun n₂ : ℕ =>
        circleNorm (X (i, b, k, ℓ) (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        10 * M * N ^ (-κ)) := by
      intro n₁
      have hXe : ∀ n₂ : ℕ, X (i, b, k, ℓ) (n₁, n₂) =
          A₀ * ((csmp2Mult Bm (n₁, n₂) i : ℤ) : ℝ) ^ s *
              ((mixedQR0 q s ε N : ℝ) ^ s * cupRow k (w b)) +
            A₀ * ((ℓ 0 : ℝ) * ((mixedQR0 q s ε N : ℝ) ^ s / (mixedQTstar q s ε N : ℝ))) *
              ((csmp2Mult Bm (n₁, n₂) 1 : ℤ) : ℝ) ^ s :=
        fun n₂ => mixedQ_typeII_expr _ _ _ _ _ s k (w b) ℓ
      have key : ∃ y c₀ : ℝ, |y| ≤ N ^ (-(6 / 10 : ℝ)) ∧
          ∀ n₂ : ℕ, X (i, b, k, ℓ) (n₁, n₂) =
            (A₀ * (y + (ℓ 0 : ℝ) *
              ((mixedQR0 q s ε N : ℝ) ^ s / (mixedQTstar q s ε N : ℝ)))) *
                ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀ := by
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · refine ⟨0, A₀ * ((Bm + n₁ : ℤ) : ℝ) ^ s *
            ((mixedQR0 q s ε N : ℝ) ^ s * cupRow k (w b)), by rw [abs_zero]; positivity,
            fun n₂ => ?_⟩
          rw [hXe n₂, mixedQ_csmp2Mult_zero, mixedQ_csmp2Mult_one]
          ring
        · refine ⟨(mixedQR0 q s ε N : ℝ) ^ s * cupRow k (w b), 0, hy', fun n₂ => ?_⟩
          rw [hXe n₂, mixedQ_csmp2Mult_one]
          ring
      obtain ⟨y, c₀, hy0, hXe'⟩ := key
      obtain ⟨hlo, hhi⟩ := mixedQ_typeII_coef_sizes (s := s) hq hε hε1 hυ100 hok hA₀ e1 e2 e34
        hy0 hℓ00 hℓb
      rw [Finset.filter_congr (fun n₂ _ => by rw [hXe' n₂])]
      exact hcnt N hNN₃ _ c₀ hlo hhi M hM Bm
    have hle : Bad (i, b, k, ℓ) ⊆ ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
        circleNorm (X (i, b, k, ℓ) n) < N ^ (-(1 / 2 : ℝ))) := by
      intro n hn
      rw [hBad, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      exact ⟨hn.1, hn.2.2⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hle)).trans ?_
    rw [csmp3_card_filter_prod, Nat.cast_sum]
    calc ∑ a ∈ Finset.range M, ((((Finset.range M).filter (fun b' : ℕ =>
          circleNorm (X (i, b, k, ℓ) (a, b')) < N ^ (-(1 / 2 : ℝ)))).card : ℝ))
        ≤ ∑ _a ∈ Finset.range M, 10 * M * N ^ (-κ) := Finset.sum_le_sum fun a _ => hfib a
      _ = M * (10 * M * N ^ (-κ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- step 3: the number of tests
  have hTcard : (T.card : ℝ) ≤ 2 * nL * (27 * N ^ (3 * κ / 8)) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Finset.card_univ]
    have hU : (Fintype.card Lb : ℝ) ≤ nL := by exact_mod_cast hLb
    have hb2 := csmp3_box_card (n := 2) (X := N ^ υ) (Real.one_le_rpow hN1 hυ)
    have hb1 := csmp3_box_card (n := 1) (X := N ^ υ) (Real.one_le_rpow hN1 hυ)
    have hB : (Bx2.card : ℝ) * Bx1.card ≤ 27 * N ^ (3 * κ / 8) := by
      calc (Bx2.card : ℝ) * Bx1.card ≤ (3 * N ^ υ) ^ 2 * (3 * N ^ υ) ^ 1 :=
            mul_le_mul hb2 hb1 (Nat.cast_nonneg _) (by positivity)
        _ = 27 * (N ^ υ * N ^ υ * N ^ υ) := by ring
        _ = 27 * N ^ (3 * υ) := by rw [hNa, hNa]; ring_nf
        _ ≤ 27 * N ^ (3 * κ / 8) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
              (by norm_num)
    have hU0 : (0 : ℝ) ≤ (Fintype.card Lb : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    calc (2 : ℝ) * ((Fintype.card Lb : ℝ) * ((Bx2.card : ℝ) * Bx1.card))
        ≤ 2 * (nL * (27 * N ^ (3 * κ / 8))) := by gcongr
      _ = _ := by ring
  -- conclusion
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hfinal : 2 * nL * (27 * N ^ (3 * κ / 8)) * (10 * N ^ (-κ)) ≤ N ^ (-(κ / 4)) := by
    have h1 : 2 * (nL : ℝ) * (27 * N ^ (3 * κ / 8)) * (10 * N ^ (-κ)) =
        (540 * nL) * (N ^ (3 * κ / 8) * N ^ (-κ)) := by ring
    have h2 : N ^ (3 * κ / 8) * N ^ (-κ) * N ^ (3 * κ / 8) = N ^ (-(κ / 4)) := by
      rw [hNa, hNa]; ring_nf
    rw [h1]
    have h3 : 0 ≤ N ^ (3 * κ / 8) * N ^ (-κ) := by positivity
    nlinarith
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  calc (T.card : ℝ) * (M * (10 * M * N ^ (-κ)))
      = (T.card : ℝ) * (10 * N ^ (-κ)) * (M : ℝ) ^ 2 := by ring
    _ ≤ 2 * nL * (27 * N ^ (3 * κ / 8)) * (10 * N ^ (-κ)) * (M : ℝ) ^ 2 := by gcongr
    _ ≤ N ^ (-(κ / 4)) * (M : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) ^ 2 * N ^ (-(κ / 4)) := by ring

end GelfondSarnak.LocalLaws
