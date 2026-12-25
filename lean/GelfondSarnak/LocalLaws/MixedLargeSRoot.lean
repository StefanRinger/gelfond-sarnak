import GelfondSarnak.LocalLaws.MixedLargeSOrd
import GelfondSarnak.PisotNumeration.COstSRootII

/-!
# Root tests at all upper windows in case Z

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Root tests at all upper
windows", eq. `cllt:jointroot`: "Let `λ_i` denote either `k/Q_a^h` at an upper ordinary window of
index `h`, or `φ^{-h}(k + k'/φ)` at a Zeckendorf upper endpoint `h = uW`. Require
`‖R_0^s(C_i λ_i + l ξ C_g)‖ ≥ N^{-1/2}` (`|k|, |k'| ≤ N^υ`, `1 ≤ |l| ≤ N^υ`). … In case Z,
`R_0 = 1`, `ξ = φ`, `|λ_i| ≤ 2N^{-1+υ}`, so the last argument of Proposition
`c:ostrowski-sampling` applies. Explicitly, in Type I the first term has size `O(N^{-0.94})` and
the second has distance `≫ N^{-0.06}` … In Type II fix `m_1` and vary `m_2`. … The number of tests
is `O(N^{3υ})` because the number of windows is bounded independently of `X`. The pair exclusions
thus cost `O(N^{-7υ})` in total."

Here the root tests are proved for an arbitrary finite family of upper coordinate vectors `w_b`
with `|k · w_b| ≤ 2 N^{1/10}/N` for `|k| ≤ N^υ` (both the Zeckendorf coordinates `b_{h_r}`,
`r > H`, by `PisotNumeration.COst.costs_bdot_small`, and the ordinary coordinates `(Q_a^{-u}, 0)`,
`Q_a^u ≥ N`, by `mixeds_ordV_small`), for the Ostrowski row `α` of bounded partial quotients:

* `mixeds_root_one`: Type I, every datum (copy of `PisotNumeration.COst.costs_root_typeI`);
* `mixeds_root_typeII`: Type II, all but `M² N^{-κ/4}` multiplier pairs (copy of
  `PisotNumeration.COst.costs_root_typeII` with the label set `Fin 2 × Icc (H+1) m` replaced by a finite
  family of at most `nL` labels).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Parameters Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- The ordinary coordinates `(Q^{-u}, 0)` with `Q^u ≥ N` are small:
`|k · w| ≤ N^υ/N ≤ 2N^{1/10}/N`. -/
theorem mixeds_ordV_small {N υ : ℝ} (hN1 : 1 ≤ N) (hυ : υ ≤ 1 / 10) {Q u : ℕ}
    (hQu : N ≤ (Q : ℝ) ^ u) (k : Fin 2 → ℤ) (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    |cupRow k (mixedsOV Q u)| ≤ 2 * N ^ (1 / 10 : ℝ) / N := by
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < (Q : ℝ) ^ u := lt_of_lt_of_le hN0 hQu
  unfold cupRow
  rw [Fin.sum_univ_two]
  simp only [mixedsOV, ite_true, one_ne_zero, ite_false, mul_zero, add_zero]
  rw [abs_mul, abs_inv, abs_of_pos hQ0]
  have hNυ : N ^ υ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hυ
  have h1 : |(k 0 : ℝ)| * ((Q : ℝ) ^ u)⁻¹ ≤ N ^ (1 / 10 : ℝ) * N⁻¹ :=
    mul_le_mul ((hk 0).trans hNυ) (inv_anti₀ hN0 hQu) (by positivity) (by positivity)
  have h2 : 0 ≤ N ^ (1 / 10 : ℝ) * N⁻¹ := by positivity
  rw [div_eq_mul_inv]
  linarith

/-- Paper: `cllt:jointroot` in Type I (`R_0 = 1`, `ξ = α`): for the leading coefficient
`C = c/B` with `0 ≠ |c| ≤ C_a`, `8(A+1) B C_a N^{3/10} ≤ N^{1/2}`, and a coordinate vector `w`
with `|k · w| ≤ 2N^{1/10}/N` for `|k| ≤ N^υ`, the root test holds at `w`. -/
theorem mixeds_root_one (hb : Bounded a A) (s : ℕ) {B : ℕ} (hB : B ≠ 0) (c : ℤ) (hc : c ≠ 0)
    {Ca N υ : ℝ} (hN1 : 1 ≤ N) (hυ : υ ≤ 1 / 10) (hcC : |(c : ℝ)| ≤ Ca)
    (hNC : 8 * ((A : ℝ) + 1) * B * Ca * N ^ (3 / 10 : ℝ) ≤ N ^ (1 / 2 : ℝ)) (w : Fin 2 → ℝ)
    (hw : ∀ k : Fin 2 → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) → |cupRow k w| ≤ 2 * N ^ (1 / 10 : ℝ) / N) :
    CUpRootTest s 1 N υ (fun m => (c : ℝ) / B * w m) (fun _ : Fin 1 => (c : ℝ) / B * alpha a) := by
  intro k hk ℓ hℓ hℓN
  rw [costs_cupRow_smul, costs_cupRow_one, Nat.cast_one, one_pow, one_mul]
  have hNυ : N ^ υ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hυ
  have hℓ0 : ℓ 0 ≠ 0 := by
    intro h; apply hℓ; funext m; rw [Subsingleton.elim m 0, h]; rfl
  have h := costs_pert_circ hb hB c hc hN1 hcC (ℓ 0) hℓ0 ((hℓN 0).trans hNυ) _ (hw k hk) hNC 1
    one_ne_zero (by simp; exact Real.one_le_rpow hN1 (by norm_num))
  refine le_trans h (le_of_eq ?_)
  congr 1
  push_cast
  ring

open Classical in
/-- Paper: `cllt:jointroot` in Type II: for multipliers `m_i = B_m + n_i`,
`(n₁, n₂) ∈ [0, M)²`, `M ≥ N²`, leading coefficients `λ_i = (c/B) m_i^s`, and at most `nL`
coordinate vectors `w_b` with `|k · w_b| ≤ 2N^{1/10}/N` for `|k| ≤ N^υ`, at most
`M² N^{-κ/4}` pairs fail one of the root tests `‖λ_i (k · w_b) + l α λ_2‖ ≥ N^{-1/2}`
(`υ ≤ κ/8`, `κ = costsKappa s`). Copy of `PisotNumeration.COst.costs_root_typeII`. -/
theorem mixeds_root_typeII (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) {cf : ℤ} (hcf : cf ≠ 0)
    {Bp : ℕ} (hBp : Bp ≠ 0) (nL : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → υ ≤ costsKappa s / 8 →
      ∀ (Lb : Type) [Fintype Lb], Fintype.card Lb ≤ nL → ∀ w : Lb → Fin 2 → ℝ,
      (∀ b (k : Fin 2 → ℤ), (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
        |cupRow k (w b)| ≤ 2 * N ^ (1 / 10 : ℝ) / N) →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ ∀ (i : Fin 2) (b : Lb), CUpRootTest s 1 N υ
            (fun m => (cf : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s * w b m)
            (fun _ : Fin 1 => (cf : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * alpha a))).card :
            ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(costsKappa s / 4)) := by
  classical
  have hκ := costsKappa_pos hs
  have hκ1 := costsKappa_le hs
  set κ := costsKappa s with hκdef
  obtain ⟨N₃, hN₃1, hcnt⟩ := costs_dioph_count hs
  have ev := (eventually_ge_atTop (max N₃ 2)).and <|
    (csamp_ev_mul_le (8 * ((A : ℝ) + 1) * Bp * |(cf : ℝ)|) (p := 3 / 10) (q := 1 / 2)
      (by norm_num)).and
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 3 * κ / 8) (540 * (nL : ℝ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN υ hυ hυκ Lb _ hLb w hw M hM Bm => ?_⟩
  obtain ⟨hNm, eC, eL⟩ := hN₀ N hN
  have hNN₃ : N₃ ≤ N := le_trans (le_max_left _ _) hNm
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  have hυ10 : υ ≤ 1 / 10 := by linarith
  have hNυ : N ^ υ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hυ10
  set Bx2 := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx2
  set Bx1 := Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx1
  set T := (Finset.univ : Finset (Fin 2)) ×ˢ ((Finset.univ : Finset Lb) ×ˢ (Bx2 ×ˢ Bx1))
    with hT
  set lam : ℕ × ℕ → Fin 2 → ℝ := fun n i => (cf : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s
    with hlam
  set X : (Fin 2 × Lb × (Fin 2 → ℤ) × (Fin 1 → ℤ)) → ℕ × ℕ → ℝ :=
    fun τ n => lam n τ.1 * cupRow τ.2.2.1 (w τ.2.1) +
      (τ.2.2.2 0 : ℝ) * (lam n 1 * alpha a) with hX
  set Bad := fun τ : Fin 2 × Lb × (Fin 2 → ℤ) × (Fin 1 → ℤ) =>
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      τ.2.2.2 ≠ 0 ∧ circleNorm (X τ n) < N ^ (-(1 / 2 : ℝ))) with hBad
  -- step 1: the bad pairs lie in the union of the test sets
  have hsub : ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      ¬ ∀ (i : Fin 2) (b : Lb), CUpRootTest s 1 N υ
        (fun m => (cf : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s * w b m)
        (fun _ : Fin 1 => (cf : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * alpha a)) ⊆
      T.biUnion Bad := by
    intro n hn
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
      refine ⟨hnM, hℓ0, ?_⟩
      have e : ((1 : ℕ) : ℝ) ^ s * (cupRow k (fun m => (cf : ℝ) / Bp *
          ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s * w b m) + cupRow ℓ (fun _ : Fin 1 =>
          (cf : ℝ) / Bp * ((csmp2Mult Bm n 1 : ℤ) : ℝ) ^ s * alpha a)) = X (i, b, k, ℓ) n := by
        rw [costs_cupRow_smul, costs_cupRow_one, Nat.cast_one, one_pow, one_mul]
      rw [e] at hlt
      exact hlt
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
    have hℓb : |(ℓ 0 : ℝ)| ≤ N ^ (1 / 10 : ℝ) :=
      (csmp3_box_coord (by positivity) hℓ 0).trans hNυ
    have hxs := hw b k hkb
    have hdio : ∀ x : ℝ, |x| ≤ 2 * N ^ (1 / 10 : ℝ) / N → ∀ n : ℤ, n ≠ 0 →
        |(n : ℝ)| ≤ N ^ (1 / 5 : ℝ) →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (n * ((cf / Bp) * (x + (ℓ 0 : ℤ) * alpha a))) :=
      fun x hx n hn hnN => costs_pert_circ hb hBp cf hcf hN1 le_rfl (ℓ 0) hℓ00 hℓb x hx eC n hn
        hnN
    -- the fibre bound
    have hfib : ∀ n₁ : ℕ, ((((Finset.range M).filter (fun n₂ : ℕ =>
        circleNorm (X (i, b, k, ℓ) (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        10 * M * N ^ (-κ)) := by
      intro n₁
      have key : ∃ x c₀ : ℝ, |x| ≤ 2 * N ^ (1 / 10 : ℝ) / N ∧
          ∀ n₂ : ℕ, X (i, b, k, ℓ) (n₁, n₂) =
            ((cf / Bp) * (x + (ℓ 0 : ℤ) * alpha a)) * ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀ := by
        fin_cases i
        · refine ⟨0, (cf : ℝ) / Bp * ((Bm + n₁ : ℤ) : ℝ) ^ s * cupRow k (w b), by simp; positivity,
            fun n₂ => ?_⟩
          simp [hX, hlam, csmp2Mult]
          ring
        · refine ⟨cupRow k (w b), 0, hxs, fun n₂ => ?_⟩
          simp [hX, hlam, csmp2Mult]
          ring
      obtain ⟨x, c₀, hx, hXe⟩ := key
      rw [Finset.filter_congr (fun n₂ _ => by rw [hXe n₂])]
      exact hcnt N hNN₃ _ c₀ (hdio x hx) M hM Bm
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
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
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
