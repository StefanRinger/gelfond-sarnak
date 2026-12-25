import GelfondSarnak.PisotNumeration.COstSRoot
import GelfondSarnak.PisotNumeration.CSmp3RootII

/-!
# Ostrowski sampling: the root test in Type II

Paper, proof of Proposition `c:ostrowski-sampling`: "In Type II vary `m_g`. At frequencies
through `N^{20υ}` and differences through `N^{1/(100s)}`, the nonzero multiplier of the leading
coefficient has size at most `N^{.02}`. Its `A_0lα` part has distance `≫ N^{−.07}`, while the
possible upper perturbation for `i = g` has size `O(N^{−.93})`. Weyl differencing gives means
`O(N^{−100υ})` and discrepancy `O(N^{−10υ})`. There are `O(N^{3υ})` root tests …, so their
exclusion costs `O(N^{−7υ})`."

* `costsRootPair a s ε N υ L_* λ`: the root test for two groups with leading coefficients
  `λ : Fin 2 → ℝ`, distinguished group `1`; `costs_rootTest_of_pair` transfers it to
  `COstLRootTest` of every datum with these leading coefficients;
* `costs_root_typeII`: for multipliers `m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`, `M ≥ N²`,
  `λ_i = (c_s/B_p) m_i^s`, at most `M² N^{−κ/4}` pairs fail the root test once `υ ≤ κ/8`
  (`κ = costsKappa s`).  The proportion `N^{−κ/4}` replaces the paper's `O(N^{−7υ})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration GelfondSarnak.Parameters Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- The root test for two groups with leading coefficients `λ`, distinguished group `1`. -/
def costsRootPair (a : ℕ → ℕ) (s : ℕ) (ε N υ Lstar : ℝ) (lam : Fin 2 → ℝ) : Prop :=
  ∀ (i : Fin 2) (r : ℕ), costlH ε < r → r ≤ costlM Lstar ε →
    CUpRootTest s 1 N υ (fun m => lam i * bvec a (costlh a ε N r) m)
      (fun _ : Fin 1 => lam 1 * alpha a)

/-- The pair form of the root test gives `COstLRootTest` for two groups. -/
theorem costs_rootTest_of_pair {sh : COstLShape} (ε N : ℝ) (hng : sh.ng = 2)
    (hg : sh.g₀.val = 1) (D : COstLDatum sh) (lam : Fin 2 → ℝ)
    (hlead : ∀ i : Fin sh.ng, D.lead i = lam ⟨i.val, by omega⟩)
    (h : costsRootPair a sh.s ε N sh.υ sh.Lstar lam) : COstLRootTest a sh ε N D := by
  intro i r hr hrm
  have hg' : (⟨sh.g₀.val, by omega⟩ : Fin 2) = 1 := Fin.ext hg
  rw [hlead i, hlead sh.g₀, hg']
  exact h _ r hr hrm

/-- The root expression, unfolded. -/
theorem costs_root_expr (s : ℕ) (lam : Fin 2 → ℝ) (i : Fin 2) (b : Fin 2 → ℝ) (k : Fin 2 → ℤ)
    (ℓ : Fin 1 → ℤ) :
    ((1 : ℕ) : ℝ) ^ s * (cupRow k (fun m => lam i * b m) + cupRow ℓ (fun _ => lam 1 * alpha a)) =
      lam i * cupRow k b + (ℓ 0 : ℝ) * (lam 1 * alpha a) := by
  rw [costs_cupRow_smul, costs_cupRow_one, Nat.cast_one, one_pow, one_mul]

open Classical in
/-- Paper: c:ostrowski-sampling, the root test in Type II: all but `M² N^{−κ/4}` of the
multiplier pairs pass the root test. -/
theorem costs_root_typeII (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) {cf : ℤ} (hcf : cf ≠ 0)
    {Bp : ℕ} (hBp : Bp ≠ 0) (Lstar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → υ ≤ costsKappa s / 8 →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ costsRootPair a s ε N υ Lstar
            (fun i => (cf : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s))).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(costsKappa s / 4)) := by
  classical
  have hκ := costsKappa_pos hs
  have hκ1 := costsKappa_le hs
  set κ := costsKappa s with hκdef
  obtain ⟨N₃, hN₃1, hcnt⟩ := costs_dioph_count hs
  set mU := costlM Lstar ε with hmU
  have ev := (eventually_ge_atTop (max N₃ 2)).and <|
    (csamp_ev_mul_le (8 * ((A : ℝ) + 1) * Bp * |(cf : ℝ)|) (p := 3 / 10) (q := 1 / 2)
      (by norm_num)).and
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 3 * κ / 8) (540 * (mU : ℝ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN υ hυ hυκ M hM Bm => ?_⟩
  obtain ⟨hNm, eC, eL⟩ := hN₀ N hN
  have hNN₃ : N₃ ≤ N := le_trans (le_max_left _ _) hNm
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  have hQ : 1 < costlQ ε N := Real.one_lt_rpow (by linarith) hε
  have hυ10 : υ ≤ 1 / 10 := by linarith
  have hNυ : N ^ υ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hυ10
  set H := costlH ε
  set Bx2 := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx2
  set Bx1 := Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx1
  set T := (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc (H + 1) mU ×ˢ (Bx2 ×ˢ Bx1)) with hT
  set lam : ℕ × ℕ → Fin 2 → ℝ := fun n i => (cf : ℝ) / Bp * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s
    with hlam
  set X : (Fin 2 × ℕ × (Fin 2 → ℤ) × (Fin 1 → ℤ)) → ℕ × ℕ → ℝ :=
    fun τ n => lam n τ.1 * cupRow τ.2.2.1 (bvec a (costlh a ε N τ.2.1)) +
      (τ.2.2.2 0 : ℝ) * (lam n 1 * alpha a) with hX
  set Bad := fun τ : Fin 2 × ℕ × (Fin 2 → ℤ) × (Fin 1 → ℤ) =>
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      τ.2.2.2 ≠ 0 ∧ circleNorm (X τ n) < N ^ (-(1 / 2 : ℝ))) with hBad
  -- step 1: the bad pairs lie in the union of the test sets
  have hsub : ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      ¬ costsRootPair a s ε N υ Lstar (lam n)) ⊆ T.biUnion Bad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnM, hn⟩ := hn
    unfold costsRootPair CUpRootTest at hn
    push Not at hn
    obtain ⟨i, r, hr, hrm, k, hk, ℓ, hℓ0, hℓ, hlt⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨(i, r, k, ℓ), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, ⟨Nat.succ_le_of_lt hr, hrm⟩, csmp3_mem_box hk, csmp3_mem_box hℓ⟩
    · rw [hBad, Finset.mem_filter]
      refine ⟨hnM, hℓ0, ?_⟩
      rw [costs_root_expr] at hlt
      exact hlt
  -- step 2: each test set is small
  have hone : ∀ τ ∈ T, ((Bad τ).card : ℝ) ≤ M * (10 * M * N ^ (-κ)) := by
    intro τ hτ
    obtain ⟨i, r, k, ℓ⟩ := τ
    rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc] at hτ
    obtain ⟨-, ⟨hr1, -⟩, hk, hℓ⟩ := hτ
    by_cases hℓ0 : ℓ = 0
    · have : Bad (i, r, k, ℓ) = ∅ := by
        rw [hBad, Finset.filter_eq_empty_iff]
        intro n _ h; exact h.1 hℓ0
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    have hℓ00 : ℓ 0 ≠ 0 := by
      intro h; apply hℓ0; funext m; rw [Subsingleton.elim m 0, h]; rfl
    have hkb : ∀ m, |(k m : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hk
    have hℓb : |(ℓ 0 : ℝ)| ≤ N ^ (1 / 10 : ℝ) :=
      (csmp3_box_coord (by positivity) hℓ 0).trans hNυ
    have hxs := costs_bdot_small hb hε hN1 hQ (Nat.lt_of_succ_le hr1) hυ10 k hkb
    have hdio : ∀ x : ℝ, |x| ≤ 2 * N ^ (1 / 10 : ℝ) / N → ∀ n : ℤ, n ≠ 0 →
        |(n : ℝ)| ≤ N ^ (1 / 5 : ℝ) →
        N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (n * ((cf / Bp) * (x + (ℓ 0 : ℤ) * alpha a))) :=
      fun x hx n hn hnN => costs_pert_circ hb hBp cf hcf hN1 le_rfl (ℓ 0) hℓ00 hℓb x hx eC n hn
        hnN
    -- the fibre bound
    have hfib : ∀ n₁ : ℕ, ((((Finset.range M).filter (fun n₂ : ℕ =>
        circleNorm (X (i, r, k, ℓ) (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        10 * M * N ^ (-κ)) := by
      intro n₁
      have key : ∃ x c₀ : ℝ, |x| ≤ 2 * N ^ (1 / 10 : ℝ) / N ∧
          ∀ n₂ : ℕ, X (i, r, k, ℓ) (n₁, n₂) =
            ((cf / Bp) * (x + (ℓ 0 : ℤ) * alpha a)) * ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀ := by
        fin_cases i
        · refine ⟨0, (cf : ℝ) / Bp * ((Bm + n₁ : ℤ) : ℝ) ^ s *
            cupRow k (bvec a (costlh a ε N r)), by simp; positivity, fun n₂ => ?_⟩
          simp [hX, hlam, csmp2Mult]
          ring
        · refine ⟨cupRow k (bvec a (costlh a ε N r)), 0, hxs, fun n₂ => ?_⟩
          simp [hX, hlam, csmp2Mult]
          ring
      obtain ⟨x, c₀, hx, hXe⟩ := key
      rw [Finset.filter_congr (fun n₂ _ => by rw [hXe n₂])]
      exact hcnt N hNN₃ _ c₀ (hdio x hx) M hM Bm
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
  have hTcard : (T.card : ℝ) ≤ 2 * mU * (27 * N ^ (3 * κ / 8)) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Nat.card_Icc]
    have hU : ((mU + 1 - (H + 1) : ℕ) : ℝ) ≤ mU := by exact_mod_cast (by omega)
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
    have hU0 : (0 : ℝ) ≤ ((mU + 1 - (H + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    calc (2 : ℝ) * (((mU + 1 - (H + 1) : ℕ) : ℝ) * ((Bx2.card : ℝ) * Bx1.card))
        ≤ 2 * (mU * (27 * N ^ (3 * κ / 8))) := by gcongr
      _ = _ := by ring
  -- conclusion
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hfinal : 2 * mU * (27 * N ^ (3 * κ / 8)) * (10 * N ^ (-κ)) ≤ N ^ (-(κ / 4)) := by
    have h1 : 2 * (mU : ℝ) * (27 * N ^ (3 * κ / 8)) * (10 * N ^ (-κ)) =
        (540 * mU) * (N ^ (3 * κ / 8) * N ^ (-κ)) := by ring
    have h2 : N ^ (3 * κ / 8) * N ^ (-κ) * N ^ (3 * κ / 8) = N ^ (-(κ / 4)) := by
      rw [hNa, hNa]; ring_nf
    rw [h1]
    have h3 : 0 ≤ N ^ (3 * κ / 8) * N ^ (-κ) := by positivity
    nlinarith
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  calc (T.card : ℝ) * (M * (10 * M * N ^ (-κ)))
      = (T.card : ℝ) * (10 * N ^ (-κ)) * (M : ℝ) ^ 2 := by ring
    _ ≤ 2 * mU * (27 * N ^ (3 * κ / 8)) * (10 * N ^ (-κ)) * (M : ℝ) ^ 2 := by gcongr
    _ ≤ N ^ (-(κ / 4)) * (M : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) ^ 2 * N ^ (-(κ / 4)) := by ring

end GelfondSarnak.PisotNumeration.COst
