import GelfondSarnak.PisotNumeration.CSmp3RootI
import GelfondSarnak.PisotNumeration.CSmp3MonoCount
import GelfondSarnak.PisotNumeration.CSmp2MStage

/-!
# The root test in Type II

Paper, proof of Proposition `c:arithmetic-sampling`, paragraph "The root test and the
original offsets": "In Type II vary `m_g`. … the final leading coefficient has absolute value
between `N^{−.23}` and `N^{−.16}`, even if `i = g`. … The forbidden arc has length `2N^{−1/2}`;
the union over `O(N^{2dυ})` tests excludes at most `O(N^{−5dυ})` of the pairs."

* `csmp3RootPair c s ε N υ L_* λ`: the root test for two groups with leading coefficients
  `λ : Fin 2 → ℝ` (distinguished group `1`); `csmp3_rootTest_of_pair` transfers it to
  `CSampRootTest` of any datum with these leading coefficients.
* `csmp3_root_typeII`: for multipliers `m_i = B_m + n_i`, `(n₁, n₂) ∈ [0, M)²`, `M ≥ N²`, and
  `λ_i = A_0 m_i^s`, at most `M² N^{−κ_s/4}` pairs fail the root test, provided
  `dυ ≤ κ_s/8` (`κ_s = 1/(1000 s 2^s)`). The bad proportion `N^{−κ_s/4}` replaces the paper's
  `O(N^{−5dυ})`; it is a fixed power of `N` depending only on `s`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter GelfondSarnak.Parameters

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The root test for two groups with leading coefficients `λ`, distinguished group `1`. -/
def csmp3RootPair (c : ℝ) (s : ℕ) (ε N υ Lstar : ℝ) (lam : Fin 2 → ℝ) : Prop :=
  ∀ (i : Fin 2) (r : ℕ), csampH β ε N < r → r ≤ csampUpperCount β Lstar ε N →
    CUpRootTest s 1 N υ (fun m => lam i * csampPt β c ((r + 1) * csampW β ε N) 1 m)
      (fun m => lam 1 * csampPt β c (csampRstar β ε N) 1 m)

/-- The pair form of the root test gives `CSampRootTest` for two groups. -/
theorem csmp3_rootTest_of_pair (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ)
    (hng : sh.ng = 2) (D : CSampLocalDatum sh) (lam : Fin 2 → ℝ)
    (hlead : ∀ i : Fin sh.ng, D.lead i = lam ⟨i.val, by omega⟩)
    (h : csmp3RootPair (β := β) (c : ℝ) sh.s ε N sh.υ sh.Lstar lam) :
    CSampRootTest c sh ε N D := by
  intro i r hr hrm
  have hg : (⟨sh.g₀.val, by omega⟩ : Fin 2) = 1 := Fin.ext (by
    have := sh.g₀_last; simp; omega)
  rw [hlead i, hlead sh.g₀, hg]
  exact h _ r hr hrm

/-- Cardinality of a filtered product as a sum of fibres. -/
theorem csmp3_card_filter_prod (A B : Finset ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    ((A ×ˢ B).filter p).card = ∑ a ∈ A, (B.filter (fun b => p (a, b))).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

/-- `C (log_β N + 2) ≤ N^a` eventually. -/
theorem csmp3_ev_log (hβ : 1 < β) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, C * (Real.logb β N + 2) ≤ N ^ a := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  set C' : ℝ := |C| / (a / 2 * Real.log β) with hC'
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    csamp_ev_mul_le (2 * C') (p := a / 2) (q := a) (by linarith),
    eventually_constant_le_rpow ha (4 * |C|)] with N hN1 e1 e2
  have hN0 : 0 < N := by linarith
  have hlog : Real.logb β N ≤ N ^ (a / 2) / (a / 2 * Real.log β) := by
    rw [Real.logb, div_le_div_iff₀ hlβ (by positivity)]
    have := Real.log_le_rpow_div hN0.le (by positivity : 0 < a / 2)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hlog0 : 0 ≤ Real.logb β N := Real.logb_nonneg hβ hN1
  calc C * (Real.logb β N + 2) ≤ |C| * (Real.logb β N + 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ |C| * (N ^ (a / 2) / (a / 2 * Real.log β) + 2) := by gcongr
    _ = C' * N ^ (a / 2) + 2 * |C| := by rw [hC']; ring
    _ ≤ N ^ a := by nlinarith [abs_nonneg C]

/-- The integral box `[−⌊X⌋, ⌊X⌋]^d` contains every row with coordinates at most `X`. -/
theorem csmp3_mem_box {n : ℕ} {X : ℝ} {k : Fin n → ℤ} (hk : ∀ m, |(k m : ℝ)| ≤ X) :
    k ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊) := by
  rw [Fintype.mem_piFinset]
  intro m
  have h1 : (k m).natAbs ≤ ⌊X⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_natAbs]; push_cast; exact hk m
  have h2 : |k m| ≤ (⌊X⌋₊ : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  rw [Finset.mem_Icc]
  exact abs_le.mp h2

theorem csmp3_box_coord {n : ℕ} {X : ℝ} (hX : 0 ≤ X) {k : Fin n → ℤ}
    (hk : k ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊)) (m : Fin n) :
    |(k m : ℝ)| ≤ X := by
  rw [Fintype.mem_piFinset] at hk
  have h := Finset.mem_Icc.mp (hk m)
  have h2 : |k m| ≤ (⌊X⌋₊ : ℤ) := abs_le.mpr h
  have h3 : |(k m : ℝ)| ≤ (⌊X⌋₊ : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast h2
  exact h3.trans (Nat.floor_le hX)

theorem csmp3_box_card {n : ℕ} {X : ℝ} (hX : 1 ≤ X) :
    ((Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊)).card : ℝ) ≤
      (3 * X) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have hf : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have : (((⌊X⌋₊ : ℤ) + 1 - -(⌊X⌋₊ : ℤ)).toNat : ℝ) = 2 * ⌊X⌋₊ + 1 := by
    rw [show ((⌊X⌋₊ : ℤ) + 1 - -(⌊X⌋₊ : ℤ)) = ((2 * ⌊X⌋₊ + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [this]
  linarith

open Classical in
/-- Paper: c:arithmetic-sampling, the root test in Type II: all but `M² N^{−κ_s/4}` of the
multiplier pairs pass the root test. -/
theorem csmp3_root_typeII (hP : IsPisot β) {c : ℝ} (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) {A0 : ℝ} (hA0 : A0 ≠ 0) {s : ℕ} (hs : 1 ≤ s) (Lstar : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ υ : ℝ, 0 ≤ υ → (dimP β : ℝ) * υ ≤ csmp3Kappa s / 8 →
      ∀ M : ℕ, N ^ (2 : ℝ) ≤ M → ∀ Bm : ℤ,
        ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ csmp3RootPair (β := β) c s ε N υ Lstar
            (fun i => A0 * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s))).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(csmp3Kappa s / 4)) := by
  classical
  have hκ := csmp3Kappa_pos hs
  have hκ1 := csmp3Kappa_le hs
  set κ := csmp3Kappa s with hκdef
  have hA : 0 < |A0| := abs_pos.mpr hA0
  obtain ⟨N₁, hN₁1, hΛ⟩ := csmp3_Lambda_bounds hP hc hε hε1
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₃, -, hcnt⟩ := csmp3_monomial_count hs
  have ev := (eventually_ge_atTop (max (max N₁ N₂) N₃)).and <|
    (csamp_ev_mul_le (1 / |A0|) (p := -(1 / 3 : ℝ)) (q := -(1 / 4)) (by norm_num)).and <|
    (csamp_ev_mul_le |A0| (p := -(1 / 6 : ℝ)) (q := -(1 / 7)) (by norm_num)).and
    (csmp3_ev_log hP.2.1 (20 * 9 ^ dimP β * (|Lstar| + 1)) (a := κ / 2) (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN υ hυ hdυ M hM Bm => ?_⟩
  obtain ⟨hNm, e1, e2, e3⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNm
  have hNN₃ : N₃ ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, hW1, hHW, -, -, -, -, -⟩ := hpow N hNN₂
  have hdυ' : (dimP β : ℝ) * υ ≤ 1 / 100 := by
    have : κ / 8 ≤ 1 / 100 := by linarith
    linarith
  set W := csampW β ε N
  set H := csampH β ε N
  set mU := csampUpperCount β Lstar ε N
  set Rs := csampRstar β ε N
  set Bx := Fintype.piFinset (fun _ : Fin (dimP β) => Finset.Icc (-(⌊N ^ υ⌋₊ : ℤ)) ⌊N ^ υ⌋₊)
    with hBx
  set T := (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.Icc (H + 1) mU ×ˢ (Bx ×ˢ Bx)) with hT
  set lam : ℕ × ℕ → Fin 2 → ℝ := fun n i => A0 * ((csmp2Mult Bm n i : ℤ) : ℝ) ^ s with hlam
  set X : (Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ)) → ℕ × ℕ → ℝ :=
    fun τ n => lam n 1 * ((-(1 / c) / β ^ Rs) * xiF β τ.2.2.2) +
      lam n τ.1 * ((-(1 / c) / β ^ ((τ.2.1 + 1) * W)) * xiF β τ.2.2.1) with hX
  set Bad := fun τ : Fin 2 × ℕ × (Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ) =>
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      τ.2.2.2 ≠ 0 ∧ circleNorm (X τ n) < N ^ (-(1 / 2 : ℝ))) with hBad
  -- step 1: the bad pairs lie in the union of the test sets
  have hsub : ((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
      ¬ csmp3RootPair (β := β) c s ε N υ Lstar (lam n)) ⊆ T.biUnion Bad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnM, hn⟩ := hn
    unfold csmp3RootPair CUpRootTest at hn
    push Not at hn
    obtain ⟨i, r, hr, hrm, k, hk, ℓ, hℓ0, hℓ, hlt⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨(i, r, k, ℓ), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, ⟨Nat.succ_le_of_lt hr, hrm⟩, csmp3_mem_box hk, csmp3_mem_box hℓ⟩
    · rw [hBad, Finset.mem_filter]
      refine ⟨hnM, hℓ0, ?_⟩
      rw [csmp3_root_expr] at hlt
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
    have hkb : ∀ m, |(k m : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hk
    have hℓb : ∀ m, |(ℓ m : ℝ)| ≤ N ^ υ := csmp3_box_coord (by positivity) hℓ
    have hbig : N ≤ β ^ ((r + 1) * W) := csmp3_upper_pow hP hHW (Nat.lt_of_succ_le hr1)
    have hlead : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        N ^ (-(1 / 3 : ℝ)) ≤ |A0 * ((-(1 / c) / β ^ Rs) * xiF β ℓ +
          δ * ((-(1 / c) / β ^ ((r + 1) * W)) * xiF β k))| ∧
        |A0 * ((-(1 / c) / β ^ Rs) * xiF β ℓ +
          δ * ((-(1 / c) / β ^ ((r + 1) * W)) * xiF β k))| ≤ N ^ (-(1 / 7 : ℝ)) := by
      intro δ hδ0 hδ1
      obtain ⟨hlo, hup⟩ := hΛ N hNN₁ υ hυ hdυ' _ hbig δ hδ0 hδ1 k ℓ hkb hℓ0 hℓb
      rw [abs_mul]
      constructor
      · have : 1 / |A0| * N ^ (-(1 / 3 : ℝ)) * |A0| = N ^ (-(1 / 3 : ℝ)) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hlo hA.le, mul_le_mul_of_nonneg_right e1 hA.le]
      · nlinarith [mul_le_mul_of_nonneg_left hup hA.le]
    -- the fibre bound
    have hfib : ∀ n₁ : ℕ, ((((Finset.range M).filter (fun n₂ : ℕ =>
        circleNorm (X (i, r, k, ℓ) (n₁, n₂)) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        10 * M * N ^ (-κ)) := by
      intro n₁
      have hm1 : ∀ n₂ : ℕ, lam (n₁, n₂) 1 = A0 * ((Bm + n₂ : ℤ) : ℝ) ^ s := fun n₂ => by
        simp [hlam, csmp2Mult]
      have hm0 : ∀ n₂ : ℕ, lam (n₁, n₂) 0 = A0 * ((Bm + n₁ : ℤ) : ℝ) ^ s := fun n₂ => by
        simp [hlam, csmp2Mult]
      have key : ∃ a c₀ : ℝ, N ^ (-(1 / 3 : ℝ)) ≤ |a| ∧ |a| ≤ N ^ (-(1 / 7 : ℝ)) ∧
          ∀ n₂ : ℕ, X (i, r, k, ℓ) (n₁, n₂) = a * ((Bm + n₂ : ℤ) : ℝ) ^ s + c₀ := by
        fin_cases i
        · obtain ⟨hlo, hup⟩ := hlead 0 le_rfl zero_le_one
          refine ⟨_, A0 * ((Bm + n₁ : ℤ) : ℝ) ^ s *
            ((-(1 / c) / β ^ ((r + 1) * W)) * xiF β k), hlo, hup, fun n₂ => ?_⟩
          simp [hX, hlam, csmp2Mult]
          ring
        · obtain ⟨hlo, hup⟩ := hlead 1 zero_le_one le_rfl
          refine ⟨_, 0, hlo, hup, fun n₂ => ?_⟩
          simp [hX, hlam, csmp2Mult]
          ring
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
    have hU : ((mU + 1 - (H + 1) : ℕ) : ℝ) ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
      have h1 : ((mU + 1 - (H + 1) : ℕ) : ℝ) ≤ mU := by exact_mod_cast (by omega)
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
    have hU0 : (0 : ℝ) ≤ ((mU + 1 - (H + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL0 : 0 ≤ (|Lstar| + 1) * (Real.logb β N + 2) := by
      have := Real.logb_nonneg hP.2.1 hN1; positivity
    refine le_trans (le_of_eq (by push_cast; ring :
      _ = (2 : ℝ) * (((mU + 1 - (H + 1) : ℕ) : ℝ) * ((Bx.card : ℝ) * Bx.card)))) ?_
    calc (2 : ℝ) * (((mU + 1 - (H + 1) : ℕ) : ℝ) * ((Bx.card : ℝ) * Bx.card))
        ≤ 2 * (((|Lstar| + 1) * (Real.logb β N + 2)) * (9 ^ dimP β * N ^ (κ / 4))) := by
          gcongr
      _ = _ := by ring
  -- conclusion
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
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
