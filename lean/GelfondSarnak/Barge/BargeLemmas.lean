import GelfondSarnak.Barge.BargeConfig
import GelfondSarnak.Barge.BargeAsym

/-!
# Barge's Lemmas `stably equiv 2`, `initial stability`, `eventually` (Barge, ETDS 2018, §4)

Non-simple Parry and rank one fails: initial stability (`dis_barge`), stable equivalence of `T_i`
and `T_i⁰` (`sEq_Tz`), and the criterion `fp_barge` for the quotient substitution (the
terminal-letter criteria are in `BargeLP`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot TSubst Filter Topology

noncomputable section

/-! ### Generic lemmas on tilings and dense coincidence -/

namespace TSubst

variable {S : TSubst}

theorem bl_exists_len_lb : ∃ m > 0, ∀ a : S.A, m ≤ S.len a := by
  obtain ⟨a0, -, ha0⟩ := Finset.univ.exists_min_image S.len Finset.univ_nonempty
  exact ⟨S.len a0, S.len_pos a0, fun a => ha0 a (Finset.mem_univ a)⟩

theorem bl_eq_of_overlap {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h1 : τ.pos < S.right σ) (h2 : σ.pos < S.right τ) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact S.eq_of_mem_of_mem hX hτ hσ (max τ.pos σ.pos)
    ⟨le_max_left _ _, max_lt (by linarith) h2⟩ ⟨le_max_right _ _, max_lt h1 (by linarith)⟩

theorem bl_eq_of_pos_eq {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h : τ.pos = σ.pos) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact bl_eq_of_overlap hX hτ hσ (by linarith) (by linarith)

theorem bl_eq_of_right_eq {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h : S.right τ = S.right σ) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact bl_eq_of_overlap hX hτ hσ (by linarith) (by linarith)

/-- Every tile of a tiling has a successor. -/
theorem bl_exists_right_adj {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : ∃ σ' ∈ X, σ'.pos = S.right σ := by
  obtain ⟨σ', ⟨hσ', h1, h2⟩, -⟩ := hX (S.right σ)
  refine ⟨σ', hσ', ?_⟩
  rcases h1.lt_or_eq with h | h
  · exfalso
    have hl := S.len_pos σ.type
    have eσ : S.right σ = σ.pos + S.len σ.type := rfl
    have := bl_eq_of_overlap hX hσ' hσ h (by linarith)
    rw [this] at h2
    exact lt_irrefl _ h2
  · exact h

/-- Every tile of a tiling has a predecessor. -/
theorem bl_exists_left_adj {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : ∃ ρ ∈ X, S.right ρ = σ.pos := by
  obtain ⟨m, hm, hle⟩ := bl_exists_len_lb (S := S)
  obtain ⟨ρ, ⟨hρ, h1, h2⟩, -⟩ := hX (σ.pos - m / 2)
  have hlσ := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  rcases lt_trichotomy (S.right ρ) σ.pos with h | h | h
  · exfalso
    obtain ⟨ρ', hρ', he⟩ := bl_exists_right_adj hX hρ
    have hl' := hle ρ'.type
    have eρ' : S.right ρ' = ρ'.pos + S.len ρ'.type := rfl
    have := bl_eq_of_overlap hX hρ' hσ (by linarith) (by linarith)
    rw [this] at he
    linarith
  · exact ⟨ρ, hρ, h⟩
  · exfalso
    have := bl_eq_of_overlap hX hρ hσ (by linarith) h
    rw [this] at h1
    linarith

/-- A tiling containing a tile starting at `0` has no tile straddling `0`. -/
theorem bl_pos_nonneg {X : Set (Tile S.A)} (hX : S.IsTiling X) {a : S.A}
    (ha : (⟨a, 0⟩ : Tile S.A) ∈ X) {τ : Tile S.A} (hτ : τ ∈ X) (hr : 0 < S.right τ) :
    0 ≤ τ.pos := by
  by_contra hc
  push Not at hc
  have := bl_eq_of_overlap hX hτ ha (by show τ.pos < 0 + S.len a; linarith [S.len_pos a]) hr
  rw [this] at hc
  exact lt_irrefl _ hc

theorem bl_isTiling_iterate {X : Set (Tile S.A)} (hX : S.IsTiling X) (n : ℕ) :
    S.IsTiling ((S.Ψ^[n]) X) := by
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.isTiling_Ψ ih

theorem bl_iterate_fixed {X : Set (Tile S.A)} {K : ℕ} (hfix : (S.Ψ^[K]) X = X) (j : ℕ) :
    (S.Ψ^[K * j]) X = X := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed hfix j

theorem bl_iterate_fixed' {X : Set (Tile S.A)} {K : ℕ} (hfix : (S.Ψ^[K]) X = X) (n : ℕ) :
    (S.Ψ^[K]) ((S.Ψ^[n]) X) = (S.Ψ^[n]) X := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]

/-- Upscaling dense coincidence by `Ψⁿ`. -/
theorem dCoinOn_Ψ_iterate {X Y : Set (Tile S.A)} {ε : ℝ} (h : S.DCoinOn X Y (Set.Ioo 0 ε))
    (n : ℕ) : S.DCoinOn ((S.Ψ^[n]) X) ((S.Ψ^[n]) Y) (Set.Ioo 0 (S.infl ^ n * ε)) := by
  intro s hs δ hδ
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  have hs1 : s / S.infl ^ n < ε := by rw [div_lt_iff₀ hp]; linarith [hs.2]
  obtain ⟨s', hs', hd, hc⟩ := h (s / S.infl ^ n) ⟨div_pos hs.1 hp, hs1⟩ (δ / S.infl ^ n)
    (div_pos hδ hp)
  refine ⟨S.infl ^ n * s', ⟨mul_pos hp hs'.1, mul_lt_mul_of_pos_left hs'.2 hp⟩, ?_,
    (coinPt_Ψ_iterate n s').mpr hc⟩
  have e : S.infl ^ n * s' - s = S.infl ^ n * (s' - s / S.infl ^ n) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hp]
  rw [lt_div_iff₀ hp] at hd
  linarith

/-- Downscaling dense coincidence by `Ψⁿ`. -/
theorem dCoinOn_of_Ψ_iterate {X Y : Set (Tile S.A)} {ε : ℝ} (n : ℕ)
    (h : S.DCoinOn ((S.Ψ^[n]) X) ((S.Ψ^[n]) Y) (Set.Ioo 0 ε)) :
    S.DCoinOn X Y (Set.Ioo 0 (ε / S.infl ^ n)) := by
  intro s hs δ hδ
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  have hs1 : S.infl ^ n * s < ε := by
    have := hs.2; rw [lt_div_iff₀ hp] at this; linarith
  obtain ⟨s', hs', hd, hc⟩ := h (S.infl ^ n * s) ⟨mul_pos hp hs.1, hs1⟩ (S.infl ^ n * δ)
    (mul_pos hp hδ)
  refine ⟨s' / S.infl ^ n, ⟨div_pos hs'.1 hp, div_lt_div_of_pos_right hs'.2 hp⟩, ?_, ?_⟩
  · have e : s' / S.infl ^ n - s = (s' - S.infl ^ n * s) / S.infl ^ n := by
      field_simp
    rw [e, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith
  · rw [← coinPt_Ψ_iterate n, mul_div_cancel₀ _ hp.ne']
    exact hc

theorem dCoinOn_shift_Ioo {X Y : Set (Tile S.A)} {p e : ℝ}
    (h : S.DCoinOn X Y (Set.Ioo p (p + e))) :
    S.DCoinOn (S.shift p X) (S.shift p Y) (Set.Ioo 0 e) := by
  intro s hs δ hδ
  obtain ⟨s', hs', hd, hc⟩ := h (s + p) ⟨by linarith [hs.1], by linarith [hs.2]⟩ δ hδ
  refine ⟨s' - p, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, ?_, ?_⟩
  · rw [show s' - p - s = s' - (s + p) by ring]
    exact hd
  · rw [coinPt_shift, sub_add_cancel]
    exact hc

theorem dCoinOn_Ioo_mono {X Y : Set (Tile S.A)} {ε ε' : ℝ} (h : S.DCoinOn X Y (Set.Ioo 0 ε))
    (hle : ε' ≤ ε) : S.DCoinOn X Y (Set.Ioo 0 ε') :=
  dCoinOn_mono isOpen_Ioo (Set.Ioo_subset_Ioo_right hle) h isOpen_Ioo

/-- A pair of `Ψᴷ`-fixed tilings densely coincident near `0⁺` is densely coincident on `(0, ∞)`. -/
theorem dCoinOn_Ioi_of_fixed {X Y : Set (Tile S.A)} {K : ℕ} (hK : 0 < K)
    (hfX : (S.Ψ^[K]) X = X) (hfY : (S.Ψ^[K]) Y = Y) {ε : ℝ} (hε : 0 < ε)
    (h : S.DCoinOn X Y (Set.Ioo 0 ε)) : S.DCoinOn X Y (Set.Ioi 0) := by
  intro s hs δ hδ
  have hq : 1 < S.infl ^ K := one_lt_pow₀ S.one_lt_infl hK.ne'
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (s / ε) hq
  have hj' : s < S.infl ^ (K * j) * ε := by
    rw [pow_mul]; rw [div_lt_iff₀ hε] at hj; exact hj
  have h2 := dCoinOn_Ψ_iterate h (K * j)
  rw [bl_iterate_fixed hfX, bl_iterate_fixed hfY] at h2
  obtain ⟨s', hs', hd, hc⟩ := h2 s ⟨hs, hj'⟩ δ hδ
  exact ⟨s', hs'.1, hd, hc⟩

/-- A coincidence of `Ψᴷ`-fixed tilings gives a common tile. -/
theorem common_tile_of_coinPt {X Y : Set (Tile S.A)} (hX : S.IsTiling X) {K : ℕ} (hK : 0 < K)
    (hfX : (S.Ψ^[K]) X = X) (hfY : (S.Ψ^[K]) Y = Y) {t : ℝ} (h : S.CoinPt X Y t) :
    ∃ N : ℕ, ∃ τ, τ ∈ X ∧ τ ∈ Y ∧ τ.pos ≤ S.infl ^ N * t ∧ S.infl ^ N * t < S.right τ := by
  obtain ⟨n, hn⟩ := h
  have hN : S.CoinAt (K * n) (S.shift t X) (S.shift t Y) :=
    coinAt_mono (Nat.le_mul_of_pos_left n hK) hn
  refine ⟨K * n, ?_⟩
  unfold CoinAt at hN
  rw [Ψ_iterate_shift, Ψ_iterate_shift, bl_iterate_fixed hfX, bl_iterate_fixed hfY, B0_shift,
    B0_shift] at hN
  obtain ⟨τ, ⟨hτ, h1, h2⟩, -⟩ := hX (S.infl ^ (K * n) * t)
  have hmem : (⟨τ.type, τ.pos - S.infl ^ (K * n) * t⟩ : Tile S.A) ∈
      S.shift (S.infl ^ (K * n) * t)
        {τ | τ ∈ X ∧ τ.pos ≤ S.infl ^ (K * n) * t ∧ S.infl ^ (K * n) * t ≤ S.right τ} := by
    rw [mem_shift]
    simp only [sub_add_cancel]
    exact ⟨hτ, h1, h2.le⟩
  rw [hN, mem_shift] at hmem
  simp only [sub_add_cancel] at hmem
  exact ⟨τ, hτ, hmem.1, h1, h2⟩

/-- Tiles of a tiling in a bounded window form a finite set. -/
theorem finite_tiles {X : Set (Tile S.A)} (hX : S.IsTiling X) (R : ℝ) :
    {τ | τ ∈ X ∧ 0 ≤ τ.pos ∧ τ.pos ≤ R}.Finite := by
  obtain ⟨m, hm, hle⟩ := bl_exists_len_lb (S := S)
  apply Set.Finite.of_finite_image (f := fun τ : Tile S.A => ⌊τ.pos / m⌋₊)
  · apply (Set.finite_Iic ⌊R / m⌋₊).subset
    rintro _ ⟨τ, ⟨-, -, h2⟩, rfl⟩
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right h2 hm.le)
  · rintro τ ⟨hτ, h0, -⟩ σ ⟨hσ, h0', -⟩ he
    simp only at he
    have hlt1 : τ.pos / m < ⌊τ.pos / m⌋₊ + 1 := Nat.lt_floor_add_one _
    have hle1 : (⌊τ.pos / m⌋₊ : ℝ) ≤ τ.pos / m := Nat.floor_le (div_nonneg h0 hm.le)
    have hlt2 : σ.pos / m < ⌊σ.pos / m⌋₊ + 1 := Nat.lt_floor_add_one _
    have hle2 : (⌊σ.pos / m⌋₊ : ℝ) ≤ σ.pos / m := Nat.floor_le (div_nonneg h0' hm.le)
    rw [he] at hlt1 hle1
    have a1 : τ.pos < σ.pos + m := by
      have : τ.pos / m < σ.pos / m + 1 := by linarith
      rw [div_lt_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at this
      exact this
    have a2 : σ.pos < τ.pos + m := by
      have : σ.pos / m < τ.pos / m + 1 := by linarith
      rw [div_lt_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at this
      exact this
    have l1 := hle τ.type
    have l2 := hle σ.type
    have e1 : S.right τ = τ.pos + S.len τ.type := rfl
    have e2 : S.right σ = σ.pos + S.len σ.type := rfl
    exact bl_eq_of_overlap hX hτ hσ (by linarith) (by linarith)

/-- The first common tile at a nonnegative position. -/
def IsFirstC (X Y : Set (Tile S.A)) (t : ℝ) : Prop :=
  (∃ τ, τ ∈ X ∧ τ ∈ Y ∧ τ.pos = t) ∧ 0 ≤ t ∧
    ∀ τ, τ ∈ X → τ ∈ Y → 0 ≤ τ.pos → t ≤ τ.pos

theorem exists_isFirstC {X Y : Set (Tile S.A)} (hX : S.IsTiling X)
    (h : ∃ τ, τ ∈ X ∧ τ ∈ Y ∧ 0 ≤ τ.pos) : ∃ t, IsFirstC X Y t := by
  obtain ⟨τ0, h0X, h0Y, h00⟩ := h
  have hF : ({τ | τ ∈ X ∧ 0 ≤ τ.pos ∧ τ.pos ≤ τ0.pos} ∩ {τ | τ ∈ Y}).Finite :=
    (finite_tiles hX τ0.pos).subset Set.inter_subset_left
  obtain ⟨τ1, ⟨⟨h1X, h10, h1le⟩, h1Y⟩, hmin⟩ :=
    Set.exists_min_image _ Tile.pos hF ⟨τ0, ⟨h0X, h00, le_rfl⟩, h0Y⟩
  refine ⟨τ1.pos, ⟨τ1, h1X, h1Y, rfl⟩, h10, fun τ hτX hτY hτ0 => ?_⟩
  rcases le_or_gt τ.pos τ0.pos with hle | hlt
  · exact hmin τ ⟨⟨hτX, hτ0, hle⟩, hτY⟩
  · linarith

theorem isFirstC_unique {X Y : Set (Tile S.A)} {t t' : ℝ} (h : IsFirstC X Y t)
    (h' : IsFirstC X Y t') : t = t' := by
  obtain ⟨⟨τ, hX, hY, rfl⟩, h0, hmin⟩ := h
  obtain ⟨⟨τ', hX', hY', rfl⟩, h0', hmin'⟩ := h'
  exact le_antisymm (hmin τ' hX' hY' h0') (hmin' τ hX hY h0)

/-- Tilings whose successors of common tiles always agree are asymptotic. -/
theorem asymp_of_succ {X Y : Set (Tile S.A)} (hX : S.IsTiling X) (hY : S.IsTiling Y)
    {σ0 : Tile S.A} (h0X : σ0 ∈ X) (h0Y : σ0 ∈ Y)
    (H : ∀ σ ∈ X, σ ∈ Y → σ0.pos ≤ σ.pos → ∀ τ ∈ X, ∀ τ' ∈ Y, τ.pos = S.right σ →
      τ'.pos = S.right σ → τ.type = τ'.type) :
    ∀ τ ∈ X, σ0.pos ≤ τ.pos → τ ∈ Y := by
  obtain ⟨m, hm, hle⟩ := bl_exists_len_lb (S := S)
  have claim : ∀ k : ℕ, ∀ τ ∈ X, σ0.pos ≤ τ.pos → τ.pos < σ0.pos + k * m → τ ∈ Y := by
    intro k
    induction k with
    | zero => intro τ _ h1 h2; simp at h2; linarith
    | succ k ih =>
      intro τ hτ h1 h2
      rcases h1.lt_or_eq with h1 | h1
      · obtain ⟨ρ, hρ, hr⟩ := bl_exists_left_adj hX hτ
        have hl := hle ρ.type
        have eρ : S.right ρ = ρ.pos + S.len ρ.type := rfl
        have hρ0 : σ0.pos ≤ ρ.pos := by
          by_contra hc
          push Not at hc
          have := bl_eq_of_overlap hX hρ h0X (by
            have := S.len_pos σ0.type
            show ρ.pos < σ0.pos + S.len σ0.type; linarith) (by linarith)
          rw [this] at hc
          exact lt_irrefl _ hc
        have hρY := ih ρ hρ hρ0 (by push_cast at h2; linarith)
        obtain ⟨τ', hτ', he⟩ := bl_exists_right_adj hY hρY
        have ht := H ρ hρ hρY hρ0 τ hτ τ' hτ' hr.symm he
        have : τ = τ' := Tile.ext ht (by rw [he, hr])
        rw [this]
        exact hτ'
      · rw [bl_eq_of_pos_eq hX hτ h0X h1.symm]
        exact h0Y
  intro τ hτ h1
  obtain ⟨k, hk⟩ := exists_nat_gt ((τ.pos - σ0.pos) / m)
  refine claim k τ hτ h1 ?_
  rw [div_lt_iff₀ hm] at hk
  linarith

end TSubst

namespace TSubst

variable {S : TSubst}

/-- A germ from one example: the tiles at `0` decide the coincidence near `0⁺`. -/
theorem germR_of_example {a b : S.A} {ε : ℝ} {X0 Y0 : Set (Tile S.A)} (hX0 : X0 ∈ S.Ω)
    (hY0 : Y0 ∈ S.Ω) (ha : (⟨a, 0⟩ : Tile S.A) ∈ X0) (hb : (⟨b, 0⟩ : Tile S.A) ∈ Y0)
    (hεa : ε ≤ S.len a) (hεb : ε ≤ S.len b) (h : S.DCoinOn X0 Y0 (Set.Ioo 0 ε)) :
    S.GermR ε a b := by
  intro X hX Y hY haX hbY s hs δ hδ
  obtain ⟨s', hs', hd, hc⟩ := h s hs δ hδ
  refine ⟨s', hs', hd, ?_⟩
  have e1 : (⟨a, 0⟩ : Tile S.A).pos < s' := hs'.1
  have e2 : s' < S.right ⟨a, 0⟩ := by show s' < 0 + S.len a; linarith [hs'.2]
  have e3 : (⟨b, 0⟩ : Tile S.A).pos < s' := hs'.1
  have e4 : s' < S.right ⟨b, 0⟩ := by show s' < 0 + S.len b; linarith [hs'.2]
  exact (coinPt_congr_interior hX.1 hX0.1 hY.1 hY0.1 haX ha hbY hb e1 e2 e3 e4).mpr hc

theorem germR_mono {a b : S.A} {ε ε' : ℝ} (h : S.GermR ε a b) (hle : ε' ≤ ε) :
    S.GermR ε' a b :=
  fun X hX Y hY ha hb => dCoinOn_Ioo_mono (h X hX Y hY ha hb) hle

theorem germR_symm {a b : S.A} {ε : ℝ} (h : S.GermR ε a b) : S.GermR ε b a :=
  fun X hX Y hY hb ha => dCoinOn_symm (h Y hY X hX ha hb)

theorem germR_trans {a b c : S.A} {ε : ℝ} (hZ : ∃ Z ∈ S.Ω, (⟨b, 0⟩ : Tile S.A) ∈ Z)
    (h : S.GermR ε a b) (h' : S.GermR ε b c) : S.GermR ε a c := by
  obtain ⟨Z, hZ, hbZ⟩ := hZ
  intro X hX Y hY ha hc
  exact dCoinOn_trans hX.1 hZ.1 hY.1 isOpen_Ioo (h X hX Z hZ ha hbZ) (h' Z hZ Y hY hbZ hc)

theorem germR_refl (a : S.A) : S.GermR (S.len a) a a := by
  intro X hX Y hY ha ha' s hs δ hδ
  refine ⟨s, hs, by rw [sub_self, abs_zero]; exact hδ, ?_⟩
  exact coinPt_of_mem hX.1 hY.1 ha ha' hs.1 (by show s < 0 + S.len a; linarith [hs.2])

theorem first_mem_iterate_of_mem {X : Set (Tile S.A)} {a : S.A} (ha : (⟨a, 0⟩ : Tile S.A) ∈ X)
    (n : ℕ) : (⟨(firstL (S := S))^[n] a, 0⟩ : Tile S.A) ∈ (S.Ψ^[n]) X := by
  have := first_mem_iterate (S := S) n ⟨a, 0⟩
  simp only [mul_zero] at this
  exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr ha) this

/-- Backward transport of germs under `Ψⁿ`. -/
theorem germR_back {a b a' b' : S.A} {ε : ℝ} (n : ℕ) (h : S.GermR ε a' b')
    (ha : (firstL (S := S))^[n] a = a') (hb : (firstL (S := S))^[n] b = b') :
    S.GermR (ε / S.infl ^ n) a b := by
  intro X hX Y hY haX hbY
  apply dCoinOn_of_Ψ_iterate n
  refine h _ (S.Ψ_iterate_mem_Ω hX n) _ (S.Ψ_iterate_mem_Ω hY n) ?_ ?_
  · rw [← ha]; exact first_mem_iterate_of_mem haX n
  · rw [← hb]; exact first_mem_iterate_of_mem hbY n

/-- Forward transport of a dense coincidence example to a germ of the initial letters. -/
theorem germ_of_example_iter {a b : S.A} {e : ℝ} {X0 Y0 : Set (Tile S.A)} (hX0 : X0 ∈ S.Ω)
    (hY0 : Y0 ∈ S.Ω) (ha : (⟨a, 0⟩ : Tile S.A) ∈ X0) (hb : (⟨b, 0⟩ : Tile S.A) ∈ Y0)
    (he : 0 < e) (h : S.DCoinOn X0 Y0 (Set.Ioo 0 e)) (n : ℕ) :
    ∃ ε > 0, S.GermR ε ((firstL (S := S))^[n] a) ((firstL (S := S))^[n] b) := by
  refine ⟨min (S.infl ^ n * e) (min (S.len ((firstL (S := S))^[n] a))
    (S.len ((firstL (S := S))^[n] b))), lt_min (mul_pos (pow_pos S.infl_pos n) he)
      (lt_min (S.len_pos _) (S.len_pos _)), ?_⟩
  exact germR_of_example (S.Ψ_iterate_mem_Ω hX0 n) (S.Ψ_iterate_mem_Ω hY0 n)
    (first_mem_iterate_of_mem ha n) (first_mem_iterate_of_mem hb n)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (dCoinOn_Ioo_mono (dCoinOn_Ψ_iterate h n) (min_le_left _ _))

/-- Tiles of `fixedTiling b a k` at negative positions come from the `b`-seed. -/
theorem mem_fixedTiling_of_neg {b a a' : S.A} {k : ℕ} {ρ : Tile S.A}
    (hρ : ρ ∈ S.fixedTiling b a k) (hneg : ρ.pos < 0) :
    ρ ∈ S.fixedTiling b a' k ∧ S.right ρ ≤ 0 := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hρ
  simp only [seed2, Set.insert_eq, Ψ_iterate_union] at hj
  rcases hj with hj | hj
  · refine ⟨Set.mem_iUnion.mpr ⟨j, ?_⟩, ?_⟩
    · simp only [seed2, Set.insert_eq, Ψ_iterate_union]
      exact Or.inl hj
    · have := (S.iterate_single_bounds _ _ hj).2
      have e : S.right (⟨b, -S.len b⟩ : Tile S.A) = 0 := by simp [right]
      rw [e, mul_zero] at this
      exact this
  · exfalso
    have := (S.iterate_single_bounds _ _ hj).1
    simp only [mul_zero] at this
    linarith

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem lp_of_witness (hS : S.IsPisotOver β) {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω)
    (hY : Y ∈ S.Ω) (h : S.SEq β X Y) {a b : S.A} {t : ℝ}
    (ha : (⟨a, t - S.len a⟩ : Tile S.A) ∈ X) (hb : (⟨b, t - S.len b⟩ : Tile S.A) ∈ Y) :
    S.LP β a b := by
  refine ⟨min (S.len a) (S.len b), lt_min (S.len_pos a) (S.len_pos b), fun s hs hsδ => ?_⟩
  have h1 : s < S.len a := lt_of_lt_of_le hsδ (min_le_left _ _)
  have h2 : s < S.len b := lt_of_lt_of_le hsδ (min_le_right _ _)
  have i1 : S.InRange (a, S.len a - s) :=
    ⟨(by linarith : (0 : ℝ) ≤ S.len a - s), (by linarith : S.len a - s ≤ S.len a)⟩
  have i2 : S.InRange (b, S.len b - s) :=
    ⟨(by linarith : (0 : ℝ) ≤ S.len b - s), (by linarith : S.len b - s ≤ S.len b)⟩
  refine Relation.EqvGen.rel _ _ ⟨i1, i2, S.shift (t - s) X, S.shift_mem_Ω _ hX,
    S.shift (t - s) Y, S.shift_mem_Ω _ hY, sEq_shift hS h _, ?_, ?_⟩
  · rw [mem_shift]
    convert ha using 2
    simp only
    ring
  · rw [mem_shift]
    convert hb using 2
    simp only
    ring

end TSubst

/-! ### Auxiliary lemmas on the `β`-substitution -/

section Helpers

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β}

theorem firstL_iterate_eq_b0_iff (hns : NonSimple β) (n : ℕ) (k : BT hP) :
    (firstL (S := bargeSubst hP))^[n] k = b0 hP ↔ k = b0 hP := by
  induction n generalizing k with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (f := firstL (S := bargeSubst hP)) (x := k)]
    exact (ih _).trans (firstL_eq_b0_iff hP hns k)

theorem isPer_iterate (hP' : IsPisot β) {c : ℝ} (hc : IsPer β c) (n : ℕ) :
    IsPer β ((bTm β)^[n] c) := by
  induction n with
  | zero => exact hc
  | succ n ih => rw [Function.iterate_succ_apply']; exact isPer_bTm' hP' ih

theorem typeS_ne_b0 (hns : NonSimple β) {c : ℝ} (hc : IsPer β c) : typeS hP c ≠ b0 hP := by
  intro h
  have h1 := congrArg (bl hP) h
  rw [bl_typeS hP (Or.inr ⟨hc.1, isPer_lt_one' hP hns hc⟩), bl_b0] at h1
  exact absurd h1 (caps_mem hc.1).1.ne'

theorem exists_T0z (hns : NonSimple β) :
    ∃ Z ∈ (bargeSubst hP).Ω, (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ Z := by
  obtain ⟨c, hc⟩ := exists_isPer' hP
  exact ⟨T0z hP c, T0z_mem_Ω hns hc, b0_mem_T0z hns hc⟩

end Helpers

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β} (hns : NonSimple β)
include hns
variable (hr : ¬ (bargeSubst hP).Rank1 β)
include hr

/-- Barge, Lemma `stably equiv 2`. -/
theorem germ_b0 {c : ℝ} (hc : IsPer β c) :
    ∃ ε > 0, (bargeSubst hP).GermR ε (typeS hP c) (b0 hP) := by
  -- Case (A): a germ for one periodic cap propagates along the cycle of periodic caps.
  have caseA : ∀ c0 : ℝ, IsPer β c0 → ∀ ε0 > 0,
      (bargeSubst hP).GermR ε0 (typeS hP c0) (b0 hP) →
      ∃ ε > 0, (bargeSubst hP).GermR ε (typeS hP c) (b0 hP) := by
    intro c0 hc0 ε0 hε0 hg
    obtain ⟨n, hn⟩ := isPer_cycle hc0 hc
    have h := hg _ (Tz_mem_Ω hns hc0) _ (T0z_mem_Ω hns hc0) (typeS_mem_Tz hns hc0)
      (b0_mem_T0z hns hc0)
    obtain ⟨ε, hε, hg'⟩ := germ_of_example_iter (Tz_mem_Ω hns hc0) (T0z_mem_Ω hns hc0)
      (typeS_mem_Tz hns hc0) (b0_mem_T0z hns hc0) hε0 h n
    rw [firstL_iterate_typeS hP hns hc0.1 (isPer_lt_one' hP hns hc0), hn,
      firstL_iterate_b0] at hg'
    exact ⟨ε, hε, hg'⟩
  -- An example of dense coincidence between a non-`b0` tile and `b0` gives case (A).
  have fromEx : ∀ (X0 Y0 : Set (Tile (BT hP))) (r : BT hP) (e : ℝ),
      X0 ∈ (bargeSubst hP).Ω → Y0 ∈ (bargeSubst hP).Ω → r ≠ b0 hP → 0 < e →
      (⟨r, 0⟩ : Tile (BT hP)) ∈ X0 → (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ Y0 →
      (bargeSubst hP).DCoinOn X0 Y0 (Set.Ioo 0 e) →
      ∃ c0 : ℝ, IsPer β c0 ∧ ∃ ε0 > 0, (bargeSubst hP).GermR ε0 (typeS hP c0) (b0 hP) := by
    intro X0 Y0 r e hX0 hY0 hrb he hrX hbY hD
    obtain ⟨n, hn⟩ := eventually_firstL hP hns
    rcases hn r with h | ⟨c'', hc'', h⟩
    · exact absurd ((firstL_iterate_eq_b0_iff hns n r).mp h) hrb
    · obtain ⟨ε, hε, hg⟩ := germ_of_example_iter hX0 hY0 hrX hbY he hD n
      rw [h, firstL_iterate_b0] at hg
      exact ⟨c'', hc'', ε, hε, hg⟩
  have key : ∃ c0 : ℝ, IsPer β c0 ∧ ∃ ε0 > 0,
      (bargeSubst hP).GermR ε0 (typeS hP c0) (b0 hP) := by
    rcases lemma1 hns hr with h | ⟨c1, c2, hc1, hc2, hne, ε, hε, hg⟩
    · exact h
    · -- Case (B): `T_{c1}` and `T_{c2}` are densely coincident on `(0, ∞)` but not asymptotic.
      have hX := Tz_mem_Ω (hP := hP) hns hc1
      have hY := Tz_mem_Ω (hP := hP) hns hc2
      have hfX := Tz_fixed (hP := hP) hns hc1
      have hfY := Tz_fixed (hP := hP) hns hc2
      have h0X := typeS_mem_Tz (hP := hP) hns hc1
      have h0Y := typeS_mem_Tz (hP := hP) hns hc2
      have D := dCoinOn_Ioi_of_fixed (bP_pos hP) hfX hfY hε (hg _ hX _ hY h0X h0Y)
      obtain ⟨σ0, hσ0X, hσ0Y, hσ00⟩ : ∃ σ0 : Tile (BT hP), σ0 ∈ Tz hP c1 ∧ σ0 ∈ Tz hP c2 ∧
          0 ≤ σ0.pos := by
        obtain ⟨t, ht, -, hct⟩ := D 1 (Set.mem_Ioi.mpr one_pos) 1 one_pos
        obtain ⟨N, τ, hτX, hτY, -, h2⟩ := common_tile_of_coinPt hX.1 (bP_pos hP) hfX hfY hct
        refine ⟨τ, hτX, hτY, bl_pos_nonneg hX.1 h0X hτX ?_⟩
        have := mul_pos (pow_pos (bargeSubst hP).infl_pos N) (Set.mem_Ioi.mp ht)
        linarith
      obtain ⟨σ, hσX, hσY, hσ0, τ, hτX, τ', hτ'Y, hτp, hτ'p, hne'⟩ :
          ∃ σ : Tile (BT hP), σ ∈ Tz hP c1 ∧ σ ∈ Tz hP c2 ∧ 0 ≤ σ.pos ∧
            ∃ τ ∈ Tz hP c1, ∃ τ' ∈ Tz hP c2, τ.pos = (bargeSubst hP).right σ ∧
              τ'.pos = (bargeSubst hP).right σ ∧ τ.type ≠ τ'.type := by
        by_contra hcon
        push Not at hcon
        apply not_asymptotic (hP := hP) hns hc1 hc2 hne
        refine ⟨σ0.pos, fun τ hτ => ⟨fun h => asymp_of_succ hX.1 hY.1 hσ0X hσ0Y ?_ τ h hτ,
          fun h => asymp_of_succ hY.1 hX.1 hσ0Y hσ0X ?_ τ h hτ⟩⟩
        · intro σ h1 h2 h3 τ h4 τ' h5 h6 h7
          exact hcon σ h1 h2 (le_trans hσ00 h3) τ h4 τ' h5 h6 h7
        · intro σ h1 h2 h3 τ h4 τ' h5 h6 h7
          exact (hcon σ h2 h1 (le_trans hσ00 h3) τ' h5 τ h4 h7 h6).symm
      have hp : 0 < (bargeSubst hP).right σ := by
        have := (bargeSubst hP).len_pos σ.type
        show 0 < σ.pos + _
        linarith
      have hL1 := legal2_of_adjacent hX hσX hτX hτp.symm
      have hL2 := legal2_of_adjacent hY hσY hτ'Y hτ'p.symm
      have h2 := property2 hP hL1 hL2 hne'
      have Dp := dCoinOn_shift_Ioo (p := (bargeSubst hP).right σ) (e := 1)
        (dCoinOn_mono isOpen_Ioo (fun x hx => Set.mem_Ioi.mpr (by linarith [hx.1])) D isOpen_Ioi)
      have hsX := (bargeSubst hP).shift_mem_Ω ((bargeSubst hP).right σ) hX
      have hsY := (bargeSubst hP).shift_mem_Ω ((bargeSubst hP).right σ) hY
      have hτs : (⟨τ.type, 0⟩ : Tile (BT hP)) ∈
          (bargeSubst hP).shift ((bargeSubst hP).right σ) (Tz hP c1) := by
        show (⟨τ.type, 0 + (bargeSubst hP).right σ⟩ : Tile (BT hP)) ∈ Tz hP c1
        rw [zero_add, ← hτp]
        exact hτX
      have hτ's : (⟨τ'.type, 0⟩ : Tile (BT hP)) ∈
          (bargeSubst hP).shift ((bargeSubst hP).right σ) (Tz hP c2) := by
        show (⟨τ'.type, 0 + (bargeSubst hP).right σ⟩ : Tile (BT hP)) ∈ Tz hP c2
        rw [zero_add, ← hτ'p]
        exact hτ'Y
      rcases h2 with h2 | h2
      · refine fromEx _ _ τ'.type 1 hsY hsX (fun h => hne' (h2.trans h.symm)) one_pos hτ's
          (h2 ▸ hτs) (dCoinOn_symm Dp)
      · exact fromEx _ _ τ.type 1 hsX hsY (fun h => hne' (h.trans h2.symm)) one_pos hτs
          (h2 ▸ hτ's) Dp
  obtain ⟨c0, hc0, ε0, hε0, hg0⟩ := key
  exact caseA c0 hc0 ε0 hε0 hg0

/-- Barge, Lemma `initial stability`. -/
theorem dis_barge : (bargeSubst hP).DIS := by
  obtain ⟨n, hn⟩ := eventually_firstL hP hns
  have h1 : ∀ a : BT hP, ∃ ε > 0,
      (bargeSubst hP).GermR ε ((firstL (S := bargeSubst hP))^[n] a) (b0 hP) := by
    intro a
    rcases hn a with h | ⟨c, hc, h⟩
    · rw [h]
      exact ⟨_, (bargeSubst hP).len_pos _, germR_refl _⟩
    · rw [h]
      exact germ_b0 hns hr hc
  choose ε hε hg using h1
  obtain ⟨a0, -, ha0⟩ := Finset.univ.exists_min_image ε Finset.univ_nonempty
  have hle : ∀ a, ε a0 ≤ ε a := fun a => ha0 a (Finset.mem_univ a)
  have h2 : ∀ a : BT hP, (bargeSubst hP).GermR (ε a0 / (bargeSubst hP).infl ^ n) a (b0 hP) :=
    fun a => germR_back n (germR_mono (hg a) (hle a)) rfl (firstL_iterate_b0 hP n)
  refine ⟨ε a0 / (bargeSubst hP).infl ^ n, div_pos (hε a0) (pow_pos (bargeSubst hP).infl_pos n),
    fun (a : BT hP) (b : BT hP) => ?_⟩
  exact germR_trans (exists_T0z hns) (h2 a) (germR_symm (h2 b))

/-- Barge, Corollary `approx nontrivial`. -/
theorem sEq_Tz {c : ℝ} (hc : IsPer β c) : (bargeSubst hP).SEq β (Tz hP c) (T0z hP c) := by
  have hS := isPisotOver_barge hP (nonint_of_nonSimple hns)
  have hX := Tz_mem_Ω (hP := hP) hns hc
  have hY := T0z_mem_Ω (hP := hP) hns hc
  refine ⟨⟨0, 0, isAddr_of_fixed hS hX (bP_pos hP) (Tz_fixed hns hc)
      ⟨_, typeS_mem_Tz hns hc, zero_mem _⟩,
    isAddr_of_fixed hS hY (bP_pos hP) (T0z_fixed hns hc) ⟨_, b0_mem_T0z hns hc, zero_mem _⟩⟩, ?_⟩
  obtain ⟨ε, hε, hg⟩ := germ_b0 hns hr hc
  have D := dCoinOn_Ioi_of_fixed (bP_pos hP) (Tz_fixed hns hc) (T0z_fixed hns hc) hε
    (hg _ hX _ hY (typeS_mem_Tz hns hc) (b0_mem_T0z hns hc))
  intro s _ δ hδ
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨s', hs', hd, hcp⟩ := D (s + δ / 2) (Set.mem_Ioi.mpr (by linarith)) (δ / 2)
      (by linarith)
    refine ⟨s', Set.mem_univ _, ?_, hcp⟩
    rw [abs_lt] at hd ⊢
    constructor <;> linarith [hd.1, hd.2]
  · obtain ⟨ρ, ⟨hρ, h1, h2⟩, -⟩ := hX.1 s
    obtain ⟨hρY, hr0⟩ := mem_fixedTiling_of_neg (a' := b0 hP) hρ (by linarith)
    have hm : 0 < min δ ((bargeSubst hP).right ρ - s) := lt_min hδ (by linarith)
    refine ⟨s + min δ ((bargeSubst hP).right ρ - s) / 2, Set.mem_univ _, ?_,
      coinPt_of_mem hX.1 hY.1 hρ hρY (by linarith) ?_⟩
    · rw [show s + min δ ((bargeSubst hP).right ρ - s) / 2 - s =
          min δ ((bargeSubst hP).right ρ - s) / 2 by ring, abs_of_pos (by linarith)]
      linarith [min_le_left δ ((bargeSubst hP).right ρ - s)]
    · linarith [min_le_right δ ((bargeSubst hP).right ρ - s)]

/-- Barge, Lemma `eventually`, initial letters. -/
theorem fp_barge : ∃ n : ℕ, ∀ a b : BT hP,
    (bargeSubst hP).FP β ((firstL (S := bargeSubst hP))^[n] a)
      ((firstL (S := bargeSubst hP))^[n] b) := by
  have hS := isPisotOver_barge hP (nonint_of_nonSimple hns)
  have hFP : ∀ c : ℝ, IsPer β c → (bargeSubst hP).FP β (typeS hP c) (b0 hP) := by
    intro c hc
    refine ⟨min ((bargeSubst hP).len (typeS hP c)) ((bargeSubst hP).len (b0 hP)),
      lt_min ((bargeSubst hP).len_pos _) ((bargeSubst hP).len_pos _), fun s hs hsδ => ?_⟩
    have i1 : (bargeSubst hP).InRange (typeS hP c, s) :=
      ⟨hs.le, (lt_of_lt_of_le hsδ (min_le_left _ _)).le⟩
    have i2 : (bargeSubst hP).InRange (b0 hP, s) :=
      ⟨hs.le, (lt_of_lt_of_le hsδ (min_le_right _ _)).le⟩
    refine Relation.EqvGen.rel _ _ ⟨i1, i2, _, (bargeSubst hP).shift_mem_Ω s (Tz_mem_Ω hns hc),
      _, (bargeSubst hP).shift_mem_Ω s (T0z_mem_Ω hns hc), sEq_shift hS (sEq_Tz hns hr hc) s,
      ?_, ?_⟩
    · show (⟨typeS hP c, -s + s⟩ : Tile (BT hP)) ∈ Tz hP c
      rw [neg_add_cancel]
      exact typeS_mem_Tz hns hc
    · show (⟨b0 hP, -s + s⟩ : Tile (BT hP)) ∈ T0z hP c
      rw [neg_add_cancel]
      exact b0_mem_T0z hns hc
  obtain ⟨n, hn⟩ := eventually_firstL hP hns
  have h1 : ∀ a : BT hP,
      (bargeSubst hP).FP β ((firstL (S := bargeSubst hP))^[n] a) (b0 hP) := by
    intro a
    rcases hn a with h | ⟨c, hc, h⟩
    · rw [h]
      exact fp_refl _
    · rw [h]
      exact hFP c hc
  exact ⟨n, fun a b => fp_trans (h1 a) (fp_symm (h1 b))⟩


end

end GelfondSarnak.Barge
