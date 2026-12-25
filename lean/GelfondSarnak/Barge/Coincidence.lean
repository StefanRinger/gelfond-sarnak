import GelfondSarnak.Barge.Limits
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Eventual coincidence and good shifts

`B0 X` are the tiles of `X` whose closed support contains `0`. Two sets of tiles are
*eventually coincident* (`Coin`) if `B0 (Ψⁿ X) = B0 (Ψⁿ Y)` for some `n` (Barge's
`B₀[Φⁿ(T)] = B₀[Φⁿ(T')]`); `CoinPt X Y s` is eventual coincidence of `X − s` and `Y − s`.
`DCoinOn X Y I`: eventually coincident at a dense set of points of `I`.

`U v X = {s | X − s and X − v − s are eventually coincident}` and `Good v` (`U v X` dense for
every `X ∈ Ω`) are the objects of the proof of Theorem 3.1 of Barge, arXiv:1403.7826 ("main
tool"): `Good` is an additive subgroup of `ℝ` stable under division by the inflation
(`good_add`, `good_neg`, `good_div`), and once it contains a nonzero element, every nonempty
`U w X` is dense (`dense_U_of_nonempty`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

noncomputable section

namespace TSubst

variable (S : TSubst)

/-- The tiles whose closed support contains `0`. -/
def B0 (X : Set (Tile S.A)) : Set (Tile S.A) := {τ | τ ∈ X ∧ τ.pos ≤ 0 ∧ 0 ≤ S.right τ}

/-- Coincidence at `0` after `n` substitutions. -/
def CoinAt (n : ℕ) (X Y : Set (Tile S.A)) : Prop := S.B0 ((S.Ψ^[n]) X) = S.B0 ((S.Ψ^[n]) Y)

/-- Eventual coincidence at `0`. -/
def Coin (X Y : Set (Tile S.A)) : Prop := ∃ n, S.CoinAt n X Y

/-- `X − s` and `Y − s` are eventually coincident at `0`. -/
def CoinPt (X Y : Set (Tile S.A)) (s : ℝ) : Prop := S.Coin (S.shift s X) (S.shift s Y)

/-- `X` and `Y` are eventually coincident at a dense set of points of `I`. -/
def DCoinOn (X Y : Set (Tile S.A)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ ε > 0, ∃ s', s' ∈ I ∧ |s' - s| < ε ∧ S.CoinPt X Y s'

/-- `X` and `Y` are densely eventually coincident. -/
def DCoin (X Y : Set (Tile S.A)) : Prop := S.DCoinOn X Y Set.univ

/-- `U v X = {s | X − s ∼ X − v − s}`. -/
def U (v : ℝ) (X : Set (Tile S.A)) : Set ℝ := {s | S.CoinPt X (S.shift v X) s}

/-- A good shift: `U v X` is dense for every tiling of the tiling space. -/
def Good (v : ℝ) : Prop := ∀ X ∈ S.Ω, Dense (S.U v X)

variable {S}

theorem B0_subset (X : Set (Tile S.A)) : S.B0 X ⊆ X := by
  intro τ h
  exact h.1

/-- `B0` of the substituted set only depends on `B0`. -/
theorem B0_Ψ (X : Set (Tile S.A)) : S.B0 (S.Ψ X) = S.B0 (S.Ψ (S.B0 X)) := by
  ext σ
  constructor
  · rintro ⟨⟨τ, hτ, hσ⟩, h1, h2⟩
    have hb := S.subTile_bounds hσ
    have hi := S.infl_pos
    refine ⟨⟨τ, ⟨hτ, ?_, ?_⟩, hσ⟩, h1, h2⟩
    · by_contra hc
      replace hc := not_le.mp hc
      have := mul_pos hi hc
      linarith [hb.1]
    · by_contra hc
      replace hc := not_le.mp hc
      have := mul_neg_of_pos_of_neg hi hc
      linarith [hb.2]
  · rintro ⟨⟨τ, hτ, hσ⟩, h1, h2⟩
    exact ⟨⟨τ, hτ.1, hσ⟩, h1, h2⟩

theorem B0_Ψ_iterate (n : ℕ) (X : Set (Tile S.A)) :
    S.B0 ((S.Ψ^[n]) X) = S.B0 ((S.Ψ^[n]) (S.B0 X)) := by
  induction n with
  | zero =>
    show S.B0 X = S.B0 (S.B0 X)
    ext τ
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨⟨h, h1, h2⟩, h1, h2⟩
    · rintro ⟨⟨h, -, -⟩, h1, h2⟩
      exact ⟨h, h1, h2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', B0_Ψ ((S.Ψ^[n]) X), ih,
      ← B0_Ψ]

theorem coinAt_succ {n : ℕ} {X Y : Set (Tile S.A)} (h : S.CoinAt n X Y) :
    S.CoinAt (n + 1) X Y := by
  unfold CoinAt at h ⊢
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', B0_Ψ ((S.Ψ^[n]) X), h,
    ← B0_Ψ]

theorem coinAt_mono {m n : ℕ} (hmn : m ≤ n) {X Y : Set (Tile S.A)} (h : S.CoinAt m X Y) :
    S.CoinAt n X Y := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact coinAt_succ ih

theorem coin_refl (X : Set (Tile S.A)) : S.Coin X X := ⟨0, rfl⟩

theorem coin_symm {X Y : Set (Tile S.A)} (h : S.Coin X Y) : S.Coin Y X := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.symm⟩

theorem coin_trans {X Y Z : Set (Tile S.A)} (h : S.Coin X Y) (h' : S.Coin Y Z) :
    S.Coin X Z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨max m n, ?_⟩
  have h1 : S.CoinAt (max m n) X Y := coinAt_mono (le_max_left m n) hm
  have h2 : S.CoinAt (max m n) Y Z := coinAt_mono (le_max_right m n) hn
  unfold CoinAt at h1 h2 ⊢
  rw [h1, h2]

theorem coin_of_B0_eq {X Y : Set (Tile S.A)} (h : S.B0 X = S.B0 Y) : S.Coin X Y := ⟨0, h⟩

theorem coin_congr {X X' Y Y' : Set (Tile S.A)} (hX : S.B0 X = S.B0 X') (hY : S.B0 Y = S.B0 Y') :
    S.Coin X Y ↔ S.Coin X' Y' := by
  have key : ∀ (n : ℕ) (Z Z' : Set (Tile S.A)), S.B0 Z = S.B0 Z' →
      S.B0 ((S.Ψ^[n]) Z) = S.B0 ((S.Ψ^[n]) Z') := by
    intro n Z Z' h
    rw [B0_Ψ_iterate n Z, B0_Ψ_iterate n Z', h]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    unfold CoinAt at hn ⊢
    rw [← key n X X' hX, ← key n Y Y' hY]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    unfold CoinAt at hn ⊢
    rw [key n X X' hX, key n Y Y' hY]
    exact hn

theorem coin_Ψ_iff {X Y : Set (Tile S.A)} : S.Coin (S.Ψ X) (S.Ψ Y) ↔ S.Coin X Y := by
  have key : ∀ n, S.CoinAt n (S.Ψ X) (S.Ψ Y) ↔ S.CoinAt (n + 1) X Y := by
    intro n
    unfold CoinAt
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (key n).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (key n).mpr (coinAt_succ hn)⟩

theorem coin_Ψ_iterate_iff (n : ℕ) {X Y : Set (Tile S.A)} :
    S.Coin ((S.Ψ^[n]) X) ((S.Ψ^[n]) Y) ↔ S.Coin X Y := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coin_Ψ_iff, ih]

/-- `B0` of a translate: the tiles whose closed support contains `s`, moved by `−s`. -/
theorem B0_shift (s : ℝ) (X : Set (Tile S.A)) :
    S.B0 (S.shift s X) = S.shift s {τ | τ ∈ X ∧ τ.pos ≤ s ∧ s ≤ S.right τ} := by
  ext σ
  constructor
  · rintro ⟨h, h1, h2⟩
    have e : S.right σ = σ.pos + S.len σ.type := rfl
    refine ⟨h, ?_, ?_⟩
    · show σ.pos + s ≤ s
      linarith
    · show s ≤ σ.pos + s + S.len σ.type
      linarith
  · rintro ⟨h, h1, h2⟩
    change σ.pos + s ≤ s at h1
    change s ≤ σ.pos + s + S.len σ.type at h2
    refine ⟨h, ?_, ?_⟩
    · linarith
    · show 0 ≤ σ.pos + S.len σ.type
      linarith

/-- Eventual coincidence at `s` only depends on the tiles whose closed support contains `s`. -/
theorem coinPt_congr {X X' Y Y' : Set (Tile S.A)} {s : ℝ}
    (hX : ∀ τ : Tile S.A, τ.pos ≤ s → s ≤ S.right τ → (τ ∈ X ↔ τ ∈ X'))
    (hY : ∀ τ : Tile S.A, τ.pos ≤ s → s ≤ S.right τ → (τ ∈ Y ↔ τ ∈ Y')) :
    S.CoinPt X Y s ↔ S.CoinPt X' Y' s := by
  have e1 : S.B0 (S.shift s X) = S.B0 (S.shift s X') := by
    rw [B0_shift, B0_shift]
    congr 1
    ext τ
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨(hX τ h1 h2).mp h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨(hX τ h1 h2).mpr h, h1, h2⟩
  have e2 : S.B0 (S.shift s Y) = S.B0 (S.shift s Y') := by
    rw [B0_shift, B0_shift]
    congr 1
    ext τ
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨(hY τ h1 h2).mp h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨(hY τ h1 h2).mpr h, h1, h2⟩
  exact coin_congr e1 e2

theorem coinPt_symm {X Y : Set (Tile S.A)} {s : ℝ} (h : S.CoinPt X Y s) : S.CoinPt Y X s :=
  coin_symm h

theorem coinPt_trans {X Y Z : Set (Tile S.A)} {s : ℝ} (h : S.CoinPt X Y s)
    (h' : S.CoinPt Y Z s) : S.CoinPt X Z s :=
  coin_trans h h'

theorem coinPt_shift {X Y : Set (Tile S.A)} (t s : ℝ) :
    S.CoinPt (S.shift t X) (S.shift t Y) s ↔ S.CoinPt X Y (s + t) := by
  unfold CoinPt
  rw [shift_shift, shift_shift]

theorem coinPt_Ψ {X Y : Set (Tile S.A)} (s : ℝ) :
    S.CoinPt (S.Ψ X) (S.Ψ Y) (S.infl * s) ↔ S.CoinPt X Y s := by
  unfold CoinPt
  rw [← Ψ_shift, ← Ψ_shift, coin_Ψ_iff]

theorem coinPt_Ψ_iterate {X Y : Set (Tile S.A)} (n : ℕ) (s : ℝ) :
    S.CoinPt ((S.Ψ^[n]) X) ((S.Ψ^[n]) Y) (S.infl ^ n * s) ↔ S.CoinPt X Y s := by
  unfold CoinPt
  rw [← Ψ_iterate_shift, ← Ψ_iterate_shift, coin_Ψ_iterate_iff]

/-- A tile common to two tilings gives coincidence at the interior points of its support. -/
theorem coinPt_of_mem {X Y : Set (Tile S.A)} (hX : S.IsTiling X) (hY : S.IsTiling Y)
    {τ : Tile S.A} (hτX : τ ∈ X) (hτY : τ ∈ Y) {s : ℝ} (h1 : τ.pos < s) (h2 : s < S.right τ) :
    S.CoinPt X Y s := by
  have key : ∀ Z : Set (Tile S.A), S.IsTiling Z → τ ∈ Z →
      {σ | σ ∈ Z ∧ σ.pos ≤ s ∧ s ≤ S.right σ} = {τ} := by
    intro Z hZ hτZ
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hσ, hσ1, hσ2⟩
      have hl := S.len_pos σ.type
      have hl' := S.len_pos τ.type
      have eσ : S.right σ = σ.pos + S.len σ.type := rfl
      have eτ : S.right τ = τ.pos + S.len τ.type := rfl
      refine S.eq_of_mem_of_mem hZ hσ hτZ (max σ.pos τ.pos) ⟨le_max_left _ _, ?_⟩
        ⟨le_max_right _ _, ?_⟩
      · exact max_lt (by linarith) (by linarith)
      · exact max_lt (by linarith) (by linarith)
    · rintro rfl
      exact ⟨hτZ, h1.le, h2.le⟩
  unfold CoinPt
  apply coin_of_B0_eq
  rw [B0_shift, B0_shift, key X hX hτX, key Y hY hτY]

private theorem coin_isTiling_iterate {X : Set (Tile S.A)} (hX : S.IsTiling X) (n : ℕ) :
    S.IsTiling ((S.Ψ^[n]) X) := by
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.isTiling_Ψ ih

private theorem coin_exists_len_lb (S : TSubst) : ∃ m > 0, ∀ a : S.A, m ≤ S.len a := by
  rcases isEmpty_or_nonempty S.A with hA | hA
  · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
  · obtain ⟨a0, -, ha0⟩ := Finset.univ.exists_min_image S.len Finset.univ_nonempty
    exact ⟨S.len a0, S.len_pos a0, fun a => ha0 a (Finset.mem_univ a)⟩

/-- In a tiling, the tiles whose closed support contains a point close enough to `0` also
contain `0` in their closed support. -/
private theorem coin_near_zero {X : Set (Tile S.A)} (hX : S.IsTiling X) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ τ ∈ X, τ.pos ≤ e → e ≤ S.right τ →
      τ.pos ≤ 0 ∧ 0 ≤ S.right τ := by
  obtain ⟨τ0, ⟨h0X, h01, h02⟩, -⟩ := hX 0
  obtain ⟨m, hm, hle⟩ := coin_exists_len_lb S
  have hτ0l := S.len_pos τ0.type
  have e0 : S.right τ0 = τ0.pos + S.len τ0.type := rfl
  rcases h01.lt_or_eq with hlt | heq
  · refine ⟨min (-τ0.pos) (S.right τ0), lt_min (by linarith) h02, ?_⟩
    intro e he τ hτ h1 h2
    obtain ⟨hl1, hl2⟩ := abs_lt.mp (lt_of_lt_of_le he (min_le_left _ _))
    obtain ⟨hr1, hr2⟩ := abs_lt.mp (lt_of_lt_of_le he (min_le_right _ _))
    have hτl := S.len_pos τ.type
    have eτ : S.right τ = τ.pos + S.len τ.type := rfl
    have : τ = τ0 := S.eq_of_mem_of_mem hX hτ h0X (max τ.pos τ0.pos)
      ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
      ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩
    subst this
    exact ⟨h01, h02.le⟩
  · refine ⟨min m (S.right τ0), lt_min hm h02, ?_⟩
    intro e he τ hτ h1 h2
    obtain ⟨hl1, hl2⟩ := abs_lt.mp (lt_of_lt_of_le he (min_le_left _ _))
    obtain ⟨hr1, hr2⟩ := abs_lt.mp (lt_of_lt_of_le he (min_le_right _ _))
    have hτl := S.len_pos τ.type
    have eτ : S.right τ = τ.pos + S.len τ.type := rfl
    constructor
    · by_contra hc
      replace hc := not_le.mp hc
      have : τ = τ0 := S.eq_of_mem_of_mem hX hτ h0X τ.pos ⟨le_rfl, by linarith⟩
        ⟨by linarith, by linarith⟩
      rw [this] at hc
      linarith
    · by_contra hc
      replace hc := not_le.mp hc
      obtain ⟨ρ, ⟨hρX, hρ1, hρ2⟩, -⟩ := hX (S.right τ)
      have hρl := hle ρ.type
      have eρ : S.right ρ = ρ.pos + S.len ρ.type := rfl
      have hρr : S.right ρ ≤ 0 := by
        by_contra hc'
        replace hc' := not_le.mp hc'
        have : ρ = τ0 := S.eq_of_mem_of_mem hX hρX h0X 0 ⟨by linarith, hc'⟩ ⟨h01, h02⟩
        rw [this] at hρ1
        linarith
      have : ρ = τ := S.eq_of_mem_of_mem hX hρX hτ (max ρ.pos τ.pos)
        ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
        ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩
      rw [this] at hρ2
      exact lt_irrefl _ hρ2

/-- Two tilings with the same `B0` have the same `B0` after small translations. -/
private theorem coin_B0_shift_eq {X Y : Set (Tile S.A)} (hX : S.IsTiling X)
    (hY : S.IsTiling Y) (h : S.B0 X = S.B0 Y) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → S.B0 (S.shift e X) = S.B0 (S.shift e Y) := by
  obtain ⟨δ1, hδ1, h1⟩ := coin_near_zero hX
  obtain ⟨δ2, hδ2, h2⟩ := coin_near_zero hY
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun e he => ?_⟩
  have he1 := lt_of_lt_of_le he (min_le_left _ _)
  have he2 := lt_of_lt_of_le he (min_le_right _ _)
  rw [B0_shift, B0_shift]
  congr 1
  ext τ
  constructor
  · rintro ⟨hτ, ha, hb⟩
    have hB : τ ∈ S.B0 X := ⟨hτ, h1 e he1 τ hτ ha hb⟩
    rw [h] at hB
    exact ⟨hB.1, ha, hb⟩
  · rintro ⟨hτ, ha, hb⟩
    have hB : τ ∈ S.B0 Y := ⟨hτ, h2 e he2 τ hτ ha hb⟩
    rw [← h] at hB
    exact ⟨hB.1, ha, hb⟩

/-- Eventual coincidence of tilings is an open condition. -/
theorem coinPt_eventually {X Y : Set (Tile S.A)} (hX : S.IsTiling X) (hY : S.IsTiling Y)
    {s : ℝ} (h : S.CoinPt X Y s) : ∃ δ > 0, ∀ s', |s' - s| < δ → S.CoinPt X Y s' := by
  obtain ⟨n, hn⟩ := h
  have hX' := coin_isTiling_iterate (S.isTiling_shift s hX) n
  have hY' := coin_isTiling_iterate (S.isTiling_shift s hY) n
  obtain ⟨δ, hδ, hδe⟩ := coin_B0_shift_eq hX' hY' hn
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  refine ⟨δ / S.infl ^ n, div_pos hδ hp, fun s' hs' => ⟨n, ?_⟩⟩
  have e1 : S.shift s' X = S.shift (s' - s) (S.shift s X) := by rw [shift_shift, sub_add_cancel]
  have e2 : S.shift s' Y = S.shift (s' - s) (S.shift s Y) := by rw [shift_shift, sub_add_cancel]
  show S.B0 ((S.Ψ^[n]) (S.shift s' X)) = S.B0 ((S.Ψ^[n]) (S.shift s' Y))
  rw [e1, e2, S.Ψ_iterate_shift n (s' - s) (S.shift s X),
    S.Ψ_iterate_shift n (s' - s) (S.shift s Y)]
  apply hδe
  rw [abs_mul, abs_of_pos hp, mul_comm]
  exact (lt_div_iff₀ hp).mp hs'

theorem isOpen_coinPt {X Y : Set (Tile S.A)} (hX : S.IsTiling X) (hY : S.IsTiling Y) :
    IsOpen {s | S.CoinPt X Y s} := by
  rw [Metric.isOpen_iff]
  intro s hs
  obtain ⟨δ, hδ, h⟩ := coinPt_eventually hX hY hs
  refine ⟨δ, hδ, fun s' hs' => h s' ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq] at hs'

theorem dCoinOn_symm {X Y : Set (Tile S.A)} {I : Set ℝ} (h : S.DCoinOn X Y I) :
    S.DCoinOn Y X I := by
  intro s hs ε hε
  obtain ⟨s', h1, h2, h3⟩ := h s hs ε hε
  exact ⟨s', h1, h2, coinPt_symm h3⟩

theorem dCoinOn_trans {X Y Z : Set (Tile S.A)} (hX : S.IsTiling X) (hY : S.IsTiling Y)
    (hZ : S.IsTiling Z) {I : Set ℝ} (hI : IsOpen I) (h : S.DCoinOn X Y I)
    (h' : S.DCoinOn Y Z I) : S.DCoinOn X Z I := by
  intro s hs ε hε
  obtain ⟨s1, hs1I, hs1, hc1⟩ := h s hs (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδc⟩ := coinPt_eventually hX hY hc1
  obtain ⟨s2, hs2I, hs2, hc2⟩ := h' s1 hs1I (min δ (ε / 2)) (lt_min hδ (half_pos hε))
  refine ⟨s2, hs2I, ?_, coinPt_trans (hδc s2 (lt_of_lt_of_le hs2 (min_le_left _ _))) hc2⟩
  have h1 := abs_lt.mp hs1
  have h2 := abs_lt.mp (lt_of_lt_of_le hs2 (min_le_right _ _))
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem dCoinOn_mono {X Y : Set (Tile S.A)} {I J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ I)
    (h : S.DCoinOn X Y I) (hI : IsOpen I) : S.DCoinOn X Y J := by
  intro s hs ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ s hs
  obtain ⟨s', -, hs', hc⟩ := h s (hJI hs) (min ε δ) (lt_min hε hδ)
  refine ⟨s', hball ?_, lt_of_lt_of_le hs' (min_le_left _ _), hc⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact lt_of_lt_of_le hs' (min_le_right _ _)

theorem dCoin_iff_dense {X Y : Set (Tile S.A)} :
    S.DCoin X Y ↔ Dense {s | S.CoinPt X Y s} := by
  rw [Metric.dense_iff]
  constructor
  · intro h x r hr
    obtain ⟨s', -, hs', hc⟩ := h x (Set.mem_univ x) r hr
    refine ⟨s', ?_, hc⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hs'
  · intro h s _ ε hε
    obtain ⟨s', hs', hc⟩ := h s ε hε
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    exact ⟨s', Set.mem_univ _, hs', hc⟩

/-! ### `U` and good shifts -/

theorem mem_U {v : ℝ} {X : Set (Tile S.A)} {s : ℝ} :
    s ∈ S.U v X ↔ S.Coin (S.shift s X) (S.shift (s + v) X) := by
  show S.Coin (S.shift s X) (S.shift s (S.shift v X)) ↔ _
  rw [shift_shift]

theorem isOpen_U {v : ℝ} {X : Set (Tile S.A)} (hX : S.IsTiling X) : IsOpen (S.U v X) := by
  exact isOpen_coinPt hX (S.isTiling_shift v hX)

/-- A return vector (two tiles of the same type at distance `v`) gives a point of `U v`. -/
theorem nonempty_U_of_return {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ : Tile S.A}
    (hτ : τ ∈ X) {v : ℝ} (hτv : (⟨τ.type, τ.pos + v⟩ : Tile S.A) ∈ X) : (S.U v X).Nonempty := by
  have hl := S.len_pos τ.type
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact ⟨τ.pos + S.len τ.type / 2,
    coinPt_of_mem hX (S.isTiling_shift v hX) hτ hτv (by linarith) (by linarith)⟩

theorem good_zero : S.Good 0 := by
  intro X _
  have : S.U 0 X = Set.univ := by
    ext s
    simp only [Set.mem_univ, iff_true]
    rw [mem_U, add_zero]
    exact coin_refl _
  rw [this]
  exact dense_univ

theorem good_add {v w : ℝ} (hv : S.Good v) (hw : S.Good w) : S.Good (v + w) := by
  intro X hX
  have hsub : S.U v X ∩ S.U w (S.shift v X) ⊆ S.U (v + w) X := by
    rintro s ⟨h1, h2⟩
    rw [mem_U] at h1 h2 ⊢
    rw [shift_shift, shift_shift] at h2
    refine coin_trans h1 ?_
    have : s + w + v = s + (v + w) := by ring
    rw [this] at h2
    exact h2
  exact ((hv X hX).inter_of_isOpen_left (hw _ (S.shift_mem_Ω v hX)) (isOpen_U hX.1)).mono hsub

theorem good_neg {v : ℝ} (hv : S.Good v) : S.Good (-v) := by
  intro X hX
  have key : S.U (-v) X = S.U v (S.shift (-v) X) := by
    ext s
    rw [mem_U, mem_U, shift_shift, shift_shift]
    have : s + v + -v = s := by ring
    rw [this]
    exact ⟨fun h => coin_symm h, fun h => coin_symm h⟩
  rw [key]
  exact hv _ (S.shift_mem_Ω (-v) hX)

theorem good_div {v : ℝ} (hv : S.Good v) : S.Good (v / S.infl) := by
  intro X hX
  have hi := S.infl_pos
  have key : S.U (v / S.infl) X = (fun s => S.infl * s) ⁻¹' S.U v (S.Ψ X) := by
    ext s
    simp only [Set.mem_preimage]
    show S.CoinPt X (S.shift (v / S.infl) X) s ↔
      S.CoinPt (S.Ψ X) (S.shift v (S.Ψ X)) (S.infl * s)
    rw [← coinPt_Ψ s, Ψ_shift, mul_div_cancel₀ v hi.ne']
  rw [key]
  exact (hv _ (S.Ψ_mem_Ω hX)).preimage (Homeomorph.mulLeft₀ S.infl hi.ne').isOpenMap

theorem good_zsmul {v : ℝ} (hv : S.Good v) (n : ℤ) : S.Good (n * v) := by
  induction n with
  | zero =>
    rw [Int.cast_zero, zero_mul]
    exact good_zero
  | succ i ih =>
    have e : (((i : ℤ) + 1 : ℤ) : ℝ) * v = ((i : ℤ) : ℝ) * v + v := by push_cast; ring
    rw [e]
    exact good_add ih hv
  | pred i ih =>
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * v = ((-(i : ℤ) : ℤ) : ℝ) * v + -v := by push_cast; ring
    rw [e]
    exact good_add ih (good_neg hv)

theorem good_div_pow {v : ℝ} (hv : S.Good v) (n : ℕ) : S.Good (v / S.infl ^ n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    have := good_div ih
    rwa [div_div, ← pow_succ] at this

/-- The good shifts form an additive subgroup of `ℝ`. -/
def goodSubgroup : AddSubgroup ℝ where
  carrier := {v | S.Good v}
  add_mem' := good_add
  zero_mem' := good_zero
  neg_mem' := good_neg

/-- With one nonzero good shift the good shifts are dense. -/
theorem dense_good {v : ℝ} (hv : S.Good v) (hv0 : v ≠ 0) : Dense {w | S.Good w} := by
  have habs : S.Good |v| := by
    rcases abs_choice v with h | h <;> rw [h]
    · exact hv
    · exact good_neg hv
  have hpos : 0 < |v| := abs_pos.mpr hv0
  show Dense ((goodSubgroup (S := S) : AddSubgroup ℝ) : Set ℝ)
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|v| / ε) S.one_lt_infl
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  refine ⟨|v| / S.infl ^ n, good_div_pow habs n, div_pos hpos hp, ?_⟩
  rw [div_lt_iff₀ hp]
  rw [div_lt_iff₀ hε] at hn
  linarith

/-- Barge, arXiv:1403.7826, proof of Theorem 3.1 (the claim "if `U_v` is nonempty then it is
dense"), for the tiling space: once there is a nonzero good shift, every nonempty `U w X` is
dense. -/
theorem dense_U_of_nonempty {v : ℝ} (hv : S.Good v) (hv0 : v ≠ 0) {X : Set (Tile S.A)}
    (hX : X ∈ S.Ω) {w : ℝ} (hw : (S.U w X).Nonempty) : Dense (S.U w X) := by
  obtain ⟨x, hx⟩ := hw
  have hD := dense_good hv hv0
  have hε2 : ∀ ε : ℝ, 0 < ε → 0 < ε / 2 := fun ε hε => half_pos hε
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨g, hg1, hg⟩ := Metric.dense_iff.mp hD (y - x) (ε / 2) (hε2 ε hε)
  have hg' : S.Good g := hg
  have hUg := hg' X hX
  have hUo : IsOpen (S.U w X) := isOpen_U hX.1
  have hUgo : IsOpen (S.U g X) := isOpen_U hX.1
  have hV : IsOpen (Metric.ball x (ε / 2) ∩ S.U w X) := Metric.isOpen_ball.inter hUo
  obtain ⟨x1, ⟨hx1b, hx1w⟩, hx1g⟩ :=
    hUg.inter_open_nonempty _ hV ⟨x, Metric.mem_ball_self (hε2 ε hε), hx⟩
  have hV2 : IsOpen ((fun z => z - w) ⁻¹' (Metric.ball x (ε / 2) ∩ S.U w X ∩ S.U g X)) :=
    ((Metric.isOpen_ball.inter hUo).inter hUgo).preimage (continuous_sub_right w)
  obtain ⟨z, hz, hzg⟩ := hUg.inter_open_nonempty _ hV2 ⟨x1 + w, by
    show x1 + w - w ∈ Metric.ball x (ε / 2) ∩ S.U w X ∩ S.U g X
    rw [add_sub_cancel_right]
    exact ⟨⟨hx1b, hx1w⟩, hx1g⟩⟩
  have hz' : z - w ∈ Metric.ball x (ε / 2) ∩ S.U w X ∩ S.U g X := hz
  obtain ⟨⟨hzb, hzw⟩, hzg'⟩ := hz'
  refine ⟨z - w + g, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq] at hzb hg1 ⊢
    have h1 := abs_lt.mp hzb
    have h2 := abs_lt.mp hg1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [mem_U] at hzw hzg' hzg ⊢
    have e1 : z - w + w = z := sub_add_cancel z w
    have e2 : z - w + g + w = z + g := by ring
    rw [e1] at hzw
    rw [e2]
    exact coin_trans (coin_symm hzg') (coin_trans hzw hzg)

end TSubst

end

end GelfondSarnak.Barge
