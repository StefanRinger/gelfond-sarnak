import GelfondSarnak.Barge.BargeBasic

/-!
# Barge, Proposition `not asymptotic` (Barge, ETDS 2018, §4)

For distinct periodic caps `c ≠ c'`, the fixed tilings `Tz c`, `Tz c'` do not agree on any half
line `[t₀, ∞)`.

Proof (a variant of Barge's argument, see the private lemmas `na_*`). Write `Xₙ = Tz cₙ`,
`X'ₙ = Tz c'ₙ` with `cₙ = bTm^[n] c`; then `Ψ Xₙ = Xₙ₊₁` and `X'ₙ = Xₙ₊ᵣ`. If `Xₙ`, `X'ₙ` are
asymptotic, they have a merge point `sₙ > 0`: both have a `b0`-tile at `sₙ`, agree on `[sₙ, ∞)`, and
the tiles ending at `sₙ` are `typeE xₙ ≠ typeE x'ₙ`. Under `Ψ`, `sₙ₊₁ = β sₙ` unless
`bTm xₙ = bTm x'ₙ` (a collapse), where `sₙ₊₁ = β (sₙ - min (xₙ, x'ₙ))` and the longer run gets the
end cap `1`. Since everything is `bP`-periodic, `sₙ - max (xₙ, x'ₙ) ≤ 0` and collapses occur. If the
tiling with the longer run changed between two consecutive collapses, Barge's Property 1 and
`pred_of_b0_sub` would produce a periodic cap of a period shorter than the gap between them;
otherwise one tiling always has its run through `0` ending at `sₙ`, i.e. no `b0` in `(0, sₙ)`, while
the other has one at a collapse, contradicting `X'ₙ = Xₙ₊ᵣ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot TSubst Filter Topology

noncomputable section

section NAHelpers

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Generic tiling facts -/

private theorem na_eq_of_overlap {S : TSubst} {X : Set (Tile S.A)} (hX : S.IsTiling X)
    {ρ ρ' : Tile S.A} (hρ : ρ ∈ X) (hρ' : ρ' ∈ X) (h1 : ρ.pos < S.right ρ')
    (h2 : ρ'.pos < S.right ρ) : ρ = ρ' := by
  have l1 : ρ.pos < S.right ρ := by simp only [TSubst.right]; linarith [S.len_pos ρ.type]
  have l2 : ρ'.pos < S.right ρ' := by simp only [TSubst.right]; linarith [S.len_pos ρ'.type]
  exact S.eq_of_mem_of_mem hX hρ hρ' (max ρ.pos ρ'.pos) ⟨le_max_left _ _, max_lt l1 h2⟩
    ⟨le_max_right _ _, max_lt h1 l2⟩

private theorem na_exists_len_lb (S : TSubst) : ∃ η > 0, ∀ a : S.A, η ≤ S.len a := by
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min S.len
  exact ⟨S.len a₀, S.len_pos a₀, ha₀⟩

private theorem na_tile_at {S : TSubst} {X : Set (Tile S.A)} (hX : S.IsTiling X) (y : ℝ) :
    ∃ τ ∈ X, τ.pos ≤ y ∧ y < S.right τ := by
  obtain ⟨τ, ⟨h1, h2, h3⟩, -⟩ := hX y
  exact ⟨τ, h1, h2, h3⟩

private theorem na_pred_exists {S : TSubst} {X : Set (Tile S.A)} (hX : S.IsTiling X)
    {τ : Tile S.A} (hτ : τ ∈ X) : ∃ ρ ∈ X, S.right ρ = τ.pos := by
  obtain ⟨η, hη, hlen⟩ := na_exists_len_lb S
  obtain ⟨ρ, hρ, h1, h2⟩ := na_tile_at hX (τ.pos - η)
  refine ⟨ρ, hρ, ?_⟩
  have hτr : τ.pos < S.right τ := by simp only [TSubst.right]; linarith [S.len_pos τ.type]
  rcases lt_trichotomy (S.right ρ) τ.pos with h | h | h
  · exfalso
    obtain ⟨ρ₂, hρ₂, h3, h4⟩ := na_tile_at hX (S.right ρ)
    have hne : ρ₂ ≠ ρ := by rintro rfl; linarith
    have hpos : S.right ρ ≤ ρ₂.pos := by
      by_contra hlt
      push Not at hlt
      exact hne (na_eq_of_overlap hX hρ₂ hρ hlt (by linarith))
    have hp : ρ₂.pos = S.right ρ := le_antisymm h3 hpos
    have hr2 : τ.pos < S.right ρ₂ := by
      have := hlen ρ₂.type
      simp only [TSubst.right] at h2 ⊢
      rw [hp]; simp only [TSubst.right]; linarith
    have := S.eq_of_mem_of_mem hX hρ₂ hτ τ.pos ⟨by rw [hp]; exact h.le, hr2⟩ ⟨le_rfl, hτr⟩
    rw [← this, hp] at h
    exact lt_irrefl _ h
  · exact h
  · exfalso
    have := S.eq_of_mem_of_mem hX hρ hτ τ.pos ⟨by linarith, h⟩ ⟨le_rfl, hτr⟩
    rw [this] at h1
    linarith

private theorem na_subset_eq {S : TSubst} {X Y : Set (Tile S.A)} (hX : S.IsTiling X)
    (hY : S.IsTiling Y) (h : X ⊆ Y) : X = Y := by
  refine Set.Subset.antisymm h fun τ hτ => ?_
  have hτr : τ.pos < S.right τ := by simp only [TSubst.right]; linarith [S.len_pos τ.type]
  obtain ⟨σ, hσ, h1, h2⟩ := na_tile_at hX τ.pos
  have := S.eq_of_mem_of_mem hY (h hσ) hτ τ.pos ⟨h1, h2⟩ ⟨le_rfl, hτr⟩
  rwa [← this]

/-! ### Runs (Barge's Property 1) and frame offsets -/

variable {hP : IsPisot β}

private theorem na_right (τ : Tile (BT hP)) :
    (bargeSubst hP).right τ = τ.pos + (br hP τ.type - bl hP τ.type) := rfl

/-- Property 1 along a run: below a tile `⟨k, v⟩` sit all the tiles `⟨i, v - bl k + bl i⟩`. -/
private theorem na_run {Y : Set (Tile (BT hP))} (hY : Y ∈ (bargeSubst hP).Ω) {k : BT hP} {v : ℝ}
    (hk : (⟨k, v⟩ : Tile (BT hP)) ∈ Y) (i : BT hP) (hi : i ≤ k) :
    (⟨i, v - bl hP k + bl hP i⟩ : Tile (BT hP)) ∈ Y := by
  suffices H : ∀ d : ℕ, ∀ i : BT hP, i.val + d = k.val →
      (⟨i, v - bl hP k + bl hP i⟩ : Tile (BT hP)) ∈ Y from
    H (k.val - i.val) i (by have : i.val ≤ k.val := hi; omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    have : i = k := Fin.ext (by omega)
    subst this
    simpa using hk
  | succ d ih =>
    intro i hi
    have hlt : i.val + 1 < bN hP := by have := k.isLt; omega
    set i' : BT hP := ⟨i.val + 1, hlt⟩ with hi'
    have h' := ih i' (by simp only [i']; omega)
    obtain ⟨ρ, hρ, hρr⟩ := na_pred_exists hY.1 h'
    have hleg := legal2_of_adjacent hY hρ h' hρr
    obtain ⟨n, c, t, h1, h2⟩ := hleg
    have hty := pred_type_of_adjacent hP h1 h2 (by simp [TSubst.right]) (by simp [i'])
    have hρt : ρ.type = i := Fin.ext (by simp only [i'] at hty; omega)
    have hbr : br hP i = bl hP i' := br_eq_bl_succ hP i hlt
    have hpos : ρ.pos = v - bl hP k + bl hP i := by
      have := hρr
      simp only [TSubst.right] at this
      rw [hρt, bargeSubst_len] at this
      linarith
    have : ρ = ⟨i, v - bl hP k + bl hP i⟩ := Tile.ext hρt hpos
    rw [this] at hρ; exact hρ

private theorem na_typ {K : BT hP} {f : ℝ} (h0 : 0 ≤ f) (h1 : f < br hP K) :
    ∃ i : BT hP, i ≤ K ∧ bl hP i ≤ f ∧ f < br hP i := by
  have hβ := beta_pos hP
  have hK : K.val + 1 < bN hP + 1 := by have := K.isLt; omega
  obtain ⟨i, hi, h2, h3⟩ := exists_interval hP (mul_nonneg hβ.le h0) (K.val + 1) hK
    (by
      have : bs hP ⟨K.val + 1, hK⟩ = br hP K := rfl
      rw [this]; exact mul_lt_mul_of_pos_left h1 hβ)
  refine ⟨i, ?_, ?_, ?_⟩
  · show i.val ≤ K.val
    simp at hi; omega
  · exact le_of_mul_le_mul_left h2 hβ
  · exact lt_of_mul_lt_mul_left h3 hβ.le

/-- The run ending at `s` with end cap `x` covers `[s - x, s)`. -/
private theorem na_run_cover {Y : Set (Tile (BT hP))} (hY : Y ∈ (bargeSubst hP).Ω) {x s : ℝ}
    (hx : x ∈ caps β)
    (ht : (⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈ Y) {z : ℝ}
    (hz1 : s - x ≤ z) (hz2 : z < s) :
    ∃ i : BT hP, (⟨i, s - x + bl hP i⟩ : Tile (BT hP)) ∈ Y ∧ s - x + bl hP i ≤ z ∧
      z < s - x + br hP i := by
  have hbr := br_typeE hP hx
  obtain ⟨i, hiK, h1, h2⟩ := na_typ (K := typeE hP x) (f := z - (s - x)) (by linarith)
    (by rw [hbr]; linarith)
  have hm := na_run hY ht i hiK
  have e : s - (bargeSubst hP).len (typeE hP x) - bl hP (typeE hP x) + bl hP i =
      s - x + bl hP i := by
    rw [bargeSubst_len, hbr]; ring
  rw [e] at hm
  exact ⟨i, hm, by linarith, by linarith⟩

private theorem na_b0_run {Y : Set (Tile (BT hP))} (hY : Y ∈ (bargeSubst hP).Ω) {x s : ℝ}
    (hx : x ∈ caps β)
    (ht : (⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈ Y) :
    (⟨b0 hP, s - x⟩ : Tile (BT hP)) ∈ Y := by
  have hm := na_run hY ht (b0 hP) (Fin.zero_le _)
  have e : s - (bargeSubst hP).len (typeE hP x) - bl hP (typeE hP x) + bl hP (b0 hP) = s - x := by
    rw [bargeSubst_len, br_typeE hP hx, bl_b0]; ring
  rwa [e] at hm

private theorem na_no_b0_run {Y : Set (Tile (BT hP))} (hY : Y ∈ (bargeSubst hP).Ω) {x s : ℝ}
    (hx : x ∈ caps β)
    (ht : (⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈ Y) {p : ℝ}
    (hp1 : s - x < p) (hp2 : p < s) : (⟨b0 hP, p⟩ : Tile (BT hP)) ∉ Y := by
  intro hb
  obtain ⟨i, hi, h1, h2⟩ := na_run_cover hY hx ht hp1.le hp2
  have hlen := bl_lt_br hP (b0 hP)
  have := (bargeSubst hP).eq_of_mem_of_mem hY.1 hb hi p
    ⟨le_rfl, by rw [na_right]; simp only; linarith⟩ ⟨h1, by rw [na_right]; simp only; linarith⟩
  have hpos := congrArg Tile.pos this
  have htyp := congrArg Tile.type this
  simp only at hpos htyp
  rw [← htyp, bl_b0] at hpos
  linarith

/-- The frame offset of a subtile. -/
private theorem na_sub_offset {τ σ : Tile (BT hP)} (hσ : σ ∈ (bargeSubst hP).subTiles τ) {y : ℝ}
    (hy1 : σ.pos ≤ y) (hy2 : y < (bargeSubst hP).right σ) :
    σ.pos - bl hP σ.type = β * (τ.pos - bl hP τ.type) +
      ⌊y - β * (τ.pos - bl hP τ.type)⌋ := by
  obtain ⟨j, -, -, hj⟩ := (mem_subTiles_barge hP).mp hσ
  rw [na_right] at hy2
  have hb0 := bl_nonneg hP σ.type
  have hb1 := br_le_one hP σ.type
  have hfl : ⌊y - β * (τ.pos - bl hP τ.type)⌋ = j := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [hfl]; linarith

/-- Two tiles containing `y` with the same frame offset coincide. -/
private theorem na_eq_of_offset {σ σ' : Tile (BT hP)} {y : ℝ} (h1 : σ.pos ≤ y)
    (h2 : y < (bargeSubst hP).right σ) (h1' : σ'.pos ≤ y) (h2' : y < (bargeSubst hP).right σ')
    (ho : σ.pos - bl hP σ.type = σ'.pos - bl hP σ'.type) : σ = σ' := by
  rw [na_right] at h2 h2'
  have ht : σ.type = σ'.type := by
    rcases le_total (bl hP σ.type) (bl hP σ'.type) with h | h
    · exact eq_of_bl_le_lt hP h (by linarith)
    · exact (eq_of_bl_le_lt hP h (by linarith)).symm
  exact Tile.ext ht (by rw [ht] at ho; linarith)

/-- The subtile of `τ` containing `y`, when `y / β` lies in `τ`. -/
private theorem na_subtile_at {τ : Tile (BT hP)} {y : ℝ} (h1 : β * τ.pos ≤ y)
    (h2 : y < β * (bargeSubst hP).right τ) :
    ∃ σ ∈ (bargeSubst hP).subTiles τ, σ.pos ≤ y ∧ y < (bargeSubst hP).right σ := by
  obtain ⟨σ, ⟨h3, h4, h5⟩, -⟩ := (bargeSubst hP).existsUnique_subTile τ y ⟨h1, h2⟩
  exact ⟨σ, h3, h4, h5⟩

/-! ### Merge data of two asymptotic tilings -/

/-- `X` and `X'` share the tile containing `y`. -/
private def na_Ag (X X' : Set (Tile (BT hP))) (y : ℝ) : Prop :=
  ∃ τ ∈ X, τ ∈ X' ∧ τ.pos ≤ y ∧ y < (bargeSubst hP).right τ

/-- Merge data: `X`, `X'` agree on `[s, ∞)`, both have `⟨b0, s⟩`, and the tiles ending at `s` are
`typeE x ≠ typeE x'`. -/
private def na_MD (X X' : Set (Tile (BT hP))) (s x x' : ℝ) : Prop :=
  (∀ y, s ≤ y → na_Ag X X' y) ∧ (⟨b0 hP, s⟩ : Tile (BT hP)) ∈ X ∧
    (⟨b0 hP, s⟩ : Tile (BT hP)) ∈ X' ∧ x ∈ caps β ∧ x' ∈ caps β ∧ x ≠ x' ∧
    (⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈ X ∧
    (⟨typeE hP x', s - (bargeSubst hP).len (typeE hP x')⟩ : Tile (BT hP)) ∈ X'

private theorem na_tileB {X : Set (Tile (BT hP))} (hX : (bargeSubst hP).IsTiling X) (y : ℝ) :
    ∃ τ : Tile (BT hP), τ ∈ X ∧ τ.pos ≤ y ∧ y < (bargeSubst hP).right τ := by
  obtain ⟨τ, h1, h2, h3⟩ := na_tile_at hX y
  exact ⟨τ, h1, h2, h3⟩

private theorem na_predB {X : Set (Tile (BT hP))} (hX : (bargeSubst hP).IsTiling X)
    {τ : Tile (BT hP)} (hτ : τ ∈ X) : ∃ ρ : Tile (BT hP), ρ ∈ X ∧ (bargeSubst hP).right ρ = τ.pos := by
  obtain ⟨ρ, h1, h2⟩ := na_pred_exists hX hτ
  exact ⟨ρ, h1, h2⟩

private theorem na_right_end (k : BT hP) (s : ℝ) :
    (bargeSubst hP).right (⟨k, s - (bargeSubst hP).len k⟩ : Tile (BT hP)) = s := by
  simp [TSubst.right]

private theorem na_MD_symm {X X' : Set (Tile (BT hP))} {s x x' : ℝ} (h : na_MD X X' s x x') :
    na_MD X' X s x' x := by
  obtain ⟨hA, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun y hy => ?_, h2, h1, h4, h3, Ne.symm h5, h7, h6⟩
  obtain ⟨τ, a, b, c, d⟩ := hA y hy
  exact ⟨τ, b, a, c, d⟩

private theorem na_MD_pos {X X' : Set (Tile (BT hP))} {s x x' : ℝ} (h0 : ¬ na_Ag X X' 0)
    (h : na_MD X X' s x x') : 0 < s := by
  by_contra hs
  exact h0 (h.1 0 (not_lt.mp hs))

private theorem na_MD_le {X X' : Set (Tile (BT hP))} (hX : (bargeSubst hP).IsTiling X)
    (hX' : (bargeSubst hP).IsTiling X') {s x x' t : ℝ} (h : na_MD X X' s x x')
    (ht : ∀ y, t ≤ y → na_Ag X X' y) : s ≤ t := by
  by_contra hst
  push Not at hst
  obtain ⟨-, -, -, hx, hx', hne, h6, h7⟩ := h
  set ρ : Tile (BT hP) := ⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩
  set ρ' : Tile (BT hP) := ⟨typeE hP x', s - (bargeSubst hP).len (typeE hP x')⟩
  have l1 := (bargeSubst hP).len_pos (typeE hP x)
  have l2 := (bargeSubst hP).len_pos (typeE hP x')
  set y := max t (max ρ.pos ρ'.pos)
  have hy : y < s := max_lt hst (max_lt (by show s - (bargeSubst hP).len (typeE hP x) < s; linarith)
    (by show s - (bargeSubst hP).len (typeE hP x') < s; linarith))
  obtain ⟨τ, hτ, hτ', h1, h2⟩ := ht y (le_max_left _ _)
  have e1 := (bargeSubst hP).eq_of_mem_of_mem hX hτ h6 y ⟨h1, h2⟩
    ⟨le_trans (le_max_left _ _) (le_max_right _ _), by rw [na_right_end]; exact hy⟩
  have e2 := (bargeSubst hP).eq_of_mem_of_mem hX' hτ' h7 y ⟨h1, h2⟩
    ⟨le_trans (le_max_right _ _) (le_max_right _ _), by rw [na_right_end]; exact hy⟩
  have e3 : typeE hP x = typeE hP x' := congrArg Tile.type (e1.symm.trans e2)
  apply hne
  rw [← br_typeE hP hx, e3, br_typeE hP hx']

private theorem na_MD_unique {X X' : Set (Tile (BT hP))} (hX : (bargeSubst hP).IsTiling X)
    (hX' : (bargeSubst hP).IsTiling X') {s₁ x₁ x₁' s₂ x₂ x₂' : ℝ} (h₁ : na_MD X X' s₁ x₁ x₁')
    (h₂ : na_MD X X' s₂ x₂ x₂') : s₁ = s₂ ∧ x₁ = x₂ ∧ x₁' = x₂' := by
  have hs : s₁ = s₂ := le_antisymm (na_MD_le hX hX' h₁ h₂.1) (na_MD_le hX hX' h₂ h₁.1)
  subst hs
  have key : ∀ {Y : Set (Tile (BT hP))} (_ : (bargeSubst hP).IsTiling Y) {a b : ℝ},
      a ∈ caps β → b ∈ caps β →
      (⟨typeE hP a, s₁ - (bargeSubst hP).len (typeE hP a)⟩ : Tile (BT hP)) ∈ Y →
      (⟨typeE hP b, s₁ - (bargeSubst hP).len (typeE hP b)⟩ : Tile (BT hP)) ∈ Y → a = b := by
    intro Y hY a b ha hb h1 h2
    have la := (bargeSubst hP).len_pos (typeE hP a)
    have lb := (bargeSubst hP).len_pos (typeE hP b)
    have e := na_eq_of_overlap hY h1 h2 (by rw [na_right_end]; simp only; linarith)
      (by rw [na_right_end]; simp only; linarith)
    have e3 : typeE hP a = typeE hP b := congrArg Tile.type e
    rw [← br_typeE hP ha, e3, br_typeE hP hb]
  exact ⟨rfl, key hX h₁.2.2.2.1 h₂.2.2.2.1 h₁.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1,
    key hX' h₁.2.2.2.2.1 h₂.2.2.2.2.1 h₁.2.2.2.2.2.2.2 h₂.2.2.2.2.2.2.2⟩

private theorem na_MD_exists {X X' : Set (Tile (BT hP))} (hX : X ∈ (bargeSubst hP).Ω)
    (hX' : X' ∈ (bargeSubst hP).Ω) (hasym : ∃ t, ∀ y, t ≤ y → na_Ag X X' y)
    (h0 : ¬ na_Ag X X' 0) : ∃ s x x', na_MD X X' s x x' := by
  set A : Set ℝ := {t | ∀ y, t ≤ y → na_Ag X X' y} with hA
  have hne : A.Nonempty := hasym
  have hpos : ∀ t ∈ A, 0 < t := fun t ht => by
    by_contra h
    exact h0 (ht 0 (not_lt.mp h))
  have hbdd : BddBelow A := ⟨0, fun t ht => (hpos t ht).le⟩
  set s := sInf A with hs
  have hgt : ∀ y, s < y → na_Ag X X' y := by
    intro y hy
    obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt hne hy
    exact ht y hty.le
  -- agreement at `s`
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := na_tileB hX.1 s
  obtain ⟨τ', hτ', hτ1', hτ2'⟩ := na_tileB hX'.1 s
  set y₀ := (s + min ((bargeSubst hP).right τ) ((bargeSubst hP).right τ')) / 2
  have hy₀1 : s < y₀ := by
    have := lt_min hτ2 hτ2'; simp only [y₀]; linarith
  have hy₀2 : y₀ < (bargeSubst hP).right τ := by
    have := min_le_left ((bargeSubst hP).right τ) ((bargeSubst hP).right τ')
    have := lt_min hτ2 hτ2'; simp only [y₀]; linarith
  have hy₀3 : y₀ < (bargeSubst hP).right τ' := by
    have := min_le_right ((bargeSubst hP).right τ) ((bargeSubst hP).right τ')
    have := lt_min hτ2 hτ2'; simp only [y₀]; linarith
  obtain ⟨σ, hσ, hσ', hσ1, hσ2⟩ := hgt y₀ hy₀1
  have e1 := (bargeSubst hP).eq_of_mem_of_mem hX.1 hσ hτ y₀ ⟨hσ1, hσ2⟩ ⟨by linarith, hy₀2⟩
  have e2 := (bargeSubst hP).eq_of_mem_of_mem hX'.1 hσ' hτ' y₀ ⟨hσ1, hσ2⟩ ⟨by linarith, hy₀3⟩
  have hττ' : τ = τ' := e1.symm.trans e2
  subst hττ'
  have hsA : s ∈ A := by
    intro y hy
    rcases hy.lt_or_eq with h | h
    · exact hgt y h
    · subst h; exact ⟨τ, hτ, hτ', hτ1, hτ2⟩
  -- the common tile starts at `s`
  have hτs : τ.pos = s := by
    refine le_antisymm hτ1 (csInf_le hbdd ?_)
    intro y hy
    rcases lt_or_ge y s with h | h
    · exact ⟨τ, hτ, hτ', hy, by linarith⟩
    · exact hsA y h
  obtain ⟨ρ, hρ, hρr⟩ := na_predB hX.1 hτ
  obtain ⟨ρ', hρ', hρr'⟩ := na_predB hX'.1 hτ'
  have hρρ' : ρ ≠ ρ' := by
    rintro rfl
    have : s ≤ ρ.pos := by
      refine csInf_le hbdd ?_
      intro y hy
      rcases lt_or_ge y s with h | h
      · exact ⟨ρ, hρ, hρ', hy, by rw [hρr, hτs]; exact h⟩
      · exact hsA y h
    have := bl_lt_br hP ρ.type
    rw [na_right] at hρr
    linarith
  have htyne : ρ.type ≠ ρ'.type := by
    intro h
    apply hρρ'
    refine Tile.ext h ?_
    rw [na_right] at hρr hρr'
    rw [h] at hρr
    linarith
  have hb0 : τ.type = b0 hP :=
    property3 hP (legal2_of_adjacent hX hρ hτ hρr) (legal2_of_adjacent hX' hρ' hτ' hρr') htyne
  have hτeq : τ = ⟨b0 hP, s⟩ := Tile.ext hb0 hτs
  have hρeq : ρ = ⟨typeE hP (br hP ρ.type), s - (bargeSubst hP).len (typeE hP (br hP ρ.type))⟩ := by
    rw [typeE_br]
    refine Tile.ext rfl ?_
    have := hρr; rw [hτs] at this; simp only [TSubst.right] at this; simp only; linarith
  have hρeq' : ρ' = ⟨typeE hP (br hP ρ'.type),
      s - (bargeSubst hP).len (typeE hP (br hP ρ'.type))⟩ := by
    rw [typeE_br]
    refine Tile.ext rfl ?_
    have := hρr'; rw [hτs] at this; simp only [TSubst.right] at this; simp only; linarith
  refine ⟨s, br hP ρ.type, br hP ρ'.type, hsA, hτeq ▸ hτ, hτeq ▸ hτ', br_mem_caps hP _,
    br_mem_caps hP _, fun h => htyne (br_injective hP h), hρeq ▸ hρ, hρeq' ▸ hρ'⟩

/-- Agreement is carried along by the substitution. -/
private theorem na_Ag_Ψ {X X' : Set (Tile (BT hP))} {z : ℝ} (h : na_Ag X X' z) :
    na_Ag ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ X') (β * z) := by
  obtain ⟨τ, hτ, hτ', h1, h2⟩ := h
  have hβ := beta_pos hP
  obtain ⟨σ, hσ, h3, h4⟩ := na_subtile_at (τ := τ) (y := β * z)
    (mul_le_mul_of_nonneg_left h1 hβ.le) (mul_lt_mul_of_pos_left h2 hβ)
  exact ⟨σ, ⟨τ, hτ, hσ⟩, ⟨τ, hτ', hσ⟩, h3, h4⟩

private theorem na_Ag_Ψ_ge {X X' : Set (Tile (BT hP))} {t : ℝ}
    (h : ∀ y, t ≤ y → na_Ag X X' y) :
    ∀ y, β * t ≤ y → na_Ag ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ X') y := by
  intro y hy
  have hβ := beta_pos hP
  have := na_Ag_Ψ (h (y / β) (by rw [le_div_iff₀ hβ]; linarith))
  rwa [mul_div_cancel₀ _ hβ.ne'] at this

/-! ### Evolution of merge data under `Ψ` -/

private theorem na_lastL_typeE {x : ℝ} (hx : x ∈ caps β) :
    lastL (S := bargeSubst hP) (typeE hP x) = typeE hP (bTm β x) := by
  rw [lastL_barge, br_typeE hP hx]

/-- The last subtile of the tile ending at `s`. -/
private theorem na_last_mem {Y : Set (Tile (BT hP))} {x s : ℝ} (hx : x ∈ caps β)
    (h : (⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈ Y) :
    (⟨typeE hP (bTm β x), β * s - (bargeSubst hP).len (typeE hP (bTm β x))⟩ : Tile (BT hP)) ∈
      (bargeSubst hP).Ψ Y := by
  have := (bargeSubst hP).last_subTile
    (⟨typeE hP x, s - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP))
  simp only [na_right_end, bargeSubst_infl] at this
  rw [na_lastL_typeE hx] at this
  exact ⟨_, h, this⟩

/-- The first subtile of a `b0`-tile. -/
private theorem na_first_b0 {Y : Set (Tile (BT hP))} {s : ℝ}
    (h : (⟨b0 hP, s⟩ : Tile (BT hP)) ∈ Y) :
    (⟨b0 hP, β * s⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ Y := by
  have := (bargeSubst hP).first_subTile (⟨b0 hP, s⟩ : Tile (BT hP))
  simp only [bargeSubst_infl] at this
  rw [firstL_b0] at this
  exact ⟨_, h, this⟩

/-- No collapse: the merge point is multiplied by `β`. -/
private theorem na_tr0 {X X' : Set (Tile (BT hP))} {s x x' : ℝ} (h : na_MD X X' s x x')
    (hne : bTm β x ≠ bTm β x') :
    na_MD ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ X') (β * s) (bTm β x) (bTm β x') := by
  obtain ⟨hA, h1, h2, hx, hx', -, h6, h7⟩ := h
  exact ⟨na_Ag_Ψ_ge hA, na_first_b0 h1, na_first_b0 h2, bTm_mem_caps' hP hx,
    bTm_mem_caps' hP hx', hne, na_last_mem hx h6, na_last_mem hx' h7⟩

/-- Collapse (`bTm x = bTm x'`, `x' < x`): the merge point moves to `β (s - x')`. -/
private theorem na_tr1 (hns : NonSimple β) {X X' : Set (Tile (BT hP))}
    (hX : X ∈ (bargeSubst hP).Ω) (hX' : X' ∈ (bargeSubst hP).Ω) {s x x' : ℝ}
    (h : na_MD X X' s x x') (hcoll : bTm β x = bTm β x') (hlt : x' < x) {x'' : ℝ}
    (hx'' : x'' ∈ caps β)
    (ht'' : (⟨typeE hP x'', s - x' - (bargeSubst hP).len (typeE hP x'')⟩ : Tile (BT hP)) ∈ X') :
    na_MD ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ X') (β * (s - x')) 1 (bTm β x'') := by
  obtain ⟨hA, h1, h2, hx, hx', -, h6, h7⟩ := h
  have hβ := beta_pos hP
  have hΨX := (bargeSubst hP).isTiling_Ψ hX.1
  have hΨX' := (bargeSubst hP).isTiling_Ψ hX'.1
  set N : ℤ := ⌈β * x⌉ - ⌈β * x'⌉ with hNdef
  have hN : β * x - β * x' = N := by
    simp only [bTm] at hcoll
    rw [hNdef]; push_cast; linarith
  -- agreement on `[β (s - x'), ∞)`
  have hag : ∀ y, β * (s - x') ≤ y → na_Ag ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ X') y := by
    intro y hy
    rcases le_or_gt (β * s) y with hys | hys
    · exact na_Ag_Ψ_ge hA y hys
    · set z := y / β with hz
      have hzy : β * z = y := by rw [hz]; field_simp
      have hz1 : s - x' ≤ z := by rw [hz, le_div_iff₀ hβ]; linarith
      have hz2 : z < s := by rw [hz, div_lt_iff₀ hβ]; linarith
      obtain ⟨i, hi, hi1, hi2⟩ := na_run_cover hX hx h6 (z := z) (by linarith) hz2
      obtain ⟨i', hi', hi1', hi2'⟩ := na_run_cover hX' hx' h7 hz1 hz2
      obtain ⟨σ, hσ, hσ1, hσ2⟩ := na_subtile_at (τ := ⟨i, s - x + bl hP i⟩) (y := y)
        (by rw [← hzy]; exact mul_le_mul_of_nonneg_left hi1 hβ.le)
        (by rw [← hzy, na_right]; simp only
            exact mul_lt_mul_of_pos_left (by linarith) hβ)
      obtain ⟨σ', hσ', hσ1', hσ2'⟩ := na_subtile_at (τ := ⟨i', s - x' + bl hP i'⟩) (y := y)
        (by rw [← hzy]; exact mul_le_mul_of_nonneg_left hi1' hβ.le)
        (by rw [← hzy, na_right]; simp only
            exact mul_lt_mul_of_pos_left (by linarith) hβ)
      have o1 := na_sub_offset hσ hσ1 hσ2
      have o2 := na_sub_offset hσ' hσ1' hσ2'
      simp only [add_sub_cancel_right] at o1 o2
      have hfl : ⌊y - β * (s - x)⌋ = ⌊y - β * (s - x')⌋ + N := by
        rw [← Int.floor_add_intCast]; congr 1; linarith
      rw [hfl] at o1
      push_cast at o1
      have heq : σ = σ' := na_eq_of_offset hσ1 hσ2 hσ1' hσ2' (by rw [o1, o2]; linarith)
      exact ⟨σ, ⟨_, hi, hσ⟩, heq ▸ ⟨_, hi', hσ'⟩, hσ1, hσ2⟩
  -- the `b0` at `β (s - x')`
  have hb' : (⟨b0 hP, β * (s - x')⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ X' :=
    na_first_b0 (na_b0_run hX' hx' h7)
  have hb0len := bl_lt_br hP (b0 hP)
  have hb : (⟨b0 hP, β * (s - x')⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ X := by
    obtain ⟨σ, hσ, hσ', hσ1, hσ2⟩ := hag (β * (s - x')) le_rfl
    have := (bargeSubst hP).eq_of_mem_of_mem hΨX' hσ' hb' _ ⟨hσ1, hσ2⟩
      ⟨le_rfl, by rw [na_right]; simp only; linarith⟩
    rw [← this]; exact hσ
  -- the tile of `Ψ X` ending at `β (s - x')` is `typeE 1`
  obtain ⟨i, hi, hi1, hi2⟩ := na_run_cover hX hx h6 (z := s - x') (by linarith) (by
    linarith [(caps_mem hx').1])
  have hstrict : s - x + bl hP i < s - x' := by
    rcases hi1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hbl : bl hP i = x - x' := by linarith
      rcases bl_mem hP i with h0 | ⟨hc, -⟩
      · rw [h0] at hbl; exact absurd (by linarith : x = x') (ne_of_gt hlt)
      · exact hns _ hc N (by rw [hbl, mul_sub]; exact hN)
  set τ : Tile (BT hP) := ⟨i, s - x + bl hP i⟩
  have hτr : (bargeSubst hP).right τ = s - x + br hP i := by rw [na_right]; simp only [τ]; ring
  have hBsub : (⟨b0 hP, β * (s - x')⟩ : Tile (BT hP)) ∈ (bargeSubst hP).subTiles τ := by
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := na_subtile_at (τ := τ) (y := β * (s - x'))
      (mul_le_mul_of_nonneg_left hi1 hβ.le) (by rw [hτr]; exact mul_lt_mul_of_pos_left hi2 hβ)
    have := (bargeSubst hP).eq_of_mem_of_mem hΨX ⟨τ, hi, hσ⟩ hb _ ⟨hσ1, hσ2⟩
      ⟨le_rfl, by rw [na_right]; simp only; linarith⟩
    rw [← this]; exact hσ
  obtain ⟨ρ, hρ, hρr⟩ := na_predB hΨX hb
  have hρlen := bl_lt_br hP ρ.type
  have hρpos : ρ.pos < β * (s - x') := by rw [na_right] at hρr; simp only at hρr; linarith
  have hρsub : ρ ∈ (bargeSubst hP).subTiles τ := by
    set p := max (β * τ.pos) ρ.pos
    have hp : p < β * (s - x') := max_lt (mul_lt_mul_of_pos_left hstrict hβ) hρpos
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := na_subtile_at (τ := τ) (y := p) (le_max_left _ _)
      (by rw [hτr]; have := mul_lt_mul_of_pos_left hi2 hβ; linarith)
    have := (bargeSubst hP).eq_of_mem_of_mem hΨX ⟨τ, hi, hσ⟩ hρ p ⟨hσ1, hσ2⟩
      ⟨le_max_right _ _, by rw [hρr]; exact hp⟩
    rw [← this]; exact hσ
  have hρt := pred_of_b0_sub hP hρsub hBsub hρr rfl
  have hρeq : ρ = ⟨typeE hP 1, β * (s - x') - (bargeSubst hP).len (typeE hP 1)⟩ := by
    refine Tile.ext hρt ?_
    rw [na_right] at hρr; simp only at hρr ⊢; rw [bargeSubst_len, ← hρt]; linarith
  have hlt1 := bTm_lt_one hns hx''
  refine ⟨hag, hb, hb', one_mem_caps β, bTm_mem_caps' hP hx'', ne_of_gt hlt1, hρeq ▸ hρ, ?_⟩
  exact na_last_mem hx'' ht''

/-! ### Going back along `b0`-tiles -/

private theorem na_back (hns : NonSimple β) {Y : Set (Tile (BT hP))} (hY : Y ∈ (bargeSubst hP).Ω)
    {M x : ℝ} (hx : x ∈ caps β) (hb : (⟨b0 hP, M⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ Y)
    (ht : (⟨typeE hP x, M - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈
      (bargeSubst hP).Ψ Y) :
    x = 1 ∨ ((⟨b0 hP, M / β⟩ : Tile (BT hP)) ∈ Y ∧ ∃ y ∈ caps β, bTm β y = x ∧
      (⟨typeE hP y, M / β - (bargeSubst hP).len (typeE hP y)⟩ : Tile (BT hP)) ∈ Y) := by
  have hβ := beta_pos hP
  have hΨY := (bargeSubst hP).isTiling_Ψ hY.1
  obtain ⟨ρ, hρ, hBρ⟩ : ∃ ρ : Tile (BT hP), ρ ∈ Y ∧
      (⟨b0 hP, M⟩ : Tile (BT hP)) ∈ (bargeSubst hP).subTiles ρ := hb
  obtain ⟨ρ', hρ', hσρ'⟩ : ∃ ρ' : Tile (BT hP), ρ' ∈ Y ∧
      (⟨typeE hP x, M - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈
        (bargeSubst hP).subTiles ρ' := ht
  set B : Tile (BT hP) := ⟨b0 hP, M⟩
  set σ : Tile (BT hP) := ⟨typeE hP x, M - (bargeSubst hP).len (typeE hP x)⟩
  have hσr : (bargeSubst hP).right σ = M := na_right_end _ _
  by_cases hρρ : ρ = ρ'
  · left
    subst hρρ
    have := pred_of_b0_sub hP hσρ' hBρ hσr rfl
    have e : typeE hP x = typeE hP 1 := this
    rw [← br_typeE hP hx, e, br_typeE hP (one_mem_caps β)]
  · right
    have bB := (bargeSubst hP).subTile_bounds hBρ
    have bσ := (bargeSubst hP).subTile_bounds hσρ'
    simp only [bargeSubst_infl] at bB bσ
    rw [hσr] at bσ
    have hBr : M < (bargeSubst hP).right B := by
      rw [na_right]; simp only [B]; linarith [bl_lt_br hP (b0 hP)]
    have hσl : σ.pos < M := by
      show M - (bargeSubst hP).len (typeE hP x) < M
      linarith [(bargeSubst hP).len_pos (typeE hP x)]
    have hρr : β * ρ.pos ≤ M := bB.1
    have hρ'p : β * ρ'.pos < M := lt_of_le_of_lt bσ.1 hσl
    have h1 : β * ρ.pos = M := by
      by_contra hne
      have hlt : β * ρ.pos < M := lt_of_le_of_ne hρr hne
      apply hρρ
      apply na_eq_of_overlap hY.1 hρ hρ'
      · have : ρ.pos < M / β := by rw [lt_div_iff₀ hβ]; linarith
        have : M / β ≤ (bargeSubst hP).right ρ' := by rw [div_le_iff₀ hβ]; linarith
        linarith
      · have : ρ'.pos < M / β := by rw [lt_div_iff₀ hβ]; linarith
        have : M / β < (bargeSubst hP).right ρ := by rw [div_lt_iff₀ hβ]; linarith
        linarith
    have hρpos : ρ.pos = M / β := by rw [eq_div_iff hβ.ne']; linarith
    have h2 : (bargeSubst hP).right ρ' = M / β := by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        apply hρρ
        apply na_eq_of_overlap hY.1 hρ hρ'
        · rw [hρpos]; exact hgt
        · have : ρ'.pos < M / β := by rw [lt_div_iff₀ hβ]; linarith
          have : M / β < (bargeSubst hP).right ρ := by rw [div_lt_iff₀ hβ]; linarith
          linarith
      · rw [div_le_iff₀ hβ]; linarith
    -- `ρ` is a `b0`-tile
    have hf := (bargeSubst hP).first_subTile ρ
    simp only [bargeSubst_infl] at hf
    rw [h1] at hf
    have hl1 := (bargeSubst hP).len_pos (firstL (S := bargeSubst hP) ρ.type)
    have hfB := (bargeSubst hP).eq_of_mem_of_mem hΨY ⟨ρ, hρ, hf⟩ ⟨ρ, hρ, hBρ⟩ M
      ⟨le_rfl, by simp only [TSubst.right]; linarith⟩
      ⟨le_rfl, hBr⟩
    have hft : firstL (S := bargeSubst hP) ρ.type = b0 hP := congrArg Tile.type hfB
    have hρt : ρ.type = b0 hP := (firstL_eq_b0_iff hP hns ρ.type).mp hft
    refine ⟨?_, br hP ρ'.type, br_mem_caps hP _, ?_, ?_⟩
    · have : ρ = ⟨b0 hP, M / β⟩ := Tile.ext hρt hρpos
      rw [this] at hρ; exact hρ
    · have hl := (bargeSubst hP).last_subTile ρ'
      simp only [bargeSubst_infl] at hl
      rw [h2, mul_div_cancel₀ _ hβ.ne'] at hl
      have hlr : (bargeSubst hP).right
          (⟨lastL (S := bargeSubst hP) ρ'.type,
            M - (bargeSubst hP).len (lastL (S := bargeSubst hP) ρ'.type)⟩ : Tile (BT hP)) = M :=
        na_right_end _ _
      have hl0 := (bargeSubst hP).len_pos (lastL (S := bargeSubst hP) ρ'.type)
      have hσ0 := (bargeSubst hP).len_pos (typeE hP x)
      have e := na_eq_of_overlap hΨY ⟨ρ', hρ', hl⟩ ⟨ρ', hρ', hσρ'⟩
        (by simp only [TSubst.right]; linarith) (by simp only [TSubst.right]; linarith)
      have e2 : lastL (S := bargeSubst hP) ρ'.type = typeE hP x := congrArg Tile.type e
      rw [lastL_barge] at e2
      have e3 := congrArg (br hP) e2
      rwa [br_typeE hP (bTm_mem_caps' hP (br_mem_caps hP _)), br_typeE hP hx] at e3
    · have : ρ' = ⟨typeE hP (br hP ρ'.type), M / β - (bargeSubst hP).len (typeE hP (br hP ρ'.type))⟩ := by
        rw [typeE_br]
        refine Tile.ext rfl ?_
        rw [← h2]; simp only [TSubst.right]; ring
      rw [this] at hρ'; exact hρ'

/-- Iterating `na_back`: if the `b0` at `M` does not come from a `b0` of `Y`, the tile before it is
`typeE (bTm^i 1)` for some `i < j`. -/
private theorem na_chain (hns : NonSimple β) : ∀ (j : ℕ) {Y : Set (Tile (BT hP))}
    (_ : Y ∈ (bargeSubst hP).Ω) {M x : ℝ}, x ∈ caps β →
    (⟨b0 hP, M⟩ : Tile (BT hP)) ∈ ((bargeSubst hP).Ψ^[j]) Y →
    (⟨typeE hP x, M - (bargeSubst hP).len (typeE hP x)⟩ : Tile (BT hP)) ∈
      ((bargeSubst hP).Ψ^[j]) Y →
    (⟨b0 hP, M / β ^ j⟩ : Tile (BT hP)) ∉ Y → ∃ i < j, x = (bTm β)^[i] 1 := by
  intro j
  induction j with
  | zero =>
    intro Y _ M x _ hb _ hn
    simp only [Function.iterate_zero, pow_zero, div_one] at hb hn
    exact absurd hb hn
  | succ j ih =>
    intro Y hY M x hx hb ht hn
    have e := Function.iterate_succ_apply' (bargeSubst hP).Ψ j Y
    replace hb := e ▸ hb
    replace ht := e ▸ ht
    rcases na_back hns ((bargeSubst hP).Ψ_iterate_mem_Ω hY j) hx hb ht with h | ⟨hb', y, hy, hyx, ht'⟩
    · exact ⟨0, Nat.succ_pos j, by simpa using h⟩
    · have hβ := beta_pos hP
      obtain ⟨i, hi, hyi⟩ := ih hY hy hb' ht' (by
        rw [div_div, ← pow_succ']; exact hn)
      refine ⟨i + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', ← hyi, hyx]

/-! ### The tilings `Tz` along the orbit -/

private theorem na_Ψ_Tz (hns : NonSimple β) {c : ℝ} (hc : IsPer β c) :
    (bargeSubst hP).Ψ (Tz hP c) = Tz hP (bTm β c) := by
  have hc1 := isPer_lt_one' hP hns hc
  have hseed : (bargeSubst hP).seed2 (typeE hP (bTm β c)) (typeS hP (bTm β c)) ⊆
      (bargeSubst hP).Ψ ((bargeSubst hP).seed2 (typeE hP c) (typeS hP c)) := by
    intro τ hτ
    simp only [TSubst.seed2, Set.mem_insert_iff, Set.mem_singleton_iff] at hτ
    rcases hτ with rfl | rfl
    · have := (bargeSubst hP).last_subTile
        (⟨typeE hP c, -(bargeSubst hP).len (typeE hP c)⟩ : Tile (BT hP))
      simp only [TSubst.right, neg_add_cancel, mul_zero, zero_sub] at this
      rw [na_lastL_typeE hc.1] at this
      exact ⟨_, Set.mem_insert _ _, this⟩
    · have := (bargeSubst hP).first_subTile (⟨typeS hP c, 0⟩ : Tile (BT hP))
      simp only [mul_zero] at this
      rw [firstL_typeS hP hns hc.1 hc1] at this
      exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), this⟩
  have hsub : Tz hP (bTm β c) ⊆ (bargeSubst hP).Ψ (Tz hP c) := by
    intro σ hσ
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hσ
    have h1 := (bargeSubst hP).Ψ_iterate_mono (j * bP hP) hseed hj
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h1
    exact (bargeSubst hP).Ψ_mono (Set.subset_iUnion_of_subset j le_rfl) h1
  have hT := Tz_mem_Ω (hP := hP) hns (isPer_bTm' hP hc)
  exact (na_subset_eq (S := bargeSubst hP) hT.1 ((bargeSubst hP).isTiling_Ψ (Tz_mem_Ω (hP := hP) hns hc).1)
    hsub).symm

private theorem na_isPer_iter (hP : IsPisot β) {c : ℝ} (hc : IsPer β c) (n : ℕ) : IsPer β ((bTm β)^[n] c) := by
  induction n with
  | zero => exact hc
  | succ n ih => rw [Function.iterate_succ_apply']; exact isPer_bTm' hP ih

private theorem na_Ψ_iter_Tz (hns : NonSimple β) {c : ℝ} (hc : IsPer β c) (n : ℕ) :
    ((bargeSubst hP).Ψ^[n]) (Tz hP c) = Tz hP ((bTm β)^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 : ((bargeSubst hP).Ψ^[n + 1]) (Tz hP c) =
        (bargeSubst hP).Ψ (((bargeSubst hP).Ψ^[n]) (Tz hP c)) := Function.iterate_succ_apply' _ _ _
    have e2 : (bTm β)^[n + 1] c = bTm β ((bTm β)^[n] c) := Function.iterate_succ_apply' _ _ _
    exact e1.trans ((congrArg (bargeSubst hP).Ψ ih).trans
      ((na_Ψ_Tz hns (na_isPer_iter hP hc n)).trans (congrArg (Tz hP) e2.symm)))

private theorem na_not_Ag0 (hns : NonSimple β) {c c' : ℝ} (hc : IsPer β c) (hc' : IsPer β c')
    (hne : c ≠ c') : ¬ na_Ag (Tz hP c) (Tz hP c') 0 := by
  rintro ⟨σ, hσ, hσ', h1, h2⟩
  have l1 := bl_lt_br hP (typeS hP c)
  have l2 := bl_lt_br hP (typeS hP c')
  have e1 := (bargeSubst hP).eq_of_mem_of_mem (Tz_mem_Ω hns hc).1 hσ (typeS_mem_Tz hns hc) 0
    ⟨h1, h2⟩ ⟨le_rfl, by rw [na_right]; simp only; linarith⟩
  have e2 := (bargeSubst hP).eq_of_mem_of_mem (Tz_mem_Ω hns hc').1 hσ' (typeS_mem_Tz hns hc') 0
    ⟨h1, h2⟩ ⟨le_rfl, by rw [na_right]; simp only; linarith⟩
  have e3 : typeS hP c = typeS hP c' := congrArg Tile.type (e1.symm.trans e2)
  apply hne
  rw [← bl_typeS hP (Or.inr ⟨hc.1, isPer_lt_one' hP hns hc⟩), e3,
    bl_typeS hP (Or.inr ⟨hc'.1, isPer_lt_one' hP hns hc'⟩)]

/-! ### The merge data along the orbit -/

private theorem na_MD_of_eq {X X' Y Y' : Set (Tile (BT hP))} (e : X = Y) (e' : X' = Y')
    {s x x' : ℝ} (h : na_MD X X' s x x') : na_MD Y Y' s x x' := e ▸ e' ▸ h

private theorem na_mem_of_eq {X Y : Set (Tile (BT hP))} (e : X = Y) {σ : Tile (BT hP)}
    (h : σ ∈ X) : σ ∈ Y := e ▸ h

/-- Point-wise asymptoticity of `Tz d`, `Tz d'`. -/
private def na_Asy (hP : IsPisot β) (d d' : ℝ) : Prop :=
  ∃ t, ∀ y, t ≤ y → na_Ag (Tz hP d) (Tz hP d') y

open Classical in
/-- The merge data of `Tz d`, `Tz d'`. -/
private def na_D (hP : IsPisot β) (d d' : ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ p : ℝ × ℝ × ℝ, na_MD (Tz hP d) (Tz hP d') p.1 p.2.1 p.2.2 then h.choose else 0

private structure na_Ctx (hP : IsPisot β) (c c' : ℝ) : Prop where
  hns : NonSimple β
  hc : IsPer β c
  hc' : IsPer β c'
  hne : c ≠ c'
  hasym : na_Asy hP c c'

private theorem na_Ctx_swap {c c' : ℝ} (H : na_Ctx hP c c') : na_Ctx hP c' c := by
  refine ⟨H.hns, H.hc', H.hc, Ne.symm H.hne, ?_⟩
  obtain ⟨t, ht⟩ := H.hasym
  refine ⟨t, fun y hy => ?_⟩
  obtain ⟨τ, a, b, h1, h2⟩ := ht y hy
  exact ⟨τ, b, a, h1, h2⟩

private def na_s (hP : IsPisot β) (c c' : ℝ) (n : ℕ) : ℝ :=
  (na_D hP ((bTm β)^[n] c) ((bTm β)^[n] c')).1

private def na_x (hP : IsPisot β) (c c' : ℝ) (n : ℕ) : ℝ :=
  (na_D hP ((bTm β)^[n] c) ((bTm β)^[n] c')).2.1

private def na_x' (hP : IsPisot β) (c c' : ℝ) (n : ℕ) : ℝ :=
  (na_D hP ((bTm β)^[n] c) ((bTm β)^[n] c')).2.2

/-- A collapse at time `n`. -/
private def na_coll (hP : IsPisot β) (c c' : ℝ) (n : ℕ) : Prop :=
  bTm β (na_x hP c c' n) = bTm β (na_x' hP c c' n)

private theorem na_iter_ne {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    (bTm β)^[n] c ≠ (bTm β)^[n] c' := by
  intro h
  have p1 : Function.IsPeriodicPt (bTm β) (bP hP * n) c :=
    Function.IsPeriodicPt.mul_const (bP_spec hP H.hc) n
  have p2 : Function.IsPeriodicPt (bTm β) (bP hP * n) c' :=
    Function.IsPeriodicPt.mul_const (bP_spec hP H.hc') n
  have hle : n ≤ bP hP * n := Nat.le_mul_of_pos_left n (bP_pos hP)
  apply H.hne
  have e1 : c = (bTm β)^[bP hP * n - n] ((bTm β)^[n] c) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact p1.eq.symm
  have e2 : c' = (bTm β)^[bP hP * n - n] ((bTm β)^[n] c') := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact p2.eq.symm
  rw [e1, e2, h]

private theorem na_Tz_succ {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    (bargeSubst hP).Ψ (Tz hP ((bTm β)^[n] c)) = Tz hP ((bTm β)^[n + 1] c) ∧
      (bargeSubst hP).Ψ (Tz hP ((bTm β)^[n] c')) = Tz hP ((bTm β)^[n + 1] c') := by
  have e1 := na_Ψ_Tz (hP := hP) H.hns (na_isPer_iter hP H.hc n)
  have e2 := na_Ψ_Tz (hP := hP) H.hns (na_isPer_iter hP H.hc' n)
  rw [← Function.iterate_succ_apply' (f := bTm β)] at e1 e2
  exact ⟨e1, e2⟩

private theorem na_asy_iter {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    na_Asy hP ((bTm β)^[n] c) ((bTm β)^[n] c') := by
  induction n with
  | zero => exact H.hasym
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨β * t, fun y hy => ?_⟩
    obtain ⟨τ, h1, h2, h3, h4⟩ := na_Ag_Ψ_ge ht y hy
    have e := na_Tz_succ H n
    exact ⟨τ, na_mem_of_eq e.1 h1, na_mem_of_eq e.2 h2, h3, h4⟩

private theorem na_MD_n {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    na_MD (Tz hP ((bTm β)^[n] c)) (Tz hP ((bTm β)^[n] c')) (na_s hP c c' n) (na_x hP c c' n)
      (na_x' hP c c' n) := by
  have hex : ∃ p : ℝ × ℝ × ℝ, na_MD (Tz hP ((bTm β)^[n] c)) (Tz hP ((bTm β)^[n] c'))
      p.1 p.2.1 p.2.2 := by
    obtain ⟨s, x, x', h⟩ := na_MD_exists (Tz_mem_Ω H.hns (na_isPer_iter hP H.hc n))
      (Tz_mem_Ω H.hns (na_isPer_iter hP H.hc' n)) (na_asy_iter H n)
      (na_not_Ag0 H.hns (na_isPer_iter hP H.hc n) (na_isPer_iter hP H.hc' n) (na_iter_ne H n))
    exact ⟨(s, x, x'), h⟩
  have := hex.choose_spec
  simp only [na_s, na_x, na_x', na_D, dite_eq_left hex]
  exact this

private theorem na_Ω_n {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    Tz hP ((bTm β)^[n] c) ∈ (bargeSubst hP).Ω ∧ Tz hP ((bTm β)^[n] c') ∈ (bargeSubst hP).Ω :=
  ⟨Tz_mem_Ω H.hns (na_isPer_iter hP H.hc n), Tz_mem_Ω H.hns (na_isPer_iter hP H.hc' n)⟩

private theorem na_s_pos {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) : 0 < na_s hP c c' n :=
  na_MD_pos (na_not_Ag0 H.hns (na_isPer_iter hP H.hc n) (na_isPer_iter hP H.hc' n)
    (na_iter_ne H n)) (na_MD_n H n)

private theorem na_MD_eq {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) {s x x' : ℝ}
    (h : na_MD (Tz hP ((bTm β)^[n] c)) (Tz hP ((bTm β)^[n] c')) s x x') :
    na_s hP c c' n = s ∧ na_x hP c c' n = x ∧ na_x' hP c c' n = x' :=
  na_MD_unique (na_Ω_n H n).1.1 (na_Ω_n H n).2.1 (na_MD_n H n) h

private theorem na_T0 {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) (h : ¬ na_coll hP c c' n) :
    na_s hP c c' (n + 1) = β * na_s hP c c' n ∧
      na_x hP c c' (n + 1) = bTm β (na_x hP c c' n) ∧
      na_x' hP c c' (n + 1) = bTm β (na_x' hP c c' n) := by
  have := na_tr0 (na_MD_n H n) h
  exact na_MD_eq H (n + 1) (na_MD_of_eq (na_Tz_succ H n).1 (na_Tz_succ H n).2 this)

private theorem na_T1 {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) (h : na_coll hP c c' n)
    (hlt : na_x' hP c c' n < na_x hP c c' n) :
    na_s hP c c' (n + 1) = β * (na_s hP c c' n - na_x' hP c c' n) ∧
      na_x hP c c' (n + 1) = 1 ∧
      ∃ x'' ∈ caps β, (⟨typeE hP x'', na_s hP c c' n - na_x' hP c c' n -
        (bargeSubst hP).len (typeE hP x'')⟩ : Tile (BT hP)) ∈ Tz hP ((bTm β)^[n] c') ∧
        na_x' hP c c' (n + 1) = bTm β x'' := by
  have hMD := na_MD_n H n
  have hΩ := na_Ω_n H n
  have hb := na_b0_run hΩ.2 hMD.2.2.2.2.1 hMD.2.2.2.2.2.2.2
  obtain ⟨ρ, hρ, hρr⟩ := na_predB hΩ.2.1 hb
  have hρeq : ρ = ⟨typeE hP (br hP ρ.type), na_s hP c c' n - na_x' hP c c' n -
      (bargeSubst hP).len (typeE hP (br hP ρ.type))⟩ := by
    rw [typeE_br]
    refine Tile.ext rfl ?_
    simp only [TSubst.right] at hρr; simp only; linarith
  rw [hρeq] at hρ
  have := na_tr1 H.hns hΩ.1 hΩ.2 hMD h hlt (br_mem_caps hP ρ.type) hρ
  have e := na_MD_eq H (n + 1) (na_MD_of_eq (na_Tz_succ H n).1 (na_Tz_succ H n).2 this)
  exact ⟨e.1, e.2.1, br hP ρ.type, br_mem_caps hP _, hρ, e.2.2⟩

private theorem na_swap {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    na_s hP c' c n = na_s hP c c' n ∧ na_x hP c' c n = na_x' hP c c' n ∧
      na_x' hP c' c n = na_x hP c c' n :=
  na_MD_eq (na_Ctx_swap H) n (na_MD_symm (na_MD_n H n))

private theorem na_T1' {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) (h : na_coll hP c c' n)
    (hlt : na_x hP c c' n < na_x' hP c c' n) :
    na_s hP c c' (n + 1) = β * (na_s hP c c' n - na_x hP c c' n) ∧
      na_x' hP c c' (n + 1) = 1 ∧
      ∃ x'' ∈ caps β, (⟨typeE hP x'', na_s hP c c' n - na_x hP c c' n -
        (bargeSubst hP).len (typeE hP x'')⟩ : Tile (BT hP)) ∈ Tz hP ((bTm β)^[n] c) ∧
        na_x hP c c' (n + 1) = bTm β x'' := by
  have H' := na_Ctx_swap H
  have sw := na_swap H n
  have sw1 := na_swap H (n + 1)
  have hcoll : na_coll hP c' c n := by
    unfold na_coll; rw [sw.2.1, sw.2.2]; exact h.symm
  have := na_T1 H' n hcoll (by rw [sw.2.1, sw.2.2]; exact hlt)
  rw [sw1.1, sw1.2.1, sw1.2.2, sw.1, sw.2.2] at this
  exact this

private theorem na_per {c c' : ℝ} (H : na_Ctx hP c c') {q : ℕ}
    (hq : ∀ d, IsPer β d → (bTm β)^[q] d = d) (n : ℕ) :
    na_s hP c c' (n + q) = na_s hP c c' n ∧ na_x hP c c' (n + q) = na_x hP c c' n ∧
      na_x' hP c c' (n + q) = na_x' hP c c' n := by
  have e1 : (bTm β)^[n + q] c = (bTm β)^[n] c := by
    rw [Function.iterate_add_apply, hq c H.hc]
  have e2 : (bTm β)^[n + q] c' = (bTm β)^[n] c' := by
    rw [Function.iterate_add_apply, hq c' H.hc']
  simp only [na_s, na_x, na_x', e1, e2, and_self]

private theorem na_per_bP {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    na_s hP c c' (n + bP hP) = na_s hP c c' n ∧ na_x hP c c' (n + bP hP) = na_x hP c c' n ∧
      na_x' hP c c' (n + bP hP) = na_x' hP c c' n :=
  na_per H (fun _ hd => bP_spec hP hd) n

/-! ### The dynamics of the merge point -/

omit [Fact (IsIntegral ℤ β)] in
private theorem na_bTm_le {y : ℝ} (hβ : 0 < β) (hy : 0 < y) : bTm β y ≤ β * y := by
  unfold bTm
  have h1 := Int.ceil_pos.mpr (mul_pos hβ hy)
  have h2 : (1 : ℝ) ≤ ⌈β * y⌉ := by exact_mod_cast h1
  linarith

omit [Fact (IsIntegral ℤ β)] in
private theorem na_coll_one {x x' : ℝ} (hcoll : bTm β x = bTm β x') (hlt : x' < x)
    (hβ : 0 < β) : 1 ≤ β * (x - x') := by
  unfold bTm at hcoll
  have hN : β * (x - x') = ((⌈β * x⌉ - ⌈β * x'⌉ : ℤ) : ℝ) := by push_cast; linarith
  have hpos : (0 : ℝ) < ((⌈β * x⌉ - ⌈β * x'⌉ : ℤ) : ℝ) := by
    rw [← hN]; exact mul_pos hβ (by linarith)
  have hpos' : 0 < ⌈β * x⌉ - ⌈β * x'⌉ := by exact_mod_cast hpos
  have h1 : (1 : ℝ) ≤ ((⌈β * x⌉ - ⌈β * x'⌉ : ℤ) : ℝ) := by exact_mod_cast hpos'
  linarith

omit [Fact (IsIntegral ℤ β)] in
private theorem na_grow {f : ℕ → ℝ} {P n₀ : ℕ} (hβ : 1 < β) (hP0 : 0 < P)
    (hstep : ∀ n, n₀ ≤ n → β * f n ≤ f (n + 1)) (hper : ∀ n, n₀ ≤ n → f (n + P) = f n) :
    ∀ n, n₀ ≤ n → f n ≤ 0 := by
  intro n hn
  by_contra h
  push Not at h
  have key : ∀ k, β ^ k * f n ≤ f (n + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc β ^ (k + 1) * f n = β * (β ^ k * f n) := by ring
        _ ≤ β * f (n + k) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ f (n + k + 1) := hstep (n + k) (by omega)
  have h1 := key P
  rw [hper n hn] at h1
  have h2 : 1 < β ^ P := one_lt_pow₀ hβ hP0.ne'
  nlinarith

private theorem na_x_pos {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    0 < na_x hP c c' n ∧ na_x hP c c' n ≤ 1 ∧ 0 < na_x' hP c c' n ∧ na_x' hP c c' n ≤ 1 :=
  ⟨(caps_mem (na_MD_n H n).2.2.2.1).1, (caps_mem (na_MD_n H n).2.2.2.1).2,
    (caps_mem (na_MD_n H n).2.2.2.2.1).1, (caps_mem (na_MD_n H n).2.2.2.2.1).2⟩

/-- `L_n = s_n - max(x_n, x'_n)` grows at least by `β`, hence is `≤ 0`. -/
private theorem na_L {c c' : ℝ} (H : na_Ctx hP c c') (n : ℕ) :
    na_s hP c c' n - max (na_x hP c c' n) (na_x' hP c c' n) ≤ 0 := by
  have hβ := beta_pos hP
  refine na_grow (f := fun n => na_s hP c c' n - max (na_x hP c c' n) (na_x' hP c c' n))
    (P := bP hP) (n₀ := 0) hP.2.1 (bP_pos hP) (fun n _ => ?_) (fun n _ => ?_) n (Nat.zero_le n)
  · have hp := na_x_pos H n
    have hp1 := na_x_pos H (n + 1)
    by_cases hc : na_coll hP c c' n
    · rcases lt_or_gt_of_ne (na_MD_n H n).2.2.2.2.2.1 with h | h
      · obtain ⟨e1, e2, -⟩ := na_T1' H n hc h
        have := na_coll_one hc.symm h hβ
        rw [e1, e2, max_eq_right hp1.2.1, max_eq_right h.le]
        nlinarith
      · obtain ⟨e1, e2, -⟩ := na_T1 H n hc h
        have := na_coll_one hc h hβ
        rw [e1, e2, max_eq_left hp1.2.2.2, max_eq_left h.le]
        nlinarith
    · obtain ⟨e1, e2, e3⟩ := na_T0 H n hc
      rw [e1, e2, e3]
      have a1 := na_bTm_le hβ hp.1
      have a2 := na_bTm_le hβ hp.2.2.1
      have a3 : bTm β (na_x hP c c' n) ≤ β * max (na_x hP c c' n) (na_x' hP c c' n) :=
        le_trans a1 (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.le)
      have a4 : bTm β (na_x' hP c c' n) ≤ β * max (na_x hP c c' n) (na_x' hP c c' n) :=
        le_trans a2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ.le)
      have := max_le a3 a4
      nlinarith
  · rw [(na_per_bP H n).1, (na_per_bP H n).2.1, (na_per_bP H n).2.2]

/-- Collapses occur after any time. -/
private theorem na_exists_coll {c c' : ℝ} (H : na_Ctx hP c c') (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ na_coll hP c c' n := by
  by_contra h
  push Not at h
  have := na_grow (f := na_s hP c c') (P := bP hP) (n₀ := n₀) hP.2.1 (bP_pos hP)
    (fun n hn => (na_T0 H n (h n hn)).1.symm.le) (fun n _ => (na_per_bP H n).1) n₀ le_rfl
  linarith [na_s_pos H n₀]

/-- Without collapses the merge data just evolves by `β` and `bTm`. -/
private theorem na_ev {c c' : ℝ} (H : na_Ctx hP c c') (u : ℕ) : ∀ j : ℕ,
    (∀ i < j, ¬ na_coll hP c c' (u + i)) →
    na_s hP c c' (u + j) = β ^ j * na_s hP c c' u ∧
      na_x hP c c' (u + j) = (bTm β)^[j] (na_x hP c c' u) ∧
      na_x' hP c c' (u + j) = (bTm β)^[j] (na_x' hP c c' u) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hno
    obtain ⟨i1, i2, i3⟩ := ih (fun i hi => hno i (by omega))
    obtain ⟨e1, e2, e3⟩ := na_T0 H (u + j) (hno j (by omega))
    rw [show u + (j + 1) = u + j + 1 by omega, e1, e2, e3, i1, i2, i3,
      Function.iterate_succ_apply' (f := bTm β), Function.iterate_succ_apply' (f := bTm β)]
    exact ⟨by ring, rfl, rfl⟩

/-- If `X` (first tiling) has the longer run at a collapse `t`, then also at the next collapse
`t'`: otherwise the run of `X` at `t'` starts at a `b0` coming from the `1`-run created at `t`,
which forces the periodic caps to have a period `< t' - t`. -/
private theorem na_next {c c' : ℝ} (H : na_Ctx hP c c') {t t' : ℕ} (ht : na_coll hP c c' t)
    (hlong : na_x' hP c c' t < na_x hP c c' t) (htt' : t < t') (hcoll' : na_coll hP c c' t')
    (hno : ∀ u, t < u → u < t' → ¬ na_coll hP c c' u) :
    na_x' hP c c' t' < na_x hP c c' t' := by
  have hβ := beta_pos hP
  by_contra hcon
  push Not at hcon
  have hlt' : na_x hP c c' t' < na_x' hP c c' t' :=
    lt_of_le_of_ne hcon (na_MD_n H t').2.2.2.2.2.1
  obtain ⟨k₀, rfl⟩ : ∃ k₀, t' = t + 1 + k₀ := ⟨t' - (t + 1), by omega⟩
  obtain ⟨-, hx1, -⟩ := na_T1 H t ht hlong
  have hs1 : na_s hP c c' (t + 1) ≤ 1 := by
    have hL := na_L H (t + 1)
    rw [hx1, max_eq_left (na_x_pos H (t + 1)).2.2.2] at hL
    linarith
  have hev := na_ev H (t + 1) k₀ (fun i hi => hno (t + 1 + i) (by omega) (by omega))
  obtain ⟨hs2, hx'1, x'', hx'', ht'', hx3⟩ := na_T1' H (t + 1 + k₀) hcoll' hlt'
  set M := na_s hP c c' (t + 1 + k₀) - na_x hP c c' (t + 1 + k₀) with hM
  have hMpos : 0 < M := by
    have := na_s_pos H (t + 1 + k₀ + 1)
    rw [hs2] at this
    exact pos_of_mul_pos_right this hβ.le
  have hMD := na_MD_n H (t + 1 + k₀)
  have hΩ := na_Ω_n H (t + 1 + k₀)
  have hb := na_b0_run hΩ.1 hMD.2.2.2.1 hMD.2.2.2.2.2.2.1
  have eT : ((bargeSubst hP).Ψ^[k₀]) (Tz hP ((bTm β)^[t + 1] c)) =
      Tz hP ((bTm β)^[t + 1 + k₀] c) := by
    refine (na_Ψ_iter_Tz H.hns (na_isPer_iter hP H.hc (t + 1)) k₀).trans (congrArg (Tz hP) ?_)
    rw [← Function.iterate_add_apply, show k₀ + (t + 1) = t + 1 + k₀ by omega]
  have hb' := na_mem_of_eq eT.symm hb
  have ht''' := na_mem_of_eq eT.symm ht''
  have hMD1 := na_MD_n H (t + 1)
  have hΩ1 := na_Ω_n H (t + 1)
  have hpow : 0 < β ^ k₀ := pow_pos hβ k₀
  have hn : (⟨b0 hP, M / β ^ k₀⟩ : Tile (BT hP)) ∉ Tz hP ((bTm β)^[t + 1] c) := by
    refine na_no_b0_run hΩ1.1 hMD1.2.2.2.1 hMD1.2.2.2.2.2.2.1 ?_ ?_
    · rw [hx1]; have := div_pos hMpos hpow; linarith
    · rw [div_lt_iff₀ hpow, mul_comm, ← hev.1]
      have := (na_x_pos H (t + 1 + k₀)).1
      rw [hM]; linarith
  obtain ⟨i, hi, hxi⟩ := na_chain H.hns k₀ hΩ1.1 hx'' hb' ht''' hn
  -- the next collapse after `t + 1 + k₀`
  obtain ⟨n₃, hn₃, hc₃⟩ := na_exists_coll H (t + 1 + k₀ + 1)
  have hex : ∃ k, na_coll hP c c' (t + 1 + k₀ + 1 + k) := by
    refine ⟨n₃ - (t + 1 + k₀ + 1), ?_⟩
    rw [show t + 1 + k₀ + 1 + (n₃ - (t + 1 + k₀ + 1)) = n₃ by omega]
    exact hc₃
  classical
  set k₁ := Nat.find hex
  have hk₁ : na_coll hP c c' (t + 1 + k₀ + 1 + k₁) := Nat.find_spec hex
  have hev2 := na_ev H (t + 1 + k₀ + 1) k₁ (fun i hi => Nat.find_min hex hi)
  unfold na_coll at hk₁
  rw [hev2.2.1, hev2.2.2, hx3, hx'1, hxi] at hk₁
  -- a periodic cap of period `i + 1`
  set w := (bTm β)^[k₁ + 1] 1 with hw
  have hwper : (bTm β)^[i + 1] w = w := by
    rw [hw, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
      Function.iterate_succ_apply' (f := bTm β) (n := k₁), Function.iterate_succ_apply' (f := bTm β),
      hk₁, ← Function.iterate_succ_apply' (f := bTm β)]
  have hwP : IsPer β w := ⟨iterate_one_mem_caps hP (k₁ + 1), i + 1, Nat.succ_pos i, hwper⟩
  have hq : ∀ d, IsPer β d → (bTm β)^[i + 1] d = d := by
    intro d hd
    obtain ⟨a, ha⟩ := isPer_cycle hwP hd
    rw [← ha, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hwper]
  have hper := na_per H hq t
  apply hno (t + (i + 1)) (by omega) (by omega)
  unfold na_coll
  rw [hper.2.1, hper.2.2]
  exact ht

/-- The case where the first tiling has the longer run at some collapse. -/
private theorem na_caseA {c c' : ℝ} (H : na_Ctx hP c c') (n₁ : ℕ) (h1 : na_coll hP c c' n₁)
    (h2 : na_x' hP c c' n₁ < na_x hP c c' n₁) : False := by
  have hβ := beta_pos hP
  classical
  -- the first tiling has the longer run at all later collapses
  have hall : ∀ t, n₁ ≤ t → na_coll hP c c' t → na_x' hP c c' t < na_x hP c c' t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro hle hct
      rcases hle.lt_or_eq with hlt | heq
      · let P : ℕ → Prop := fun u => n₁ ≤ u ∧ na_coll hP c c' u
        have hPt₀ : P (Nat.findGreatest P (t - 1)) :=
          Nat.findGreatest_spec (m := n₁) (by omega) ⟨le_rfl, h1⟩
        have ht₀le : Nat.findGreatest P (t - 1) ≤ t - 1 := Nat.findGreatest_le (t - 1)
        have hlong₀ := ih _ (by omega) hPt₀.1 hPt₀.2
        exact na_next H hPt₀.2 hlong₀ (by omega) hct (fun u hu1 hu2 hcu =>
          Nat.findGreatest_is_greatest (P := P) hu1 (by omega) ⟨by omega, hcu⟩)
      · subst heq; exact h2
  -- `ℓ_n = s_n - x_n ≤ 0`
  have hℓ : ∀ n, n₁ ≤ n → na_s hP c c' n - na_x hP c c' n ≤ 0 := by
    refine na_grow (f := fun n => na_s hP c c' n - na_x hP c c' n) (P := bP hP) hP.2.1
      (bP_pos hP) (fun n hn => ?_) (fun n _ => ?_)
    · have hp := na_x_pos H n
      by_cases hc : na_coll hP c c' n
      · have h := hall n hn hc
        obtain ⟨e1, e2, -⟩ := na_T1 H n hc h
        have := na_coll_one hc h hβ
        rw [e1, e2]
        nlinarith
      · obtain ⟨e1, e2, -⟩ := na_T0 H n hc
        rw [e1, e2]
        have := na_bTm_le hβ hp.1
        nlinarith
    · rw [(na_per_bP H n).1, (na_per_bP H n).2.1]
  -- no `b0` of the first tiling in `(0, s_n)`
  have hnob0 : ∀ n, n₁ ≤ n → ∀ p, 0 < p → p < na_s hP c c' n →
      (⟨b0 hP, p⟩ : Tile (BT hP)) ∉ Tz hP ((bTm β)^[n] c) := by
    intro n hn p hp1 hp2
    have hMD := na_MD_n H n
    exact na_no_b0_run (na_Ω_n H n).1 hMD.2.2.2.1 hMD.2.2.2.2.2.2.1
      (by linarith [hℓ n hn]) hp2
  -- the second tiling is a later tiling of the orbit of the first
  obtain ⟨r, hr⟩ := isPer_cycle H.hc H.hc'
  have hcn : ∀ n, (bTm β)^[n] c' = (bTm β)^[n + r] c := by
    intro n; rw [← hr, ← Function.iterate_add_apply]
  have hsr : ∀ n, n₁ ≤ n → na_s hP c c' (n + r) ≤ na_s hP c c' n := by
    intro n hn
    by_contra h
    push Not at h
    have hb := na_mem_of_eq (congrArg (Tz hP) (hcn n)) (na_MD_n H n).2.2.1
    exact hnob0 (n + r) (by omega) _ (na_s_pos H n) h hb
  have hstrict : na_s hP c c' (n₁ + r) < na_s hP c c' n₁ := by
    have hMD := na_MD_n H n₁
    have hb := na_b0_run (na_Ω_n H n₁).2 hMD.2.2.2.2.1 hMD.2.2.2.2.2.2.2
    have hb' := na_mem_of_eq (congrArg (Tz hP) (hcn n₁)) hb
    obtain ⟨e1, -, -⟩ := na_T1 H n₁ h1 h2
    have hMpos : 0 < na_s hP c c' n₁ - na_x' hP c c' n₁ := by
      have := na_s_pos H (n₁ + 1)
      rw [e1] at this
      exact pos_of_mul_pos_right this hβ.le
    have hx' := (na_x_pos H n₁).2.2.1
    by_contra hge
    push Not at hge
    exact hnob0 (n₁ + r) (by omega) _ hMpos (by linarith) hb'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact H.hne hr
  have hk : ∀ k : ℕ, na_s hP c c' (n₁ + (k + 1) * r) ≤ na_s hP c c' (n₁ + r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hsr (n₁ + (k + 1) * r) (by omega)
      rw [show n₁ + (k + 1) * r + r = n₁ + (k + 1 + 1) * r by ring] at this
      linarith
  have hq : ∀ d, IsPer β d → (bTm β)^[bP hP * r] d = d := fun d hd =>
    (Function.IsPeriodicPt.mul_const (bP_spec hP hd) r).eq
  have hper := (na_per H hq n₁).1
  have hbP := bP_pos hP
  have := hk (bP hP - 1)
  rw [show (bP hP - 1 + 1) * r = bP hP * r by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ bP hP)], hper] at this
  linarith

end NAHelpers

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β} (hns : NonSimple β)
include hns

/-- Barge, Proposition `not asymptotic` / Corollary: for distinct periodic caps the tilings
`T_i`, `T_j` are not asymptotic on `ℝ⁺`. -/
theorem not_asymptotic {c c' : ℝ} (hc : IsPer β c) (hc' : IsPer β c') (hne : c ≠ c') :
    ¬ ∃ t₀ : ℝ, ∀ τ : Tile (BT hP), t₀ ≤ τ.pos → (τ ∈ Tz hP c ↔ τ ∈ Tz hP c') := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨L, -, hL⟩ := TSubst.exists_len_le (S := bargeSubst hP)
  have hasym : na_Asy hP c c' := by
    refine ⟨t₀ + L, fun y hy => ?_⟩
    obtain ⟨τ, hτ, h1, h2⟩ := na_tileB (Tz_mem_Ω (hP := hP) hns hc).1 y
    have : t₀ ≤ τ.pos := by
      have := hL τ.type
      simp only [TSubst.right] at h2
      linarith
    exact ⟨τ, hτ, (ht₀ τ this).mp hτ, h1, h2⟩
  have H : na_Ctx hP c c' := ⟨hns, hc, hc', hne, hasym⟩
  obtain ⟨n₀, -, hcoll⟩ := na_exists_coll H 0
  rcases lt_or_gt_of_ne (na_MD_n H n₀).2.2.2.2.2.1 with h | h
  · have sw := na_swap H n₀
    refine na_caseA (na_Ctx_swap H) n₀ ?_ ?_
    · unfold na_coll
      rw [sw.2.1, sw.2.2]
      exact hcoll.symm
    · rw [sw.2.1, sw.2.2]
      exact h
  · exact na_caseA H n₀ hcoll h

end

end GelfondSarnak.Barge
