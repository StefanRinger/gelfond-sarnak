import GelfondSarnak.Barge.BargeLemmas

/-!
# Barge, Lemma `eventually`, terminal letters (Barge, ETDS 2018, §4)

Non-simple Parry and rank one fails: the terminal piece of the last prototile `typeE 1` is
`R̄`-related to that of another prototile (first agreement of `Ψⁿ T_i` and `Ψⁿ T_i⁰`), and
consequently a power of the terminal letter map fixes every terminal piece up to `R̄`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot TSubst Filter Topology

noncomputable section

/-! ### Generic lemmas -/

section LPGeneric

variable {S : TSubst}

/-- A tiling containing a tile starting at `0` has no tile straddling `0`. -/
private theorem lp_pos_nonneg {X : Set (Tile S.A)} (hX : S.IsTiling X) {a : S.A}
    (ha : (⟨a, 0⟩ : Tile S.A) ∈ X) {τ : Tile S.A} (hτ : τ ∈ X) (hr : 0 < S.right τ) :
    0 ≤ τ.pos := by
  by_contra hc
  replace hc := not_le.mp hc
  have := rl_eq_of_overlap hX hτ ha (by show τ.pos < 0 + S.len a; linarith [S.len_pos a]) hr
  rw [this] at hc
  exact lt_irrefl _ hc

private theorem lp_eq_of_pos_eq {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h : τ.pos = σ.pos) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact rl_eq_of_overlap hX hτ hσ (by linarith) (by linarith)

private theorem lp_eq_of_right_eq {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h : S.right τ = S.right σ) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact rl_eq_of_overlap hX hτ hσ (by linarith) (by linarith)

/-- `t` is the position of the first common tile of `X` and `Y` at a nonnegative position. -/
private def lp_IsFirst (X Y : Set (Tile S.A)) (t : ℝ) : Prop :=
  (∃ τ, τ ∈ X ∧ τ ∈ Y ∧ τ.pos = t) ∧ 0 ≤ t ∧
    ∀ τ, τ ∈ X → τ ∈ Y → 0 ≤ τ.pos → t ≤ τ.pos

private theorem lp_exists_isFirst {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω)
    (h : ∃ τ, τ ∈ X ∧ τ ∈ Y ∧ 0 ≤ τ.pos) : ∃ t, lp_IsFirst X Y t := by
  obtain ⟨τ0, h0X, h0Y, h00⟩ := h
  obtain ⟨a, v, n, hw⟩ := hX.2 (τ0.pos + 1)
  have hF : {τ | τ ∈ X ∧ τ ∈ Y ∧ 0 ≤ τ.pos ∧ τ.pos ≤ τ0.pos}.Finite := by
    apply (S.finite_iterate_single n ⟨a, v⟩).subset
    rintro τ ⟨hτX, -, h0, h1⟩
    apply hw
    have := S.len_pos τ.type
    refine ⟨hτX, by linarith, ?_⟩
    show -(τ0.pos + 1) < τ.pos + S.len τ.type
    linarith
  obtain ⟨τ1, ⟨h1X, h1Y, h10, -⟩, hmin⟩ :=
    Set.exists_min_image _ Tile.pos hF ⟨τ0, h0X, h0Y, h00, le_rfl⟩
  refine ⟨τ1.pos, ⟨τ1, h1X, h1Y, rfl⟩, h10, fun τ hτX hτY hτ0 => ?_⟩
  rcases le_or_gt τ.pos τ0.pos with hle | hlt
  · exact hmin τ ⟨hτX, hτY, hτ0, hle⟩
  · linarith [hmin τ0 ⟨h0X, h0Y, h00, le_rfl⟩]

private theorem lp_isFirst_unique {X Y : Set (Tile S.A)} {t t' : ℝ} (h : lp_IsFirst X Y t)
    (h' : lp_IsFirst X Y t') : t = t' := by
  obtain ⟨⟨τ, hX, hY, rfl⟩, h0, hmin⟩ := h
  obtain ⟨⟨τ', hX', hY', rfl⟩, h0', hmin'⟩ := h'
  exact le_antisymm (hmin τ' hX' hY' h0') (hmin' τ hX hY h0)

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Two stably equivalent tilings with tiles of types `a`, `b` ending at the same point relate the
terminal pieces of `a` and `b`. -/
private theorem lp_of_ends (hS : S.IsPisotOver β) {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω)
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

omit [Fact (IsIntegral ℤ β)] in
/-- Stably equivalent `Ψᴷ`-fixed tilings, one with a tile starting at `0`, have a common tile at
a nonnegative position. -/
private theorem lp_common_tile {X Y : Set (Tile S.A)} (hX : S.IsTiling X) {K : ℕ} (hK : 0 < K)
    (hfX : (S.Ψ^[K]) X = X) (hfY : (S.Ψ^[K]) Y = Y) (h : S.SEq β X Y) {a : S.A}
    (ha : (⟨a, 0⟩ : Tile S.A) ∈ X) : ∃ τ, τ ∈ X ∧ τ ∈ Y ∧ 0 ≤ τ.pos := by
  obtain ⟨s, -, hs, hc⟩ := h.2 1 (Set.mem_univ _) (1 / 2) (by norm_num)
  have hs0 : 0 < s := by have := (abs_lt.mp hs).1; linarith
  obtain ⟨n, hn⟩ := hc
  have hN : S.CoinAt (K * n) (S.shift s X) (S.shift s Y) :=
    coinAt_mono (Nat.le_mul_of_pos_left n hK) hn
  have hfix : ∀ Z : Set (Tile S.A), (S.Ψ^[K]) Z = Z → (S.Ψ^[K * n]) Z = Z := fun Z hZ => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hZ n
  unfold CoinAt at hN
  rw [Ψ_iterate_shift, Ψ_iterate_shift, hfix X hfX, hfix Y hfY, B0_shift, B0_shift] at hN
  have hv0 : 0 < S.infl ^ (K * n) * s := mul_pos (pow_pos S.infl_pos _) hs0
  obtain ⟨τ, ⟨hτ, h1, h2⟩, -⟩ := hX (S.infl ^ (K * n) * s)
  have hmem : (⟨τ.type, τ.pos - S.infl ^ (K * n) * s⟩ : Tile S.A) ∈
      S.shift (S.infl ^ (K * n) * s)
        {τ | τ ∈ X ∧ τ.pos ≤ S.infl ^ (K * n) * s ∧
          S.infl ^ (K * n) * s ≤ S.right τ} := by
    rw [mem_shift]
    simp only [sub_add_cancel]
    exact ⟨hτ, h1, h2.le⟩
  rw [hN, mem_shift] at hmem
  simp only [sub_add_cancel] at hmem
  exact ⟨τ, hτ, hmem.1, lp_pos_nonneg hX ha hτ (by linarith)⟩

end LPGeneric

/-! ### Barge's case analysis -/

section LPBarge

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β}

/-- One tiling in Barge's case analysis: the tile `σ` of `X` containing `t / β` either starts
there (then it is of type `b0` and the tile of `Ψ X` ending at `t` is not of type `typeE 1`), or
contains `t / β` in its interior (then the tile of `Ψ X` ending at `t` is of type `typeE 1`). -/
private theorem lp_side (hns : NonSimple β) {X : Set (Tile (BT hP))}
    (hX : X ∈ (bargeSubst hP).Ω) {t : ℝ} {ρ π σ : Tile (BT hP)}
    (hρ : ρ ∈ (bargeSubst hP).Ψ X) (hρt : ρ.pos = t) (hρ0 : ρ.type = b0 hP)
    (hπ : π ∈ (bargeSubst hP).Ψ X) (hπt : (bargeSubst hP).right π = t) (hσ : σ ∈ X)
    (hσ1 : σ.pos ≤ t / (bargeSubst hP).infl)
    (hσ2 : t / (bargeSubst hP).infl < (bargeSubst hP).right σ) :
    (σ.pos = t / (bargeSubst hP).infl ∧ σ.type = b0 hP ∧ π.type ≠ typeE hP 1) ∨
      π.type = typeE hP 1 := by
  have hi := (bargeSubst hP).infl_pos
  have hXΨ := (bargeSubst hP).isTiling_Ψ hX.1
  have htw : (bargeSubst hP).infl * (t / (bargeSubst hP).infl) = t := by
    field_simp
  rcases hσ1.lt_or_eq with hlt | heq
  · -- `t / β` is interior to `σ`
    right
    have hlπ := (bargeSubst hP).len_pos π.type
    have eπ : (bargeSubst hP).right π = π.pos + (bargeSubst hP).len π.type := rfl
    obtain ⟨τ, hτ, hπτ⟩ := hπ
    have hb := (bargeSubst hP).subTile_bounds hπτ
    have k1 : τ.pos < t / (bargeSubst hP).infl := by
      apply lt_of_mul_lt_mul_left _ hi.le
      rw [htw]
      linarith [hb.1]
    have k2 : t / (bargeSubst hP).infl ≤ (bargeSubst hP).right τ := by
      apply le_of_mul_le_mul_left _ hi
      rw [htw]
      linarith [hb.2]
    have e1 : τ = σ := rl_eq_of_overlap hX.1 hτ hσ (by linarith) (by linarith)
    obtain ⟨τ', hτ', hρτ'⟩ := hρ
    have hb' := (bargeSubst hP).subTile_bounds hρτ'
    have hlρ := (bargeSubst hP).len_pos ρ.type
    have eρ : (bargeSubst hP).right ρ = ρ.pos + (bargeSubst hP).len ρ.type := rfl
    have k3 : τ'.pos ≤ t / (bargeSubst hP).infl := by
      apply le_of_mul_le_mul_left _ hi
      rw [htw]
      linarith [hb'.1]
    have k4 : t / (bargeSubst hP).infl < (bargeSubst hP).right τ' := by
      apply lt_of_mul_lt_mul_left _ hi.le
      rw [htw]
      linarith [hb'.2]
    have e2 : τ' = σ := rl_eq_of_overlap hX.1 hτ' hσ (by linarith) (by linarith)
    subst e1 e2
    exact pred_of_b0_sub hP hπτ hρτ' (hπt.trans hρt.symm) hρ0
  · -- `σ` starts at `t / β`
    left
    have hσt : (bargeSubst hP).infl * σ.pos = t := by rw [heq, htw]
    refine ⟨heq, ?_, ?_⟩
    · have hf : (⟨firstL (S := bargeSubst hP) σ.type, (bargeSubst hP).infl * σ.pos⟩ :
          Tile (BT hP)) ∈ (bargeSubst hP).Ψ X :=
        ⟨σ, hσ, first_subTile (S := bargeSubst hP) σ⟩
      have e := lp_eq_of_pos_eq hXΨ hf hρ (by show _ = ρ.pos; rw [hσt, hρt])
      have h2 : firstL (S := bargeSubst hP) σ.type = b0 hP := by
        rw [← hρ0]
        exact congrArg Tile.type e
      exact (firstL_eq_b0_iff hP hns _).mp h2
    · obtain ⟨κ, hκ, hκr⟩ := rl_exists_left_adj hX.1 hσ
      have hl : (⟨lastL (S := bargeSubst hP) κ.type,
          (bargeSubst hP).infl * (bargeSubst hP).right κ -
            (bargeSubst hP).len (lastL (S := bargeSubst hP) κ.type)⟩ : Tile (BT hP)) ∈
          (bargeSubst hP).Ψ X := ⟨κ, hκ, last_subTile (S := bargeSubst hP) κ⟩
      have e := lp_eq_of_right_eq hXΨ hl hπ (by
        show (bargeSubst hP).infl * (bargeSubst hP).right κ -
          (bargeSubst hP).len (lastL (S := bargeSubst hP) κ.type) +
          (bargeSubst hP).len (lastL (S := bargeSubst hP) κ.type) = (bargeSubst hP).right π
        rw [hκr, hσt, hπt]
        ring)
      rw [← e]
      exact lastL_ne_top hP hns _

/-- Barge's argument at the level `n` where the first agreement drops: `X`, `Y` play the roles of
`Ψⁿ T_i`, `Ψⁿ T_i⁰`, and `t` is the position of the first agreement of `Ψ X` and `Ψ Y`. -/
private theorem lp_step (hns : NonSimple β) (hS : (bargeSubst hP).IsPisotOver β)
    {X Y : Set (Tile (BT hP))} (hX : X ∈ (bargeSubst hP).Ω) (hY : Y ∈ (bargeSubst hP).Ω)
    (hXY : (bargeSubst hP).SEq β ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ Y))
    {a b : BT hP} (ha : (⟨a, 0⟩ : Tile (BT hP)) ∈ X) (hb : (⟨b, 0⟩ : Tile (BT hP)) ∈ Y)
    {t : ℝ} (ht : 0 < t) (h1 : lp_IsFirst ((bargeSubst hP).Ψ X) ((bargeSubst hP).Ψ Y) t)
    (h0 : ∀ τ, τ ∈ X → τ ∈ Y → 0 ≤ τ.pos → t / (bargeSubst hP).infl < τ.pos) :
    ∃ k : BT hP, k ≠ typeE hP 1 ∧ (bargeSubst hP).LP β k (typeE hP 1) := by
  have hX1 := (bargeSubst hP).Ψ_mem_Ω hX
  have hY1 := (bargeSubst hP).Ψ_mem_Ω hY
  have hi := (bargeSubst hP).infl_pos
  obtain ⟨⟨ρ, hρX, hρY, hρt⟩, -, hmin⟩ := h1
  obtain ⟨π, hπ, hπr⟩ := rl_exists_left_adj hX1.1 hρX
  obtain ⟨π', hπ', hπr'⟩ := rl_exists_left_adj hY1.1 hρY
  have ha1 : (⟨firstL (S := bargeSubst hP) a, 0⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ X :=
    ⟨_, ha, rl_first_subTile (S := bargeSubst hP) a⟩
  have hb1 : (⟨firstL (S := bargeSubst hP) b, 0⟩ : Tile (BT hP)) ∈ (bargeSubst hP).Ψ Y :=
    ⟨_, hb, rl_first_subTile (S := bargeSubst hP) b⟩
  have hπ0 : 0 ≤ π.pos := lp_pos_nonneg hX1.1 ha1 hπ (by rw [hπr, hρt]; exact ht)
  have hlen := (bargeSubst hP).len_pos π.type
  have hlen' := (bargeSubst hP).len_pos π'.type
  have eπ : (bargeSubst hP).right π = π.pos + (bargeSubst hP).len π.type := rfl
  have eπ' : (bargeSubst hP).right π' = π'.pos + (bargeSubst hP).len π'.type := rfl
  have hne : π.type ≠ π'.type := by
    intro he
    have hpp : π.pos = π'.pos := by
      have : (bargeSubst hP).len π.type = (bargeSubst hP).len π'.type := by rw [he]
      linarith
    have e : π = π' := Tile.ext he hpp
    subst e
    have := hmin π hπ hπ' hπ0
    linarith
  have hρ0 : ρ.type = b0 hP :=
    property3 hP (legal2_of_adjacent hX1 hπ hρX hπr) (legal2_of_adjacent hY1 hπ' hρY hπr') hne
  obtain ⟨σ, ⟨hσ, hσ1, hσ2⟩, -⟩ := hX.1 (t / (bargeSubst hP).infl)
  obtain ⟨σ', ⟨hσ', hσ1', hσ2'⟩, -⟩ := hY.1 (t / (bargeSubst hP).infl)
  have A := lp_side hns hX hρX hρt hρ0 hπ (hπr.trans hρt) hσ hσ1 hσ2
  have B := lp_side hns hY hρY hρt hρ0 hπ' (hπr'.trans hρt) hσ' hσ1' hσ2'
  have mπ : (⟨π.type, t - (bargeSubst hP).len π.type⟩ : Tile (BT hP)) ∈
      (bargeSubst hP).Ψ X := by
    have e : (⟨π.type, t - (bargeSubst hP).len π.type⟩ : Tile (BT hP)) = π :=
      Tile.ext rfl (by show t - _ = π.pos; linarith)
    rw [e]
    exact hπ
  have mπ' : (⟨π'.type, t - (bargeSubst hP).len π'.type⟩ : Tile (BT hP)) ∈
      (bargeSubst hP).Ψ Y := by
    have e : (⟨π'.type, t - (bargeSubst hP).len π'.type⟩ : Tile (BT hP)) = π' :=
      Tile.ext rfl (by show t - _ = π'.pos; linarith)
    rw [e]
    exact hπ'
  rcases A with ⟨e1, e2, e3⟩ | e1 <;> rcases B with ⟨f1, f2, f3⟩ | f1
  · -- both start at `t / β`: a common tile before the first agreement
    exfalso
    have e : σ = σ' := Tile.ext (e2.trans f2.symm) (e1.trans f1.symm)
    subst e
    have := h0 σ hσ hσ' (by rw [e1]; positivity)
    linarith
  · refine ⟨π.type, e3, ?_⟩
    rw [← f1]
    exact lp_of_ends hS hX1 hY1 hXY mπ mπ'
  · refine ⟨π'.type, f3, ?_⟩
    rw [← e1]
    exact lp_symm (lp_of_ends hS hX1 hY1 hXY mπ mπ')
  · exact absurd (e1.trans f1.symm) hne

end LPBarge

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {hP : IsPisot β} (hns : NonSimple β)
include hns
variable (hr : ¬ (bargeSubst hP).Rank1 β)
include hr

/-- Barge, Lemma `eventually`, first part: the terminal piece of the last prototile is related to
that of another prototile. -/
theorem lp_top_exists : ∃ k : BT hP, k ≠ typeE hP 1 ∧ (bargeSubst hP).LP β k (typeE hP 1) := by
  have hS : (bargeSubst hP).IsPisotOver β := isPisotOver_barge hP (nonint_of_nonSimple hns)
  have hi := (bargeSubst hP).infl_pos
  obtain ⟨c, hc⟩ := exists_isPer' hP
  obtain ⟨X, hXd⟩ : ∃ X : ℕ → Set (Tile (BT hP)),
      ∀ n, X n = ((bargeSubst hP).Ψ^[n]) (Tz hP c) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → Set (Tile (BT hP)),
      ∀ n, Y n = ((bargeSubst hP).Ψ^[n]) (T0z hP c) :=
    ⟨_, fun _ => rfl⟩
  have hXΩ : ∀ n, X n ∈ (bargeSubst hP).Ω := fun n => by
    rw [hXd]; exact (bargeSubst hP).Ψ_iterate_mem_Ω (Tz_mem_Ω hns hc) n
  have hYΩ : ∀ n, Y n ∈ (bargeSubst hP).Ω := fun n => by
    rw [hYd]; exact (bargeSubst hP).Ψ_iterate_mem_Ω (T0z_mem_Ω hns hc) n
  have hsX : ∀ n, X (n + 1) = (bargeSubst hP).Ψ (X n) := fun n => by
    rw [hXd, hXd]; exact Function.iterate_succ_apply' _ _ _
  have hsY : ∀ n, Y (n + 1) = (bargeSubst hP).Ψ (Y n) := fun n => by
    rw [hYd, hYd]; exact Function.iterate_succ_apply' _ _ _
  have hSEq : ∀ n, (bargeSubst hP).SEq β (X n) (Y n) := by
    intro n
    induction n with
    | zero => rw [hXd, hYd]; exact sEq_Tz hns hr hc
    | succ n ih => rw [hsX, hsY]; exact sEq_Ψ hS ih
  have hpX : ∀ n, X (n + bP hP) = X n := fun n => by
    rw [hXd, hXd]
    exact (Function.iterate_add_apply _ _ _ _).trans
      (congrArg ((bargeSubst hP).Ψ^[n]) (Tz_fixed hns hc))
  have hpY : ∀ n, Y (n + bP hP) = Y n := fun n => by
    rw [hYd, hYd]
    exact (Function.iterate_add_apply _ _ _ _).trans
      (congrArg ((bargeSubst hP).Ψ^[n]) (T0z_fixed hns hc))
  -- the tiles at `0`
  have hne0 : typeS hP c ≠ b0 hP := by
    intro h
    have h1 := congrArg (bl hP) h
    rw [bl_typeS hP (Or.inr ⟨hc.1, isPer_lt_one' hP hns hc⟩), bl_b0] at h1
    exact absurd h1 (caps_mem hc.1).1.ne'
  have hneN : ∀ n, (firstL (S := bargeSubst hP))^[n] (typeS hP c) ≠ b0 hP := by
    intro n
    induction n with
    | zero => exact hne0
    | succ n ih =>
      exact fun h => ih ((firstL_eq_b0_iff hP hns _).mp
        ((Function.iterate_succ_apply' _ n _).symm.trans h))
  have hstX : ∀ n,
      (⟨(firstL (S := bargeSubst hP))^[n] (typeS hP c), 0⟩ : Tile (BT hP)) ∈ X n := by
    intro n
    have := first_mem_iterate (S := bargeSubst hP) n ⟨typeS hP c, 0⟩
    simp only [mul_zero] at this
    rw [hXd]
    exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr (typeS_mem_Tz hns hc)) this
  have hstY : ∀ n, (⟨b0 hP, 0⟩ : Tile (BT hP)) ∈ Y n := by
    intro n
    have := first_mem_iterate (S := bargeSubst hP) n ⟨b0 hP, 0⟩
    simp only [mul_zero] at this
    rw [firstL_iterate_b0] at this
    rw [hYd]
    exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr (b0_mem_T0z hns hc)) this
  -- common tiles at nonnegative positions
  have hcom : ∀ n, ∃ τ, τ ∈ X n ∧ τ ∈ Y n ∧ 0 ≤ τ.pos := by
    intro n
    induction n with
    | zero =>
      have hfX : ((bargeSubst hP).Ψ^[bP hP]) (X 0) = X 0 := by
        rw [hXd]; exact Tz_fixed hns hc
      have hfY : ((bargeSubst hP).Ψ^[bP hP]) (Y 0) = Y 0 := by
        rw [hYd]; exact T0z_fixed hns hc
      exact lp_common_tile (hXΩ 0).1 (bP_pos hP) hfX hfY (hSEq 0) (hstX 0)
    | succ n ih =>
      obtain ⟨τ, h1, h2, h3⟩ := ih
      refine ⟨⟨firstL (S := bargeSubst hP) τ.type, (bargeSubst hP).infl * τ.pos⟩,
        ?_, ?_, ?_⟩
      · rw [hsX]; exact ⟨τ, h1, first_subTile (S := bargeSubst hP) τ⟩
      · rw [hsY]; exact ⟨τ, h2, first_subTile (S := bargeSubst hP) τ⟩
      · exact mul_nonneg hi.le h3
  choose u hu using fun n => lp_exists_isFirst (hXΩ n) (hcom n)
  have hupos : ∀ n, 0 < u n := by
    intro n
    obtain ⟨⟨τ, h1, h2, h3⟩, h0, -⟩ := hu n
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 := lp_eq_of_pos_eq (hXΩ n).1 h1 (hstX n) (by rw [h3, ← h])
      have e2 := lp_eq_of_pos_eq (hYΩ n).1 h2 (hstY n) (by rw [h3, ← h])
      exact hneN n (congrArg Tile.type (e1.symm.trans e2))
  have hule : ∀ n, u (n + 1) ≤ (bargeSubst hP).infl * u n := by
    intro n
    obtain ⟨⟨τ, h1, h2, h3⟩, h0, -⟩ := hu n
    obtain ⟨-, -, hmin⟩ := hu (n + 1)
    have := hmin ⟨firstL (S := bargeSubst hP) τ.type, (bargeSubst hP).infl * τ.pos⟩
      (by rw [hsX]; exact ⟨τ, h1, first_subTile (S := bargeSubst hP) τ⟩)
      (by rw [hsY]; exact ⟨τ, h2, first_subTile (S := bargeSubst hP) τ⟩)
      (mul_nonneg hi.le (h3 ▸ h0))
    rw [h3] at this
    exact this
  have huper : ∀ n, u (n + bP hP) = u n := by
    intro n
    have := hu (n + bP hP)
    rw [hpX, hpY] at this
    exact lp_isFirst_unique this (hu n)
  -- the first agreement drops at some level
  have hex : ∃ n, u (n + 1) < (bargeSubst hP).infl * u n := by
    by_contra hcon
    have hcon' : ∀ n, (bargeSubst hP).infl * u n ≤ u (n + 1) := fun n =>
      not_lt.mp fun h => hcon ⟨n, h⟩
    have key : ∀ k, (bargeSubst hP).infl ^ k * u 0 ≤ u k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (bargeSubst hP).infl ^ (k + 1) * u 0
            = (bargeSubst hP).infl * ((bargeSubst hP).infl ^ k * u 0) := by ring
          _ ≤ (bargeSubst hP).infl * u k := mul_le_mul_of_nonneg_left ih hi.le
          _ ≤ u (k + 1) := hcon' k
    have h1 := key (bP hP)
    have h2 := huper 0
    rw [zero_add] at h2
    rw [h2] at h1
    have hq : 1 < (bargeSubst hP).infl ^ bP hP :=
      one_lt_pow₀ (bargeSubst hP).one_lt_infl (bP_pos hP).ne'
    nlinarith [hupos 0]
  obtain ⟨n, hn⟩ := hex
  have hXY1 : (bargeSubst hP).SEq β ((bargeSubst hP).Ψ (X n)) ((bargeSubst hP).Ψ (Y n)) := by
    rw [← hsX, ← hsY]; exact hSEq (n + 1)
  have h1 : lp_IsFirst ((bargeSubst hP).Ψ (X n)) ((bargeSubst hP).Ψ (Y n)) (u (n + 1)) := by
    rw [← hsX, ← hsY]; exact hu (n + 1)
  refine lp_step hns hS (hXΩ n) (hYΩ n) hXY1 (hstX n) (hstY n) (hupos (n + 1)) h1 ?_
  intro τ h1 h2 h3
  obtain ⟨-, -, hmin⟩ := hu n
  have := hmin τ h1 h2 h3
  rw [div_lt_iff₀ hi, mul_comm]
  exact lt_of_lt_of_le hn (mul_le_mul_of_nonneg_left this hi.le)

/-- Barge, Lemma `eventually`, terminal letters. -/
theorem lp_eventually : ∃ n : ℕ, 0 < n ∧ ∀ a : BT hP,
    (bargeSubst hP).LP β ((lastL (S := bargeSubst hP))^[n] a) a := by
  have hS : (bargeSubst hP).IsPisotOver β := isPisotOver_barge hP (nonint_of_nonSimple hns)
  obtain ⟨k, hk, hLP⟩ := lp_top_exists hns hr
  obtain ⟨n, rfl⟩ := exists_lastL_iterate_top hP k
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => hk (by subst h0; rfl), fun a => ?_⟩
  obtain ⟨r, rfl⟩ := exists_lastL_iterate_top hP a
  have key : ∀ j : ℕ, ∀ x y : BT hP, (bargeSubst hP).LP β x y →
      (bargeSubst hP).LP β ((lastL (S := bargeSubst hP))^[j] x)
        ((lastL (S := bargeSubst hP))^[j] y) := by
    intro j
    induction j with
    | zero => intro x y h; exact h
    | succ j ih => intro x y h; exact ih _ _ (lp_lastL hS h)
  have := key r _ _ hLP
  have e := Function.Commute.iterate_iterate_self (lastL (S := bargeSubst hP)) r n (typeE hP 1)
  rw [e] at this
  exact this

end

end GelfondSarnak.Barge
