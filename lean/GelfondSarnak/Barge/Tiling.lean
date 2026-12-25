import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-dimensional self-similar tile substitutions

A `TSubst` is a substitution `sub : A → List A` on finitely many prototile types with positive
lengths `len` and inflation `infl > 1`, self-similar: `infl · len a = ∑_{b ∈ sub a} len b`.
A tile is a type with a left endpoint `pos`; it occupies the half-open interval
`[pos, pos + len type)`. The tile substitution `Ψ` inflates a tile by `infl` and subdivides it
following `sub`. Tilings are sets of tiles covering every point exactly once; the tiling space
`Ω` consists of the tilings all of whose bounded patches lie in a supertile `Ψ^n {τ}` (allowed
patches). `shift t X = X − t` is translation.

This replaces the tiling-space background of Barge (2018), Section 2, and of Barge,
arXiv:1403.7826, Section 2, with explicit sets of tiles.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

noncomputable section

/-- A one-dimensional self-similar tile substitution. -/
structure TSubst where
  /-- prototile types -/
  A : Type
  [fA : Fintype A]
  [dA : DecidableEq A]
  [nA : Nonempty A]
  /-- prototile lengths -/
  len : A → ℝ
  len_pos : ∀ a, 0 < len a
  /-- The substitution on types -/
  sub : A → List A
  sub_ne_nil : ∀ a, sub a ≠ []
  /-- The inflation factor -/
  infl : ℝ
  one_lt_infl : 1 < infl
  len_sub : ∀ a, infl * len a = ((sub a).map len).sum

attribute [instance] TSubst.fA TSubst.dA TSubst.nA

/-- A tile: a type and a left endpoint. -/
@[ext] structure Tile (A : Type) where
  type : A
  pos : ℝ

namespace TSubst

variable (S : TSubst)

/-- The right endpoint of a tile. -/
def right (τ : Tile S.A) : ℝ := τ.pos + S.len τ.type

/-- The offset of the `k`-th tile of `sub a` from the start of the supertile. -/
def off (a : S.A) (k : ℕ) : ℝ := (((S.sub a).take k).map S.len).sum

/-- The tiles of the substituted tile `Ψ τ`, in order. -/
def subTiles (τ : Tile S.A) : List (Tile S.A) :=
  (S.sub τ.type).mapIdx fun k b => ⟨b, S.infl * τ.pos + S.off τ.type k⟩

/-- The tile substitution on sets of tiles. -/
def Ψ (X : Set (Tile S.A)) : Set (Tile S.A) := {σ | ∃ τ ∈ X, σ ∈ S.subTiles τ}

/-- Translation: `shift t X = X − t`. -/
def shift (t : ℝ) (X : Set (Tile S.A)) : Set (Tile S.A) := {σ | (⟨σ.type, σ.pos + t⟩ : Tile S.A) ∈ X}

/-- A tiling of `ℝ` by the half-open tiles `[pos, right)`. -/
def IsTiling (X : Set (Tile S.A)) : Prop :=
  ∀ x : ℝ, ∃! τ, τ ∈ X ∧ τ.pos ≤ x ∧ x < S.right τ

/-- The tiles of `X` meeting the open window `(-R, R)`. -/
def window (R : ℝ) (X : Set (Tile S.A)) : Set (Tile S.A) :=
  {τ | τ ∈ X ∧ τ.pos < R ∧ -R < S.right τ}

/-- All bounded patches of `X` lie in supertiles. -/
def Allowed (X : Set (Tile S.A)) : Prop :=
  ∀ R : ℝ, ∃ (a : S.A) (v : ℝ) (n : ℕ), S.window R X ⊆ (S.Ψ^[n]) {⟨a, v⟩}

/-- The tiling space. -/
def Ω : Set (Set (Tile S.A)) := {X | S.IsTiling X ∧ S.Allowed X}

/-- The substitution on words. -/
def subW (w : List S.A) : List S.A := w.flatMap S.sub

/-- Primitivity: some power of the substitution maps every type to a word containing every
type. -/
def Primitive : Prop := ∃ p : ℕ, 0 < p ∧ ∀ a b : S.A, b ∈ (S.subW^[p]) [a]

/-! ### Basic properties -/

theorem off_zero (a : S.A) : S.off a 0 = 0 := by
  simp [off]

theorem off_succ (a : S.A) (k : ℕ) (hk : k < (S.sub a).length) :
    S.off a (k + 1) = S.off a k + S.len ((S.sub a).get ⟨k, hk⟩) := by
  simp only [off, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero, List.get_eq_getElem]

theorem off_length (a : S.A) : S.off a (S.sub a).length = S.infl * S.len a := by
  simp [off, S.len_sub]

theorem infl_pos : 0 < S.infl := by
  linarith [S.one_lt_infl]

theorem off_le_off_succ (a : S.A) (k : ℕ) : S.off a k ≤ S.off a (k + 1) := by
  simp only [off, List.take_add_one, List.map_append, List.sum_append]
  have : 0 ≤ ((S.sub a)[k]?.toList.map S.len).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
    exact (S.len_pos b).le
  linarith

theorem off_mono (a : S.A) {k j : ℕ} (h : k ≤ j) : S.off a k ≤ S.off a j :=
  monotone_nat_of_le_succ (S.off_le_off_succ a) h

theorem off_nonneg (a : S.A) (k : ℕ) : 0 ≤ S.off a k := by
  have := S.off_mono a (Nat.zero_le k)
  rwa [off_zero] at this

theorem mem_subTiles {τ σ : Tile S.A} :
    σ ∈ S.subTiles τ ↔ ∃ (k : ℕ) (hk : k < (S.sub τ.type).length),
      σ = ⟨(S.sub τ.type)[k], S.infl * τ.pos + S.off τ.type k⟩ := by
  unfold subTiles
  rw [List.mem_mapIdx]
  constructor <;> rintro ⟨k, hk, h⟩ <;> exact ⟨k, hk, h.symm⟩

theorem right_subTile (a : S.A) (p : ℝ) (k : ℕ) (hk : k < (S.sub a).length) :
    S.right ⟨(S.sub a)[k], p + S.off a k⟩ = p + S.off a (k + 1) := by
  simp only [right, S.off_succ a k hk, List.get_eq_getElem]
  ring

/-- The subtiles of `τ` tile `[infl·pos, infl·right)`: every point lies in exactly one. -/
theorem existsUnique_subTile (τ : Tile S.A) (x : ℝ)
    (hx : S.infl * τ.pos ≤ x ∧ x < S.infl * S.right τ) :
    ∃! σ, σ ∈ S.subTiles τ ∧ σ.pos ≤ x ∧ x < S.right σ := by
  classical
  have hn : 0 < (S.sub τ.type).length := List.length_pos_of_ne_nil (S.sub_ne_nil _)
  have hlast : x - S.infl * τ.pos < S.off τ.type (S.sub τ.type).length := by
    rw [off_length]; unfold right at hx; linarith [hx.2]
  have hex : ∃ k, x - S.infl * τ.pos < S.off τ.type (k + 1) :=
    ⟨(S.sub τ.type).length - 1, by rwa [Nat.sub_add_cancel hn]⟩
  obtain ⟨k, hk1, hkmin⟩ : ∃ k, x - S.infl * τ.pos < S.off τ.type (k + 1) ∧
      ∀ j < k, ¬ (x - S.infl * τ.pos < S.off τ.type (j + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hk0 : S.off τ.type k ≤ x - S.infl * τ.pos := by
    rcases k with _ | j
    · rw [off_zero]; linarith [hx.1]
    · exact not_lt.mp (hkmin j (Nat.lt_succ_self j))
  have hklt : k < (S.sub τ.type).length := by
    by_contra h
    have := S.off_mono τ.type (not_lt.mp h)
    linarith
  refine ⟨⟨(S.sub τ.type)[k], S.infl * τ.pos + S.off τ.type k⟩,
    ⟨S.mem_subTiles.mpr ⟨k, hklt, rfl⟩, ?_, ?_⟩, ?_⟩
  · show S.infl * τ.pos + S.off τ.type k ≤ x
    linarith
  · rw [right_subTile _ _ _ _ hklt]
    linarith
  · rintro σ ⟨hσ, h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := S.mem_subTiles.mp hσ
    rw [right_subTile _ _ _ _ hj] at h2
    change S.infl * τ.pos + S.off τ.type j ≤ x at h1
    have : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have := S.off_mono τ.type (Nat.succ_le_of_lt h)
        linarith
      · exact h
      · have := S.off_mono τ.type (Nat.succ_le_of_lt h)
        linarith
    subst this
    rfl

/-- Every subtile lies inside the inflated tile. -/
theorem subTile_bounds {τ σ : Tile S.A} (h : σ ∈ S.subTiles τ) :
    S.infl * τ.pos ≤ σ.pos ∧ S.right σ ≤ S.infl * S.right τ := by
  obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp h
  refine ⟨?_, ?_⟩
  · show S.infl * τ.pos ≤ S.infl * τ.pos + S.off τ.type k
    linarith [S.off_nonneg τ.type k]
  · rw [right_subTile _ _ _ _ hk]
    have h1 := S.off_mono τ.type (Nat.succ_le_of_lt hk)
    rw [off_length] at h1
    unfold right
    linarith

theorem mem_Ψ {X : Set (Tile S.A)} {σ : Tile S.A} : σ ∈ S.Ψ X ↔ ∃ τ ∈ X, σ ∈ S.subTiles τ :=
  Iff.rfl

theorem Ψ_mono {X Y : Set (Tile S.A)} (h : X ⊆ Y) : S.Ψ X ⊆ S.Ψ Y := by
  rintro σ ⟨τ, hτ, hσ⟩
  exact ⟨τ, h hτ, hσ⟩

theorem Ψ_union (X Y : Set (Tile S.A)) : S.Ψ (X ∪ Y) = S.Ψ X ∪ S.Ψ Y := by
  ext σ
  constructor
  · rintro ⟨τ, hτ | hτ, hσ⟩
    · exact Or.inl ⟨τ, hτ, hσ⟩
    · exact Or.inr ⟨τ, hτ, hσ⟩
  · rintro (⟨τ, hτ, hσ⟩ | ⟨τ, hτ, hσ⟩)
    · exact ⟨τ, Or.inl hτ, hσ⟩
    · exact ⟨τ, Or.inr hτ, hσ⟩

theorem Ψ_inter_subset (X Y : Set (Tile S.A)) : S.Ψ (X ∩ Y) ⊆ S.Ψ X ∩ S.Ψ Y := by
  rintro σ ⟨τ, ⟨h1, h2⟩, hσ⟩
  exact ⟨⟨τ, h1, hσ⟩, ⟨τ, h2, hσ⟩⟩

theorem mem_shift {t : ℝ} {X : Set (Tile S.A)} {σ : Tile S.A} :
    σ ∈ S.shift t X ↔ (⟨σ.type, σ.pos + t⟩ : Tile S.A) ∈ X := Iff.rfl

theorem shift_zero (X : Set (Tile S.A)) : S.shift 0 X = X := by
  ext σ
  show (⟨σ.type, σ.pos + 0⟩ : Tile S.A) ∈ X ↔ σ ∈ X
  rw [add_zero]

theorem shift_shift (s t : ℝ) (X : Set (Tile S.A)) :
    S.shift s (S.shift t X) = S.shift (s + t) X := by
  ext σ
  show (⟨σ.type, σ.pos + s + t⟩ : Tile S.A) ∈ X ↔ (⟨σ.type, σ.pos + (s + t)⟩ : Tile S.A) ∈ X
  rw [add_assoc]

theorem mem_subTiles_shift (t : ℝ) (τ σ : Tile S.A) :
    σ ∈ S.subTiles τ ↔
      (⟨σ.type, σ.pos + S.infl * t⟩ : Tile S.A) ∈ S.subTiles ⟨τ.type, τ.pos + t⟩ := by
  rw [mem_subTiles, mem_subTiles]
  simp only [Tile.ext_iff]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, hk, h1, by rw [h2]; ring⟩
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, hk, h1, by linarith⟩

theorem Ψ_shift (t : ℝ) (X : Set (Tile S.A)) :
    S.Ψ (S.shift t X) = S.shift (S.infl * t) (S.Ψ X) := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, hσ⟩
    exact ⟨_, hτ, (S.mem_subTiles_shift t τ σ).mp hσ⟩
  · rintro ⟨τ', hτ', hσ'⟩
    refine ⟨⟨τ'.type, τ'.pos - t⟩, ?_, ?_⟩
    · show (⟨τ'.type, τ'.pos - t + t⟩ : Tile S.A) ∈ X
      rw [sub_add_cancel]
      exact hτ'
    · rw [S.mem_subTiles_shift t]
      simp only [sub_add_cancel]
      exact hσ'

theorem Ψ_iterate_shift (n : ℕ) (t : ℝ) (X : Set (Tile S.A)) :
    (S.Ψ^[n]) (S.shift t X) = S.shift (S.infl ^ n * t) ((S.Ψ^[n]) X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Ψ_shift, pow_succ]
    congr 1
    ring

/-- A point lies in exactly one tile of `Ψ X` if its deflation lies in exactly one tile of
`X`. -/
theorem existsUnique_Ψ {X : Set (Tile S.A)} {x : ℝ}
    (h : ∃! τ, τ ∈ X ∧ τ.pos ≤ x / S.infl ∧ x / S.infl < S.right τ) :
    ∃! σ, σ ∈ S.Ψ X ∧ σ.pos ≤ x ∧ x < S.right σ := by
  obtain ⟨τ, ⟨hτX, h1, h2⟩, huniq⟩ := h
  have hi := S.infl_pos
  have hx : S.infl * τ.pos ≤ x ∧ x < S.infl * S.right τ := by
    constructor
    · rw [le_div_iff₀ hi] at h1; linarith
    · rw [div_lt_iff₀ hi] at h2; linarith
  obtain ⟨σ, ⟨hσ, hσ1, hσ2⟩, hσu⟩ := S.existsUnique_subTile τ x hx
  refine ⟨σ, ⟨⟨τ, hτX, hσ⟩, hσ1, hσ2⟩, ?_⟩
  rintro σ' ⟨⟨τ', hτ'X, hσ'⟩, h1', h2'⟩
  have hb := S.subTile_bounds hσ'
  have : τ' = τ := huniq τ' ⟨hτ'X, by rw [le_div_iff₀ hi]; linarith [hb.1],
    by rw [div_lt_iff₀ hi]; linarith [hb.2]⟩
  subst this
  exact hσu σ' ⟨hσ', h1', h2'⟩

theorem isTiling_Ψ {X : Set (Tile S.A)} (hX : S.IsTiling X) : S.IsTiling (S.Ψ X) :=
  fun x => S.existsUnique_Ψ (hX (x / S.infl))

theorem isTiling_shift (t : ℝ) {X : Set (Tile S.A)} (hX : S.IsTiling X) :
    S.IsTiling (S.shift t X) := by
  intro x
  obtain ⟨τ, ⟨hτ, h1, h2⟩, hu⟩ := hX (x + t)
  unfold right at h2
  refine ⟨⟨τ.type, τ.pos - t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · show (⟨τ.type, τ.pos - t + t⟩ : Tile S.A) ∈ X
    rw [sub_add_cancel]
    exact hτ
  · show τ.pos - t ≤ x
    linarith
  · show x < τ.pos - t + S.len τ.type
    linarith
  · rintro σ ⟨hσ, h1', h2'⟩
    unfold right at h2'
    have := hu ⟨σ.type, σ.pos + t⟩ ⟨hσ, by show σ.pos + t ≤ x + t; linarith,
      by show x + t < σ.pos + t + S.len σ.type; linarith⟩
    rw [Tile.ext_iff] at this ⊢
    obtain ⟨e1, e2⟩ := this
    simp only at e1 e2
    exact ⟨e1, by simp only; linarith⟩

theorem allowed_Ψ {X : Set (Tile S.A)} (hX : S.Allowed X) : S.Allowed (S.Ψ X) := by
  intro R
  obtain ⟨a, v, n, h⟩ := hX (R / S.infl)
  refine ⟨a, v, n + 1, ?_⟩
  rintro σ ⟨⟨τ, hτ, hσ⟩, h1, h2⟩
  have hb := S.subTile_bounds hσ
  have hi := S.infl_pos
  rw [Function.iterate_succ_apply']
  refine ⟨τ, h ⟨hτ, ?_, ?_⟩, hσ⟩
  · rw [lt_div_iff₀ hi]; linarith [hb.1]
  · rw [← neg_div, div_lt_iff₀ hi]; linarith [hb.2]

theorem allowed_shift (t : ℝ) {X : Set (Tile S.A)} (hX : S.Allowed X) :
    S.Allowed (S.shift t X) := by
  intro R
  obtain ⟨a, v, n, h⟩ := hX (R + |t|)
  refine ⟨a, v - t / S.infl ^ n, n, ?_⟩
  have hpow : 0 < S.infl ^ n := pow_pos S.infl_pos n
  have key : (S.Ψ^[n]) {⟨a, v - t / S.infl ^ n⟩} = S.shift t ((S.Ψ^[n]) {⟨a, v⟩}) := by
    have h1 : ({⟨a, v - t / S.infl ^ n⟩} : Set (Tile S.A)) =
        S.shift (t / S.infl ^ n) {⟨a, v⟩} := by
      ext σ
      simp only [mem_shift, Set.mem_singleton_iff, Tile.ext_iff]
      constructor <;> rintro ⟨e1, e2⟩ <;> exact ⟨e1, by linarith⟩
    rw [h1, Ψ_iterate_shift, mul_div_cancel₀ _ hpow.ne']
  rw [key]
  rintro σ ⟨hσ, h1, h2⟩
  apply h
  refine ⟨hσ, ?_, ?_⟩
  · show σ.pos + t < R + |t|
    linarith [le_abs_self t]
  · show -(R + |t|) < σ.pos + t + S.len σ.type
    unfold right at h2
    linarith [neg_abs_le t]

theorem Ψ_mem_Ω {X : Set (Tile S.A)} (hX : X ∈ S.Ω) : S.Ψ X ∈ S.Ω :=
  ⟨S.isTiling_Ψ hX.1, S.allowed_Ψ hX.2⟩

theorem Ψ_iterate_mem_Ω {X : Set (Tile S.A)} (hX : X ∈ S.Ω) (n : ℕ) : (S.Ψ^[n]) X ∈ S.Ω := by
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.Ψ_mem_Ω ih

theorem shift_mem_Ω (t : ℝ) {X : Set (Tile S.A)} (hX : X ∈ S.Ω) : S.shift t X ∈ S.Ω :=
  ⟨S.isTiling_shift t hX.1, S.allowed_shift t hX.2⟩

/-- In a tiling, two tiles whose half-open supports share a point are equal. -/
theorem eq_of_mem_of_mem {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (x : ℝ) (hxτ : τ.pos ≤ x ∧ x < S.right τ)
    (hxσ : σ.pos ≤ x ∧ x < S.right σ) : τ = σ :=
  (hX x).unique ⟨hτ, hxτ⟩ ⟨hσ, hxσ⟩

/-- The tiles of a supertile `Ψ^n {τ}` tile `[infl^n pos, infl^n right)`. -/
theorem existsUnique_iterate_single (n : ℕ) (τ : Tile S.A) (x : ℝ)
    (hx : S.infl ^ n * τ.pos ≤ x ∧ x < S.infl ^ n * S.right τ) :
    ∃! σ, σ ∈ (S.Ψ^[n]) {τ} ∧ σ.pos ≤ x ∧ x < S.right σ := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul] at hx ⊢
    exact ⟨τ, ⟨Set.mem_singleton τ, hx⟩, fun σ hσ => hσ.1⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply S.existsUnique_Ψ
    have hi := S.infl_pos
    rw [pow_succ] at hx
    apply ih
    constructor
    · rw [le_div_iff₀ hi]; linarith [hx.1]
    · rw [div_lt_iff₀ hi]; linarith [hx.2]

theorem iterate_single_bounds (n : ℕ) (τ : Tile S.A) {σ : Tile S.A}
    (h : σ ∈ (S.Ψ^[n]) {τ}) :
    S.infl ^ n * τ.pos ≤ σ.pos ∧ S.right σ ≤ S.infl ^ n * S.right τ := by
  induction n generalizing σ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Set.mem_singleton_iff] at h
    subst h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨ρ, hρ, hσ⟩ := h
    have hb := S.subTile_bounds hσ
    have hρb := ih hρ
    have hi := S.infl_pos
    constructor
    · calc S.infl ^ (n + 1) * τ.pos = S.infl * (S.infl ^ n * τ.pos) := by ring
        _ ≤ S.infl * ρ.pos := mul_le_mul_of_nonneg_left hρb.1 hi.le
        _ ≤ σ.pos := hb.1
    · calc S.right σ ≤ S.infl * S.right ρ := hb.2
        _ ≤ S.infl * (S.infl ^ n * S.right τ) := mul_le_mul_of_nonneg_left hρb.2 hi.le
        _ = S.infl ^ (n + 1) * S.right τ := by ring

theorem Ψ_iterate_eq_iUnion (n : ℕ) (X : Set (Tile S.A)) :
    (S.Ψ^[n]) X = ⋃ τ ∈ X, (S.Ψ^[n]) {τ} := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    ext σ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ρ, hρ, hσ⟩
      simp only [Set.mem_iUnion] at hρ
      obtain ⟨τ, hτ, hρ⟩ := hρ
      exact ⟨τ, hτ, ρ, hρ, hσ⟩
    · rintro ⟨τ, hτ, ρ, hρ, hσ⟩
      exact ⟨ρ, Set.mem_biUnion hτ hρ, hσ⟩

theorem Ψ_iterate_add (m n : ℕ) (X : Set (Tile S.A)) :
    (S.Ψ^[m + n]) X = (S.Ψ^[m]) ((S.Ψ^[n]) X) :=
  Function.iterate_add_apply S.Ψ m n X

/-- Supertiles are finite. -/
theorem finite_Ψ {X : Set (Tile S.A)} (hX : X.Finite) : (S.Ψ X).Finite := by
  have : S.Ψ X = ⋃ τ ∈ X, {σ | σ ∈ S.subTiles τ} := by
    ext σ
    simp only [mem_Ψ, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [this]
  exact hX.biUnion fun τ _ => (S.subTiles τ).finite_toSet

theorem finite_iterate_single (n : ℕ) (τ : Tile S.A) : ((S.Ψ^[n]) {τ}).Finite := by
  induction n with
  | zero => exact Set.finite_singleton τ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.finite_Ψ ih

/-- The types of a supertile follow the iterated word substitution. -/
theorem types_iterate_single (n : ℕ) (τ : Tile S.A) :
    Tile.type '' ((S.Ψ^[n]) {τ}) = {b | b ∈ (S.subW^[n]) [τ.type]} := by
  induction n with
  | zero => ext b; simp
  | succ n ih =>
    ext b
    have ih' : ∀ a, a ∈ (S.subW^[n]) [τ.type] ↔ ∃ ρ ∈ (S.Ψ^[n]) {τ}, ρ.type = a := by
      intro a
      have := congrArg (a ∈ ·) ih
      simp only [Set.mem_image, Set.mem_ofPred_eq, eq_iff_iff] at this
      exact this.symm
    simp only [Function.iterate_succ_apply', Set.mem_image, Set.mem_ofPred_eq, subW,
      List.mem_flatMap]
    constructor
    · rintro ⟨σ, ⟨ρ, hρ, hσ⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ
      exact ⟨ρ.type, (ih' _).mpr ⟨ρ, hρ, rfl⟩, List.getElem_mem hk⟩
    · rintro ⟨a, ha, hb⟩
      obtain ⟨ρ, hρ, rfl⟩ := (ih' a).mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨_, ⟨ρ, hρ, S.mem_subTiles.mpr ⟨k, hk, rfl⟩⟩, rfl⟩

end TSubst

end

end GelfondSarnak.Barge
