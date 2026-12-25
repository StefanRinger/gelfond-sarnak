import GelfondSarnak.Barge.Address

/-!
# Identification of letters

An equivalence of letters with equal lengths and letterwise equivalent substitution words
(`LEqv`) gives a quotient substitution `E.lquot` and a map `E.lmap` that forgets the letter within
its class. `lmap` commutes with translation and substitution, maps `Ω` onto `Ω` of the quotient
(`lmap_mem_Ω`, `lmap_surj`). Second half of the quotient construction of Barge, arXiv:1403.7826, §3.
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot

noncomputable section

namespace TSubst

variable {S : TSubst}

/-- A letter equivalence compatible with lengths and substitution words. -/
structure LEqv (S : TSubst) where
  r : Setoid S.A
  len_eq : ∀ a b : S.A, r a b → S.len a = S.len b
  sub_rel : ∀ a b : S.A, r a b → List.Forall₂ (fun x y => r x y) (S.sub a) (S.sub b)

namespace LEqv

variable (E : LEqv S)

/-- The class type. -/
abbrev Q : Type := Quotient E.r

/-- Lengths of classes. -/
def qlen : E.Q → ℝ := Quotient.lift S.len (fun a b h => E.len_eq a b h)

@[simp] theorem qlen_mk (a : S.A) : E.qlen (Quotient.mk E.r a) = S.len a := rfl

/-- Substitution of classes (through a representative). -/
def qsub (k : E.Q) : List E.Q := (S.sub k.out).map (Quotient.mk E.r)

theorem qsub_mk (a : S.A) : E.qsub (Quotient.mk E.r a) = (S.sub a).map (Quotient.mk E.r) := by
  unfold qsub
  have h2 := E.sub_rel _ _ (Quotient.mk_out (s := E.r) a)
  generalize S.sub (Quotient.mk E.r a).out = l1 at h2 ⊢
  generalize S.sub a = l2 at h2 ⊢
  induction h2 with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [List.map_cons, ih]
    rw [Quotient.sound hxy]

theorem qlen_pos (k : E.Q) : 0 < E.qlen k := by
  induction k using Quotient.inductionOn with
  | h a => exact S.len_pos a

theorem qsub_ne_nil (k : E.Q) : E.qsub k ≠ [] := by
  intro h
  exact S.sub_ne_nil _ (List.map_eq_nil_iff.mp h)

theorem qsub_len (k : E.Q) : S.infl * E.qlen k = ((E.qsub k).map E.qlen).sum := by
  induction k using Quotient.inductionOn with
  | h a =>
    rw [qsub_mk, List.map_map, qlen_mk, S.len_sub]
    rfl

/-- The quotient substitution. -/
def lquot : TSubst where
  A := E.Q
  fA := Fintype.ofFinite _
  dA := Classical.decEq _
  nA := ⟨Quotient.mk E.r (Classical.arbitrary S.A)⟩
  len := E.qlen
  len_pos := E.qlen_pos
  sub := E.qsub
  sub_ne_nil := E.qsub_ne_nil
  infl := S.infl
  one_lt_infl := S.one_lt_infl
  len_sub := E.qsub_len

@[simp] theorem lquot_infl : E.lquot.infl = S.infl := rfl

/-- Forgetting the letter within its class. -/
def lmap (X : Set (Tile S.A)) : Set (Tile E.lquot.A) :=
  (fun τ : Tile S.A => (⟨Quotient.mk E.r τ.type, τ.pos⟩ : Tile E.lquot.A)) '' X

theorem mem_lmap {X : Set (Tile S.A)} {π : Tile E.lquot.A} :
    π ∈ E.lmap X ↔ ∃ τ ∈ X, Quotient.mk E.r τ.type = π.type ∧ τ.pos = π.pos := by
  simp only [lmap, Set.mem_image]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, rfl, rfl⟩
  · rintro ⟨τ, hτ, h1, h2⟩
    exact ⟨τ, hτ, Tile.ext h1 h2⟩

theorem lmap_mono {X Y : Set (Tile S.A)} (h : X ⊆ Y) : E.lmap X ⊆ E.lmap Y :=
  Set.image_mono h

theorem lmap_shift (t : ℝ) (X : Set (Tile S.A)) :
    E.lmap (S.shift t X) = E.lquot.shift t (E.lmap X) := by
  ext π
  rw [E.mem_lmap, mem_shift, E.mem_lmap]
  constructor
  · rintro ⟨τ, hτ, h1, h2⟩
    refine ⟨⟨τ.type, τ.pos + t⟩, hτ, h1, ?_⟩
    simp only
    rw [h2]
  · rintro ⟨τ, hτ, h1, h2⟩
    refine ⟨⟨τ.type, τ.pos - t⟩, ?_, h1, ?_⟩
    · show (⟨τ.type, τ.pos - t + t⟩ : Tile S.A) ∈ X
      rw [sub_add_cancel]
      exact hτ
    · simp only at h2 ⊢
      linarith

private theorem lq_off (a : S.A) (j : ℕ) : E.lquot.off (Quotient.mk E.r a) j = S.off a j := by
  unfold off
  show (((E.qsub (Quotient.mk E.r a)).take j).map E.qlen).sum = _
  rw [qsub_mk, ← List.map_take, List.map_map]
  rfl

private theorem lq_mem_subTiles (τ : Tile S.A) (π : Tile E.lquot.A) :
    π ∈ E.lquot.subTiles ⟨Quotient.mk E.r τ.type, τ.pos⟩ ↔
      ∃ σ ∈ S.subTiles τ, Quotient.mk E.r σ.type = π.type ∧ σ.pos = π.pos := by
  rw [mem_subTiles]
  have hl : (E.lquot.sub (Quotient.mk E.r τ.type)).length = (S.sub τ.type).length := by
    show (E.qsub (Quotient.mk E.r τ.type)).length = _
    rw [E.qsub_mk, List.length_map]
  have hg : ∀ (k : ℕ) (hk : k < (E.lquot.sub (Quotient.mk E.r τ.type)).length),
      (E.lquot.sub (Quotient.mk E.r τ.type))[k] =
        Quotient.mk E.r ((S.sub τ.type)[k]'(hl ▸ hk)) := by
    have key : ∀ (l : List E.Q), l = (S.sub τ.type).map (Quotient.mk E.r) → ∀ (k : ℕ)
        (hk : k < l.length) (hk' : k < (S.sub τ.type).length),
        l[k] = Quotient.mk E.r ((S.sub τ.type)[k]) := by
      rintro l rfl k hk hk'
      exact List.getElem_map _
    intro k hk
    exact key _ (E.qsub_mk _) k hk _
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, S.mem_subTiles.mpr ⟨k, hl ▸ hk, rfl⟩, (hg k hk).symm, ?_⟩
    simp only [lq_off]
    rfl
  · rintro ⟨σ, hσ, h1, h2⟩
    obtain ⟨k, hk, rfl⟩ := S.mem_subTiles.mp hσ
    refine ⟨k, hl ▸ hk, ?_⟩
    refine Tile.ext ?_ ?_
    · rw [← h1, hg]
    · rw [← h2]
      simp only [lq_off]
      rfl

private theorem lq_singleton (a : S.A) (v : ℝ) :
    E.lmap {(⟨a, v⟩ : Tile S.A)} = {(⟨Quotient.mk E.r a, v⟩ : Tile E.lquot.A)} :=
  Set.image_singleton

private theorem lq_window (R : ℝ) (X : Set (Tile S.A)) :
    E.lquot.window R (E.lmap X) = E.lmap (S.window R X) := by
  ext π
  simp only [mem_window, mem_lmap]
  constructor
  · rintro ⟨⟨τ, hτ, e1, e2⟩, h1, h2⟩
    have hr : S.right τ = E.lquot.right π := by
      simp only [right]
      rw [← e1, ← e2]
      rfl
    exact ⟨τ, ⟨hτ, by rw [e2]; exact h1, by rw [hr]; exact h2⟩, e1, e2⟩
  · rintro ⟨τ, ⟨hτ, h1, h2⟩, e1, e2⟩
    have hr : S.right τ = E.lquot.right π := by
      simp only [right]
      rw [← e1, ← e2]
      rfl
    exact ⟨⟨τ, hτ, e1, e2⟩, by rw [← e2]; exact h1, by rw [← hr]; exact h2⟩

/-- Two tilings agreeing on a window. -/
private theorem lq_window_eq {T : TSubst} {Z W : Set (Tile T.A)} (hZ : T.IsTiling Z) {R : ℝ}
    (hR : 0 < R) (hW : T.IsTiling W) (h : T.window R W ⊆ Z) : T.window R Z = T.window R W := by
  apply Set.Subset.antisymm
  · rintro π ⟨hπ, h1, h2⟩
    have hx1 : π.pos ≤ max π.pos (-R) := le_max_left _ _
    have hx2 : max π.pos (-R) < T.right π := by
      refine max_lt ?_ h2
      have := T.len_pos π.type
      simp only [right]
      linarith
    obtain ⟨σ, ⟨hσ, h3, h4⟩, -⟩ := hW (max π.pos (-R))
    have hσw : σ ∈ T.window R W := by
      refine ⟨hσ, ?_, ?_⟩
      · have : max π.pos (-R) < R := max_lt h1 (by linarith)
        linarith
      · linarith [le_max_right π.pos (-R)]
    have := T.eq_of_mem_of_mem hZ hπ (h hσw) (max π.pos (-R)) ⟨hx1, hx2⟩ ⟨h3, h4⟩
    rw [this]
    exact hσw
  · rintro π ⟨hπ, h1, h2⟩
    exact ⟨h ⟨hπ, h1, h2⟩, h1, h2⟩

theorem lmap_Ψ (X : Set (Tile S.A)) : E.lmap (S.Ψ X) = E.lquot.Ψ (E.lmap X) := by
  ext π
  rw [E.mem_lmap]
  constructor
  · rintro ⟨σ, ⟨τ, hτ, hσ⟩, h1, h2⟩
    refine ⟨⟨Quotient.mk E.r τ.type, τ.pos⟩, (E.mem_lmap).mpr ⟨τ, hτ, rfl, rfl⟩, ?_⟩
    exact (E.lq_mem_subTiles τ π).mpr ⟨σ, hσ, h1, h2⟩
  · rintro ⟨ρ, hρ, hπ⟩
    obtain ⟨τ, hτ, h1, h2⟩ := E.mem_lmap.mp hρ
    have : ρ = ⟨Quotient.mk E.r τ.type, τ.pos⟩ := Tile.ext h1.symm h2.symm
    subst this
    obtain ⟨σ, hσ, h3, h4⟩ := (E.lq_mem_subTiles τ π).mp hπ
    exact ⟨σ, ⟨τ, hτ, hσ⟩, h3, h4⟩

theorem lmap_Ψ_iterate (n : ℕ) (X : Set (Tile S.A)) :
    E.lmap ((S.Ψ^[n]) X) = (E.lquot.Ψ^[n]) (E.lmap X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', E.lmap_Ψ, ih]

theorem isTiling_lmap {X : Set (Tile S.A)} (hX : S.IsTiling X) : E.lquot.IsTiling (E.lmap X) := by
  intro x
  obtain ⟨τ, ⟨hτ, h1, h2⟩, hu⟩ := hX x
  refine ⟨⟨Quotient.mk E.r τ.type, τ.pos⟩, ⟨E.mem_lmap.mpr ⟨τ, hτ, rfl, rfl⟩, h1, h2⟩, ?_⟩
  rintro π ⟨hπ, h3, h4⟩
  obtain ⟨σ, hσ, e1, e2⟩ := E.mem_lmap.mp hπ
  have hr : E.lquot.right π = S.right σ := by
    simp only [right]
    rw [← e1, ← e2]
    rfl
  have := hu σ ⟨hσ, by rw [e2]; exact h3, by rw [← hr]; exact h4⟩
  subst this
  exact Tile.ext e1.symm e2.symm

theorem lmap_mem_Ω {X : Set (Tile S.A)} (hX : X ∈ S.Ω) : E.lmap X ∈ E.lquot.Ω := by
  refine ⟨E.isTiling_lmap hX.1, fun R => ?_⟩
  obtain ⟨a, v, n, h⟩ := hX.2 R
  refine ⟨Quotient.mk E.r a, v, n, ?_⟩
  rw [E.lq_window, ← E.lq_singleton, ← E.lmap_Ψ_iterate]
  exact E.lmap_mono h

/-- Every tiling of the quotient lifts. -/
theorem lmap_surj (hP : S.Primitive) {Y : Set (Tile E.lquot.A)} (hY : Y ∈ E.lquot.Ω) :
    ∃ X ∈ S.Ω, E.lmap X = Y := by
  obtain ⟨X₀, hX₀⟩ := nonempty_Ω hP
  have hR : ∀ R : ℕ, ∃ Z ∈ S.Ω,
      E.lquot.window ((R : ℝ) + 1) (E.lmap Z) = E.lquot.window ((R : ℝ) + 1) Y := by
    intro R
    obtain ⟨k, v, n, hw⟩ := hY.2 ((R : ℝ) + 1)
    obtain ⟨t, ht⟩ := exists_supertile_occurrence hP hX₀ n (Quotient.out (k : E.Q))
    refine ⟨S.tr (S.infl ^ n * v - t) X₀, S.shift_mem_Ω _ hX₀, ?_⟩
    apply lq_window_eq (E.isTiling_lmap (S.isTiling_shift _ hX₀.1)) (by positivity) hY.1
    refine hw.trans ?_
    have e : (⟨Quotient.mk E.r (Quotient.out (k : E.Q)), v⟩ : Tile E.lquot.A) = ⟨k, v⟩ :=
      Tile.ext (Quotient.out_eq _) rfl
    have : (E.lquot.Ψ^[n]) {⟨k, v⟩} = E.lmap ((S.Ψ^[n]) {⟨Quotient.out (k : E.Q), v⟩}) := by
      rw [E.lmap_Ψ_iterate, E.lq_singleton, e]
    rw [this]
    apply E.lmap_mono
    rw [iterate_single_eq_tr]
    calc S.tr (S.infl ^ n * v) (S.ST n (Quotient.out (k : E.Q)))
        = S.tr (S.infl ^ n * v - t) (S.tr t (S.ST n (Quotient.out (k : E.Q)))) := by
          rw [tr_tr, sub_add_cancel]
      _ ⊆ S.tr (S.infl ^ n * v - t) X₀ := tr_mono _ ht
  choose Z hZΩ hZw using hR
  have hfinY : ∀ R' : ℝ, (E.lquot.window R' Y).Finite := by
    intro R'
    obtain ⟨k, v, n, hw⟩ := hY.2 R'
    exact (E.lquot.finite_iterate_single n _).subset hw
  have hwin : ∀ (R' : ℝ) (m : ℕ), R' ≤ (m : ℝ) + 1 →
      E.lquot.window R' (E.lmap (Z m)) = E.lquot.window R' Y := by
    intro R' m hm
    rw [← window_window hm, hZw m, window_window hm]
  have hfin : ∀ R' : ℝ, (Set.range fun m => S.window R' (Z m)).Finite := by
    intro R'
    let F : Set (Tile S.A) :=
      {τ | (⟨Quotient.mk E.r τ.type, τ.pos⟩ : Tile E.lquot.A) ∈ E.lquot.window R' Y}
    have hF : F.Finite := by
      have : F ⊆ ⋃ π ∈ E.lquot.window R' Y, Set.range (fun a : S.A => (⟨a, π.pos⟩ : Tile S.A)) := by
        intro τ hτ
        simp only [Set.mem_iUnion]
        exact ⟨_, hτ, τ.type, rfl⟩
      exact ((hfinY R').biUnion fun π _ => Set.finite_range _).subset this
    obtain ⟨N, hN⟩ := exists_nat_ge R'
    have hsub : Set.range (fun m => S.window R' (Z m)) ⊆
        (fun m => S.window R' (Z m)) '' Set.Iio N ∪ 𝒫 F := by
      rintro _ ⟨m, rfl⟩
      by_cases hm : m < N
      · exact Or.inl ⟨m, hm, rfl⟩
      · right
        intro τ hτ
        show _ ∈ E.lquot.window R' Y
        have hmN : (N : ℝ) ≤ m := by exact_mod_cast not_lt.mp hm
        rw [← hwin R' m (by linarith), lq_window]
        exact E.mem_lmap.mpr ⟨τ, hτ, rfl, rfl⟩
    exact (((Set.finite_Iio N).image _).union hF.powerset).subset hsub
  obtain ⟨φ, X, hφ, hXΩ, hconv⟩ := exists_convTo Z hZΩ hfin
  refine ⟨X, hXΩ, ?_⟩
  ext π
  obtain ⟨N, hN⟩ := hconv (|π.pos| + 1)
  have hm2 : |π.pos| + 1 ≤ ((φ (max N ⌈|π.pos| + 1⌉₊) : ℕ) : ℝ) + 1 := by
    have h1 := Nat.le_ceil (|π.pos| + 1)
    have h2 : ⌈|π.pos| + 1⌉₊ ≤ φ (max N ⌈|π.pos| + 1⌉₊) :=
      (le_max_right _ _).trans (hφ.id_le _)
    have h3 : ((⌈|π.pos| + 1⌉₊ : ℕ) : ℝ) ≤ ((φ (max N ⌈|π.pos| + 1⌉₊) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have e1 := hN (max N ⌈|π.pos| + 1⌉₊) (le_max_left _ _)
  simp only [Function.comp_apply] at e1
  rw [← mem_window_abs_add_one (X := E.lmap X), ← mem_window_abs_add_one (X := Y), E.lq_window,
    ← e1, ← E.lq_window, hwin _ _ hm2]

private theorem lq_subW (w : List S.A) :
    E.lquot.subW (w.map (Quotient.mk E.r)) = (S.subW w).map (Quotient.mk E.r) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e1 : E.lquot.subW ((a :: w).map (Quotient.mk E.r)) =
        List.append (E.qsub (Quotient.mk E.r a)) (E.lquot.subW (w.map (Quotient.mk E.r))) := rfl
    rw [e1, ih, E.qsub_mk]
    show (S.sub a).map (Quotient.mk E.r) ++ (S.subW w).map (Quotient.mk E.r) =
      (S.sub a ++ S.subW w).map (Quotient.mk E.r)
    rw [List.map_append]

private theorem lq_subW_iterate (n : ℕ) (w : List S.A) :
    (E.lquot.subW^[n]) (w.map (Quotient.mk E.r)) = ((S.subW^[n]) w).map (Quotient.mk E.r) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact (congrArg (E.lquot.subW^[n]) (E.lq_subW w)).trans (ih (S.subW w))

theorem primitive_lquot (hP : S.Primitive) : E.lquot.Primitive := by
  obtain ⟨p, hp, h⟩ := hP
  refine ⟨p, hp, fun k l => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (k : E.Q)
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (l : E.Q)
  rw [show (E.lquot.subW^[p]) [Quotient.mk E.r a] = ((S.subW^[p]) [a]).map (Quotient.mk E.r) from
    E.lq_subW_iterate p [a]]
  exact List.mem_map_of_mem (h a b)

theorem isPisotOver_lquot {β : ℝ} [Fact (IsIntegral ℤ β)] (hS : S.IsPisotOver β) :
    E.lquot.IsPisotOver β := by
  refine ⟨hS.infl_eq, hS.pisot, hS.nonint, fun k => ?_, E.primitive_lquot hS.prim⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (k : E.Q)
  exact hS.len_mem a

theorem firstL_lquot (a : S.A) :
    firstL (S := E.lquot) (Quotient.mk E.r a) = Quotient.mk E.r (firstL (S := S) a) := by
  unfold firstL
  have key : ∀ (l : List E.Q) (hl : l ≠ []), l = (S.sub a).map (Quotient.mk E.r) →
      l.head hl = Quotient.mk E.r ((S.sub a).head (S.sub_ne_nil a)) := by
    rintro l hl rfl
    exact List.head_map _
  exact key _ _ (E.qsub_mk a)

theorem lastL_lquot (a : S.A) :
    lastL (S := E.lquot) (Quotient.mk E.r a) = Quotient.mk E.r (lastL (S := S) a) := by
  unfold lastL
  have key : ∀ (l : List E.Q) (hl : l ≠ []), l = (S.sub a).map (Quotient.mk E.r) →
      l.getLast hl = Quotient.mk E.r ((S.sub a).getLast (S.sub_ne_nil a)) := by
    rintro l hl rfl
    exact List.getLast_map _
  exact key _ _ (E.qsub_mk a)

end LEqv

end TSubst

end

end GelfondSarnak.Barge
