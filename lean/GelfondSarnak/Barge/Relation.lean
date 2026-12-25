import GelfondSarnak.Barge.Wfin
import GelfondSarnak.Barge.DecProto
import GelfondSarnak.Barge.Refine
import GelfondSarnak.Barge.LQuot

/-!
# Stable equivalence on the prototiles (Barge, arXiv:1403.7826, §3, mirrored)

The relation `R` of Barge, arXiv:1403.7826, on points `(a, x)`, `0 ≤ x ≤ len a`, of the prototiles:
`(a, x) R (b, y)` if some stably equivalent tilings contain `⟨a, −x⟩` and `⟨b, −y⟩` (`RR`);
`R̄ = RB` is its equivalence closure. Under initial stability (`DIS`, Barge's Lemma
`initial stability`):

* Lemma epsilon (`exists_eps`): related points have densely coincident tilings on `(0, ε)`.
* Lemma finite (`finite_class`): classes are finite, or the hypothesis `Star` holds (which gives
  weak finiteness, `weakAt_of_star`).
* The cut points (`cuts`: points related to an end point) form a cut system (`cutSys`), and
  Lemma gluing (`gluing`) makes the relation of pieces (`pcRel`) a letter equivalence of the
  refined substitution (`pieceEqv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot Filter Topology

noncomputable section

namespace TSubst

variable {S : TSubst}

/-- The tiles of types `a`, `b` starting at `0` are densely coincident on `(0, ε)`. -/
def GermR (S : TSubst) (ε : ℝ) (a b : S.A) : Prop :=
  ∀ X ∈ S.Ω, ∀ Y ∈ S.Ω, (⟨a, 0⟩ : Tile S.A) ∈ X → (⟨b, 0⟩ : Tile S.A) ∈ Y →
    S.DCoinOn X Y (Set.Ioo 0 ε)

/-- Initial stability. -/
def DIS (S : TSubst) : Prop := ∃ ε > 0, ∀ a b : S.A, S.GermR ε a b

/-- Points of the prototiles. -/
def InRange (S : TSubst) (p : S.A × ℝ) : Prop := 0 ≤ p.2 ∧ p.2 ≤ S.len p.1

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The relation `R` of Barge, arXiv:1403.7826. -/
def RR (p q : S.A × ℝ) : Prop :=
  S.InRange p ∧ S.InRange q ∧ ∃ X ∈ S.Ω, ∃ Y ∈ S.Ω, S.SEq β X Y ∧
    (⟨p.1, -p.2⟩ : Tile S.A) ∈ X ∧ (⟨q.1, -q.2⟩ : Tile S.A) ∈ Y

/-- The relation `R̄` of Barge, arXiv:1403.7826. -/
def RB : S.A × ℝ → S.A × ℝ → Prop := Relation.EqvGen (S.RR β)

/-- Cut points: points related to an end point of a prototile. -/
def cuts (a : S.A) : Set ℝ :=
  {x | ∃ b : S.A, S.RB β (a, x) (b, 0) ∨ S.RB β (a, x) (b, S.len b)}

/-- The initial pieces of `a` and `b` are related. -/
def FP (a b : S.A) : Prop := ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → S.RB β (a, s) (b, s)

/-- The terminal pieces of `a` and `b` are related. -/
def LP (a b : S.A) : Prop :=
  ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → S.RB β (a, S.len a - s) (b, S.len b - s)

variable {β}

/-! ### Auxiliary lemmas: dense coincidence -/

theorem rl_dCoinOn_of_forall {X Y : Set (Tile S.A)} {I : Set ℝ}
    (h : ∀ s ∈ I, S.CoinPt X Y s) : S.DCoinOn X Y I := fun s hs ε hε =>
  ⟨s, hs, by rw [sub_self, abs_zero]; exact hε, h s hs⟩

theorem rl_dCoinOn_congr {X Y X' Y' : Set (Tile S.A)} {I : Set ℝ}
    (h : ∀ s ∈ I, S.CoinPt X Y s ↔ S.CoinPt X' Y' s) (hd : S.DCoinOn X Y I) :
    S.DCoinOn X' Y' I := by
  intro s hs ε hε
  obtain ⟨s', h1, h2, h3⟩ := hd s hs ε hε
  exact ⟨s', h1, h2, (h s' h1).1 h3⟩

theorem rl_dCoinOn_union {X Y : Set (Tile S.A)} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : S.DCoinOn X Y (Set.Ioo a b)) (h2 : S.DCoinOn X Y (Set.Ioo b c)) :
    S.DCoinOn X Y (Set.Ioo a c) := by
  intro s hs ε hε
  rcases lt_trichotomy s b with h | h | h
  · obtain ⟨s', hs', h3, h4⟩ := h1 s ⟨hs.1, h⟩ ε hε
    exact ⟨s', ⟨hs'.1, lt_of_lt_of_le hs'.2 hbc⟩, h3, h4⟩
  · have hsa : a < s := hs.1
    have hδ0 : 0 < min ε (s - a) := lt_min hε (by linarith)
    have hδ1 : min ε (s - a) ≤ ε := min_le_left _ _
    have hδ2 : min ε (s - a) ≤ s - a := min_le_right _ _
    obtain ⟨s', hs', h3, h4⟩ := h1 (s - min ε (s - a) / 2) ⟨by linarith, by linarith⟩
      (min ε (s - a) / 2) (half_pos hδ0)
    refine ⟨s', ⟨hs'.1, lt_of_lt_of_le hs'.2 hbc⟩, ?_, h4⟩
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  · obtain ⟨s', hs', h3, h4⟩ := h2 s ⟨h, hs.2⟩ ε hε
    exact ⟨s', ⟨lt_of_le_of_lt hab hs'.1, hs'.2⟩, h3, h4⟩

/-- Transport of dense coincidence along an increasing affine map. -/
theorem rl_dCoinOn_affine {X Y X' Y' : Set (Tile S.A)} {c t : ℝ} (hc : 0 < c)
    (h : ∀ u, S.CoinPt X Y u ↔ S.CoinPt X' Y' (c * u + t)) {I : Set ℝ}
    (hd : S.DCoinOn X Y {u | c * u + t ∈ I}) : S.DCoinOn X' Y' I := by
  intro s hs ε hε
  have hs' : (s - t) / c ∈ {u | c * u + t ∈ I} := by
    show c * ((s - t) / c) + t ∈ I
    rwa [mul_div_cancel₀ _ hc.ne', sub_add_cancel]
  obtain ⟨u, hu, h1, h2⟩ := hd _ hs' (ε / c) (div_pos hε hc)
  refine ⟨c * u + t, hu, ?_, (h u).1 h2⟩
  have e : c * u + t - s = c * (u - (s - t) / c) := by
    rw [mul_sub, mul_div_cancel₀ _ hc.ne']; ring
  rw [e, abs_mul, abs_of_pos hc]
  rw [lt_div_iff₀ hc] at h1
  linarith

theorem rl_dCoinOn_shift {X Y : Set (Tile S.A)} {t u v : ℝ}
    (h : S.DCoinOn (S.shift t X) (S.shift t Y) (Set.Ioo u v)) :
    S.DCoinOn X Y (Set.Ioo (u + t) (v + t)) := by
  apply rl_dCoinOn_affine one_pos (X := S.shift t X) (Y := S.shift t Y) (t := t)
    (fun w => by rw [one_mul]; exact coinPt_shift t w)
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Auxiliary lemmas: tilings -/

theorem rl_eq_of_overlap {X : Set (Tile S.A)} (hX : S.IsTiling X) {τ σ : Tile S.A}
    (hτ : τ ∈ X) (hσ : σ ∈ X) (h1 : τ.pos < S.right σ) (h2 : σ.pos < S.right τ) : τ = σ := by
  have hl := S.len_pos τ.type
  have hl' := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  have eτ : S.right τ = τ.pos + S.len τ.type := rfl
  exact S.eq_of_mem_of_mem hX hτ hσ (max τ.pos σ.pos)
    ⟨le_max_left _ _, max_lt (by linarith) h2⟩ ⟨le_max_right _ _, max_lt h1 (by linarith)⟩

theorem rl_exists_right_adj {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : ∃ σ' ∈ X, σ'.pos = S.right σ := by
  obtain ⟨σ', ⟨hσ', h1, h2⟩, -⟩ := hX (S.right σ)
  refine ⟨σ', hσ', ?_⟩
  rcases h1.lt_or_eq with h | h
  · exfalso
    have hl := S.len_pos σ.type
    have eσ : S.right σ = σ.pos + S.len σ.type := rfl
    have := rl_eq_of_overlap hX hσ' hσ h (by linarith)
    rw [this] at h2
    exact lt_irrefl _ h2
  · exact h

theorem rl_exists_len_lb : ∃ m > 0, ∀ a : S.A, m ≤ S.len a := by
  obtain ⟨a0, -, ha0⟩ := Finset.univ.exists_min_image S.len Finset.univ_nonempty
  exact ⟨S.len a0, S.len_pos a0, fun a => ha0 a (Finset.mem_univ a)⟩

theorem rl_exists_left_adj {X : Set (Tile S.A)} (hX : S.IsTiling X) {σ : Tile S.A}
    (hσ : σ ∈ X) : ∃ ρ ∈ X, S.right ρ = σ.pos := by
  obtain ⟨m, hm, hle⟩ := rl_exists_len_lb (S := S)
  obtain ⟨ρ, ⟨hρ, h1, h2⟩, -⟩ := hX (σ.pos - m / 2)
  have hlσ := S.len_pos σ.type
  have eσ : S.right σ = σ.pos + S.len σ.type := rfl
  rcases lt_trichotomy (S.right ρ) σ.pos with h | h | h
  · exfalso
    obtain ⟨ρ', hρ', he⟩ := rl_exists_right_adj hX hρ
    have hl' := hle ρ'.type
    have eρ' : S.right ρ' = ρ'.pos + S.len ρ'.type := rfl
    have := rl_eq_of_overlap hX hρ' hσ (by linarith) (by linarith)
    rw [this] at he
    linarith
  · exact ⟨ρ, hρ, h⟩
  · exfalso
    have := rl_eq_of_overlap hX hρ hσ (by linarith) h
    rw [this] at h1
    linarith

theorem rl_first_subTile (a : S.A) : (⟨firstL a, 0⟩ : Tile S.A) ∈ S.subTiles ⟨a, 0⟩ := by
  have := first_subTile (⟨a, 0⟩ : Tile S.A)
  simp only [mul_zero] at this
  exact this

theorem rl_last_subTile (a : S.A) :
    (⟨lastL a, S.infl * S.len a - S.len (lastL a)⟩ : Tile S.A) ∈ S.subTiles ⟨a, 0⟩ := by
  have := last_subTile (⟨a, 0⟩ : Tile S.A)
  simp only [right, zero_add] at this
  exact this

/-- A subtile covering `infl · z` for a point `z` of the prototile. -/
theorem rl_exists_cover_subTile (a : S.A) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ S.len a) :
    ∃ σ ∈ S.subTiles ⟨a, 0⟩, σ.pos ≤ S.infl * z ∧ S.infl * z ≤ S.right σ := by
  have hi := S.infl_pos
  rcases h1.lt_or_eq with h | h
  · obtain ⟨σ, ⟨hσ, h2, h3⟩, -⟩ := S.existsUnique_subTile ⟨a, 0⟩ (S.infl * z)
      ⟨by show S.infl * 0 ≤ S.infl * z; nlinarith,
       by show S.infl * z < S.infl * (0 + S.len a); rw [zero_add]; nlinarith⟩
    exact ⟨σ, hσ, h2, h3.le⟩
  · refine ⟨_, rl_last_subTile a, ?_, ?_⟩
    · show S.infl * S.len a - S.len (lastL a) ≤ S.infl * z
      rw [h]; linarith [S.len_pos (lastL a)]
    · show S.infl * z ≤ S.infl * S.len a - S.len (lastL a) + S.len (lastL a)
      rw [h]; linarith

theorem rl_subTile_mem {a : S.A} {x : ℝ} {σ : Tile S.A} (hσ : σ ∈ S.subTiles ⟨a, 0⟩) :
    (⟨σ.type, σ.pos - S.infl * x⟩ : Tile S.A) ∈ S.subTiles ⟨a, -x⟩ := by
  have := (S.mem_subTiles_shift (-x) ⟨a, 0⟩ σ).1 hσ
  simp only [mul_neg, ← sub_eq_add_neg, zero_sub] at this
  exact this

/-! ### General properties of the relations -/

theorem dis_of_iec (hi : S.IEC) : S.DIS := by
  obtain ⟨n, c, hc⟩ := hi
  have hp : 0 < S.infl ^ n := pow_pos S.infl_pos n
  refine ⟨S.len c / S.infl ^ n, div_pos (S.len_pos c) hp, fun a b X hX Y hY ha hb => ?_⟩
  have key : ∀ (d : S.A) (Z : Set (Tile S.A)), (⟨d, 0⟩ : Tile S.A) ∈ Z →
      (⟨c, 0⟩ : Tile S.A) ∈ (S.Ψ^[n]) Z := by
    intro d Z hd
    have := first_mem_iterate n (⟨d, 0⟩ : Tile S.A)
    simp only [mul_zero, hc] at this
    exact Ψ_iterate_mono n (Set.singleton_subset_iff.mpr hd) this
  refine rl_dCoinOn_of_forall fun s hs => ?_
  have h1 : 0 < S.infl ^ n * s := mul_pos hp hs.1
  have h2 : S.infl ^ n * s < S.len c := by
    have := hs.2
    rw [lt_div_iff₀ hp] at this
    linarith
  rw [← coinPt_Ψ_iterate n s]
  exact coinPt_of_mem (S.Ψ_iterate_mem_Ω hX n).1 (S.Ψ_iterate_mem_Ω hY n).1 (key a X ha)
    (key b Y hb) (by show (0 : ℝ) < _; exact h1) (by show _ < (0 : ℝ) + S.len c; linarith)

theorem rr_symm {p q : S.A × ℝ} (h : S.RR β p q) : S.RR β q p := by
  obtain ⟨hp, hq, X, hX, Y, hY, hXY, h1, h2⟩ := h
  exact ⟨hq, hp, Y, hY, X, hX, ⟨sameAddr_symm hXY.1, dCoinOn_symm hXY.2⟩, h2, h1⟩

theorem rl_rb_eq_or {p q : S.A × ℝ} (h : S.RB β p q) :
    p = q ∨ (S.InRange p ∧ S.InRange q) := by
  unfold RB at h
  induction h with
  | rel x y h => exact Or.inr ⟨h.1, h.2.1⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr h2
    · subst h2; exact Or.inr h1
    · exact Or.inr ⟨h1.1, h2.2⟩

theorem rb_inRange {p q : S.A × ℝ} (h : S.RB β p q) (hp : S.InRange p) : S.InRange q := by
  rcases rl_rb_eq_or h with rfl | h
  · exact hp
  · exact h.2

theorem fp_refl (a : S.A) : S.FP β a a :=
  ⟨1, one_pos, fun _ _ _ => Relation.EqvGen.refl _⟩

theorem lp_refl (a : S.A) : S.LP β a a :=
  ⟨1, one_pos, fun _ _ _ => Relation.EqvGen.refl _⟩

theorem fp_symm {a b : S.A} (h : S.FP β a b) : S.FP β b a := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s h1 h2 => Relation.EqvGen.symm _ _ (h s h1 h2)⟩

theorem fp_trans {a b c : S.A} (h : S.FP β a b) (h' : S.FP β b c) : S.FP β a c := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  exact ⟨min δ δ', lt_min hδ hδ', fun s h1 h2 => Relation.EqvGen.trans _ _ _
    (h s h1 (lt_of_lt_of_le h2 (min_le_left _ _))) (h' s h1 (lt_of_lt_of_le h2 (min_le_right _ _)))⟩

theorem lp_symm {a b : S.A} (h : S.LP β a b) : S.LP β b a := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s h1 h2 => Relation.EqvGen.symm _ _ (h s h1 h2)⟩

theorem lp_trans {a b c : S.A} (h : S.LP β a b) (h' : S.LP β b c) : S.LP β a c := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  exact ⟨min δ δ', lt_min hδ hδ', fun s h1 h2 => Relation.EqvGen.trans _ _ _
    (h s h1 (lt_of_lt_of_le h2 (min_le_left _ _))) (h' s h1 (lt_of_lt_of_le h2 (min_le_right _ _)))⟩

/-! ### Auxiliary lemmas: Lemma epsilon -/

/-- Two tilings containing the same tile at `⟨a, −x⟩` are densely coincident on `(0, ε₀)`. -/
theorem rl_same_tile {X X' : Set (Tile S.A)} (hX : X ∈ S.Ω) (hX' : X' ∈ S.Ω) {a : S.A}
    {x ε₀ : ℝ} (hε₀ : 0 < ε₀) (hG : ∀ b c : S.A, S.GermR ε₀ b c) (hx0 : 0 ≤ x)
    (hxl : x ≤ S.len a)
    (h1 : (⟨a, -x⟩ : Tile S.A) ∈ X) (h2 : (⟨a, -x⟩ : Tile S.A) ∈ X') :
    S.DCoinOn X X' (Set.Ioo 0 ε₀) := by
  have hpos : S.right (⟨a, -x⟩ : Tile S.A) = S.len a - x := by
    show -x + S.len a = S.len a - x; ring
  obtain ⟨σ, hσ, hσp⟩ := rl_exists_right_adj hX.1 h1
  obtain ⟨σ', hσ', hσp'⟩ := rl_exists_right_adj hX'.1 h2
  have k1 : (⟨σ.type, 0⟩ : Tile S.A) ∈ S.shift (S.len a - x) X := by
    rw [mem_shift]
    have : (⟨σ.type, 0 + (S.len a - x)⟩ : Tile S.A) = σ :=
      Tile.ext rfl (by show 0 + (S.len a - x) = σ.pos; rw [hσp, hpos, zero_add])
    rw [this]; exact hσ
  have k2 : (⟨σ'.type, 0⟩ : Tile S.A) ∈ S.shift (S.len a - x) X' := by
    rw [mem_shift]
    have : (⟨σ'.type, 0 + (S.len a - x)⟩ : Tile S.A) = σ' :=
      Tile.ext rfl (by show 0 + (S.len a - x) = σ'.pos; rw [hσp', hpos, zero_add])
    rw [this]; exact hσ'
  have hD1 := hG σ.type σ'.type _ (S.shift_mem_Ω _ hX) _ (S.shift_mem_Ω _ hX') k1 k2
  have hD2 := rl_dCoinOn_shift hD1
  rw [zero_add] at hD2
  have hD0 : S.DCoinOn X X' (Set.Ioo 0 (S.len a - x)) := rl_dCoinOn_of_forall fun s hs =>
    coinPt_of_mem hX.1 hX'.1 h1 h2 (by show -x < s; linarith [hs.1])
      (by rw [hpos]; exact hs.2)
  have hD3 := rl_dCoinOn_union (by linarith) (by linarith) hD0 hD2
  exact dCoinOn_mono isOpen_Ioo (Set.Ioo_subset_Ioo_right (by linarith)) hD3 isOpen_Ioo

/-- Lemma epsilon for one step of `R`. -/
theorem rl_rr_dcoin {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hG : ∀ b c : S.A, S.GermR ε₀ b c) {p q : S.A × ℝ}
    (h : S.RR β p q) {X Y : Set (Tile S.A)} (hX : X ∈ S.Ω) (hY : Y ∈ S.Ω)
    (h1 : (⟨p.1, -p.2⟩ : Tile S.A) ∈ X) (h2 : (⟨q.1, -q.2⟩ : Tile S.A) ∈ Y) :
    S.DCoinOn X Y (Set.Ioo 0 ε₀) := by
  obtain ⟨hp, hq, X₀, hX₀, Y₀, hY₀, hXY, k1, k2⟩ := h
  have A1 := rl_same_tile hX hX₀ hε₀ hG hp.1 hp.2 h1 k1
  have A2 := rl_same_tile hY₀ hY hε₀ hG hq.1 hq.2 k2 h2
  have A3 : S.DCoinOn X₀ Y₀ (Set.Ioo 0 ε₀) :=
    dCoinOn_mono isOpen_Ioo (Set.subset_univ _) hXY.2 isOpen_univ
  exact dCoinOn_trans hX.1 hX₀.1 hY.1 isOpen_Ioo A1
    (dCoinOn_trans hX₀.1 hY₀.1 hY.1 isOpen_Ioo A3 A2)

/-- `R̄` as a reflexive transitive closure. -/
theorem rl_rtg_of_rb {p q : S.A × ℝ} (h : S.RB β p q) : Relation.ReflTransGen (S.RR β) p q := by
  unfold RB at h
  induction h with
  | rel x y h => exact Relation.ReflTransGen.single h
  | refl x => exact Relation.ReflTransGen.refl
  | symm x y _ ih =>
    clear * - ih
    induction ih with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih' => exact Relation.ReflTransGen.head (rr_symm hbc) ih'
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem rl_rr_next {p : S.A × ℝ} {e : S.A} (h : S.RR β p (e, S.len e)) :
    ∃ e' : S.A, S.RR β p (e', 0) := by
  obtain ⟨hp, -, X, hX, Y, hY, hXY, h1, h2⟩ := h
  obtain ⟨σ, hσ, hσp⟩ := rl_exists_right_adj hY.1 h2
  refine ⟨σ.type, hp, ⟨le_rfl, (S.len_pos _).le⟩, X, hX, Y, hY, hXY, h1, ?_⟩
  have h0 : σ.pos = -S.len e + S.len e := hσp
  have : (⟨σ.type, -(0 : ℝ)⟩ : Tile S.A) = σ :=
    Tile.ext rfl (by show -(0 : ℝ) = σ.pos; rw [h0]; ring)
  show (⟨σ.type, -(0 : ℝ)⟩ : Tile S.A) ∈ Y
  rw [this]; exact hσ

theorem rl_rr_prev {p : S.A × ℝ} {e : S.A} (h : S.RR β p (e, 0)) :
    ∃ e' : S.A, S.RR β p (e', S.len e') := by
  obtain ⟨hp, -, X, hX, Y, hY, hXY, h1, h2⟩ := h
  obtain ⟨ρ, hρ, hρp⟩ := rl_exists_left_adj hY.1 h2
  refine ⟨ρ.type, hp, ⟨(S.len_pos _).le, le_rfl⟩, X, hX, Y, hY, hXY, h1, ?_⟩
  have h0 : S.right ρ = -(0 : ℝ) := hρp
  have hr : S.right ρ = ρ.pos + S.len ρ.type := rfl
  rw [neg_zero] at h0
  have : (⟨ρ.type, -S.len ρ.type⟩ : Tile S.A) = ρ :=
    Tile.ext rfl (by show -S.len ρ.type = ρ.pos; linarith)
  show (⟨ρ.type, -S.len ρ.type⟩ : Tile S.A) ∈ Y
  rw [this]; exact hρ

theorem rl_half_min3 {δ A B : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    0 < min δ (min A B) / 2 ∧ min δ (min A B) / 2 < δ ∧ min δ (min A B) / 2 < A ∧
      min δ (min A B) / 2 < B := by
  have h0 : 0 < min δ (min A B) := lt_min hδ (lt_min hA hB)
  have h1 := min_le_left δ (min A B)
  have h2 := (min_le_right δ (min A B)).trans (min_le_left A B)
  have h3 := (min_le_right δ (min A B)).trans (min_le_right A B)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Auxiliary lemmas: pieces of a cut system -/

/-- Consecutive tiles from `u₀` to `u₁`. -/
def rlTChain : List (Tile S.A) → ℝ → ℝ → Prop
  | [], u₀, u₁ => u₀ = u₁
  | σ :: l, u₀, u₁ => σ.pos = u₀ ∧ rlTChain l (S.right σ) u₁

theorem rlTChain_cons {σ : Tile S.A} {l : List (Tile S.A)} {u₀ u₁ : ℝ} :
    rlTChain (σ :: l) u₀ u₁ ↔ σ.pos = u₀ ∧ rlTChain l (S.right σ) u₁ := Iff.rfl

theorem rl_tchain_mapIdx (l : List S.A) (u : ℝ) :
    rlTChain (l.mapIdx fun k b => (⟨b, u + ((l.take k).map S.len).sum⟩ : Tile S.A)) u
      (u + (l.map S.len).sum) := by
  induction l generalizing u with
  | nil => show u = u + 0; ring
  | cons b l ih =>
    have e : (b :: l).mapIdx (fun k c => (⟨c, u + (((b :: l).take k).map S.len).sum⟩ : Tile S.A)) =
        ⟨b, u⟩ :: l.mapIdx
          (fun k c => (⟨c, (u + S.len b) + ((l.take k).map S.len).sum⟩ : Tile S.A)) := by
      rw [List.mapIdx_cons]
      congr 1
      · simp
      · congr 1
        funext k c
        simp [add_assoc]
    rw [e, rlTChain_cons]
    refine ⟨rfl, ?_⟩
    have h2 : (u + S.len b) + (l.map S.len).sum = u + ((b :: l).map S.len).sum := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [← h2]
    exact ih (u + S.len b)

theorem rl_subTiles_chain' (τ : Tile S.A) :
    rlTChain (S.subTiles τ) (S.infl * τ.pos) (S.infl * S.right τ) := by
  have := rl_tchain_mapIdx (S.sub τ.type) (S.infl * τ.pos)
  have e : S.infl * τ.pos + ((S.sub τ.type).map S.len).sum = S.infl * S.right τ := by
    rw [← S.len_sub]; simp only [right]; ring
  rw [e] at this
  exact this

theorem rl_subTiles_chain (a : S.A) : rlTChain (S.subTiles ⟨a, 0⟩) 0 (S.infl * S.len a) := by
  have := rl_subTiles_chain' (⟨a, 0⟩ : Tile S.A)
  simp only [mul_zero, right, zero_add] at this
  exact this

section CutAux

variable (K : CutSys S)

theorem rl_nxt_mem (p : K.Pc) : K.nxt p ∈ K.C p.1.1 := by
  unfold CutSys.nxt
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).1

theorem rl_lt_nxt (p : K.Pc) : p.1.2 < K.nxt p := by
  unfold CutSys.nxt
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

theorem rl_nxt_le_of (p : K.Pc) {x : ℝ} (hx : x ∈ K.C p.1.1) (h : p.1.2 < x) : K.nxt p ≤ x := by
  unfold CutSys.nxt
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hx, h⟩)

theorem rl_nxt_le_len (p : K.Pc) : K.nxt p ≤ S.len p.1.1 := (K.bounds _ _ (rl_nxt_mem K p)).2

theorem rl_plen_pos (p : K.Pc) : 0 < K.plen p := sub_pos.2 (rl_lt_nxt K p)

theorem rl_start_nonneg (p : K.Pc) : 0 ≤ p.1.2 := (K.bounds _ _ p.2.1).1

theorem rl_exists_last_piece (r : S.A) : ∃ q : K.Pc, q.1.1 = r ∧ K.nxt q = S.len r := by
  have hF : ((K.C r).filter (fun x => x < S.len r)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨K.zero_mem r, S.len_pos r⟩⟩
  set m := ((K.C r).filter (fun x => x < S.len r)).max' hF with hmdef
  have hm : m ∈ K.C r ∧ m < S.len r := Finset.mem_filter.1 (Finset.max'_mem _ hF)
  refine ⟨⟨(r, m), hm.1, hm.2⟩, rfl, ?_⟩
  apply le_antisymm (rl_nxt_le_len K _)
  by_contra hc
  replace hc := lt_of_not_ge hc
  have h1 : K.nxt ⟨(r, m), hm.1, hm.2⟩ ∈ K.C r := rl_nxt_mem K ⟨(r, m), hm.1, hm.2⟩
  have h2 : m < K.nxt ⟨(r, m), hm.1, hm.2⟩ := rl_lt_nxt K ⟨(r, m), hm.1, hm.2⟩
  have h3 : K.nxt ⟨(r, m), hm.1, hm.2⟩ ≤ m := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨h1, hc⟩)
  linarith

/-- Consecutive pieces with their positions, from `u₀` to `u₁`. -/
def rlChain : List (K.Pc × ℝ) → ℝ → ℝ → Prop
  | [], u₀, u₁ => u₀ = u₁
  | x :: l, u₀, u₁ => x.2 = u₀ ∧ rlChain l (x.2 + K.plen x.1) u₁

theorem rlChain_nil {u₀ u₁ : ℝ} : rlChain K [] u₀ u₁ ↔ u₀ = u₁ := Iff.rfl

theorem rlChain_cons {x : K.Pc × ℝ} {l : List (K.Pc × ℝ)} {u₀ u₁ : ℝ} :
    rlChain K (x :: l) u₀ u₁ ↔ x.2 = u₀ ∧ rlChain K l (x.2 + K.plen x.1) u₁ := Iff.rfl

theorem rlChain_append {l₁ l₂ : List (K.Pc × ℝ)} {u₀ u₁ u₂ : ℝ} (h₁ : rlChain K l₁ u₀ u₁)
    (h₂ : rlChain K l₂ u₁ u₂) : rlChain K (l₁ ++ l₂) u₀ u₂ := by
  induction l₁ generalizing u₀ with
  | nil => rw [rlChain_nil] at h₁; subst h₁; exact h₂
  | cons x l ih =>
    rw [rlChain_cons] at h₁
    rw [List.cons_append, rlChain_cons]
    exact ⟨h₁.1, ih h₁.2⟩

theorem rlChain_bounds {l : List (K.Pc × ℝ)} {u₀ u₁ : ℝ} (h : rlChain K l u₀ u₁) :
    u₀ ≤ u₁ ∧ ∀ x ∈ l, u₀ ≤ x.2 ∧ x.2 < u₁ := by
  induction l generalizing u₀ with
  | nil =>
    rw [rlChain_nil] at h
    exact ⟨h.le, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x l ih =>
    rw [rlChain_cons] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨k1, k2⟩ := ih h2
    have hp := rl_plen_pos K x.1
    refine ⟨by linarith, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h1.ge, by linarith⟩
    · have := k2 y hy
      exact ⟨by linarith, this.2⟩

theorem rlChain_start {l : List (K.Pc × ℝ)} {u₀ u₁ : ℝ} (h : rlChain K l u₀ u₁) :
    u₀ = u₁ ∨ ∃ x ∈ l, x.2 = u₀ := by
  cases l with
  | nil => exact Or.inl h
  | cons x l => exact Or.inr ⟨x, List.mem_cons_self, h.1⟩

/-- The pieces of a chain in a window between two chain points form a chain. -/
theorem rlChain_filter {l : List (K.Pc × ℝ)} {u₀ u₁ α γ : ℝ} (h : rlChain K l u₀ u₁)
    (h0 : u₀ ≤ α) (h1 : α ≤ γ) (_h2 : γ ≤ u₁) (hα : α = u₁ ∨ ∃ x ∈ l, x.2 = α)
    (hγ : γ = u₁ ∨ ∃ x ∈ l, x.2 = γ) :
    rlChain K (l.filter (fun x => decide (α ≤ x.2 ∧ x.2 < γ))) α γ := by
  induction l generalizing u₀ α with
  | nil =>
    rw [rlChain_nil] at h
    have e1 : α = u₁ := by
      rcases hα with e | ⟨x, hx, _⟩
      · exact e
      · exact absurd hx List.not_mem_nil
    have e2 : γ = u₁ := by
      rcases hγ with e | ⟨x, hx, _⟩
      · exact e
      · exact absurd hx List.not_mem_nil
    rw [List.filter_nil, rlChain_nil, e1, e2]
  | cons x l ih =>
    rw [rlChain_cons] at h
    obtain ⟨hx, hl⟩ := h
    obtain ⟨hb1, hb2⟩ := rlChain_bounds K hl
    have hp := rl_plen_pos K x.1
    rw [List.filter_cons]
    by_cases hc : α ≤ x.2 ∧ x.2 < γ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hc)), rlChain_cons]
      refine ⟨by linarith [hc.1], ?_⟩
      have hfl : l.filter (fun y => decide (α ≤ y.2 ∧ y.2 < γ)) =
          l.filter (fun y => decide (x.2 + K.plen x.1 ≤ y.2 ∧ y.2 < γ)) := by
        apply List.filter_congr
        intro y hy
        have := hb2 y hy
        simp only [decide_eq_decide]
        constructor <;> rintro ⟨k1, k2⟩ <;> exact ⟨by linarith, k2⟩
      rw [hfl]
      refine ih hl le_rfl ?_ (rlChain_start K hl) ?_
      · rcases hγ with e | ⟨y, hy, e⟩
        · rw [e]; exact hb1
        · rcases List.mem_cons.1 hy with rfl | hy
          · linarith [hc.2]
          · rw [← e]; exact (hb2 y hy).1
      · rcases hγ with e | ⟨y, hy, e⟩
        · exact Or.inl e
        · rcases List.mem_cons.1 hy with rfl | hy
          · linarith [hc.2]
          · exact Or.inr ⟨y, hy, e⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hc))]
      by_cases hαx : α ≤ x.2
      · have e2 : γ ≤ x.2 := by
          by_contra hh
          exact hc ⟨hαx, lt_of_not_ge hh⟩
        have e3 : γ = α := by linarith
        have : l.filter (fun y => decide (α ≤ y.2 ∧ y.2 < γ)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hb2 y hy
          simp only [decide_eq_true_eq, not_and, not_lt]
          intro _
          linarith
        rw [this, rlChain_nil]
        exact e3.symm
      · replace hαx := lt_of_not_ge hαx
        refine ih hl ?_ h1 ?_ ?_
        · rcases hα with e | ⟨y, hy, e⟩
          · rw [e]; exact hb1
          · rcases List.mem_cons.1 hy with rfl | hy
            · linarith
            · rw [← e]; exact (hb2 y hy).1
        · rcases hα with e | ⟨y, hy, e⟩
          · exact Or.inl e
          · rcases List.mem_cons.1 hy with rfl | hy
            · linarith
            · exact Or.inr ⟨y, hy, e⟩
        · rcases hγ with e | ⟨y, hy, e⟩
          · exact Or.inl e
          · rcases List.mem_cons.1 hy with rfl | hy
            · linarith
            · exact Or.inr ⟨y, hy, e⟩

theorem rl_pcs_aux (b : S.A) (w : ℝ) : ∀ (l : List ℝ) (H : ∀ x ∈ l, x ∈ K.C b ∧ x < S.len b),
    l.Pairwise (· < ·) →
    (∀ y ∈ K.C b, y < S.len b → l.head?.getD (S.len b) ≤ y → y ∈ l) →
    rlChain K ((l.pmap (fun x hx => (⟨(b, x), hx⟩ : K.Pc)) H).map (fun q => (q, w + q.1.2)))
      (w + l.head?.getD (S.len b)) (w + S.len b)
  | [], _, _, _ => rfl
  | x :: l, H, hs, hcomp => by
    have hx := H x List.mem_cons_self
    have hl : ∀ y ∈ l, x < y := (List.pairwise_cons.1 hs).1
    have hu : l.head?.getD (S.len b) ∈ K.C b ∧ x < l.head?.getD (S.len b) ∧
        l.head?.getD (S.len b) ≤ S.len b := by
      cases l with
      | nil => exact ⟨K.len_mem b, hx.2, le_rfl⟩
      | cons y l =>
        have hy := H y (by simp)
        exact ⟨hy.1, hl y (by simp), hy.2.le⟩
    have hmin : ∀ y ∈ l, l.head?.getD (S.len b) ≤ y := by
      cases l with
      | nil => intro y hy; exact absurd hy List.not_mem_nil
      | cons z l =>
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact ((List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 y hy).le
    have hnxt : K.nxt ⟨(b, x), hx⟩ = l.head?.getD (S.len b) := by
      apply le_antisymm (rl_nxt_le_of K _ hu.1 hu.2.1)
      have n1 : K.nxt ⟨(b, x), hx⟩ ∈ K.C b := rl_nxt_mem K ⟨(b, x), hx⟩
      have n2 : x < K.nxt ⟨(b, x), hx⟩ := rl_lt_nxt K ⟨(b, x), hx⟩
      by_cases hlt : K.nxt ⟨(b, x), hx⟩ < S.len b
      · have hm := hcomp _ n1 hlt n2.le
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h (ne_of_gt n2)
        · exact hmin _ h
      · replace hlt := le_of_not_gt hlt
        linarith [hu.2.2]
    simp only [List.pmap_cons]
    refine ⟨rfl, ?_⟩
    have ih := rl_pcs_aux b w l (fun y hy => H y (List.mem_cons_of_mem _ hy))
      (List.pairwise_cons.1 hs).2 (fun y hy1 hy2 hy3 => by
        have := hcomp y hy1 hy2 (by show x ≤ y; linarith [hu.2.1])
        rcases List.mem_cons.1 this with h | h
        · exfalso; rw [h] at hy3; linarith [hu.2.1]
        · exact h)
    have e : w + x + K.plen ⟨(b, x), hx⟩ = w + l.head?.getD (S.len b) := by
      unfold CutSys.plen; rw [hnxt]; ring
    convert ih using 2

theorem rl_pcs_chain (b : S.A) (w : ℝ) :
    rlChain K ((K.pcs b).map (fun q => (q, w + q.1.2))) w (w + S.len b) := by
  have hs : (((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·)).Pairwise (· < ·) :=
    (Finset.sortedLT_sort _).pairwise
  have h0 : (0 : ℝ) ∈ ((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·) :=
    (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨K.zero_mem b, S.len_pos b⟩)
  have hhead : (((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·)).head?.getD (S.len b) = 0 := by
    generalize hL : ((K.C b).filter (fun x => x < S.len b)).sort (· ≤ ·) = L at hs h0
    cases L with
    | nil => exact absurd h0 List.not_mem_nil
    | cons y l =>
      show y = 0
      have hy : y ∈ (K.C b).filter (fun x => x < S.len b) := (Finset.mem_sort (· ≤ ·)).1
        (by rw [hL]; exact List.mem_cons_self)
      have hy0 := (K.bounds b y (Finset.mem_filter.1 hy).1).1
      rcases List.mem_cons.1 h0 with h | h
      · exact h.symm
      · have := (List.pairwise_cons.1 hs).1 0 h
        linarith
  have := rl_pcs_aux K b w _ (K.mem_pcs_aux b) hs
    (fun y hy1 hy2 _ => (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨hy1, hy2⟩))
  rw [hhead, add_zero] at this
  exact this

theorem rl_flatMap_chain {ts : List (Tile S.A)} {u₀ u₁ : ℝ} (h : rlTChain ts u₀ u₁) :
    rlChain K (ts.flatMap (fun σ => (K.pcs σ.type).map (fun q => (q, σ.pos + q.1.2)))) u₀ u₁ := by
  induction ts generalizing u₀ with
  | nil => exact h
  | cons σ ts ih =>
    rw [rlTChain_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.flatMap_cons]
    apply rlChain_append K _ (ih h2)
    rw [← h1]
    exact rl_pcs_chain K σ.type σ.pos

theorem rl_allP_chain (a : S.A) : rlChain K (K.allP a) 0 (S.infl * S.len a) :=
  rl_flatMap_chain K (rl_subTiles_chain a)

theorem rl_mem_allP {a : S.A} {e : K.Pc × ℝ} (h : e ∈ K.allP a) :
    ∃ σ ∈ S.subTiles ⟨a, 0⟩, e.1.1.1 = σ.type ∧ e.2 = σ.pos + e.1.1.2 := by
  unfold CutSys.allP at h
  obtain ⟨σ, hσ, he⟩ := List.mem_flatMap.1 h
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 he
  unfold CutSys.pcs at hπ
  obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hπ
  exact ⟨σ, hσ, rfl, rfl⟩

theorem rl_mem_allP_of {a : S.A} {σ : Tile S.A} (hσ : σ ∈ S.subTiles ⟨a, 0⟩) {x : ℝ}
    (hx : x ∈ K.C σ.type) (hxl : x < S.len σ.type) : ∃ e ∈ K.allP a, e.2 = σ.pos + x := by
  refine ⟨(⟨(σ.type, x), hx, hxl⟩, σ.pos + x), ?_, rfl⟩
  unfold CutSys.allP
  refine List.mem_flatMap.2 ⟨σ, hσ, List.mem_map.2 ⟨⟨(σ.type, x), hx, hxl⟩, ?_, rfl⟩⟩
  unfold CutSys.pcs
  exact List.mem_pmap.2 ⟨x, (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨hx, hxl⟩), rfl⟩

theorem rl_chain_point (a : S.A) {x : ℝ} (hx : x ∈ K.C a) :
    S.infl * x = S.infl * S.len a ∨ ∃ e ∈ K.allP a, e.2 = S.infl * x := by
  have hb := K.bounds a x hx
  rcases hb.2.lt_or_eq with hlt | heq
  · right
    have hi := S.infl_pos
    obtain ⟨σ, ⟨hσ, h1, h2⟩, -⟩ := S.existsUnique_subTile ⟨a, 0⟩ (S.infl * x)
      ⟨by show S.infl * 0 ≤ _; nlinarith [hb.1],
       by show _ < S.infl * (0 + S.len a); rw [zero_add]; nlinarith⟩
    have hc := K.inv a x hx σ hσ h1 h2.le
    have hcl : S.infl * x - σ.pos < S.len σ.type := by
      have : S.right σ = σ.pos + S.len σ.type := rfl
      linarith
    obtain ⟨e, he, he2⟩ := rl_mem_allP_of K hσ hc hcl
    exact ⟨e, he, by rw [he2]; ring⟩
  · left; rw [heq]

theorem rl_window_chain (p : K.Pc) :
    rlChain K ((K.allP p.1.1).filter
      (fun qu => decide (S.infl * p.1.2 ≤ qu.2 ∧ qu.2 < S.infl * K.nxt p)))
      (S.infl * p.1.2) (S.infl * K.nxt p) := by
  have hi := S.infl_pos
  have h0 := rl_start_nonneg K p
  have h1 := rl_lt_nxt K p
  have h2 := rl_nxt_le_len K p
  exact rlChain_filter K (rl_allP_chain K p.1.1) (by nlinarith) (by nlinarith) (by nlinarith)
    (rl_chain_point K p.1.1 p.2.1) (rl_chain_point K p.1.1 (rl_nxt_mem K p))

/-- Two chains of the same length whose pieces at equal relative positions are related (by a
relation preserving lengths) are related piecewise. -/
theorem rl_forall₂_of_chains (R : K.Pc → K.Pc → Prop)
    (hR : ∀ π π', R π π' → K.plen π = K.plen π') :
    ∀ (L₁ L₂ : List (K.Pc × ℝ)) (α₁ α₂ β₁ β₂ : ℝ), rlChain K L₁ α₁ β₁ → rlChain K L₂ α₂ β₂ →
      β₁ - α₁ = β₂ - α₂ → (∀ x₁ ∈ L₁, ∀ x₂ ∈ L₂, x₁.2 - α₁ = x₂.2 - α₂ → R x₁.1 x₂.1) →
      List.Forall₂ R (L₁.map Prod.fst) (L₂.map Prod.fst)
  | [], [], _, _, _, _, _, _, _, _ => List.Forall₂.nil
  | [], x₂ :: L₂, α₁, α₂, β₁, β₂, h₁, h₂, he, _ => by
    exfalso
    rw [rlChain_nil] at h₁
    rw [rlChain_cons] at h₂
    have := (rlChain_bounds K h₂.2).1
    have := rl_plen_pos K x₂.1
    linarith [h₂.1]
  | x₁ :: L₁, [], α₁, α₂, β₁, β₂, h₁, h₂, he, _ => by
    exfalso
    rw [rlChain_nil] at h₂
    rw [rlChain_cons] at h₁
    have := (rlChain_bounds K h₁.2).1
    have := rl_plen_pos K x₁.1
    linarith [h₁.1]
  | x₁ :: L₁, x₂ :: L₂, α₁, α₂, β₁, β₂, h₁, h₂, he, hR' => by
    rw [rlChain_cons] at h₁ h₂
    have hr : R x₁.1 x₂.1 := hR' x₁ List.mem_cons_self x₂ List.mem_cons_self
      (by rw [h₁.1, h₂.1, sub_self, sub_self])
    have hl := hR _ _ hr
    rw [List.map_cons, List.map_cons]
    refine List.Forall₂.cons hr (rl_forall₂_of_chains R hR L₁ L₂ _ _ β₁ β₂ h₁.2 h₂.2
      (by rw [hl]; linarith [h₁.1, h₂.1]) ?_)
    intro y₁ hy₁ y₂ hy₂ hy
    exact hR' y₁ (List.mem_cons_of_mem _ hy₁) y₂ (List.mem_cons_of_mem _ hy₂)
      (by rw [hl] at hy; linarith [h₁.1, h₂.1])

end CutAux

section Pisot

variable (hS : S.IsPisotOver β)
include hS

theorem rl_exists_mem_Ω (a : S.A) (u : ℝ) : ∃ X ∈ S.Ω, (⟨a, u⟩ : Tile S.A) ∈ X := by
  obtain ⟨X₀, hX₀⟩ := nonempty_Ω hS.prim
  obtain ⟨t, ht⟩ := exists_supertile_occurrence hS.prim hX₀ 0 a
  have h1 : (⟨a, t⟩ : Tile S.A) ∈ X₀ := ht (by
    rw [mem_tr]
    show (⟨a, t - t⟩ : Tile S.A) ∈ (S.Ψ^[0]) {⟨a, 0⟩}
    rw [sub_self]
    exact Set.mem_singleton _)
  refine ⟨S.shift (t - u) X₀, S.shift_mem_Ω _ hX₀, ?_⟩
  rw [mem_shift]
  have : (⟨a, u + (t - u)⟩ : Tile S.A) = ⟨a, t⟩ := by congr 1; ring
  rw [this]
  exact h1

theorem rr_refl {p : S.A × ℝ} (hp : S.InRange p) : S.RR β p p := by
  obtain ⟨X, hX, h⟩ := rl_exists_mem_Ω hS p.1 (-p.2)
  exact ⟨hp, hp, X, hX, X, hX, sEq_refl hS hX, h, h⟩

theorem rr_adj {a b : S.A} (h : S.Legal2 a b) : S.RR β (a, S.len a) (b, 0) := by
  obtain ⟨n, c, t, h1, h2⟩ := h
  obtain ⟨X₀, hX₀⟩ := nonempty_Ω hS.prim
  obtain ⟨t', ht'⟩ := exists_supertile_occurrence hS.prim hX₀ n c
  have k1 : (⟨a, t - S.len a + t'⟩ : Tile S.A) ∈ X₀ := ht' (by
    rw [mem_tr]
    show (⟨a, t - S.len a + t' - t'⟩ : Tile S.A) ∈ S.ST n c
    rw [add_sub_cancel_right]; exact h1)
  have k2 : (⟨b, t + t'⟩ : Tile S.A) ∈ X₀ := ht' (by
    rw [mem_tr]
    show (⟨b, t + t' - t'⟩ : Tile S.A) ∈ S.ST n c
    rw [add_sub_cancel_right]; exact h2)
  have hX := S.shift_mem_Ω (t + t') hX₀
  refine ⟨⟨(S.len_pos a).le, le_rfl⟩, ⟨le_rfl, (S.len_pos b).le⟩, _, hX, _, hX,
    sEq_refl hS hX, ?_, ?_⟩
  · show (⟨a, -S.len a + (t + t')⟩ : Tile S.A) ∈ X₀
    have : (⟨a, -S.len a + (t + t')⟩ : Tile S.A) = ⟨a, t - S.len a + t'⟩ := by congr 1; ring
    rw [this]; exact k1
  · show (⟨b, -0 + (t + t')⟩ : Tile S.A) ∈ X₀
    have : (⟨b, -0 + (t + t')⟩ : Tile S.A) = ⟨b, t + t'⟩ := by congr 1; ring
    rw [this]; exact k2

/-- Sliding: `R` is invariant under translation as long as both points stay in range. -/
theorem rr_slide {p q : S.A × ℝ} (h : S.RR β p q) {t : ℝ} (hp : S.InRange (p.1, p.2 - t))
    (hq : S.InRange (q.1, q.2 - t)) : S.RR β (p.1, p.2 - t) (q.1, q.2 - t) := by
  obtain ⟨-, -, X, hX, Y, hY, hXY, h1, h2⟩ := h
  refine ⟨hp, hq, S.shift (-t) X, S.shift_mem_Ω _ hX, S.shift (-t) Y, S.shift_mem_Ω _ hY,
    sEq_shift hS hXY (-t), ?_, ?_⟩
  · show (⟨p.1, -(p.2 - t) + -t⟩ : Tile S.A) ∈ X
    have : (⟨p.1, -(p.2 - t) + -t⟩ : Tile S.A) = ⟨p.1, -p.2⟩ := by congr 1; ring
    rw [this]; exact h1
  · show (⟨q.1, -(q.2 - t) + -t⟩ : Tile S.A) ∈ Y
    have : (⟨q.1, -(q.2 - t) + -t⟩ : Tile S.A) = ⟨q.1, -q.2⟩ := by congr 1; ring
    rw [this]; exact h2

/-- Invariance under the substitution, for any choice of subtiles. -/
theorem rr_Ψ {a b : S.A} {x y : ℝ} (h : S.RR β (a, x) (b, y)) {σ σ' : Tile S.A}
    (hσ : σ ∈ S.subTiles ⟨a, 0⟩) (hσ' : σ' ∈ S.subTiles ⟨b, 0⟩) (h1 : σ.pos ≤ S.infl * x)
    (h2 : S.infl * x ≤ S.right σ) (h3 : σ'.pos ≤ S.infl * y) (h4 : S.infl * y ≤ S.right σ') :
    S.RR β (σ.type, S.infl * x - σ.pos) (σ'.type, S.infl * y - σ'.pos) := by
  obtain ⟨-, -, X, hX, Y, hY, hXY, k1, k2⟩ := h
  have e2 : S.right σ = σ.pos + S.len σ.type := rfl
  have e4 : S.right σ' = σ'.pos + S.len σ'.type := rfl
  refine ⟨⟨by show (0 : ℝ) ≤ _; linarith, by show _ ≤ S.len σ.type; linarith⟩,
    ⟨by show (0 : ℝ) ≤ _; linarith, by show _ ≤ S.len σ'.type; linarith⟩,
    S.Ψ X, S.Ψ_mem_Ω hX, S.Ψ Y, S.Ψ_mem_Ω hY, sEq_Ψ hS hXY, ?_, ?_⟩
  · show (⟨σ.type, -(S.infl * x - σ.pos)⟩ : Tile S.A) ∈ S.Ψ X
    rw [neg_sub]
    exact ⟨⟨a, -x⟩, k1, rl_subTile_mem hσ⟩
  · show (⟨σ'.type, -(S.infl * y - σ'.pos)⟩ : Tile S.A) ∈ S.Ψ Y
    rw [neg_sub]
    exact ⟨⟨b, -y⟩, k2, rl_subTile_mem hσ'⟩

theorem rb_Ψ {a b : S.A} {x y : ℝ} (h : S.RB β (a, x) (b, y)) (hx : S.InRange (a, x))
    {σ σ' : Tile S.A} (hσ : σ ∈ S.subTiles ⟨a, 0⟩) (hσ' : σ' ∈ S.subTiles ⟨b, 0⟩)
    (h1 : σ.pos ≤ S.infl * x) (h2 : S.infl * x ≤ S.right σ) (h3 : σ'.pos ≤ S.infl * y)
    (h4 : S.infl * y ≤ S.right σ') :
    S.RB β (σ.type, S.infl * x - σ.pos) (σ'.type, S.infl * y - σ'.pos) := by
  have key : ∀ p q : S.A × ℝ, S.RB β p q → S.InRange p → ∀ σ σ' : Tile S.A,
      σ ∈ S.subTiles ⟨p.1, 0⟩ → σ' ∈ S.subTiles ⟨q.1, 0⟩ → σ.pos ≤ S.infl * p.2 →
      S.infl * p.2 ≤ S.right σ → σ'.pos ≤ S.infl * q.2 → S.infl * q.2 ≤ S.right σ' →
      S.RB β (σ.type, S.infl * p.2 - σ.pos) (σ'.type, S.infl * q.2 - σ'.pos) := by
    intro p q hpq
    unfold RB at hpq
    induction hpq with
    | rel p q h =>
      intro _ σ σ' hσ hσ' h1 h2 h3 h4
      exact Relation.EqvGen.rel _ _ (rr_Ψ hS h hσ hσ' h1 h2 h3 h4)
    | refl p =>
      intro hp σ σ' hσ hσ' h1 h2 h3 h4
      exact Relation.EqvGen.rel _ _ (rr_Ψ hS (rr_refl hS hp) hσ hσ' h1 h2 h3 h4)
    | symm p q hpq ih =>
      intro hq σ σ' hσ hσ' h1 h2 h3 h4
      exact Relation.EqvGen.symm _ _
        (ih (rb_inRange (Relation.EqvGen.symm _ _ hpq) hq) σ' σ hσ' hσ h3 h4 h1 h2)
    | trans p q r hpq _ ih1 ih2 =>
      intro hp σ σ' hσ hσ' h1 h2 h3 h4
      have hq : S.InRange q := rb_inRange hpq hp
      obtain ⟨ρ, hρ, k1, k2⟩ := rl_exists_cover_subTile q.1 hq.1 hq.2
      exact Relation.EqvGen.trans _ _ _ (ih1 hp σ ρ hσ hρ h1 h2 k1 k2)
        (ih2 hq ρ σ' hρ hσ' k1 k2 h3 h4)
  exact key (a, x) (b, y) h hx σ σ' hσ hσ' h1 h2 h3 h4

theorem fp_firstL {a b : S.A} (h : S.FP β a b) : S.FP β (firstL a) (firstL b) := by
  obtain ⟨δ, hδ, h⟩ := h
  have hi := S.infl_pos
  refine ⟨min (S.infl * min δ (S.len a)) (min (S.len (firstL a)) (S.len (firstL b))),
    lt_min (mul_pos hi (lt_min hδ (S.len_pos a))) (lt_min (S.len_pos _) (S.len_pos _)),
    fun s h1 h2 => ?_⟩
  have e1 : s < S.infl * min δ (S.len a) := lt_of_lt_of_le h2 (min_le_left _ _)
  have e2 : s < S.len (firstL a) :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : s < S.len (firstL b) :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  have hs' : S.infl * (s / S.infl) = s := mul_div_cancel₀ _ hi.ne'
  have hs0 : 0 < s / S.infl := div_pos h1 hi
  have hsδ : s / S.infl < min δ (S.len a) := by rw [div_lt_iff₀ hi]; linarith
  have := rb_Ψ hS (h (s / S.infl) hs0 (lt_of_lt_of_le hsδ (min_le_left _ _)))
    ⟨hs0.le, (lt_of_lt_of_le hsδ (min_le_right _ _)).le⟩ (rl_first_subTile a)
    (rl_first_subTile b) (by show (0 : ℝ) ≤ _; linarith)
    (by show _ ≤ (0 : ℝ) + _; linarith) (by show (0 : ℝ) ≤ _; linarith)
    (by show _ ≤ (0 : ℝ) + _; linarith)
  simpa only [hs', sub_zero] using this

theorem lp_lastL {a b : S.A} (h : S.LP β a b) : S.LP β (lastL a) (lastL b) := by
  obtain ⟨δ, hδ, h⟩ := h
  have hi := S.infl_pos
  refine ⟨min (S.infl * min δ (S.len a)) (min (S.len (lastL a)) (S.len (lastL b))),
    lt_min (mul_pos hi (lt_min hδ (S.len_pos a))) (lt_min (S.len_pos _) (S.len_pos _)),
    fun s h1 h2 => ?_⟩
  have e1 : s < S.infl * min δ (S.len a) := lt_of_lt_of_le h2 (min_le_left _ _)
  have e2 : s < S.len (lastL a) :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : s < S.len (lastL b) :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  have hs' : S.infl * (s / S.infl) = s := mul_div_cancel₀ _ hi.ne'
  have hs0 : 0 < s / S.infl := div_pos h1 hi
  have hsδ : s / S.infl < min δ (S.len a) := by rw [div_lt_iff₀ hi]; linarith
  have hsa := lt_of_lt_of_le hsδ (min_le_right _ _)
  have := rb_Ψ hS (h (s / S.infl) hs0 (lt_of_lt_of_le hsδ (min_le_left _ _)))
    ⟨by linarith, by linarith⟩ (rl_last_subTile a) (rl_last_subTile b)
    (by show _ ≤ S.infl * (S.len a - s / S.infl); rw [mul_sub, hs']; linarith)
    (by show S.infl * (S.len a - s / S.infl) ≤ _ + _; rw [mul_sub, hs']; linarith)
    (by show _ ≤ S.infl * (S.len b - s / S.infl); rw [mul_sub, hs']; linarith)
    (by show S.infl * (S.len b - s / S.infl) ≤ _ + _; rw [mul_sub, hs']; linarith)
  have ea : S.infl * (S.len a - s / S.infl) - (S.infl * S.len a - S.len (lastL a)) =
      S.len (lastL a) - s := by rw [mul_sub, hs']; ring
  have eb : S.infl * (S.len b - s / S.infl) - (S.infl * S.len b - S.len (lastL b)) =
      S.len (lastL b) - s := by rw [mul_sub, hs']; ring
  rw [ea, eb] at this
  exact this

theorem rb_sub_mem_ZB {p q : S.A × ℝ} (h : S.RB β p q) : p.2 - q.2 ∈ ZB β := by
  unfold RB at h
  induction h with
  | rel p q h =>
    obtain ⟨-, -, X, -, Y, -, ⟨⟨x, ω, hXa, hYa⟩, -⟩, h1, h2⟩ := h
    have k1 : -p.2 - x ∈ ZB β := (hXa _ h1).1
    have k2 : -q.2 - x ∈ ZB β := (hYa _ h2).1
    have : p.2 - q.2 = (-q.2 - x) - (-p.2 - x) := by ring
    rw [this]
    exact sub_mem k2 k1
  | refl p => rw [sub_self]; exact zero_mem _
  | symm p q _ ih => rw [← neg_sub]; exact neg_mem ih
  | trans p q r _ _ ih1 ih2 =>
    have : p.2 - r.2 = (p.2 - q.2) + (q.2 - r.2) := by ring
    rw [this]
    exact add_mem ih1 ih2

theorem zero_mem_cuts (a : S.A) : (0 : ℝ) ∈ S.cuts β a :=
  ⟨a, Or.inl (Relation.EqvGen.refl _)⟩

theorem len_mem_cuts (a : S.A) : S.len a ∈ S.cuts β a :=
  ⟨a, Or.inr (Relation.EqvGen.refl _)⟩

theorem cuts_bounds {a : S.A} {x : ℝ} (hx : x ∈ S.cuts β a) : 0 ≤ x ∧ x ≤ S.len a := by
  obtain ⟨b, h | h⟩ := hx
  · exact rb_inRange (Relation.EqvGen.symm _ _ h) ⟨le_rfl, (S.len_pos b).le⟩
  · exact rb_inRange (Relation.EqvGen.symm _ _ h) ⟨(S.len_pos b).le, le_rfl⟩

theorem cuts_mem_ZB {a : S.A} {x : ℝ} (hx : x ∈ S.cuts β a) : x ∈ ZB β := by
  obtain ⟨b, h | h⟩ := hx
  · have := rb_sub_mem_ZB hS h
    simpa using this
  · have h1 : x - S.len b ∈ ZB β := rb_sub_mem_ZB hS h
    have : x = (x - S.len b) + S.len b := by ring
    rw [this]
    exact add_mem h1 (hS.len_mem b)

theorem cuts_inv {a : S.A} {x : ℝ} (hx : x ∈ S.cuts β a) {σ : Tile S.A}
    (hσ : σ ∈ S.subTiles ⟨a, 0⟩) (h1 : σ.pos ≤ S.infl * x) (h2 : S.infl * x ≤ S.right σ) :
    S.infl * x - σ.pos ∈ S.cuts β σ.type := by
  have hxr := cuts_bounds hS hx
  obtain ⟨b, h | h⟩ := hx
  · refine ⟨firstL b, Or.inl ?_⟩
    have := rb_Ψ hS h hxr hσ (rl_first_subTile b) h1 h2 (by show (0 : ℝ) ≤ S.infl * 0; simp)
      (by show S.infl * 0 ≤ (0 : ℝ) + _; simp [(S.len_pos _).le])
    simpa only [mul_zero, sub_zero] using this
  · refine ⟨lastL b, Or.inr ?_⟩
    have := rb_Ψ hS h hxr hσ (rl_last_subTile b) h1 h2
      (by show _ - _ ≤ S.infl * S.len b; linarith [S.len_pos (lastL b)])
      (by show S.infl * S.len b ≤ _ - _ + _; linarith)
    have e : S.infl * S.len b - (S.infl * S.len b - S.len (lastL b)) = S.len (lastL b) := by ring
    rw [e] at this
    exact this

theorem cuts_rb {a b : S.A} {x y : ℝ} (hx : x ∈ S.cuts β a) (h : S.RB β (a, x) (b, y)) :
    y ∈ S.cuts β b := by
  obtain ⟨c, h' | h'⟩ := hx
  · exact ⟨c, Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')⟩
  · exact ⟨c, Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h')⟩

/-- Barge, arXiv:1403.7826, Lemma 3.5 (mirrored): related points have densely coincident
tilings to the right. -/
theorem exists_eps (hD : S.DIS) : ∃ ε > 0, ∀ p q : S.A × ℝ, S.RB β p q → S.InRange p →
    ∀ X ∈ S.Ω, ∀ Y ∈ S.Ω, (⟨p.1, -p.2⟩ : Tile S.A) ∈ X → (⟨q.1, -q.2⟩ : Tile S.A) ∈ Y →
      S.DCoinOn X Y (Set.Ioo 0 ε) := by
  obtain ⟨ε₀, hε₀, hG⟩ := hD
  refine ⟨ε₀, hε₀, fun p q hpq => ?_⟩
  unfold RB at hpq
  induction hpq with
  | rel p q h =>
    intro _ X hX Y hY h1 h2
    exact rl_rr_dcoin hε₀ hG h hX hY h1 h2
  | refl p =>
    intro hp X hX Y hY h1 h2
    exact rl_same_tile hX hY hε₀ hG hp.1 hp.2 h1 h2
  | symm p q h ih =>
    intro hq X hX Y hY h1 h2
    exact dCoinOn_symm (ih (rb_inRange (Relation.EqvGen.symm _ _ h) hq) Y hY X hX h2 h1)
  | trans p q r h _ ih1 ih2 =>
    intro hp X hX Y hY h1 h2
    obtain ⟨Z, hZ, hz⟩ := rl_exists_mem_Ω hS q.1 (-q.2)
    exact dCoinOn_trans hX.1 hZ.1 hY.1 isOpen_Ioo (ih1 hp X hX Z hZ h1 hz)
      (ih2 (rb_inRange h hp) Z hZ Y hY hz h2)

/-- Sliding for `R̄`: as long as every point of the class stays in range. -/
theorem rl_rb_slide {p q : S.A × ℝ} (h : S.RB β p q) (t : ℝ)
    (hr : ∀ m, S.RB β p m → S.InRange (m.1, m.2 - t)) :
    S.RB β (p.1, p.2 - t) (q.1, q.2 - t) := by
  revert hr
  unfold RB at h
  induction h with
  | rel p q h =>
    intro hr
    exact Relation.EqvGen.rel _ _
      (rr_slide hS h (hr p (Relation.EqvGen.refl _)) (hr q (Relation.EqvGen.rel _ _ h)))
  | refl p => intro _; exact Relation.EqvGen.refl _
  | symm p q h ih =>
    intro hr
    exact Relation.EqvGen.symm _ _
      (ih fun m hm => hr m (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hm))
  | trans p q r h1 h2 ih1 ih2 =>
    intro hr
    exact Relation.EqvGen.trans _ _ _ (ih1 hr)
      (ih2 fun m hm => hr m (Relation.EqvGen.trans _ _ _ h1 hm))

/-- An infinite set of pairwise related points of one type gives the hypothesis `Star`. -/
theorem rl_star {ε : ℝ} (hε : 0 < ε)
    (hE : ∀ p q : S.A × ℝ, S.RB β p q → S.InRange p → ∀ X ∈ S.Ω, ∀ Y ∈ S.Ω,
      (⟨p.1, -p.2⟩ : Tile S.A) ∈ X → (⟨q.1, -q.2⟩ : Tile S.A) ∈ Y →
        S.DCoinOn X Y (Set.Ioo 0 ε))
    (j : S.A) {Y : Set ℝ} (hY : Y.Infinite) (hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ S.len j)
    (hrel : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, S.RB β (j, y₁) (j, y₂)) : S.Star := by
  set e := hY.natEmbedding
  set w : ℕ → ℝ := fun n => (e n : ℝ) with hwdef
  have hw : ∀ n, w n ∈ Y := fun n => (e n).2
  have hwinj : Function.Injective w := fun m n h => e.injective (Subtype.ext h)
  obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S.len j)).tendsto_subseq
    (x := w) (fun n => ⟨(hYr _ (hw n)).1, (hYr _ (hw n)).2⟩)
  have hvinj : Function.Injective (w ∘ φ) := hwinj.comp hφ.injective
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → |(w ∘ φ) n - y| < ε / 3 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) hη
    exact ⟨N, fun n hn => by have := hN n hn; rwa [Real.dist_eq] at this⟩
  obtain ⟨X', hX', hj⟩ := rl_exists_mem_Ω hS j 0
  obtain ⟨L, hL0, hL⟩ := exists_len_le (S := S)
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (2 * L / (ε / 3)) S.one_lt_infl
  have hps : 0 < S.infl ^ s := pow_pos S.infl_pos s
  have hsη : 2 * L < S.infl ^ s * (ε / 3) := by rwa [div_lt_iff₀ hη] at hs
  have hΨX' := S.Ψ_iterate_mem_Ω hX' s
  obtain ⟨τ, ⟨hτ, hτ1, hτ2⟩, -⟩ := hΨX'.1 (S.infl ^ s * (y + ε / 3) + L)
  have hτl := hL τ.type
  have hτr : S.right τ = τ.pos + S.len τ.type := rfl
  have hτA : S.infl ^ s * (y + ε / 3) < τ.pos := by linarith
  have hτB : S.right τ < S.infl ^ s * (y + 2 * (ε / 3)) := by linarith
  refine ⟨τ.type, fun m => S.infl ^ s * ((w ∘ φ) (m + N) - (w ∘ φ) (m + N + 1)), ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun m => (w ∘ φ) (m + N)) atTop (𝓝 y) :=
      hlim.comp (tendsto_add_atTop_nat N)
    have h2 : Tendsto (fun m => (w ∘ φ) (m + N + 1)) atTop (𝓝 y) :=
      hlim.comp (tendsto_add_atTop_nat (N + 1))
    have := (h1.sub h2).const_mul (S.infl ^ s)
    simpa using this
  · intro m h
    rcases mul_eq_zero.1 h with h | h
    · exact hps.ne' h
    · have := hvinj (sub_eq_zero.1 h)
      omega
  · intro m X'' hX'' Y'' hY'' ha hb
    beta_reduce at hb ⊢
    have hy₁ : |(w ∘ φ) (m + N) - y| < ε / 3 := hN _ (by omega)
    have hy₁Y : (w ∘ φ) (m + N) ∈ Y := hw _
    have hy₂Y : (w ∘ φ) (m + N + 1) ∈ Y := hw _
    set y₁ := (w ∘ φ) (m + N) with hy₁def
    set y₂ := (w ∘ φ) (m + N + 1) with hy₂def
    have hW : S.shift y₁ (S.shift (y₂ - y₁) X') = S.shift y₂ X' := by
      rw [shift_shift]; congr 1; ring
    have hE' := hE (j, y₁) (j, y₂) (hrel _ hy₁Y _ hy₂Y) (hYr _ hy₁Y) (S.shift y₁ X')
      (S.shift_mem_Ω _ hX') (S.shift y₂ X') (S.shift_mem_Ω _ hX')
      (by show (⟨j, -y₁ + y₁⟩ : Tile S.A) ∈ X'; rw [neg_add_cancel]; exact hj)
      (by show (⟨j, -y₂ + y₂⟩ : Tile S.A) ∈ X'; rw [neg_add_cancel]; exact hj)
    rw [← hW] at hE'
    have hD1 := rl_dCoinOn_shift hE'
    rw [zero_add] at hD1
    set W := S.shift (y₂ - y₁) X' with hWdef
    have hWΩ : W ∈ S.Ω := S.shift_mem_Ω _ hX'
    have hcoin : ∀ u, S.CoinPt X' W u ↔ S.CoinPt (S.shift τ.pos ((S.Ψ^[s]) X'))
        (S.shift τ.pos ((S.Ψ^[s]) W)) (S.infl ^ s * u + -τ.pos) := by
      intro u
      rw [coinPt_shift, neg_add_cancel_right, coinPt_Ψ_iterate]
    set xm := S.infl ^ s * (y₁ - y₂) with hxm
    have hD2 : S.DCoinOn (S.shift τ.pos ((S.Ψ^[s]) X')) (S.shift τ.pos ((S.Ψ^[s]) W))
        (Set.Ioo (max 0 xm) (min (S.len τ.type) (S.len τ.type + xm))) := by
      apply rl_dCoinOn_affine hps hcoin
      refine dCoinOn_mono ?_ ?_ hD1 isOpen_Ioo
      · exact isOpen_Ioo.preimage (by fun_prop)
      · intro u hu
        obtain ⟨k1, k2⟩ := hu
        have k1' := (max_lt_iff.1 k1).1
        have k2' := (lt_min_iff.1 k2).1
        have u1 : S.infl ^ s * (y + ε / 3) < S.infl ^ s * u := by linarith
        have u2 : S.infl ^ s * u < S.infl ^ s * (y + 2 * (ε / 3)) := by linarith
        have v1 := lt_of_mul_lt_mul_left u1 hps.le
        have v2 := lt_of_mul_lt_mul_left u2 hps.le
        rw [abs_lt] at hy₁
        constructor <;> linarith [hy₁.1, hy₁.2]
    have hXs : (⟨τ.type, 0⟩ : Tile S.A) ∈ S.shift τ.pos ((S.Ψ^[s]) X') := by
      rw [mem_shift, zero_add]; exact hτ
    have hYs : (⟨τ.type, xm⟩ : Tile S.A) ∈ S.shift τ.pos ((S.Ψ^[s]) W) := by
      rw [mem_shift, hWdef, Ψ_iterate_shift, mem_shift]
      have : (⟨τ.type, xm + τ.pos + S.infl ^ s * (y₂ - y₁)⟩ : Tile S.A) = τ :=
        Tile.ext rfl (by show xm + τ.pos + S.infl ^ s * (y₂ - y₁) = τ.pos; rw [hxm]; ring)
      rw [this]; exact hτ
    refine rl_dCoinOn_congr (fun t ht => ?_) hD2
    obtain ⟨k1, k2⟩ := ht
    rw [max_lt_iff] at k1
    rw [lt_min_iff] at k2
    exact coinPt_congr_interior (S.shift_mem_Ω _ hΨX').1 hX''.1
      (S.shift_mem_Ω _ (S.Ψ_iterate_mem_Ω hWΩ s)).1 hY''.1 hXs ha hYs hb
      (by show (0 : ℝ) < t; exact k1.1) (by show t < 0 + S.len τ.type; linarith)
      (by show xm < t; exact k1.2) (by show t < xm + S.len τ.type; linarith)

/-- A chain of `R` from a point not at a right end to an end point slides to the right. -/
theorem rl_to_first {p₀ q : S.A × ℝ} (h : Relation.ReflTransGen (S.RR β) p₀ q)
    (hend : q.2 = 0 ∨ q.2 = S.len q.1) : S.InRange p₀ → p₀.2 < S.len p₀.1 →
    ∃ r : S.A, ∃ δ > 0, ∀ s, 0 < s → s < δ → S.RB β (p₀.1, p₀.2 + s) (r, s) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ hlt
    rcases hend with h0 | h0
    · refine ⟨q.1, S.len q.1, S.len_pos _, fun s _ _ => ?_⟩
      rw [h0, zero_add]
      exact Relation.EqvGen.refl _
    · exact absurd h0 (ne_of_lt hlt)
  | @head a c hac _ ih =>
    intro ha hlt
    have hc : S.InRange c := hac.2.1
    rcases hc.2.lt_or_eq with hcl | hcl
    · obtain ⟨r, δ, hδ, hr⟩ := ih hc hcl
      obtain ⟨-, k1, k2, k3⟩ := rl_half_min3 hδ (sub_pos.2 hlt) (sub_pos.2 hcl)
      refine ⟨r, min δ (min (S.len a.1 - a.2) (S.len c.1 - c.2)),
        lt_min hδ (lt_min (sub_pos.2 hlt) (sub_pos.2 hcl)), fun s h1 h2 => ?_⟩
      have m1 := lt_of_lt_of_le h2 (min_le_left _ _)
      have m2 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
      have m3 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
      have hin1 : S.InRange (a.1, a.2 - -s) :=
        ⟨by show (0 : ℝ) ≤ a.2 - -s; linarith [ha.1], by show a.2 - -s ≤ S.len a.1; linarith⟩
      have hin2 : S.InRange (c.1, c.2 - -s) :=
        ⟨by show (0 : ℝ) ≤ c.2 - -s; linarith [hc.1], by show c.2 - -s ≤ S.len c.1; linarith⟩
      have := rr_slide hS hac hin1 hin2
      rw [sub_neg_eq_add, sub_neg_eq_add] at this
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ this) (hr s h1 m1)
    · have hac' : S.RR β a (c.1, S.len c.1) := by
        have e : c = (c.1, S.len c.1) := Prod.ext rfl hcl
        rw [e] at hac
        exact hac
      obtain ⟨e', he'⟩ := rl_rr_next hac'
      refine ⟨e', min (S.len a.1 - a.2) (S.len e'), lt_min (sub_pos.2 hlt) (S.len_pos _),
        fun s h1 h2 => ?_⟩
      have m1 := lt_of_lt_of_le h2 (min_le_left _ _)
      have m2 := lt_of_lt_of_le h2 (min_le_right _ _)
      have hin1 : S.InRange (a.1, a.2 - -s) :=
        ⟨by show (0 : ℝ) ≤ a.2 - -s; linarith [ha.1], by show a.2 - -s ≤ S.len a.1; linarith⟩
      have hin2 : S.InRange ((e', (0 : ℝ)).1, (e', (0 : ℝ)).2 - -s) :=
        ⟨by show (0 : ℝ) ≤ 0 - -s; linarith, by show (0 : ℝ) - -s ≤ S.len e'; linarith⟩
      have := rr_slide hS he' hin1 hin2
      have e2 : ((e', (0 : ℝ)).1, (e', (0 : ℝ)).2 - -s) = (e', s) :=
        Prod.ext rfl (by show (0 : ℝ) - -s = s; ring)
      rw [sub_neg_eq_add, e2] at this
      exact Relation.EqvGen.rel _ _ this

/-- A chain of `R` from a point not at a left end to an end point slides to the left. -/
theorem rl_to_last {p₀ q : S.A × ℝ} (h : Relation.ReflTransGen (S.RR β) p₀ q)
    (hend : q.2 = 0 ∨ q.2 = S.len q.1) : S.InRange p₀ → 0 < p₀.2 →
    ∃ r : S.A, ∃ δ > 0, ∀ s, 0 < s → s < δ → S.RB β (p₀.1, p₀.2 - s) (r, S.len r - s) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ hpos
    rcases hend with h0 | h0
    · exact absurd h0 (ne_of_gt hpos)
    · refine ⟨q.1, 1, one_pos, fun s _ _ => ?_⟩
      rw [h0]
      exact Relation.EqvGen.refl _
  | @head a c hac _ ih =>
    intro ha hpos
    have hc : S.InRange c := hac.2.1
    rcases hc.1.lt_or_eq with hcl | hcl
    · obtain ⟨r, δ, hδ, hr⟩ := ih hc hcl
      refine ⟨r, min δ (min a.2 c.2), lt_min hδ (lt_min hpos hcl), fun s h1 h2 => ?_⟩
      have m1 := lt_of_lt_of_le h2 (min_le_left _ _)
      have m2 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
      have m3 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
      have hin1 : S.InRange (a.1, a.2 - s) :=
        ⟨by show (0 : ℝ) ≤ a.2 - s; linarith, by show a.2 - s ≤ S.len a.1; linarith [ha.2]⟩
      have hin2 : S.InRange (c.1, c.2 - s) :=
        ⟨by show (0 : ℝ) ≤ c.2 - s; linarith, by show c.2 - s ≤ S.len c.1; linarith [hc.2]⟩
      have := rr_slide hS hac hin1 hin2
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ this) (hr s h1 m1)
    · have hac' : S.RR β a (c.1, 0) := by
        have e : c = (c.1, 0) := Prod.ext rfl hcl.symm
        rw [e] at hac
        exact hac
      obtain ⟨e', he'⟩ := rl_rr_prev hac'
      refine ⟨e', min a.2 (S.len e'), lt_min hpos (S.len_pos _), fun s h1 h2 => ?_⟩
      have m1 := lt_of_lt_of_le h2 (min_le_left _ _)
      have m2 := lt_of_lt_of_le h2 (min_le_right _ _)
      have hin1 : S.InRange (a.1, a.2 - s) :=
        ⟨by show (0 : ℝ) ≤ a.2 - s; linarith, by show a.2 - s ≤ S.len a.1; linarith [ha.2]⟩
      have hin2 : S.InRange ((e', S.len e').1, (e', S.len e').2 - s) :=
        ⟨by show (0 : ℝ) ≤ S.len e' - s; linarith, by show S.len e' - s ≤ S.len e'; linarith⟩
      exact Relation.EqvGen.rel _ _ (rr_slide hS he' hin1 hin2)

variable (hD : S.DIS) (hst : ¬ S.Star)
include hD hst

/-- Barge, arXiv:1403.7826, Lemma 3.6 (mirrored): classes are finite unless `Star` holds. -/
theorem finite_class (p : S.A × ℝ) : {q | S.RB β p q}.Finite := by
  by_cases hp : S.InRange p
  · obtain ⟨ε, hε, hE⟩ := exists_eps hS hD
    have key : ∀ j : S.A, {y | S.RB β p (j, y)}.Finite := by
      intro j
      by_contra hinf
      exact hst (rl_star hS hε hE j hinf (fun y hy => rb_inRange hy hp)
        (fun y₁ hy₁ y₂ hy₂ => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hy₁) hy₂))
    refine (Set.finite_iUnion fun j => (key j).image (fun y => (j, y))).subset ?_
    intro q hq
    exact Set.mem_iUnion.2 ⟨q.1, q.2, hq, rfl⟩
  · refine (Set.finite_singleton p).subset ?_
    intro q hq
    rcases rl_rb_eq_or hq with h | h
    · exact h.symm
    · exact absurd h.1 hp

theorem finite_cuts (a : S.A) : (S.cuts β a).Finite := by
  have hF : (⋃ b : S.A, (Prod.snd '' {q | S.RB β (b, 0) q} ∪
      Prod.snd '' {q | S.RB β (b, S.len b) q})).Finite :=
    Set.finite_iUnion fun b => ((finite_class hS hD hst (b, 0)).image _).union
      ((finite_class hS hD hst _).image _)
  refine hF.subset ?_
  rintro x ⟨b, h | h⟩
  · exact Set.mem_iUnion.2 ⟨b, Or.inl ⟨(a, x), Relation.EqvGen.symm _ _ h, rfl⟩⟩
  · exact Set.mem_iUnion.2 ⟨b, Or.inr ⟨(a, x), Relation.EqvGen.symm _ _ h, rfl⟩⟩

/-- The structure of a class of a point which is not a cut point: it slides rigidly between the
two nearest cut positions `t₂ < 0 < t₁`. -/
theorem rl_class_struct {P₀ : S.A × ℝ} (hP : S.InRange P₀) (hnc : P₀.2 ∉ S.cuts β P₀.1) :
    ∃ t₁ t₂ : ℝ, t₂ < 0 ∧ 0 < t₁ ∧
      (∀ t, t₂ ≤ t → t ≤ t₁ → ∀ m, S.RB β P₀ m → S.RB β (P₀.1, P₀.2 - t) (m.1, m.2 - t)) ∧
      (∀ m, S.RB β P₀ m → m.2 - t₁ ∈ S.cuts β m.1 ∧ m.2 - t₂ ∈ S.cuts β m.1 ∧
        ∀ t, t₂ < t → t < t₁ → m.2 - t ∉ S.cuts β m.1) := by
  have hCl := finite_class hS hD hst P₀
  set T : Set ℝ := ⋃ m ∈ {q | S.RB β P₀ q}, (fun x => m.2 - x) '' S.cuts β m.1 with hT
  have hTf : T.Finite := hCl.biUnion fun m _ => (finite_cuts hS hD hst m.1).image _
  have memT : ∀ m, S.RB β P₀ m → ∀ x ∈ S.cuts β m.1, m.2 - x ∈ T :=
    fun m hm x hx => Set.mem_biUnion hm ⟨x, hx, rfl⟩
  have memT' : ∀ t ∈ T, ∃ m, S.RB β P₀ m ∧ m.2 - t ∈ S.cuts β m.1 := by
    intro t ht
    obtain ⟨m, hm, x, hx, hxt⟩ := Set.mem_iUnion₂.1 ht
    refine ⟨m, hm, ?_⟩
    rw [← hxt, sub_sub_cancel]
    exact hx
  have hmem : ∀ m, S.RB β P₀ m → S.InRange m ∧ m.2 ∉ S.cuts β m.1 := fun m hm =>
    ⟨rb_inRange hm hP, fun hc => hnc (cuts_rb hS hc (Relation.EqvGen.symm _ _ hm))⟩
  have hpos : ∀ m, S.RB β P₀ m → 0 < m.2 ∧ m.2 < S.len m.1 := by
    intro m hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmem m hm
    refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
    · intro h; apply h3; rw [← h]; exact zero_mem_cuts hS m.1
    · intro h; apply h3; rw [h]; exact len_mem_cuts hS m.1
  have memT0 : ∀ m, S.RB β P₀ m → m.2 ∈ T := fun m hm => by
    have := memT m hm 0 (zero_mem_cuts hS m.1)
    rwa [sub_zero] at this
  have memTl : ∀ m, S.RB β P₀ m → m.2 - S.len m.1 ∈ T :=
    fun m hm => memT m hm _ (len_mem_cuts hS m.1)
  have hP0 := hpos P₀ (Relation.EqvGen.refl _)
  have hTp := hTf.inter_of_left (Set.Ioi 0)
  have hTn := hTf.inter_of_left (Set.Iio 0)
  have neTp : hTp.toFinset.Nonempty :=
    ⟨P₀.2, hTp.mem_toFinset.2 ⟨memT0 P₀ (Relation.EqvGen.refl _), hP0.1⟩⟩
  have neTn : hTn.toFinset.Nonempty :=
    ⟨P₀.2 - S.len P₀.1, hTn.mem_toFinset.2 ⟨memTl P₀ (Relation.EqvGen.refl _),
      by show _ < (0 : ℝ); linarith [hP0.2]⟩⟩
  have ht₁ := hTp.mem_toFinset.1 (Finset.min'_mem _ neTp)
  have ht₂ := hTn.mem_toFinset.1 (Finset.max'_mem _ neTn)
  set t₁ := hTp.toFinset.min' neTp with ht₁def
  set t₂ := hTn.toFinset.max' neTn with ht₂def
  have ht₁pos : 0 < t₁ := ht₁.2
  have ht₂neg : t₂ < 0 := ht₂.2
  have ht₁le : ∀ t ∈ T, 0 < t → t₁ ≤ t :=
    fun t ht h => Finset.min'_le _ _ (hTp.mem_toFinset.2 ⟨ht, h⟩)
  have ht₂ge : ∀ t ∈ T, t < 0 → t ≤ t₂ :=
    fun t ht h => Finset.le_max' _ _ (hTn.mem_toFinset.2 ⟨ht, h⟩)
  have hslide : ∀ t, t₂ ≤ t → t ≤ t₁ → ∀ m, S.RB β P₀ m →
      S.RB β (P₀.1, P₀.2 - t) (m.1, m.2 - t) := by
    intro t h1 h2 m hm
    apply rl_rb_slide hS hm t
    intro m' hm'
    have hp' := hpos m' hm'
    have a1 := ht₁le _ (memT0 m' hm') hp'.1
    have a2 := ht₂ge _ (memTl m' hm') (by linarith)
    exact ⟨by show (0 : ℝ) ≤ m'.2 - t; linarith, by show m'.2 - t ≤ S.len m'.1; linarith⟩
  refine ⟨t₁, t₂, ht₂neg, ht₁pos, hslide, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨m', hm', hc⟩ := memT' t₁ ht₁.1
    have k1 := hslide t₁ (by linarith) le_rfl m' hm'
    have k2 := hslide t₁ (by linarith) le_rfl m hm
    exact cuts_rb hS (cuts_rb hS hc (Relation.EqvGen.symm _ _ k1)) k2
  · obtain ⟨m', hm', hc⟩ := memT' t₂ ht₂.1
    have k1 := hslide t₂ le_rfl (by linarith) m' hm'
    have k2 := hslide t₂ le_rfl (by linarith) m hm
    exact cuts_rb hS (cuts_rb hS hc (Relation.EqvGen.symm _ _ k1)) k2
  · intro t h1 h2 hc
    have hTt : t ∈ T := by
      have := memT m hm _ hc
      rwa [sub_sub_cancel] at this
    rcases lt_trichotomy t 0 with h | h | h
    · have := ht₂ge t hTt h
      linarith
    · rw [h, sub_zero] at hc
      exact (hmem m hm).2 hc
    · have := ht₁le t hTt h
      linarith

/-- The cut system of `R̄`. -/
def cutSys : CutSys S where
  C a := (S.finite_cuts hS hD hst a).toFinset
  zero_mem a := (Set.Finite.mem_toFinset _).2 (S.zero_mem_cuts hS a)
  len_mem a := (Set.Finite.mem_toFinset _).2 (S.len_mem_cuts hS a)
  bounds _ _ hx := S.cuts_bounds hS ((Set.Finite.mem_toFinset _).1 hx)
  inv _ _ hx _ hσ h1 h2 :=
    (Set.Finite.mem_toFinset _).2 (S.cuts_inv hS ((Set.Finite.mem_toFinset _).1 hx) hσ h1 h2)

theorem mem_cutSys {a : S.A} {x : ℝ} : x ∈ (S.cutSys hS hD hst).C a ↔ x ∈ S.cuts β a :=
  Set.Finite.mem_toFinset _

/-- Related pieces: some interior points at the same offset are related. -/
def pcRel (p q : (S.cutSys hS hD hst).Pc) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < (S.cutSys hS hD hst).plen p ∧ s < (S.cutSys hS hD hst).plen q ∧
    S.RB β (p.1.1, p.1.2 + s) (q.1.1, q.1.2 + s)

/-- Related interior points of pieces sit at the same offsets, and slide along the pieces. -/
theorem rl_pieces {r r' : (S.cutSys hS hD hst).Pc} {z z' : ℝ} (hz1 : r.1.2 < z)
    (hz2 : z < (S.cutSys hS hD hst).nxt r) (hz1' : r'.1.2 < z')
    (hz2' : z' < (S.cutSys hS hD hst).nxt r') (h : S.RB β (r.1.1, z) (r'.1.1, z')) :
    z - r.1.2 = z' - r'.1.2 ∧
      (S.cutSys hS hD hst).nxt r - z = (S.cutSys hS hD hst).nxt r' - z' ∧
      ∀ t, z - (S.cutSys hS hD hst).nxt r < t → t < z - r.1.2 →
        S.RB β (r.1.1, z - t) (r'.1.1, z' - t) := by
  have hcut : ∀ ρ : (S.cutSys hS hD hst).Pc, ρ.1.2 ∈ S.cuts β ρ.1.1 := fun ρ => (S.mem_cutSys hS hD hst).1 ρ.2.1
  have hnxt : ∀ ρ : (S.cutSys hS hD hst).Pc, (S.cutSys hS hD hst).nxt ρ ∈ S.cuts β ρ.1.1 :=
    fun ρ => (S.mem_cutSys hS hD hst).1 (rl_nxt_mem (S.cutSys hS hD hst) ρ)
  have hno : ∀ (ρ : (S.cutSys hS hD hst).Pc) (x : ℝ), x ∈ S.cuts β ρ.1.1 → ρ.1.2 < x → (S.cutSys hS hD hst).nxt ρ ≤ x :=
    fun ρ x hx hlt => rl_nxt_le_of (S.cutSys hS hD hst) ρ ((S.mem_cutSys hS hD hst).2 hx) hlt
  have hb0 := rl_start_nonneg (S.cutSys hS hD hst) r
  have hbl := rl_nxt_le_len (S.cutSys hS hD hst) r
  have hP : S.InRange (r.1.1, z) :=
    ⟨by show (0 : ℝ) ≤ z; linarith, by show z ≤ S.len r.1.1; linarith⟩
  have hnc : z ∉ S.cuts β r.1.1 := fun hc => by
    have := hno r z hc hz1
    linarith
  obtain ⟨t₁, t₂, ht₂, ht₁, hslide, hmem⟩ := rl_class_struct hS hD hst hP hnc
  have key : ∀ M : S.A × ℝ, S.RB β (r.1.1, z) M → ∀ ρ : (S.cutSys hS hD hst).Pc, ρ.1.1 = M.1 → ρ.1.2 < M.2 →
      M.2 < (S.cutSys hS hD hst).nxt ρ → M.2 - ρ.1.2 = t₁ ∧ (S.cutSys hS hD hst).nxt ρ - M.2 = -t₂ := by
    intro M hM ρ e h1 h2
    obtain ⟨c1, c2, c3⟩ := hmem M hM
    rw [← e] at c1 c2 c3
    have a1 : t₁ ≤ M.2 - ρ.1.2 := by
      by_contra hc
      replace hc := lt_of_not_ge hc
      exact c3 (M.2 - ρ.1.2) (by linarith) hc (by rw [sub_sub_cancel]; exact hcut ρ)
    have a2 : M.2 - t₁ ≤ ρ.1.2 := by
      by_contra hc
      replace hc := lt_of_not_ge hc
      have := hno ρ _ c1 hc
      linarith
    have b1 : M.2 - (S.cutSys hS hD hst).nxt ρ ≤ t₂ := by
      by_contra hc
      replace hc := lt_of_not_ge hc
      exact c3 _ hc (by linarith) (by rw [sub_sub_cancel]; exact hnxt ρ)
    have b2 : (S.cutSys hS hD hst).nxt ρ ≤ M.2 - t₂ := hno ρ _ c2 (by linarith)
    constructor <;> linarith
  have k1 : z - r.1.2 = t₁ := (key (r.1.1, z) (Relation.EqvGen.refl _) r rfl hz1 hz2).1
  have k2 : (S.cutSys hS hD hst).nxt r - z = -t₂ := (key (r.1.1, z) (Relation.EqvGen.refl _) r rfl hz1 hz2).2
  have k1' : z' - r'.1.2 = t₁ := (key (r'.1.1, z') h r' rfl hz1' hz2').1
  have k2' : (S.cutSys hS hD hst).nxt r' - z' = -t₂ := (key (r'.1.1, z') h r' rfl hz1' hz2').2
  exact ⟨by linarith, by linarith, fun t h1 h2 => hslide t (by linarith) (by linarith) _ h⟩

theorem rl_pcRel_of_rb {r r' : (S.cutSys hS hD hst).Pc} {z z' : ℝ} (hz1 : r.1.2 < z)
    (hz2 : z < (S.cutSys hS hD hst).nxt r) (hz1' : r'.1.2 < z')
    (hz2' : z' < (S.cutSys hS hD hst).nxt r') (h : S.RB β (r.1.1, z) (r'.1.1, z')) :
    S.pcRel hS hD hst r r' := by
  obtain ⟨k1, -, -⟩ := rl_pieces hS hD hst hz1 hz2 hz1' hz2' h
  refine ⟨z - r.1.2, by linarith, ?_, ?_, ?_⟩
  · show z - r.1.2 < (S.cutSys hS hD hst).nxt r - r.1.2
    linarith
  · show z - r.1.2 < (S.cutSys hS hD hst).nxt r' - r'.1.2
    linarith
  · have e1 : r.1.2 + (z - r.1.2) = z := by ring
    have e2 : r'.1.2 + (z - r.1.2) = z' := by linarith
    rw [e1, e2]
    exact h

/-- Barge, arXiv:1403.7826, Lemma 3.8 (gluing): related pieces have equal lengths and are
related at all offsets. -/
theorem gluing {p q : (S.cutSys hS hD hst).Pc} (h : S.pcRel hS hD hst p q) :
    (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).plen q ∧
      ∀ s : ℝ, 0 < s → s < (S.cutSys hS hD hst).plen p →
        S.RB β (p.1.1, p.1.2 + s) (q.1.1, q.1.2 + s) := by
  obtain ⟨s₀, h0, hp, hq, hrel⟩ := h
  have hpl : (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).nxt p - p.1.2 := rfl
  have hql : (S.cutSys hS hD hst).plen q = (S.cutSys hS hD hst).nxt q - q.1.2 := rfl
  rw [hpl] at hp
  rw [hql] at hq
  obtain ⟨-, k2, k3⟩ := rl_pieces hS hD hst (z := p.1.2 + s₀) (z' := q.1.2 + s₀)
    (by linarith) (by linarith) (by linarith) (by linarith) hrel
  refine ⟨by rw [hpl, hql]; linarith, fun s h1 h2 => ?_⟩
  rw [hpl] at h2
  have := k3 (s₀ - s) (by linarith) (by linarith)
  have e1 : p.1.2 + s₀ - (s₀ - s) = p.1.2 + s := by ring
  have e2 : q.1.2 + s₀ - (s₀ - s) = q.1.2 + s := by ring
  rw [e1, e2] at this
  exact this

theorem pcRel_equiv : Equivalence (S.pcRel hS hD hst) := by
  refine ⟨fun p => ⟨(S.cutSys hS hD hst).plen p / 2,
    half_pos (rl_plen_pos _ p), half_lt_self (rl_plen_pos _ p), half_lt_self (rl_plen_pos _ p),
    Relation.EqvGen.refl _⟩, fun {p q} h => ?_, fun {p q r} h h' => ?_⟩
  · obtain ⟨s, h0, h1, h2, h3⟩ := h
    exact ⟨s, h0, h2, h1, Relation.EqvGen.symm _ _ h3⟩
  · obtain ⟨e1, g1⟩ := gluing hS hD hst h
    obtain ⟨e2, g2⟩ := gluing hS hD hst h'
    have hp := rl_plen_pos _ p
    refine ⟨(S.cutSys hS hD hst).plen p / 2, half_pos hp, half_lt_self hp,
      by rw [← e2, ← e1]; exact half_lt_self hp, Relation.EqvGen.trans _ _ _
        (g1 _ (half_pos hp) (half_lt_self hp)) (g2 _ (half_pos hp) ?_)⟩
    rw [← e1]
    exact half_lt_self hp

theorem pcRel_sub {p q : (S.cutSys hS hD hst).Pc} (h : S.pcRel hS hD hst p q) :
    List.Forall₂ (S.pcRel hS hD hst) ((S.cutSys hS hD hst).rsub p)
      ((S.cutSys hS hD hst).rsub q) := by
  obtain ⟨hlen, hall⟩ := gluing hS hD hst h
  have hi := S.infl_pos
  have hpl : (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).nxt p - p.1.2 := rfl
  have hql : (S.cutSys hS hD hst).plen q = (S.cutSys hS hD hst).nxt q - q.1.2 := rfl
  refine rl_forall₂_of_chains (S.cutSys hS hD hst) (S.pcRel hS hD hst) (fun π π' hππ' => (gluing hS hD hst hππ').1)
    _ _ _ _ _ _ (rl_window_chain (S.cutSys hS hD hst) p) (rl_window_chain (S.cutSys hS hD hst) q) ?_ ?_
  · rw [← mul_sub, ← mul_sub, ← hpl, ← hql, hlen]
  · intro x₁ hx₁ x₂ hx₂ hx
    obtain ⟨hx₁a, hx₁w⟩ := List.mem_filter.1 hx₁
    obtain ⟨hx₂a, hx₂w⟩ := List.mem_filter.1 hx₂
    simp only [decide_eq_true_eq] at hx₁w hx₂w
    obtain ⟨σ₁, hσ₁, ht₁, hp₁⟩ := rl_mem_allP (S.cutSys hS hD hst) hx₁a
    obtain ⟨σ₂, hσ₂, ht₂, hp₂⟩ := rl_mem_allP (S.cutSys hS hD hst) hx₂a
    have hpl₁ := rl_plen_pos (S.cutSys hS hD hst) x₁.1
    have hpl₂ := rl_plen_pos (S.cutSys hS hD hst) x₂.1
    have hpl₁' : (S.cutSys hS hD hst).plen x₁.1 = (S.cutSys hS hD hst).nxt x₁.1 - x₁.1.1.2 := rfl
    have hpl₂' : (S.cutSys hS hD hst).plen x₂.1 = (S.cutSys hS hD hst).nxt x₂.1 - x₂.1.1.2 := rfl
    have hw : 0 < S.infl * (S.cutSys hS hD hst).nxt p - x₁.2 := by linarith [hx₁w.2]
    obtain ⟨ho0, ho3, ho1, ho2⟩ := rl_half_min3 hw hpl₁ hpl₂
    set o := min (S.infl * (S.cutSys hS hD hst).nxt p - x₁.2) (min ((S.cutSys hS hD hst).plen x₁.1) ((S.cutSys hS hD hst).plen x₂.1)) / 2 with ho
    have hs' : S.infl * ((x₁.2 - S.infl * p.1.2 + o) / S.infl) = x₁.2 - S.infl * p.1.2 + o :=
      mul_div_cancel₀ _ hi.ne'
    set s := (x₁.2 - S.infl * p.1.2 + o) / S.infl with hsdef
    have hs0 : 0 < s := div_pos (by linarith [hx₁w.1]) hi
    have hsl : s < (S.cutSys hS hD hst).plen p := by
      rw [hpl]
      have : S.infl * s < S.infl * ((S.cutSys hS hD hst).nxt p - p.1.2) := by rw [hs', mul_sub]; linarith
      exact lt_of_mul_lt_mul_left this hi.le
    have hrb := hall s hs0 hsl
    have hnl := rl_nxt_le_len (S.cutSys hS hD hst) p
    have hrange : S.InRange (p.1.1, p.1.2 + s) :=
      ⟨by show (0 : ℝ) ≤ p.1.2 + s; linarith [rl_start_nonneg (S.cutSys hS hD hst) p],
       by show p.1.2 + s ≤ S.len p.1.1; rw [hpl] at hsl; linarith⟩
    have c₁0 := rl_start_nonneg (S.cutSys hS hD hst) x₁.1
    have c₁1 : (S.cutSys hS hD hst).nxt x₁.1 ≤ S.len σ₁.type := by rw [← ht₁]; exact rl_nxt_le_len (S.cutSys hS hD hst) x₁.1
    have c₂0 := rl_start_nonneg (S.cutSys hS hD hst) x₂.1
    have c₂1 : (S.cutSys hS hD hst).nxt x₂.1 ≤ S.len σ₂.type := by rw [← ht₂]; exact rl_nxt_le_len (S.cutSys hS hD hst) x₂.1
    have e₁ : S.infl * (p.1.2 + s) = x₁.2 + o := by rw [mul_add, hs']; ring
    have e₂ : S.infl * (q.1.2 + s) = x₂.2 + o := by rw [mul_add, hs']; linarith
    have r₁ : S.right σ₁ = σ₁.pos + S.len σ₁.type := rfl
    have r₂ : S.right σ₂ = σ₂.pos + S.len σ₂.type := rfl
    have := rb_Ψ hS hrb hrange hσ₁ hσ₂ (by rw [e₁]; linarith) (by rw [e₁, r₁]; linarith)
      (by rw [e₂]; linarith) (by rw [e₂, r₂]; linarith)
    rw [e₁, e₂] at this
    refine ⟨o, ho0, ho1, ho2, ?_⟩
    have f₁ : (σ₁.type, x₁.2 + o - σ₁.pos) = (x₁.1.1.1, x₁.1.1.2 + o) :=
      Prod.ext ht₁.symm (by show x₁.2 + o - σ₁.pos = x₁.1.1.2 + o; rw [hp₁]; ring)
    have f₂ : (σ₂.type, x₂.2 + o - σ₂.pos) = (x₂.1.1.1, x₂.1.1.2 + o) :=
      Prod.ext ht₂.symm (by show x₂.2 + o - σ₂.pos = x₂.1.1.2 + o; rw [hp₂]; ring)
    rw [f₁, f₂] at this
    exact this

/-- The identification of related pieces. -/
def pieceEqv : LEqv (S.cutSys hS hD hst).refine where
  r := ⟨S.pcRel hS hD hst, S.pcRel_equiv hS hD hst⟩
  len_eq _ _ h := (S.gluing hS hD hst h).1
  sub_rel _ _ h := S.pcRel_sub hS hD hst h

/-- Every piece is related to the initial piece of some prototile. -/
theorem exists_pcRel_first (p : (S.cutSys hS hD hst).Pc) :
    ∃ r : S.A, S.pcRel hS hD hst p ((S.cutSys hS hD hst).first r) := by
  have hc : p.1.2 ∈ S.cuts β p.1.1 := (S.mem_cutSys hS hD hst).1 p.2.1
  have hcr := cuts_bounds hS hc
  have key : ∀ q : S.A × ℝ, S.RB β (p.1.1, p.1.2) q → (q.2 = 0 ∨ q.2 = S.len q.1) →
      ∃ r : S.A, S.pcRel hS hD hst p ((S.cutSys hS hD hst).first r) := by
    intro q hq hend
    obtain ⟨r, δ, hδ, hr⟩ := rl_to_first hS (rl_rtg_of_rb hq) hend hcr p.2.2
    obtain ⟨hs0, hs1, hs2, hs3⟩ := rl_half_min3 hδ (rl_plen_pos (S.cutSys hS hD hst) p) (rl_plen_pos (S.cutSys hS hD hst) ((S.cutSys hS hD hst).first r))
    refine ⟨r, _, hs0, hs2, hs3, ?_⟩
    show S.RB β (p.1.1, p.1.2 + _) (r, 0 + _)
    rw [zero_add]
    exact hr _ hs0 hs1
  obtain ⟨b, hb | hb⟩ := hc
  · exact key (b, 0) hb (Or.inl rfl)
  · exact key (b, S.len b) hb (Or.inr rfl)

/-- Every piece is related to the terminal piece of some prototile. -/
theorem exists_pcRel_last (p : (S.cutSys hS hD hst).Pc) :
    ∃ (t : S.A) (q : (S.cutSys hS hD hst).Pc), q.1.1 = t ∧
      (S.cutSys hS hD hst).nxt q = S.len t ∧ S.pcRel hS hD hst p q := by
  have hn : (S.cutSys hS hD hst).nxt p ∈ S.cuts β p.1.1 := (S.mem_cutSys hS hD hst).1 (rl_nxt_mem (S.cutSys hS hD hst) p)
  have hnr := cuts_bounds hS hn
  have hlt := rl_lt_nxt (S.cutSys hS hD hst) p
  have hpos : 0 < (S.cutSys hS hD hst).nxt p := lt_of_le_of_lt (rl_start_nonneg (S.cutSys hS hD hst) p) hlt
  have key : ∀ q : S.A × ℝ, S.RB β (p.1.1, (S.cutSys hS hD hst).nxt p) q → (q.2 = 0 ∨ q.2 = S.len q.1) →
      ∃ (t : S.A) (q : (S.cutSys hS hD hst).Pc), q.1.1 = t ∧ (S.cutSys hS hD hst).nxt q = S.len t ∧ S.pcRel hS hD hst p q := by
    intro q hq hend
    obtain ⟨r, δ, hδ, hr⟩ := rl_to_last hS (rl_rtg_of_rb hq) hend hnr hpos
    obtain ⟨q', hq'1, hq'2⟩ := rl_exists_last_piece (S.cutSys hS hD hst) r
    have hp1 := rl_plen_pos (S.cutSys hS hD hst) p
    have hp2 := rl_plen_pos (S.cutSys hS hD hst) q'
    obtain ⟨hs0, hs1, hs2, hs3⟩ := rl_half_min3 hδ hp1 hp2
    refine ⟨r, q', hq'1, hq'2, ?_⟩
    have hrb := hr _ hs0 hs1
    rw [← hq'2] at hrb
    rw [← hq'1] at hrb
    have hpl : (S.cutSys hS hD hst).plen p = (S.cutSys hS hD hst).nxt p - p.1.2 := rfl
    have hql : (S.cutSys hS hD hst).plen q' = (S.cutSys hS hD hst).nxt q' - q'.1.2 := rfl
    exact rl_pcRel_of_rb hS hD hst (r := p) (r' := q') (by linarith) (by linarith) (by linarith)
      (by linarith) hrb
  obtain ⟨b, hb | hb⟩ := hn
  · exact key (b, 0) hb (Or.inl rfl)
  · exact key (b, S.len b) hb (Or.inr rfl)

end Pisot

end TSubst

end

end GelfondSarnak.Barge
