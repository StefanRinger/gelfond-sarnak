import GelfondSarnak.PisotNumeration.CQuadTileUnique

/-!
# Lemma `c:quadratic-finiteness`: fixed finite digit refinements

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-finiteness`, both norms: "Every fixed finite digit
refinement has boundary a finite union of line segments; its `δ`-neighborhood has area `O(δ)`."

The digits `f_{−1}, f_{−2}, …` depend only on `r_0` and change only at the finitely many points of
`cutsR`; the digits `f_0, f_1, …` depend only on `y_0` and change only at the finitely many points of
`cutsY` ("A finite refinement applies finitely many affine maps [...], hence adds only finitely
many segments and interval endpoints"). So all cuts are axis-parallel, and the pieces are the
products of the gaps.

* `digits_eq_of_cutsR`, `digits_eq_of_cutsY`: the digits agree when no cut separates;
* `exists_gap`: the gaps of a finite set of reals;
* `axis_area`: the `δ`-neighbourhood of finitely many segments has area `O(δ)`;
* `cQuadTileRefinement_holds`: `CQuadTileRefinementStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

namespace CQuadData

variable (q : CQuadData)

/-! ### The cuts -/

open Classical in
/-- The points of the `r`-axis at which one of the digits `f_{−1}, …, f_{−n}` changes. -/
def cutsR : ℕ → Finset ℝ
  | 0 => ∅
  | n + 1 => ((Finset.range (q.digA + 1)) ×ˢ insert 0 (cutsR n)).image
      fun x => ((x.1 : ℝ) + x.2) / q.β

/-- The offset of the digit cuts in `y`: the digits `e − 1` and `e` are separated by
`y = e − 1 + c` for negative and by `y = e` for positive norm. -/
def offY : ℝ := if q.σ = 1 then 0 else q.capC - 1

open Classical in
/-- The points of the `y`-axis at which one of the digits `f_0, …, f_{n−1}` changes. -/
def cutsY : ℕ → Finset ℝ
  | 0 => ∅
  | n + 1 => (Finset.range (q.digA + 1)).image (fun e : ℕ => (e : ℝ) + q.offY) ∪
      ((Finset.range (q.digA + 1)) ×ˢ cutsY n).image fun x => (x.1 : ℝ) + q.γ * x.2

variable {q}

theorem digits_lt_R {f f' : ℤ → ℕ} (hf : q.Legal f) (hf' : q.Legal f') {l : ℤ}
    (h : f l < f' l) : q.codeR f (l + 1) ≤ (f' l : ℝ) / q.β ∧ (f' l : ℝ) / q.β ≤ q.codeR f' (l + 1) := by
  have hb := q.beta_pos
  have h1 := codeR_succ (legal_le hf) l
  have h2 := codeR_succ (legal_le hf') l
  have h3 := (codeR_le_cap hf l).trans (capAt_bounds f l).2
  have h4 := codeR_nonneg (q := q) f' l
  have h5 : (f l : ℝ) + 1 ≤ f' l := by exact_mod_cast h
  rw [le_div_iff₀ hb, div_le_iff₀ hb]
  constructor <;> linarith

/-- If no cut of `cutsR n` lies between `r_l(f)` and `r_l(f')`, the `n` digits below the cut
agree. -/
theorem digits_eq_of_cutsR {f f' : ℤ → ℕ} (hf : q.Legal f) (hf' : q.Legal f') (n : ℕ) :
    ∀ l : ℤ, (∀ t ∈ q.cutsR n, t ∉ Set.uIcc (q.codeR f l) (q.codeR f' l)) →
      ∀ k : ℕ, k < n → f (l - 1 - k) = f' (l - 1 - k) := by
  have hb := q.beta_pos
  induction n with
  | zero => intro l _ k hk; omega
  | succ n ih =>
    intro l hcut
    have hmem : ∀ e : ℕ, e ≤ q.digA → ∀ t, (t = 0 ∨ t ∈ q.cutsR n) →
        ((e : ℝ) + t) / q.β ∈ q.cutsR (n + 1) := by
      intro e he t ht
      unfold cutsR
      exact Finset.mem_image.2 ⟨(e, t), Finset.mem_product.2
        ⟨Finset.mem_range.2 (by simpa using Nat.lt_succ_of_le he), Finset.mem_insert.2 ht⟩, rfl⟩
    have h0 : f (l - 1) = f' (l - 1) := by
      rcases lt_trichotomy (f (l - 1)) (f' (l - 1)) with h | h | h
      · have := digits_lt_R hf hf' h
        rw [sub_add_cancel] at this
        refine absurd ?_ (hcut _ (hmem _ (legal_le hf' (l - 1)) 0 (Or.inl rfl)))
        rw [add_zero]
        exact Set.mem_uIcc.2 (Or.inl this)
      · exact h
      · have := digits_lt_R hf' hf h
        rw [sub_add_cancel] at this
        refine absurd ?_ (hcut _ (hmem _ (legal_le hf (l - 1)) 0 (Or.inl rfl)))
        rw [add_zero]
        exact Set.mem_uIcc.2 (Or.inr this)
    have hrec := ih (l - 1) (fun t ht h' => by
      refine hcut _ (hmem _ (legal_le hf (l - 1)) t (Or.inr ht)) ?_
      have h1 := codeR_succ (legal_le hf) (l - 1)
      have h2 := codeR_succ (legal_le hf') (l - 1)
      rw [sub_add_cancel] at h1 h2
      rw [← h0] at h2
      rw [Set.mem_uIcc] at h' ⊢
      rw [le_div_iff₀ hb, div_le_iff₀ hb, le_div_iff₀ hb, div_le_iff₀ hb]
      rcases h' with ⟨a, b⟩ | ⟨a, b⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith)
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simpa using h0
    · have := hrec (k - 1) (by omega)
      rwa [show l - 1 - 1 - ((k - 1 : ℕ) : ℤ) = l - 1 - k by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at this

theorem digits_lt_Y {f f' : ℤ → ℕ} (hf : q.Legal f) (hf' : q.Legal f') {l : ℤ}
    (h : f l < f' l) : q.codeY f l ≤ (f' l : ℝ) + q.offY ∧ (f' l : ℝ) + q.offY ≤ q.codeY f' l := by
  obtain ⟨fA, fc0, fc1, fA1, fg0, fg1, flo, flo1, flo0⟩ := q.tile_facts
  have h1 := codeY_succ (legal_le hf) l
  have h2 := codeY_succ (legal_le hf') l
  have h5 : (f l : ℝ) + 1 ≤ f' l := by exact_mod_cast h
  obtain ⟨a1, a2⟩ := codeY_bounds hf (l + 1)
  obtain ⟨b1, b2⟩ := codeY_bounds hf' (l + 1)
  have a3 := a2.trans (topAt_bounds f (l + 1)).2
  rcases q.hσ with hσ | hσ
  · obtain ⟨hg, hbc⟩ := q.tile_pos hσ
    have hg0 : 0 < q.γ := by linarith
    have hgb : q.γ * q.β = 1 := by
      have := q.mul_eq; rw [hσ] at this; push_cast at this; linarith
    have ho : q.offY = 0 := by simp [offY, hσ]
    rw [q.tile_lowY_pos hσ] at a1 b1
    have e1 : q.γ * q.codeY f (l + 1) ≤ q.γ * q.β := mul_le_mul_of_nonneg_left a3 hg0.le
    have e2 : 0 ≤ q.γ * q.codeY f' (l + 1) := mul_nonneg hg0.le b1
    rw [ho]; constructor <;> linarith
  · obtain ⟨hg, hbc⟩ := q.tile_neg hσ
    have ho : q.offY = q.capC - 1 := by simp [offY, hσ]
    rw [q.tile_lowY_neg hσ] at a1
    have hfree : ¬ q.Restricted f' (l + 1) := by
      intro hR
      rcases hf' with ⟨-, -, h3⟩ | ⟨hσ', -⟩
      · have := h3 _ ((restricted_neg hσ).1 hR)
        rw [add_sub_cancel_right] at this
        omega
      · rw [hσ] at hσ'; exact absurd hσ' (by decide)
    rw [topAt_free hfree] at b2
    have e1 : q.capC * (-1) ≤ q.capC * q.codeY f (l + 1) := mul_le_mul_of_nonneg_left a1 fc0.le
    have e2 : q.capC * q.codeY f' (l + 1) ≤ q.capC * (q.β - 1) :=
      mul_le_mul_of_nonneg_left b2 fc0.le
    rw [hg] at h1 h2
    rw [ho]
    constructor <;> nlinarith

/-- If no cut of `cutsY n` lies between `y_l(f)` and `y_l(f')`, the `n` digits above the cut
agree. -/
theorem digits_eq_of_cutsY {f f' : ℤ → ℕ} (hf : q.Legal f) (hf' : q.Legal f') (n : ℕ) :
    ∀ l : ℤ, (∀ t ∈ q.cutsY n, t ∉ Set.uIcc (q.codeY f l) (q.codeY f' l)) →
      ∀ k : ℕ, k < n → f (l + k) = f' (l + k) := by
  induction n with
  | zero => intro l _ k hk; omega
  | succ n ih =>
    intro l hcut
    have hmem1 : ∀ e : ℕ, e ≤ q.digA → (e : ℝ) + q.offY ∈ q.cutsY (n + 1) := by
      intro e he
      unfold cutsY
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (by omega), rfl⟩)
    have hmem2 : ∀ e : ℕ, e ≤ q.digA → ∀ t ∈ q.cutsY n, (e : ℝ) + q.γ * t ∈ q.cutsY (n + 1) := by
      intro e he t ht
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, t), Finset.mem_product.2
        ⟨Finset.mem_range.2 (by simpa using Nat.lt_succ_of_le he), ht⟩, rfl⟩)
    have h0 : f l = f' l := by
      rcases lt_trichotomy (f l) (f' l) with h | h | h
      · exact absurd (Set.mem_uIcc.2 (Or.inl (digits_lt_Y hf hf' h)))
          (hcut _ (hmem1 _ (legal_le hf' l)))
      · exact h
      · exact absurd (Set.mem_uIcc.2 (Or.inr (digits_lt_Y hf' hf h)))
          (hcut _ (hmem1 _ (legal_le hf l)))
    have hrec := ih (l + 1) (fun t ht h' => by
      refine hcut _ (hmem2 _ (legal_le hf l) t ht) ?_
      have h1 := codeY_succ (legal_le hf) l
      have h2 := codeY_succ (legal_le hf') l
      rw [← h0] at h2
      rw [h1, h2]
      have : (fun u => (f l : ℝ) + u) ∘ (fun u => q.γ * u) = fun u => (f l : ℝ) + q.γ * u := rfl
      have h3 : (f l : ℝ) + q.γ * t ∈ (fun u => (f l : ℝ) + u) '' ((fun u => q.γ * u) ''
          Set.uIcc (q.codeY f (l + 1)) (q.codeY f' (l + 1))) :=
        ⟨_, ⟨t, h', rfl⟩, rfl⟩
      rwa [Set.image_const_mul_uIcc, Set.image_const_add_uIcc] at h3)
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simpa using h0
    · have := hrec (k - 1) (by omega)
      rwa [show l + 1 + ((k - 1 : ℕ) : ℤ) = l + k by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at this

end CQuadData

/-! ### Gaps of a finite set -/

/-- The gap of a finite set of reals around a point that is not in it. -/
theorem exists_gap (X : Finset ℝ) {a b r : ℝ} (ha : a ∈ X) (hb : b ∈ X) (har : a ≤ r) (hrb : r ≤ b)
    (hr : r ∉ X) : ∃ x ∈ X, ∃ x' ∈ X, x < r ∧ r < x' ∧ ∀ t ∈ X, t ∉ Set.Ioo x x' := by
  have har' : a < r := lt_of_le_of_ne har fun h => hr (h ▸ ha)
  have hrb' : r < b := lt_of_le_of_ne hrb fun h => hr (h ▸ hb)
  have h1 : (X.filter (· < r)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, har'⟩⟩
  have h2 : (X.filter (r < ·)).Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, hrb'⟩⟩
  have m1 := Finset.mem_filter.1 (Finset.max'_mem _ h1)
  have m2 := Finset.mem_filter.1 (Finset.min'_mem _ h2)
  refine ⟨_, m1.1, _, m2.1, m1.2, m2.2, fun t ht ⟨h3, h4⟩ => ?_⟩
  rcases lt_trichotomy t r with h | h | h
  · exact absurd (Finset.le_max' _ t (Finset.mem_filter.2 ⟨ht, h⟩)) (not_le.2 h3)
  · exact hr (h ▸ ht)
  · exact absurd (Finset.min'_le _ t (Finset.mem_filter.2 ⟨ht, h⟩)) (not_le.2 h4)

/-- Two gaps with a common point coincide. -/
theorem gap_unique {X : Finset ℝ} {x x' u u' r : ℝ} (hx : x ∈ X) (hx' : x' ∈ X) (hu : u ∈ X)
    (hu' : u' ∈ X) (h1 : ∀ t ∈ X, t ∉ Set.Ioo x x') (h2 : ∀ t ∈ X, t ∉ Set.Ioo u u')
    (hr : r ∈ Set.Ioo x x') (hr' : r ∈ Set.Ioo u u') : x = u ∧ x' = u' := by
  obtain ⟨a1, a2⟩ := hr
  obtain ⟨b1, b2⟩ := hr'
  constructor
  · rcases lt_trichotomy x u with h | h | h
    · exact absurd ⟨h, b1.trans a2⟩ (h1 u hu)
    · exact h
    · exact absurd ⟨h, a1.trans b2⟩ (h2 x hx)
  · rcases lt_trichotomy x' u' with h | h | h
    · exact absurd ⟨b1.trans a2, h⟩ (h2 x' hx')
    · exact h
    · exact absurd ⟨a1.trans b2, h⟩ (h1 u' hu')

/-! ### Neighbourhoods of segments -/

theorem box_area (u v w δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    volume (Set.Icc (u - δ) (u + δ)) * volume (Set.Icc (v - δ) (w + δ)) ≤
      ENNReal.ofReal (2 * (w - v + 2) * δ) := by
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hδ1)]

/-- Paper: c:quadratic-finiteness ("The asserted boundary-volume estimates follow"): the closed
`δ`-neighbourhood of a compact axis-parallel segment has area `O(δ)`. -/
theorem IsAxisSegment.area {s : Set (ℝ × ℝ)} (hs : IsAxisSegment s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume (Metric.cthickening δ s) ≤ ENNReal.ofReal (C * δ) := by
  have key : ∀ (I J : Set ℝ) (a a' b b' δ : ℝ), 0 < δ → I = Set.Icc a a' → J = Set.Icc b b' →
      Metric.cthickening δ (I ×ˢ J) ⊆
        Set.Icc (a - δ) (a' + δ) ×ˢ Set.Icc (b - δ) (b' + δ) := by
    rintro I J a a' b b' δ hδ rfl rfl
    rw [(isCompact_Icc.prod isCompact_Icc).cthickening_eq_biUnion_closedBall hδ.le]
    refine Set.iUnion₂_subset fun x hx p hp => ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
      abs_le] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hp
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases hs with ⟨u, v, w, hvw, rfl⟩ | ⟨u, v, w, hvw, rfl⟩
  · refine ⟨2 * (w - v + 2), by linarith, fun δ hδ hδ1 => ?_⟩
    refine (measure_mono (key _ _ u u v w δ hδ (Set.Icc_self u).symm rfl)).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact box_area u v w δ hδ hδ1
  · refine ⟨2 * (w - v + 2), by linarith, fun δ hδ hδ1 => ?_⟩
    refine (measure_mono (key _ _ v w u u δ hδ rfl (Set.Icc_self u).symm)).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, mul_comm]
    exact box_area u v w δ hδ hδ1

/-- Paper: c:quadratic-finiteness ("its `δ`-neighborhood has area `O(δ)`"). -/
theorem axis_area {S : Set (Set (ℝ × ℝ))} (hS : S.Finite) (hax : ∀ s ∈ S, IsAxisSegment s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume (Metric.cthickening δ (⋃₀ S)) ≤ ENNReal.ofReal (C * δ) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, fun δ _ _ => by simp⟩
  | @insert s S _ _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih fun t ht => hax t (Set.mem_insert_of_mem _ ht)
    obtain ⟨C', hC0', hC'⟩ := (hax s (Set.mem_insert _ _)).area
    refine ⟨C' + C, by linarith, fun δ hδ hδ1 => ?_⟩
    rw [Set.sUnion_insert, Metric.cthickening_union]
    refine (measure_union_le _ _).trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hC' δ hδ hδ1) (hC δ hδ hδ1)

namespace CQuadData

variable (q : CQuadData)

/-! ### The segments and the boxes -/

open Classical in
/-- The `r`-coordinates of the vertical segments. -/
def gridR (n : ℕ) : Finset ℝ :=
  insert 0 (insert q.capC (insert 1 ((q.cutsR n).filter fun t => 0 ≤ t ∧ t ≤ 1)))

open Classical in
/-- The `y`-coordinates of the horizontal segments. -/
def gridY (n : ℕ) : Finset ℝ :=
  insert q.lowY (insert (q.β - 1) (insert q.β
    ((q.cutsY n).filter fun t => q.lowY ≤ t ∧ t ≤ q.β)))

theorem gridR_bounds {n : ℕ} {t : ℝ} (h : t ∈ q.gridR n) : 0 ≤ t ∧ t ≤ 1 := by
  obtain ⟨fA, fc0, fc1, -⟩ := q.tile_facts
  simp only [gridR, Finset.mem_insert, Finset.mem_filter] at h
  rcases h with rfl | rfl | rfl | h
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨fc0.le, fc1.le⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact h.2

theorem gridY_bounds {n : ℕ} {t : ℝ} (h : t ∈ q.gridY n) : q.lowY ≤ t ∧ t ≤ q.β := by
  have h1 := q.tile_lowY_lt
  simp only [gridY, Finset.mem_insert, Finset.mem_filter] at h
  rcases h with rfl | rfl | rfl | h
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨h1.le, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩
  · exact h.2

/-- The vertical segment of `T` over `x`. -/
def segR (x : ℝ) : Set (ℝ × ℝ) := {x} ×ˢ Set.Icc q.lowY (if x ≤ q.capC then q.β else q.β - 1)

/-- The horizontal segment of `T` at the height `y`. -/
def segY (y : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 (if y ≤ q.β - 1 then 1 else q.capC) ×ˢ {y}

theorem segR_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : q.segR x = {p ∈ q.Tile | p.1 = x} := by
  ext p
  simp only [segR, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_ofPred_eq, tile_mem]
  constructor
  · rintro ⟨rfl, h2, h3⟩
    split_ifs at h3 with h
    · exact ⟨⟨h0, h1, h2, h3, Or.inl h⟩, rfl⟩
    · exact ⟨⟨h0, h1, h2, by linarith, Or.inr h3⟩, rfl⟩
  · rintro ⟨⟨-, -, h2, h3, h4⟩, rfl⟩
    refine ⟨rfl, h2, ?_⟩
    split_ifs with h
    · exact h3
    · exact h4.resolve_left h

theorem segY_eq {y : ℝ} (h0 : q.lowY ≤ y) (h1 : y ≤ q.β) :
    q.segY y = {p ∈ q.Tile | p.2 = y} := by
  obtain ⟨fA, fc0, fc1, -⟩ := q.tile_facts
  ext p
  simp only [segY, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_ofPred_eq, tile_mem]
  constructor
  · rintro ⟨⟨h2, h3⟩, rfl⟩
    split_ifs at h3 with h
    · exact ⟨⟨h2, h3, h0, h1, Or.inr h⟩, rfl⟩
    · exact ⟨⟨h2, by linarith, h0, h1, Or.inl h3⟩, rfl⟩
  · rintro ⟨⟨h2, h3, -, -, h4⟩, rfl⟩
    refine ⟨⟨h2, ?_⟩, rfl⟩
    split_ifs with h
    · exact h3
    · exact h4.resolve_right h

theorem segR_axis (x : ℝ) : IsAxisSegment (q.segR x) := by
  have := q.tile_lowY_lt
  refine Or.inl ⟨x, _, _, ?_, rfl⟩
  split_ifs <;> linarith

theorem segY_axis (y : ℝ) : IsAxisSegment (q.segY y) := by
  obtain ⟨fA, fc0, fc1, -⟩ := q.tile_facts
  refine Or.inr ⟨y, _, _, ?_, rfl⟩
  split_ifs <;> linarith

/-- The segments of the refinement by the digits of `[−n, n)`. -/
def gridSegs (n : ℕ) : Set (Set (ℝ × ℝ)) :=
  q.segR '' (q.gridR n : Set ℝ) ∪ q.segY '' (q.gridY n : Set ℝ)

/-- The open boxes of the refinement: products of gaps, inside `T`. -/
def gridBoxes (n : ℕ) : Set (Set (ℝ × ℝ)) :=
  {b | ∃ x ∈ q.gridR n, ∃ x' ∈ q.gridR n, ∃ y ∈ q.gridY n, ∃ y' ∈ q.gridY n, x < x' ∧ y < y' ∧
    (∀ t ∈ q.gridR n, t ∉ Set.Ioo x x') ∧ (∀ t ∈ q.gridY n, t ∉ Set.Ioo y y') ∧
    Set.Ioo x x' ×ˢ Set.Ioo y y' ⊆ q.Tile ∧ b = Set.Ioo x x' ×ˢ Set.Ioo y y'}

theorem gridSegs_mem {n : ℕ} {p : ℝ × ℝ} :
    p ∈ ⋃₀ q.gridSegs n ↔ p ∈ q.Tile ∧ (p.1 ∈ q.gridR n ∨ p.2 ∈ q.gridY n) := by
  simp only [gridSegs, Set.sUnion_union, Set.sUnion_image, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨y, hy, h⟩)
    · rw [q.segR_eq (q.gridR_bounds hx).1 (q.gridR_bounds hx).2] at h
      exact ⟨h.1, Or.inl (h.2 ▸ hx)⟩
    · rw [q.segY_eq (q.gridY_bounds hy).1 (q.gridY_bounds hy).2] at h
      exact ⟨h.1, Or.inr (h.2 ▸ hy)⟩
  · rintro ⟨h, hx | hy⟩
    · refine Or.inl ⟨p.1, hx, ?_⟩
      rw [q.segR_eq (q.gridR_bounds hx).1 (q.gridR_bounds hx).2]
      exact ⟨h, rfl⟩
    · refine Or.inr ⟨p.2, hy, ?_⟩
      rw [q.segY_eq (q.gridY_bounds hy).1 (q.gridY_bounds hy).2]
      exact ⟨h, rfl⟩

theorem gridSegs_axis {n : ℕ} : ∀ s ∈ q.gridSegs n, IsAxisSegment s ∧ s ⊆ q.Tile := by
  rintro s (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · refine ⟨q.segR_axis x, ?_⟩
    rw [q.segR_eq (q.gridR_bounds hx).1 (q.gridR_bounds hx).2]
    exact fun p hp => hp.1
  · refine ⟨q.segY_axis y, ?_⟩
    rw [q.segY_eq (q.gridY_bounds hy).1 (q.gridY_bounds hy).2]
    exact fun p hp => hp.1

theorem gridSegs_finite (n : ℕ) : (q.gridSegs n).Finite :=
  ((q.gridR n).finite_toSet.image _).union ((q.gridY n).finite_toSet.image _)

theorem gridBoxes_finite (n : ℕ) : (q.gridBoxes n).Finite := by
  refine (((((q.gridR n) ×ˢ (q.gridR n)) ×ˢ ((q.gridY n) ×ˢ (q.gridY n))).finite_toSet).image
    fun z => Set.Ioo z.1.1 z.1.2 ×ˢ Set.Ioo z.2.1 z.2.2).subset ?_
  rintro b ⟨x, hx, x', hx', y, hy, y', hy', -, -, -, -, -, rfl⟩
  exact ⟨((x, x'), (y, y')), by simp [hx, hx', hy, hy'], rfl⟩

theorem gridBoxes_disjoint (n : ℕ) : (q.gridBoxes n).PairwiseDisjoint id := by
  rintro b ⟨x, hx, x', hx', y, hy, y', hy', -, -, h1, h2, -, rfl⟩
    b' ⟨u, hu, u', hu', v, hv, v', hv', -, -, g1, g2, -, rfl⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro p ⟨a1, a2⟩ ⟨b1, b2⟩
  obtain ⟨rfl, rfl⟩ := gap_unique hx hx' hu hu' h1 g1 a1 b1
  obtain ⟨rfl, rfl⟩ := gap_unique hy hy' hv hv' h2 g2 a2 b2
  exact hne rfl

theorem gridBoxes_isOpenBox {n : ℕ} : ∀ b ∈ q.gridBoxes n, IsOpenBox b := by
  rintro b ⟨x, -, x', -, y, -, y', -, h1, h2, -, -, -, rfl⟩
  exact ⟨x, x', y, y', h1, h2, rfl⟩

theorem gridBoxes_interior {n : ℕ} : ∀ b ∈ q.gridBoxes n, IsOpen b ∧ b ⊆ interior q.Tile := by
  rintro b ⟨x, -, x', -, y, -, y', -, -, -, -, -, h, rfl⟩
  have ho := (isOpen_Ioo (a := x) (b := x')).prod (isOpen_Ioo (a := y) (b := y'))
  exact ⟨ho, interior_maximal h ho⟩

/-- `T` minus the segments is the union of the boxes. -/
theorem gridBoxes_union (n : ℕ) : q.Tile \ ⋃₀ q.gridSegs n = ⋃₀ q.gridBoxes n := by
  obtain ⟨fA, fc0, fc1, -⟩ := q.tile_facts
  ext p
  rw [Set.mem_sdiff, gridSegs_mem]
  constructor
  · rintro ⟨hp, h⟩
    have h1 : p.1 ∉ q.gridR n := fun h' => h ⟨hp, Or.inl h'⟩
    have h2 : p.2 ∉ q.gridY n := fun h' => h ⟨hp, Or.inr h'⟩
    obtain ⟨t1, t2, t3, t4, t5⟩ := q.tile_mem.1 hp
    obtain ⟨x, hx, x', hx', hxr, hrx, hgx⟩ := exists_gap (q.gridR n) (a := 0) (b := 1)
      (by simp [gridR]) (by simp [gridR]) t1 t2 h1
    obtain ⟨y, hy, y', hy', hyr, hry, hgy⟩ := exists_gap (q.gridY n) (a := q.lowY) (b := q.β)
      (by simp [gridY]) (by simp [gridY]) t3 t4 h2
    refine ⟨_, ⟨x, hx, x', hx', y, hy, y', hy', hxr.trans hrx, hyr.trans hry, hgx, hgy, ?_, rfl⟩,
      ⟨hxr, hrx⟩, hyr, hry⟩
    rintro p' ⟨⟨a1, a2⟩, a3, a4⟩
    have b1 := q.gridR_bounds hx
    have b2 := q.gridR_bounds hx'
    have b3 := q.gridY_bounds hy
    have b4 := q.gridY_bounds hy'
    refine q.tile_mem.2 ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    refine t5.imp (fun h5 => ?_) (fun h5 => ?_)
    · have : x' ≤ q.capC := by
        by_contra hc
        exact hgx q.capC (by simp [gridR]) ⟨by linarith, not_le.1 hc⟩
      linarith
    · have : y' ≤ q.β - 1 := by
        by_contra hc
        exact hgy (q.β - 1) (by simp [gridY]) ⟨by linarith, not_le.1 hc⟩
      linarith
  · rintro ⟨b, ⟨x, hx, x', hx', y, hy, y', hy', -, -, h1, h2, h3, rfl⟩, hp⟩
    refine ⟨h3 hp, ?_⟩
    rintro ⟨-, h | h⟩
    · exact h1 _ h hp.1
    · exact h2 _ h hp.2

variable {q}

/-- The digits of the window `[−n, n)` agree for any two words that code points of one box. -/
theorem gridBoxes_digits {n : ℕ} {b : Set (ℝ × ℝ)} (hb : b ∈ q.gridBoxes n) {f f' : ℤ → ℕ}
    (hf : q.Legal f) (hf' : q.Legal f') (h : q.codeP f 0 ∈ b) (h' : q.codeP f' 0 ∈ b) (l : ℤ)
    (hl : -(n : ℤ) ≤ l) (hl' : l < n) : f l = f' l := by
  obtain ⟨x, hx, x', hx', y, hy, y', hy', -, -, h1, h2, h3, rfl⟩ := hb
  have b1 := q.gridR_bounds hx
  have b2 := q.gridR_bounds hx'
  have b3 := q.gridY_bounds hy
  have b4 := q.gridY_bounds hy'
  rcases lt_or_ge l 0 with hneg | hpos
  · have := digits_eq_of_cutsR hf hf' n 0 (fun t ht htm => ?_) (-l - 1).toNat (by omega)
    · rwa [show (0 : ℤ) - 1 - ((-l - 1).toNat : ℤ) = l by omega] at this
    · have hto : t ∈ Set.Ioo x x' := Set.ordConnected_Ioo.uIcc_subset h.1 h'.1 htm
      refine h1 t ?_ hto
      simp only [gridR, Finset.mem_insert, Finset.mem_filter]
      exact Or.inr (Or.inr (Or.inr ⟨ht, by linarith [hto.1], by linarith [hto.2]⟩))
  · have := digits_eq_of_cutsY hf hf' n 0 (fun t ht htm => ?_) l.toNat (by omega)
    · rwa [show (0 : ℤ) + (l.toNat : ℤ) = l by omega] at this
    · have hto : t ∈ Set.Ioo y y' := Set.ordConnected_Ioo.uIcc_subset h.2 h'.2 htm
      refine h2 t ?_ hto
      simp only [gridY, Finset.mem_insert, Finset.mem_filter]
      exact Or.inr (Or.inr (Or.inr ⟨ht, by linarith [hto.1], by linarith [hto.2]⟩))

/-- Every point of the interior of `T` is the point `(r_0, y_0)` of a legal word. -/
theorem exists_codeP {p : ℝ × ℝ} (hp : p ∈ interior q.Tile) :
    ∃ f, q.Legal f ∧ q.codeP f 0 = p := by
  obtain ⟨f, hf⟩ := code_exists (q := q) (-p.1, p.2)
  exact ⟨f, hf.1, codes_interior hp hf⟩

theorem digitCell_subset (n : ℕ) (w : ℤ → ℕ) : q.digitCell n w ⊆ q.Tile := by
  rintro p ⟨f, hf, -, rfl⟩
  exact (code_bounds hf 0).1

/-- A box that meets a digit cell lies in it. -/
theorem gridBoxes_subset_cell {n : ℕ} {w : ℤ → ℕ} {b : Set (ℝ × ℝ)} (hb : b ∈ q.gridBoxes n)
    {p : ℝ × ℝ} (hp : p ∈ b) (hpw : p ∈ q.digitCell n w) : b ⊆ q.digitCell n w := by
  obtain ⟨f, hf, hfw, rfl⟩ := hpw
  intro p' hp'
  obtain ⟨f', hf', rfl⟩ := exists_codeP ((q.gridBoxes_interior b hb).2 hp')
  exact ⟨f', hf', fun l h1 h2 => (gridBoxes_digits hb hf' hf hp' hp l h1 h2).trans (hfw l h1 h2),
    rfl⟩

end CQuadData

/-- Paper: c:quadratic-finiteness ("Every fixed finite digit refinement has boundary a finite
union of line segments; its `δ`-neighborhood has area `O(δ)`"), both norms. -/
theorem cQuadTileRefinement_holds : CQuadTileRefinementStatement := by
  intro q n
  have hax := q.gridSegs_axis (n := n)
  have hun := q.gridBoxes_union n
  obtain ⟨C, -, hC⟩ := axis_area (q.gridSegs_finite n) fun s hs => (hax s hs).1
  refine ⟨q.gridSegs n, q.gridBoxes n, q.gridSegs_finite n, hax, q.gridBoxes_finite n,
    q.gridBoxes_isOpenBox, q.gridBoxes_disjoint n, hun, fun b hb => ?_, fun w => ⟨?_, ?_⟩, C, hC⟩
  · obtain ⟨u, u', v, v', h1, h2, hbe⟩ := q.gridBoxes_isOpenBox b hb
    have hp0 : (((u + u') / 2, (v + v') / 2) : ℝ × ℝ) ∈ b := by
      rw [hbe]
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩
    obtain ⟨w, hw, hwp⟩ := CQuadData.exists_codeP ((q.gridBoxes_interior b hb).2 hp0)
    refine ⟨w, fun p hp f hf => ?_⟩
    have e := CQuadData.codes_interior ((q.gridBoxes_interior b hb).2 hp) hf
    exact ⟨e, CQuadData.gridBoxes_digits hb hf.1 hw (e ▸ hp) (hwp ▸ hp0)⟩
  · refine ⟨{b ∈ q.gridBoxes n | b ⊆ q.digitCell n w}, fun b hb => hb.1, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, hps⟩
      have : p ∈ ⋃₀ q.gridBoxes n := by
        rw [← hun]; exact ⟨CQuadData.digitCell_subset n w hp, hps⟩
      obtain ⟨b, hb, hpb⟩ := this
      exact ⟨b, ⟨hb, CQuadData.gridBoxes_subset_cell hb hpb hp⟩, hpb⟩
    · rintro ⟨b, ⟨hb, hbc⟩, hpb⟩
      have : p ∈ q.Tile \ ⋃₀ q.gridSegs n := by rw [hun]; exact ⟨b, hb, hpb⟩
      exact ⟨hbc hpb, this.2⟩
  · intro p hp
    by_contra hps
    have hpT : p ∈ q.Tile :=
      closure_minimal (CQuadData.digitCell_subset n w) q.tile_isClosed hp.1
    have : p ∈ ⋃₀ q.gridBoxes n := by rw [← hun]; exact ⟨hpT, hps⟩
    obtain ⟨b, hb, hpb⟩ := this
    have hbo := (q.gridBoxes_interior b hb).1
    obtain ⟨p', hp'b, hp'c⟩ := mem_closure_iff.1 hp.1 b hbo hpb
    exact hp.2 (interior_maximal (CQuadData.gridBoxes_subset_cell hb hp'b hp'c) hbo hpb)

end GelfondSarnak.PisotNumeration
