import GelfondSarnak.PisotNumeration.CXFtsFrame

/-!
# Two bookkeeping lemmas for the dyadic estimate

Paper, proof of Theorem `c:full-automata`, "Quantitative evaluation of the tables".

* `cxfts_piecewise_scale`: a `ℤ^m`-periodic function constant off `N` affine hyperplanes of the
  parameter cube stays so after the dilation `t ↦ D t`, with `N D^m + m D` hyperplanes. The
  common torus point of the two frames is `x = p(v/(D₊D₋β^R))`; the positive chart reads
  `D₋ x` and the negative chart `D₊ x`, and along the parameters of `c:ray-tori` the dilation of
  the torus point is the dilation of the parameter.
* `cxftsSubCut`, `cxfts_cut_split`: a progression cut splits into `q₀` cuts of modulus
  `q q₀` (on each of which `n mod q₀` is fixed, so that `P(n) + b mod D₋` is fixed).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets

section Scale

variable {m : Type} [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
/-- The floor of `D t_i` is determined by the signs of `t_i − c/D`, `1 ≤ c < D`. -/
theorem cxfts_floor_eq_of_signs {D : ℕ} (hD : 0 < D) {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ c : ℕ, 1 ≤ c → c < D → SignType.sign (a - (c : ℝ) / D) = SignType.sign (b - (c : ℝ) / D)) :
    ⌊(D : ℝ) * a⌋₊ = ⌊(D : ℝ) * b⌋₊ := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have key : ∀ x y : ℝ, x ∈ Set.Ico (0 : ℝ) 1 → y ∈ Set.Ico (0 : ℝ) 1 →
      (∀ c : ℕ, 1 ≤ c → c < D → SignType.sign (x - (c : ℝ) / D) =
        SignType.sign (y - (c : ℝ) / D)) → ⌊(D : ℝ) * x⌋₊ ≤ ⌊(D : ℝ) * y⌋₊ := by
    intro x y hx hy hxy
    by_contra hlt
    push Not at hlt
    set c := ⌊(D : ℝ) * x⌋₊ with hc
    have hc1 : 1 ≤ c := by omega
    have hcx : (c : ℝ) ≤ D * x := Nat.floor_le (by nlinarith [hx.1])
    have hcD : c < D := by
      have : (D : ℝ) * x < D := by nlinarith [hx.2]
      have h2 : ((c : ℕ) : ℝ) < D := lt_of_le_of_lt hcx this
      exact_mod_cast h2
    have hyc : (D : ℝ) * y < c := by
      have := Nat.lt_floor_add_one ((D : ℝ) * y)
      have h3 : ((⌊(D : ℝ) * y⌋₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      linarith
    have e1 : 0 ≤ x - (c : ℝ) / D := by
      rw [sub_nonneg, div_le_iff₀ hD0]; linarith
    have e2 : y - (c : ℝ) / D < 0 := by
      rw [sub_neg, lt_div_iff₀ hD0]; linarith
    have := hxy c hc1 hcD
    rw [sign_neg e2] at this
    rcases e1.lt_or_eq with e1 | e1
    · rw [sign_pos e1] at this; exact absurd this (by decide)
    · rw [← e1, sign_zero] at this; exact absurd this (by decide)
  exact le_antisymm (key a b ha hb h) (key b a hb ha fun c h1 h2 => (h c h1 h2).symm)

omit [Fintype m] [DecidableEq m] in
/-- The dilation of a parameter of the cube, reduced modulo `ℤ^m`, lies in the cube. -/
theorem cxfts_dilate_sub_mem {D : ℕ} {t : m → ℝ} (ht : t ∈ cTermCube m) :
    (fun i => (D : ℝ) * t i - (⌊(D : ℝ) * t i⌋₊ : ℝ)) ∈ cTermCube m := by
  intro i _
  have h0 : 0 ≤ (D : ℝ) * t i := mul_nonneg (Nat.cast_nonneg _) (ht i (Set.mem_univ _)).1
  exact ⟨sub_nonneg.2 (Nat.floor_le h0), by
    have := Nat.lt_floor_add_one ((D : ℝ) * t i); linarith⟩

omit [Fintype m] [DecidableEq m] in
/-- The floors of a dilated parameter of the cube are below `D`. -/
theorem cxfts_floor_lt {D : ℕ} (hD : 0 < D) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ⌊(D : ℝ) * a⌋₊ < D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h : (D : ℝ) * a < D := by nlinarith [ha.2]
  have := (Nat.floor_lt (mul_nonneg hD0.le ha.1)).2 h
  exact_mod_cast this

open Classical in
/-- Paper, c:full-automata (quantitative evaluation): dilation of the parameter keeps a
periodic table constant off polynomially many affine hyperplanes. -/
theorem cxfts_piecewise_scale (f : (m → ℝ) → ℂ)
    (hper : ∀ (t : m → ℝ) (z : m → ℤ), f (t + fun i => (z i : ℝ)) = f t) {N : ℝ}
    (hf : CTermPiecewise f N) {D : ℕ} (hD : 0 < D) :
    CTermPiecewise (fun t => f fun i => (D : ℝ) * t i)
      (N * (D : ℝ) ^ Fintype.card m + Fintype.card m * D) := by
  obtain ⟨F, hFc, hF0, hFs⟩ := hf
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set F₁ : Finset ((m → ℝ) × ℝ) := (F ×ˢ (Finset.univ : Finset (m → Fin D))).image
    fun pz => (fun k => (D : ℝ) * pz.1.1 k, pz.1.2 - ∑ k, pz.1.1 k * ((pz.2 k : ℕ) : ℝ))
    with hF₁
  set F₂ : Finset ((m → ℝ) × ℝ) := ((Finset.univ : Finset m) ×ˢ Finset.Ico 1 D).image
    fun ic => (fun k => if k = ic.1 then (1 : ℝ) else 0, -((ic.2 : ℝ) / D)) with hF₂
  refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
  · have h1n : F₁.card ≤ F.card * D ^ Fintype.card m := by
      rw [hF₁]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have h1 : (F₁.card : ℝ) ≤ N * (D : ℝ) ^ Fintype.card m := by
      have h2 : (F₁.card : ℝ) ≤ (F.card : ℝ) * (D : ℝ) ^ Fintype.card m := by
        exact_mod_cast h1n
      exact h2.trans (mul_le_mul_of_nonneg_right hFc (by positivity))
    have h2n : F₂.card ≤ Fintype.card m * (D - 1) := by
      rw [hF₂]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Nat.card_Ico]
    have h2 : (F₂.card : ℝ) ≤ Fintype.card m * D := by
      have h3 : (F₂.card : ℝ) ≤ (Fintype.card m : ℝ) * ((D - 1 : ℕ) : ℝ) := by exact_mod_cast h2n
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact_mod_cast Nat.sub_le D 1
    calc ((F₁ ∪ F₂).card : ℝ) ≤ F₁.card + F₂.card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := add_le_add h1 h2
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨⟨⟨a, b⟩, z⟩, hpz, rfl⟩ := Finset.mem_image.1 hp
      have ha : a ≠ 0 := hF0 _ (Finset.mem_product.1 hpz).1
      intro h0
      apply ha
      funext k
      have := congrFun h0 k
      simp only [Pi.zero_apply, mul_eq_zero] at this
      rcases this with h | h
      · exact absurd h hD0.ne'
      · exact h
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 hp
      intro h0
      have := congrFun h0 i
      simp at this
  · intro t ht t' ht' hsg
    -- equal floors
    have hfl : ∀ i, ⌊(D : ℝ) * t i⌋₊ = ⌊(D : ℝ) * t' i⌋₊ := by
      intro i
      refine cxfts_floor_eq_of_signs hD (ht i (Set.mem_univ _)) (ht' i (Set.mem_univ _))
        fun c hc1 hcD => ?_
      have hmem : ((fun k => if k = i then (1 : ℝ) else 0), -((c : ℝ) / D)) ∈ F₁ ∪ F₂ :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_product.2
          ⟨Finset.mem_univ _, Finset.mem_Ico.2 ⟨hc1, hcD⟩⟩, rfl⟩)
      have := hsg _ hmem
      simpa [Finset.sum_ite_eq', sub_eq_add_neg] using this
    set z : m → Fin D := fun i => ⟨⌊(D : ℝ) * t i⌋₊, cxfts_floor_lt hD (ht i (Set.mem_univ _))⟩
      with hz
    have hshift : ∀ s : m → ℝ, (∀ i, ⌊(D : ℝ) * s i⌋₊ = (z i : ℕ)) →
        f (fun i => (D : ℝ) * s i) = f (fun i => (D : ℝ) * s i - (⌊(D : ℝ) * s i⌋₊ : ℝ)) := by
      intro s _
      have h := hper (fun i => (D : ℝ) * s i - (⌊(D : ℝ) * s i⌋₊ : ℝ))
        (fun i => (⌊(D : ℝ) * s i⌋₊ : ℤ))
      rw [← h]
      congr 1
      funext i
      simp
    have ht1 : ∀ i, ⌊(D : ℝ) * t i⌋₊ = (z i : ℕ) := fun i => rfl
    have ht2 : ∀ i, ⌊(D : ℝ) * t' i⌋₊ = (z i : ℕ) := fun i => (hfl i).symm
    show f (fun i => (D : ℝ) * t i) = f (fun i => (D : ℝ) * t' i)
    rw [hshift t ht1, hshift t' ht2]
    refine hFs _ (cxfts_dilate_sub_mem ht) _ (cxfts_dilate_sub_mem ht') fun p hp => ?_
    have hmem : ((fun k => (D : ℝ) * p.1 k), p.2 - ∑ k, p.1 k * ((z k : ℕ) : ℝ)) ∈ F₁ ∪ F₂ :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, z), Finset.mem_product.2
        ⟨hp, Finset.mem_univ _⟩, rfl⟩)
    have h := hsg _ hmem
    have e : ∀ s : m → ℝ, (∀ i, ⌊(D : ℝ) * s i⌋₊ = (z i : ℕ)) →
        ∑ k, p.1 k * ((D : ℝ) * s k - (⌊(D : ℝ) * s k⌋₊ : ℝ)) + p.2 =
          ∑ k, (D : ℝ) * p.1 k * s k + (p.2 - ∑ k, p.1 k * ((z k : ℕ) : ℝ)) := by
      intro s hs
      have hk : ∀ k, p.1 k * ((D : ℝ) * s k - (⌊(D : ℝ) * s k⌋₊ : ℝ)) =
          (D : ℝ) * p.1 k * s k - p.1 k * ((z k : ℕ) : ℝ) := fun k => by rw [hs k]; ring
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib]
      ring
    rw [e t ht1, e t' ht2]
    exact h

end Scale

section Split

/-- The subcut of the residue `a + q t` modulo `q q₀` of a progression cut `(a mod q)`. -/
def cxftsSubCut (cut : ProgressionCut) (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (t : ℕ) : ProgressionCut where
  lower := cut.lower
  upper := cut.upper
  residue := cut.residue + (cut.modulus : ℤ) * t
  modulus := cut.modulus * q₀
  modulus_pos := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by have := cut.modulus_pos; omega) (by omega))

theorem cxfts_subCut_upper (cut : ProgressionCut) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (t : ℕ) :
    (cxftsSubCut cut q₀ hq₀ t).upper = cut.upper := rfl

/-- On a subcut the residue modulo `q₀` is fixed. -/
theorem cxfts_subCut_modEq (cut : ProgressionCut) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (t : ℕ) {N n : ℕ}
    (hn : n ∈ (cxftsSubCut cut q₀ hq₀ t).indices N) :
    Int.ModEq (q₀ : ℤ) (n : ℤ) (cut.residue + (cut.modulus : ℤ) * t) := by
  unfold ProgressionCut.indices at hn
  have h := (Finset.mem_filter.1 hn).2.2.2
  simp only [cxftsSubCut, Nat.cast_mul] at h
  exact Int.ModEq.of_mul_left _ h

/-- The fibre index of an element of a progression `a mod q`: `((n − a)/q) mod q₀`. -/
def cxftsFib (cut : ProgressionCut) (q₀ : ℕ) (n : ℕ) : ℕ :=
  ((((n : ℤ) - cut.residue) / cut.modulus) % q₀).toNat

theorem cxfts_fib_iff (cut : ProgressionCut) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {t : ℕ} (ht : t < q₀)
    (n : ℕ) :
    (Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue ∧ cxftsFib cut q₀ n = t) ↔
      Int.ModEq ((cut.modulus * q₀ : ℕ) : ℤ) (n : ℤ) (cut.residue + (cut.modulus : ℤ) * t) := by
  have hq : (cut.modulus : ℤ) ≠ 0 := by have := cut.modulus_pos; omega
  have hq₀' : (0 : ℤ) < q₀ := by exact_mod_cast hq₀
  constructor
  · rintro ⟨h1, h2⟩
    have hd : (cut.modulus : ℤ) ∣ (n : ℤ) - cut.residue := (Int.ModEq.dvd h1.symm)
    obtain ⟨k, hk⟩ := hd
    have hk' : ((n : ℤ) - cut.residue) / cut.modulus = k := by
      rw [hk, Int.mul_ediv_cancel_left _ hq]
    unfold cxftsFib at h2
    rw [hk'] at h2
    have hmod : k % q₀ = t := by
      have h0 : 0 ≤ k % (q₀ : ℤ) := Int.emod_nonneg _ hq₀'.ne'
      rw [← h2, Int.toNat_of_nonneg h0]
    have hk2 := Int.emod_add_mul_ediv k q₀
    refine (Int.modEq_iff_dvd.2 ⟨k / q₀, ?_⟩).symm
    push_cast
    rw [hmod] at hk2
    linear_combination hk - (cut.modulus : ℤ) * hk2
  · intro h
    obtain ⟨j, hj⟩ := (Int.ModEq.dvd h.symm)
    push_cast at hj
    have e : (n : ℤ) - cut.residue = cut.modulus * (t + q₀ * j) := by linear_combination hj
    refine ⟨(Int.modEq_iff_dvd.2 ⟨t + q₀ * j, ?_⟩).symm, ?_⟩
    · exact e
    · unfold cxftsFib
      rw [e, Int.mul_ediv_cancel_left _ hq, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]
      rfl

/-- Paper, c:full-automata (bookkeeping): a progression cut is the disjoint union of the
`q₀` subcuts modulo `q q₀`. -/
theorem cxfts_cut_split (cut : ProgressionCut) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ cut.indices N, f n =
      ∑ t ∈ Finset.range q₀, ∑ n ∈ (cxftsSubCut cut q₀ hq₀ t).indices N, f n := by
  classical
  have hq₀' : (0 : ℤ) < q₀ := by exact_mod_cast hq₀
  rw [← Finset.sum_fiberwise_of_maps_to (g := cxftsFib cut q₀) (t := Finset.range q₀)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < q₀ := Finset.mem_range.1 ht
    congr 1
    ext n
    unfold ProgressionCut.indices
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, hl, hu, hm⟩, hf⟩
      exact ⟨hI, hl, hu, (cxfts_fib_iff cut hq₀ ht' n).1 ⟨hm, hf⟩⟩
    · rintro ⟨hI, hl, hu, hm⟩
      obtain ⟨h1, h2⟩ := (cxfts_fib_iff cut hq₀ ht' n).2 hm
      exact ⟨⟨hI, hl, hu, h1⟩, h2⟩
  · intro n _
    rw [Finset.mem_range]
    unfold cxftsFib
    have h0 := Int.emod_nonneg (((n : ℤ) - cut.residue) / cut.modulus) hq₀'.ne'
    have h1 := Int.emod_lt_of_pos (((n : ℤ) - cut.residue) / cut.modulus) hq₀'
    omega

end Split

section Dilate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The common torus point and the torus points of the two frames:
`p(v/(D₊β^R)) = D₋ · p(v/(D₊D₋β^R))`. -/
theorem cxfts_cTermPt_mul (c : ℝ) (D₁ D₂ R : ℕ) (hD₂ : 0 < D₂) (v : ℝ) :
    cTermPt β c D₁ R v = fun k => (D₂ : ℝ) * cTermPt β c (D₁ * D₂) R v k := by
  have hD : (D₂ : ℝ) ≠ 0 := by exact_mod_cast hD₂.ne'
  funext k
  unfold cTermPt physPoint
  push_cast
  field_simp

/-- Along the parameters of `c:ray-tori`, the dilation of the torus point by `D₂` is the
dilation of the parameter: `D₂ · x_{D₁D₂}(t) = x_{D₁}(D₂ t)` for the data `a, U` of the
denominator `C D₁ D₂ N^R` read at the denominator `C D₁ N^R`. -/
theorem cxfts_torusPt_mul {s : ℕ} (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (M₁ D₂ : ℕ) (hD₂ : 0 < D₂) (vu vj : ℤ) (A : Fin s → ℤ)
    (t : Fin s × Fin (dimP β - 1) → ℝ) :
    (fun k => (D₂ : ℝ) * cTermTorusPt a U (M₁ * D₂) vu vj A t k) =
      cTermTorusPt a U M₁ vu vj A (fun lp => (D₂ : ℝ) * t lp) := by
  have hD : (D₂ : ℝ) ≠ 0 := by exact_mod_cast hD₂.ne'
  funext k
  unfold cTermTorusPt
  push_cast
  have hsum : ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (A lp.1 : ℝ) * ((D₂ : ℝ) * t lp) =
      (D₂ : ℝ) * ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (A lp.1 : ℝ) * t lp := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun lp _ => by ring
  rw [hsum, mul_add, mul_add]
  congr 2
  · rw [mul_div_assoc', mul_comm (M₁ : ℝ), ← div_div, mul_div_cancel_left₀ _ hD]
  · rw [mul_div_assoc', mul_comm (M₁ : ℝ), ← div_div, mul_div_cancel_left₀ _ hD]

end Dilate

section Combine

variable {m : Type} [Fintype m]

open Classical in
/-- Two piecewise functions combine: the union of the hyperplane sets. -/
theorem cxfts_piecewise_comb {f g : (m → ℝ) → ℂ} {N N' : ℝ} (hf : CTermPiecewise f N)
    (hg : CTermPiecewise g N') (op : ℂ → ℂ → ℂ) :
    CTermPiecewise (fun t => op (f t) (g t)) (N + N') := by
  obtain ⟨F, hFc, hF0, hFs⟩ := hf
  obtain ⟨G, hGc, hG0, hGs⟩ := hg
  refine ⟨F ∪ G, ?_, fun p hp => ?_, fun t ht t' ht' h => ?_⟩
  · calc ((F ∪ G).card : ℝ) ≤ F.card + G.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ N + N' := add_le_add hFc hGc
  · rcases Finset.mem_union.1 hp with hp | hp
    · exact hF0 p hp
    · exact hG0 p hp
  · show op (f t) (g t) = op (f t') (g t')
    rw [hFs t ht t' ht' fun p hp => h p (Finset.mem_union_left _ hp),
      hGs t ht t' ht' fun p hp => h p (Finset.mem_union_right _ hp)]

/-- Products of piecewise functions. -/
theorem cxfts_piecewise_mul {f g : (m → ℝ) → ℂ} {N N' : ℝ} (hf : CTermPiecewise f N)
    (hg : CTermPiecewise g N') : CTermPiecewise (fun t => f t * g t) (N + N') :=
  cxfts_piecewise_comb hf hg (· * ·)

/-- Scalar multiples of piecewise functions. -/
theorem cxfts_piecewise_smul {f : (m → ℝ) → ℂ} {N : ℝ} (hf : CTermPiecewise f N) (c : ℂ) :
    CTermPiecewise (fun t => c * f t) N := by
  obtain ⟨F, hFc, hF0, hFs⟩ := hf
  exact ⟨F, hFc, hF0, fun t ht t' ht' h => by
    show c * f t = c * f t'
    rw [hFs t ht t' ht' h]⟩

/-- Finite sums of piecewise functions. -/
theorem cxfts_piecewise_sum {ι : Type} (s : Finset ι) {f : ι → (m → ℝ) → ℂ} {N : ℝ}
    (hf : ∀ i ∈ s, CTermPiecewise (f i) N) :
    CTermPiecewise (fun t => ∑ i ∈ s, f i t) (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, fun p hp => absurd hp (Finset.notMem_empty _), fun t _ t' _ _ => ?_⟩
    simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h3 := cxfts_piecewise_comb h1 h2 (· + ·)
    rw [Finset.card_insert_of_notMem ha]
    have e : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; rw [Finset.sum_insert ha]
    rw [e]
    convert h3 using 1
    push_cast; ring

end Combine

end GelfondSarnak.PisotNumeration
