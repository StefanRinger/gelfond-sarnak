import GelfondSarnak.PisotNumeration.CUpTLeafItems

/-!
# From a leaf system to the conclusion of c:upper-tree

Paper: c:upper-tree. A leaf system satisfying the leaf hypotheses for every unit-modulus
branch of the upper factors, with the marginal, congruence and size items of its base and an
insertion bound for `X'`, yields `UpperTreeConclusion` with `A = ∑_e a_e` directions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d)

theorem G_zero_eq (Fl : Fin ng → Fin nS → ℝ → ℂ) (x t : ℤ) :
    L.G Dt Fl 0 x t = e (MvPolynomial.eval ![(x : ℝ), (t : ℝ)] Dt.tw) *
      (∏ i, ∏ j, Fl i j ((Dt.P i j).eval ((x : ℝ) + Dt.dst * t))) *
      ∏ b, ∏ j, Dt.f b j (fun m => (Dt.P (Dt.grp b) j).eval ((x : ℝ) + Dt.dst * t) * Dt.v b m) := by
  unfold G lowerF labelF
  rw [Finset.filter_true_of_mem (fun b _ => Nat.zero_le _)]

/-- Paper: c:upper-tree, the conclusion for a leaf system. -/
theorem leaf_conclusion {dstar : ℕ} (s : ℕ) (R : ι → ℕ) (σ : Fin L.K → ι → ℝ)
    (δ : Fin L.K → ℝ) (errL : ℝ) (N Q C c : ℝ) (R₀ : ℕ) (αC : Fin dstar → ℝ)
    (xOf : L.Base → ℤ) (ηins : ℝ)
    (hf : ∀ b j y, ‖Dt.f b j y‖ ≤ 1) (hgrid : ∀ b j, CUpGridFunction d (R b) (Dt.f b j))
    (hH : ∀ f' : ι → Fin nS → (Fin d → ℝ) → ℂ, (∀ b j, CUpGridFunction d (R b) (f' b j)) →
      (∀ b j y, ‖f' b j y‖ = 1) → L.Hyp d₀ { Dt with f := f' } s R σ δ errL)
    (h1 : ∀ φ : ℤ → ℝ, (L.hist d₀ xOf).base.real (fun b => φ ((L.hist d₀ xOf).x b)) =
      cupRealMean ⌊N ^ 2⌋₊ φ)
    (h2 : ∀ E : Set ℤ, |(L.hist d₀ xOf).base.real (fun b => E.indicator 1 ((L.hist d₀ xOf).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ C * Q ^ (-5 : ℝ))
    (h3 : ∀ b, (L.hist d₀ xOf).base.weight b ≠ 0 →
      (L.hist d₀ xOf).X b ≡ (L.hist d₀ xOf).x b [ZMOD (R₀ : ℤ)] ∧
        ∀ k, (R₀ : ℤ) ∣ (L.hist d₀ xOf).D b k)
    (h4 : ∀ ι0, L.intLaw.weight ι0 ≠ 0 → ∀ u : Fin L.K → ℤ,
      (∀ e, 1 - ((L.r e * L.na d₀ e * L.Bl e : ℕ) : ℤ) ≤ u e ∧
        u e ≤ L.Y e + ((L.r e * L.na d₀ e * L.Bl e : ℕ) : ℤ)) →
      |((L.Xint ι0 + ∑ e, L.S ι0 e * u e : ℤ) : ℝ)| ≤ 2 * N ^ 2)
    (h5 : s = 1 → ∀ b, (L.hist d₀ xOf).base.weight b ≠ 0 →
      (L.hist d₀ xOf).X b = (L.hist d₀ xOf).x b ∧ ∀ k, (L.hist d₀ xOf).D b k = R₀)
    (h6 : ∀ (e : Fin L.K) (ι0 : L.Int), L.intLaw.weight ι0 ≠ 0 →
      (∀ b j z, CharProp s Q (C * Q ^ (-20 : ℝ)) αC (L.lawOf e b j ι0 z) (L.S ι0 e * L.r e)) ∧
      CharProp s Q (C * Q ^ (-20 : ℝ)) αC (L.tlaw e ι0) (L.S ι0 e * L.r e))
    (hins : ∀ J : ℤ → ℂ, (∀ z, ‖J z‖ ≤ 1) →
      ‖(L.intLaw.prod L.leafLaw).complex (fun b => J (L.Xp b)) - cupMean ⌊N ^ 2⌋₊ J‖ ≤ ηins)
    (hη : 0 ≤ ηins)
    (herr : (2 : ℝ) ^ L.AT d₀ * 2 ^ (2 ^ L.AT d₀) * ηins + L.K * (L.Zf d₀ * errL) ≤
      C * Q ^ (-c)) :
    UpperTreeConclusion s (L.AT d₀) L.B N Q C c Dt.T Dt.dst R₀ Dt.tw Dt.P Dt.grp Dt.v Dt.f αC := by
  refine ⟨L.hist d₀ xOf, h1, h2, h3, L.hist_point_bound d₀ xOf N h4, h5,
    L.hist_character d₀ xOf s Q _ αC h6, ?_⟩
  intro Fl hFl
  apply cupT_unit_reduction
  intro ε
  set f' : ι → Fin nS → (Fin d → ℝ) → ℂ := fun b j y => cupUnitBranch (ε (b, j)) (Dt.f b j y)
  have H := hH f' (fun b j => (hgrid b j).unitBranch _)
    (fun b j y => norm_cupUnitBranch _ (hf b j y))
  have hm := L.leaf_main d₀ { Dt with f := f' } Fl H hFl xOf
  have hT := H.hT
  let J : ℤ → ℂ := fun z => cupMean Dt.T (fun t => L.G { Dt with f := f' } Fl 0 z t)
  have hJ : ∀ z, ‖J z‖ ≤ 1 := fun z => norm_cupMean_le _ hT _
    (fun t => L.norm_G_le { Dt with f := f' } Fl (fun b j y => (H.hunit b j y).le) hFl _ _ _)
  have horig : cupOriginalMean ⌊N ^ 2⌋₊ Dt.T Dt.dst Dt.tw Dt.P Dt.grp Dt.v f' Fl =
      cupMean ⌊N ^ 2⌋₊ J := by
    unfold cupOriginalMean
    congr 1; funext x
    simp only [J]
    congr 1; funext t
    rw [L.G_zero_eq]
  have hins' := hins J hJ
  have hle : ‖cupOriginalMean ⌊N ^ 2⌋₊ Dt.T Dt.dst Dt.tw Dt.P Dt.grp Dt.v f' Fl‖ ≤
      ‖(L.intLaw.prod L.leafLaw).complex (fun b => J (L.Xp b))‖ + ηins := by
    rw [horig]
    have := norm_sub_norm_le (cupMean ⌊N ^ 2⌋₊ J)
      ((L.intLaw.prod L.leafLaw).complex (fun b => J (L.Xp b)))
    rw [norm_sub_rev] at this
    linarith
  have hX1 : ‖cupOriginalMean ⌊N ^ 2⌋₊ Dt.T Dt.dst Dt.tw Dt.P Dt.grp Dt.v f' Fl‖ ≤ 1 := by
    rw [horig]
    rcases Nat.eq_zero_or_pos ⌊N ^ 2⌋₊ with h0 | hpos
    · rw [h0]; simp [cupMean]
    · exact norm_cupMean_le _ hpos _ hJ
  have hU1 : ‖(L.intLaw.prod L.leafLaw).complex (fun b => J (L.Xp b))‖ ≤ 1 :=
    FiniteLaw.norm_complex_le_const _ _ _ (fun b => hJ _)
  have hp := cupT_pow_le_of_le (2 ^ L.AT d₀) (norm_nonneg _) hX1 (norm_nonneg _) hU1 hη hle
  have hm' : ‖(L.intLaw.prod L.leafLaw).complex (fun b => J (L.Xp b))‖ ^ (2 ^ L.AT d₀) ≤
      (L.hist d₀ xOf).mean (fun bs pairs =>
        cupLowerMean Dt.T Dt.dst Dt.P Fl ((L.hist d₀ xOf).point bs pairs)) +
      L.K * (L.Zf d₀ * errL) := hm
  push_cast at hp
  linarith

end CUpTLeaf

end GelfondSarnak.PisotNumeration
