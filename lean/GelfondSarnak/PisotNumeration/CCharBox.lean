import GelfondSarnak.PisotNumeration.CCharSampling

/-!
# The local saving in one box

Paper, proof of Theorem `c:pisot-character`: "Proposition c:arithmetic-sampling checks all
four tests ... Theorem c:pisot-local therefore supplies the local saving."

From the local theorem `CLocLocalStatement β` and a local representation (`CCharLocalRep`) of a
normalized sum `Y^{-1} ∑_{y ∈ J} G(y)` we obtain
`|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c_4 ‖D θ_{j_*}‖²} + err)` (`cchar_box_of_local`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cchar_norm_eR (t : ℝ) : ‖eR t‖ = 1 := by
  rw [eR, Complex.norm_exp]
  simp

/-- The distance to the nearest integer is even. -/
theorem cchar_distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  unfold distZ
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    rw [Int.cast_neg] at h
    calc _ ≤ |-x - -(round x : ℝ)| := h
      _ = |x - round x| := by rw [← abs_neg]; ring_nf
  · have h := round_le x (-(round (-x)))
    rw [Int.cast_neg] at h
    calc _ ≤ |x - -(round (-x) : ℝ)| := h
      _ = |-x - round (-x)| := by rw [← abs_neg]; ring_nf

theorem cchar_distZ_sign {ng : ℕ} (i : Fin ng) (D x : ℝ) :
    distZ (D * (ccharSign i * x)) = distZ (D * x) := by
  unfold ccharSign
  split_ifs
  · rw [one_mul]
  · rw [show D * (-1 * x) = -(D * x) by ring, cchar_distZ_neg]

theorem cchar_lower_bounded (ϑ : ℝ) : (ccharLower ϑ).Bounded :=
  ⟨fun _ _ => (cchar_norm_eR _).le, fun _ _ => (cchar_norm_eR _).le⟩

/-- The central factor of `ccharLower` ignores the integer remainder, so the lower value does
not depend on the denominator `D_1` and the cut `L`. -/
theorem cchar_lowerValue_eq (c : Fld β) (sh : CSampLocalShape β) (ε N ϑ : ℝ) (D₁ L : ℕ)
    (i : Fin sh.ng) (v : ℝ) :
    clocLowerValue c sh.g₀ ε N (fun _ : Fin 1 => 0) D₁ L i (ccharLower ϑ) v =
      ccharLowerValue c sh ε N ϑ i v := rfl

/-- A natural denominator of `c`. -/
theorem cchar_exists_denom (c : Fld β) : ∃ D₁ : ℕ, 1 ≤ D₁ ∧ IsIntegral ℤ ((D₁ : Fld β) * c) := by
  obtain ⟨D, hD, hint⟩ := exists_integral_multiple c
  refine ⟨D.natAbs, Int.natAbs_pos.mpr hD, ?_⟩
  rcases Int.natAbs_eq D with h | h
  · have : ((D.natAbs : ℤ) : Fld β) = (D : Fld β) := by rw [← h]
    rw [← Int.cast_natCast, this]; exact hint
  · have : ((D.natAbs : ℤ) : Fld β) = -(D : Fld β) := by
      rw [show (D.natAbs : ℤ) = -D by omega, Int.cast_neg]
    rw [← Int.cast_natCast, this, neg_mul]; exact hint.neg

/-- The weighted sum of the representation is bounded by the integrated absolute mean. -/
theorem cchar_rep_sum_le {n : ℕ} (mass : Fin n → ℝ) (hm : ∀ ι, 0 ≤ mass ι) (term mean : Fin n → ℂ)
    (ht : ∀ ι, ‖term ι‖ ≤ 1) :
    ‖∑ ι, (mass ι : ℂ) * term ι * mean ι‖ ≤ ∑ ι, mass ι * ‖mean ι‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm ι)]
  have h0 := norm_nonneg (mean ι)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ι) h0) (hm ι)
  rw [mul_assoc]; simpa using this

/-- Paper: c:pisot-character (proof), the local saving in one box. For a fixed shape and twist
degree, `c:pisot-local` turns every local representation of `Y^{-1} ∑_{y ∈ J} G(y)` into
`|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c_4 ‖D θ_{j_*}‖²} + err)`. -/
theorem cchar_box_of_local (hloc : CLocLocalStatement β) (c : Fld β) (hc : 0 < (c : ℝ))
    (sh : CSampLocalShape β) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ),
          0 < Y → CCharLocalRep c sh ε N k θ en Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^
            (-(c₄ * distZ ((resonanceD β : ℝ) * θ (en sh.jstar)) ^ 2)) + err) := by
  obtain ⟨D₁, hD₁, hD₁c⟩ := cchar_exists_denom c
  obtain ⟨ε₀, hε₀, hloc'⟩ := hloc c hc sh k 1 (fun _ => 0) D₁ hD₁ hD₁c
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hb⟩ := hloc' ε hε hεε₀
  refine ⟨C, c₄, N₀, hc₄, fun N hN θ en Y G J err hY hrep => ?_⟩
  obtain ⟨data, hdata, tw, htw, f, hf, term, hterm, hclose⟩ := hrep
  have hmain : ∑ ι, data.mass ι * ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N)
        (data.datum ι).step (tw ι) (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι)
        (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i)‖ ≤
      C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) *
        (ccharSign sh.g₀ * θ (en sh.jstar))) ^ 2)) :=
    hb N hN data hdata 0 (Nat.zero_le _) tw htw f hf
      (fun i j => ccharLower (ccharSign i * θ (en j))) (fun i j => cchar_lower_bounded _)
  rw [cchar_distZ_sign] at hmain
  set R := ∑ ι, (data.mass ι : ℂ) * term ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι)
        (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i) with hR
  have hRle := (cchar_rep_sum_le data.mass data.mass_nonneg term _ hterm).trans hmain
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤
      C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) * θ (en sh.jstar)) ^ 2)) + err := by
    have := norm_add_le ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y - R) R
    rw [sub_add_cancel] at this
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

end GelfondSarnak.PisotNumeration
