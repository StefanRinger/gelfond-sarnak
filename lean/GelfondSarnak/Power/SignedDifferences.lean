import GelfondSarnak.Power.DerivativeChain

/-! # Signed finite differences with exact derivative domains -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Set

/-- Paper: b:sp-analytic. A signed step of size at most `H` retains an exact derivative chain on the
symmetrically trimmed interval. -/
theorem DerivativeChainOn.difference_bounded {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h H : ℝ}
    (hF : DerivativeChainOn F r a b) (hH : 0 ≤ H) (hstep : |h| ≤ H) :
    DerivativeChainOn (differenceJet h F) r (a + H) (b - H) := by
  have hstep' := abs_le.mp hstep
  have hleft : Icc (a + H) (b - H) ⊆ Icc a b := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hright : MapsTo (fun x : ℝ => x + h) (Icc (a + H) (b - H)) (Icc a b) := by
    intro x hx
    exact ⟨by linarith [hx.1, hstep'.1], by linarith [hx.2, hstep'.2]⟩
  constructor
  · intro k hk
    exact ((hF.continuous k hk).comp (continuousOn_id.add continuousOn_const) hright).sub
      ((hF.continuous k hk).mono hleft)
  · intro k hk x hx
    have hxl : x ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxr : x + h ∈ Ioo a b :=
      ⟨by linarith [hx.1, hstep'.1], by linarith [hx.2, hstep'.2]⟩
    exact ((hF.derivative k hk (x + h) hxr).comp_add_const x h).sub
      (hF.derivative k hk x hxl)

/-- Paper: b:sp-analytic. Uniform bounds retain a single sign throughout the real domain. -/
def SignedBoundsOn (f : ℝ → ℝ) (s : Set ℝ) (lower upper : ℝ) : Prop :=
  (∀ x ∈ s, lower ≤ f x ∧ f x ≤ upper) ∨
    (∀ x ∈ s, -upper ≤ f x ∧ f x ≤ -lower)

/-- Paper: b:sp-analytic. Signed derivative bounds pass through either orientation of a nonzero
step. -/
theorem differenceJet_signedBounds {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h H lower upper : ℝ}
    (hF : DerivativeChainOn F (r + 1) a b) (hH : 0 ≤ H) (hstep : |h| ≤ H) (hne : h ≠ 0)
    (hbounds : SignedBoundsOn (F (r + 1)) (Ioo a b) lower upper) :
    SignedBoundsOn (differenceJet h F r) (Icc (a + H) (b - H))
      (|h| * lower) (|h| * upper) := by
  have hstep' := abs_le.mp hstep
  rcases lt_or_gt_of_ne hne with hh | hh
  · have hpos : 0 < -h := by linarith
    have hdomain : ∀ x ∈ Icc (a + H) (b - H), x + h ∈ Icc a (b - (-h)) := by
      intro x hx
      exact ⟨by linarith [hx.1, hstep'.1], by linarith [hx.2]⟩
    rw [abs_of_neg hh]
    rcases hbounds with hb | hb
    · right
      intro x hx
      have hd := differenceJet_bounds hF hpos hb (hdomain x hx)
      dsimp only [differenceJet] at hd ⊢
      have heq : x + h + -h = x := by ring
      rw [heq] at hd
      constructor <;> nlinarith [hd.1, hd.2]
    · left
      intro x hx
      have hd := differenceJet_bounds hF hpos hb (hdomain x hx)
      dsimp only [differenceJet] at hd ⊢
      have heq : x + h + -h = x := by ring
      rw [heq] at hd
      constructor <;> nlinarith [hd.1, hd.2]
  · have hdomain : Icc (a + H) (b - H) ⊆ Icc a (b - h) := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, hstep'.2]⟩
    rw [abs_of_pos hh]
    rcases hbounds with hb | hb
    · left
      exact fun x hx => differenceJet_bounds hF hh hb (hdomain hx)
    · right
      intro x hx
      have hd := differenceJet_bounds hF hh hb (hdomain hx)
      constructor <;> nlinarith [hd.1, hd.2]

/-- Paper: b:sp-analytic. Finite differencing one order below preserves one of the two monotonicity
orientations. -/
theorem differenceJet_monotone_or_antitone {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h H : ℝ}
    (hF : DerivativeChainOn F (r + 1) a b) (hH : 0 ≤ H) (hstep : |h| ≤ H)
    (hmono : MonotoneOn (F (r + 1)) (Ioo a b) ∨ AntitoneOn (F (r + 1)) (Ioo a b)) :
    MonotoneOn (differenceJet h F r) (Icc (a + H) (b - H)) ∨
      AntitoneOn (differenceJet h F r) (Icc (a + H) (b - H)) := by
  have hd := hF.difference_bounded hH hstep
  have hstep' := abs_le.mp hstep
  have hdomain : ∀ x ∈ Ioo (a + H) (b - H), x ∈ Ioo a b ∧ x + h ∈ Ioo a b := by
    intro x hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hx.1, hstep'.1], by linarith [hx.2, hstep'.2]⟩⟩
  have hdiff : DifferentiableOn ℝ (differenceJet h F r) (interior (Icc (a + H) (b - H))) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hd.derivative r (by omega) x hx).differentiableAt.differentiableWithinAt
  have hnonneg (hderiv : ∀ x ∈ Ioo (a + H) (b - H), F (r + 1) x ≤ F (r + 1) (x + h)) :
      MonotoneOn (differenceJet h F r) (Icc (a + H) (b - H)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hd.continuous r (by omega)) hdiff
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd.derivative r (by omega) x hx).deriv]
    exact sub_nonneg.mpr (hderiv x hx)
  have hnonpos (hderiv : ∀ x ∈ Ioo (a + H) (b - H), F (r + 1) (x + h) ≤ F (r + 1) x) :
      AntitoneOn (differenceJet h F r) (Icc (a + H) (b - H)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hd.continuous r (by omega)) hdiff
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd.derivative r (by omega) x hx).deriv]
    exact sub_nonpos.mpr (hderiv x hx)
  rcases hmono with hm | hm <;> by_cases hh : 0 ≤ h
  · exact Or.inl (hnonneg fun x hx => hm (hdomain x hx).1 (hdomain x hx).2 (by linarith))
  · exact Or.inr (hnonpos fun x hx => hm (hdomain x hx).2 (hdomain x hx).1 (by linarith))
  · exact Or.inr (hnonpos fun x hx => hm (hdomain x hx).1 (hdomain x hx).2 (by linarith))
  · exact Or.inl (hnonneg fun x hx => hm (hdomain x hx).2 (hdomain x hx).1 (by linarith))

end GelfondSarnak.PowerTransfer
