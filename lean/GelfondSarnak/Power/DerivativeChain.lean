import GelfondSarnak.Power.FirstDerivativeCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Verified derivative chains and finite differences on their real domains -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Set

/-- Paper: b:sp-analytic. A finite chain records actual derivatives and continuity at both interval
endpoints. -/
structure DerivativeChainOn (F : ℕ → ℝ → ℝ) (r : ℕ) (a b : ℝ) : Prop where
  continuous : ∀ k ≤ r, ContinuousOn (F k) (Icc a b)
  derivative : ∀ k < r, ∀ x ∈ Ioo a b, HasDerivAt (F k) (F (k + 1) x) x

/-- Paper: b:sp-analytic. A shorter derivative chain retains all previously verified links. -/
theorem DerivativeChainOn.mono_order {F : ℕ → ℝ → ℝ} {r s : ℕ} {a b : ℝ}
    (h : DerivativeChainOn F r a b) (hs : s ≤ r) : DerivativeChainOn F s a b :=
  ⟨fun k hk => h.continuous k (hk.trans hs), fun k hk => h.derivative k (hk.trans_le hs)⟩

/-- Paper: b:sp-analytic. The exact derivative chain can be restricted to any smaller real interval.
-/
theorem DerivativeChainOn.mono_interval {F : ℕ → ℝ → ℝ} {r : ℕ} {a b c d : ℝ}
    (h : DerivativeChainOn F r a b) (hac : a ≤ c) (hdb : d ≤ b) : DerivativeChainOn F r c d := by
  constructor
  · intro k hk
    exact (h.continuous k hk).mono (Icc_subset_Icc hac hdb)
  · intro k hk x hx
    exact h.derivative k hk x ⟨hac.trans_lt hx.1, hx.2.trans_le hdb⟩

/-- Paper: b:sp-analytic. The derivative chain of a forward difference. -/
def differenceJet (h : ℝ) (F : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := F k (x + h) - F k x

/-- Paper: b:sp-analytic. Taking a positive finite difference shrinks the domain by precisely that
step. -/
theorem DerivativeChainOn.difference {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h : ℝ}
    (hF : DerivativeChainOn F r a b) (hh : 0 ≤ h) :
    DerivativeChainOn (differenceJet h F) r a (b - h) := by
  have hleft : Icc a (b - h) ⊆ Icc a b := by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
  have hright : MapsTo (fun x : ℝ => x + h) (Icc a (b - h)) (Icc a b) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  constructor
  · intro k hk
    exact ((hF.continuous k hk).comp (continuousOn_id.add continuousOn_const) hright).sub
      ((hF.continuous k hk).mono hleft)
  · intro k hk x hx
    have hxl : x ∈ Ioo a b := ⟨hx.1, by linarith [hx.2]⟩
    have hxr : x + h ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ((hF.derivative k hk (x + h) hxr).comp_add_const x h).sub
      (hF.derivative k hk x hxl)

/-- Paper: b:sp-analytic. The derivative lower and upper bounds pass through one finite difference
with exactly one factor of the step. -/
theorem differenceJet_bounds {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h lower upper x : ℝ}
    (hF : DerivativeChainOn F (r + 1) a b) (hh : 0 < h)
    (hbounds : ∀ y ∈ Ioo a b, lower ≤ F (r + 1) y ∧ F (r + 1) y ≤ upper)
    (hx : x ∈ Icc a (b - h)) :
    h * lower ≤ differenceJet h F r x ∧ differenceJet h F r x ≤ h * upper := by
  have hsubset : Icc x (x + h) ⊆ Icc a b := by
    intro y hy
    exact ⟨hx.1.trans hy.1, by linarith [hx.2, hy.2]⟩
  have hsubopen : Ioo x (x + h) ⊆ Ioo a b := by
    intro y hy
    exact ⟨hx.1.trans_lt hy.1, by linarith [hx.2, hy.2]⟩
  have hdiff : DifferentiableOn ℝ (F r) (Ioo x (x + h)) := fun y hy =>
    (hF.derivative r (by omega) y (hsubopen hy)).differentiableAt.differentiableWithinAt
  obtain ⟨y, hy, hmean⟩ := exists_deriv_eq_slope (F r) (by linarith : x < x + h)
    ((hF.continuous r (by omega)).mono hsubset) hdiff
  rw [(hF.derivative r (by omega) y (hsubopen hy)).deriv] at hmean
  have heq : F (r + 1) y * h = differenceJet h F r x := by
    dsimp only [differenceJet]
    have hden : x + h - x = h := by ring
    rw [hden] at hmean
    exact (eq_div_iff hh.ne').mp hmean
  have hb := hbounds y (hsubopen hy)
  constructor <;> nlinarith

/-- Paper: b:sp-analytic. Monotonicity of the top derivative is preserved by finite differencing one
order below. -/
theorem differenceJet_monotone {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h : ℝ}
    (hF : DerivativeChainOn F (r + 1) a b) (hh : 0 ≤ h)
    (hmono : MonotoneOn (F (r + 1)) (Ioo a b)) :
    MonotoneOn (differenceJet h F r) (Icc a (b - h)) := by
  have hd := hF.difference hh
  apply monotoneOn_of_deriv_nonneg (convex_Icc a (b - h)) (hd.continuous r (by omega))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd.derivative r (by omega) x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd.derivative r (by omega) x hx).deriv]
    have hxl : x ∈ Ioo a b := ⟨hx.1, by linarith [hx.2]⟩
    have hxr : x + h ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact sub_nonneg.mpr (hmono hxl hxr (by linarith))

/-- Paper: b:sp-analytic. The opposite monotonicity direction is preserved as well. -/
theorem differenceJet_antitone {F : ℕ → ℝ → ℝ} {r : ℕ} {a b h : ℝ}
    (hF : DerivativeChainOn F (r + 1) a b) (hh : 0 ≤ h)
    (hmono : AntitoneOn (F (r + 1)) (Ioo a b)) :
    AntitoneOn (differenceJet h F r) (Icc a (b - h)) := by
  have hd := hF.difference hh
  apply antitoneOn_of_deriv_nonpos (convex_Icc a (b - h)) (hd.continuous r (by omega))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd.derivative r (by omega) x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd.derivative r (by omega) x hx).deriv]
    have hxl : x ∈ Ioo a b := ⟨hx.1, by linarith [hx.2]⟩
    have hxr : x + h ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact sub_nonpos.mpr (hmono hxl hxr (by linarith))

end GelfondSarnak.PowerTransfer
