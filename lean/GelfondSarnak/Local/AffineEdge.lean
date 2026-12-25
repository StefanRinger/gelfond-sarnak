module

public import GelfondSarnak.Local.AffineBudgets
public import GelfondSarnak.Parameters.EpsilonMargins

@[expose] public section

/-! # The uniform asymptotic high-order induction step -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Polynomial Filter

/-- Paper: `b:sp-aff`, the finite binomial loss has exactly the exponent `3s nu` used in the paper.
-/
theorem affine_edge_loss_identity {N : ℝ} (hN : 0 < N) (s : ℕ) (nu parentGamma : ℝ) :
    ((s : ℝ) + 1) * (2 : ℝ) ^ s * (N ^ nu) ^ s * (2 * N ^ (2 * nu)) ^ s * N ^ (-parentGamma / 2) =
      (((s : ℝ) + 1) * (4 : ℝ) ^ s) * N ^ (3 * s * nu - parentGamma / 2) := by
  rw [mul_pow, rpow_nat_power hN.le, rpow_nat_power hN.le]
  have hfour : (2 : ℝ) ^ s * 2 ^ s = (4 : ℝ) ^ s := by rw [← mul_pow]; norm_num
  calc
    _ = ((s : ℝ) + 1) * ((2 : ℝ) ^ s * 2 ^ s) *
        (N ^ (nu * s) * N ^ (2 * nu * s) * N ^ (-parentGamma / 2)) := by ring
    _ = _ := by
      rw [hfour, ← Real.rpow_add hN, ← Real.rpow_add hN]
      congr 2
      ring

/-- Paper: `b:sp-aff`, one fresh actual return propagates all nonlinear orders across the next edge
with the original gamma scale. -/
theorem eventually_higherReturns_child {s : ℕ} (b : ℝ) {gamma parentGamma nu : ℝ}
    (hb : 0 ≤ b) (hgamma : 0 < gamma) (hparent : 0 < parentGamma) (hnu : 0 ≤ nu)
    (hshrink : gamma ≤ parentGamma / 1000000)
    (hnuSmall : 3 * (s : ℝ) * nu ≤ parentGamma / 100) :
    ∀ᶠ N : ℝ in atTop, ∀ (P : ℝ[X]), P.natDegree ≤ s →
      ∀ (k : ℕ) (R : ℤ) (l : ℕ),
      (l : ℝ) ≤ N ^ nu → |(R : ℝ)| ≤ 2 * N ^ (2 * nu) →
      circleNorm (P.coeff k * (l : ℝ) ^ k) ≤ b * N ^ (-(89 / 100 : ℝ) * gamma) →
      HigherReturns s (k + 1) (N ^ (-parentGamma / 2)) P →
      HigherReturns s k (N ^ (-gamma / 2)) (childTaylor P R l) := by
  filter_upwards [eventually_affine_edge_budget s b hgamma hparent hshrink hnuSmall,
    eventually_gt_atTop (1 : ℝ)] with N hbudget hN
  intro P hP k R l hl hR hcurrent hhigher
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hL : 1 ≤ N ^ nu := Real.one_le_rpow hN.le hnu
  have hU : 1 ≤ 2 * N ^ (2 * nu) := by
    have hh := Real.one_le_rpow hN.le (show 0 ≤ 2 * nu by positivity)
    linarith
  have hh := higherReturns_child P hP R l hL hU hl hR
    (mul_nonneg hb (Real.rpow_nonneg hNpos.le _)) (Real.rpow_nonneg hNpos.le _) hcurrent hhigher
  apply hh.mono
  rw [affine_edge_loss_identity hNpos]
  exact hbudget

/-- Paper: `b:sp-aff`, the exact selected epsilon supplies the final real-interval error uniformly
in all polynomial data. -/
theorem eventually_affine_form_from_high_returns {shape : Targets.LocalShape}
    (fixed : Targets.LocalFixed shape) (hs : 2 ≤ shape.degree) {gamma : ℝ}
    (hgamma : minimumGamma fixed ≤ gamma) :
    ∀ᶠ N : ℝ in atTop, ∀ (Q Y : ℝ), 1 ≤ Q → 1 ≤ Y →
      Q ≤ N ^ localEpsilon fixed → Y ≤ N ^ (gamma / (100000 * (shape.degree : ℝ) ^ 2)) →
      ∀ (P : ℝ[X]), P.natDegree ≤ shape.degree → ∀ z D M : ℝ,
      HigherReturns shape.degree 2 (N ^ (-gamma / 2)) (scaledTaylor P z D M) →
      ∃ g : ℝ[X], g.natDegree ≤ shape.degree ∧
        (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
          P.eval z / M + (D * P.derivative.eval z / M) * (y : ℝ) + g.eval (y : ℝ) + (n : ℝ)) ∧
        (∀ y : ℝ, |y| ≤ 3 * Y → |g.eval y| ≤ (Q ^ 10)⁻¹) := by
  have hg := (minimumGamma_pos fixed).trans_le hgamma
  filter_upwards [eventually_affine_interval_budget shape.degree_pos hg (localEpsilon_pos fixed)
    (localEpsilon_internal_budget fixed hs hgamma), eventually_gt_atTop (1 : ℝ)] with N hbudget hN
  intro Q Y hQ hY hQupper hYupper P hP z D M hreturns
  obtain ⟨g, hgdegree, hgeval, hgnorm⟩ := affine_form_of_taylor_bounds P shape.degree_pos hP z D M
    (Real.rpow_nonneg (zero_le_one.trans hN.le) _) (by linarith : 1 ≤ 3 * Y)
    (by intro i hi his; simpa only [scaledTaylor_coeff] using hreturns i hi his)
  refine ⟨g, hgdegree, hgeval, ?_⟩
  intro y hy
  exact (hgnorm y hy).trans (hbudget Q Y hQ hY hQupper hYupper)

end GelfondSarnak.Local
