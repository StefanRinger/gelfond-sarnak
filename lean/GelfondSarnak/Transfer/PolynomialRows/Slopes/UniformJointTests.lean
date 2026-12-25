module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.UniformJointDistribution
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.TestIndices

@[expose] public section

/-! Simultaneous test events with thresholds uniform before both the
outer sample space and the scale-dependent test family are chosen. -/
set_option autoImplicit false
open scoped BigOperators
universe u v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- Paper: b:sp-marg, b:sp-mix, b:sp-pol, b:mb-slopeleading.
All polynomial-slope failures lie in one explicitly defined original
product-law event of mass at most `12 C/Q`. The statement includes the
quadratic constant-phase case, every positive slope degree, and both
`Q^(-40)` marginal and the smaller `Q^(-50)` mixed thresholds. -/
theorem eventually_uniform_joint_test_union {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (ι : Type u) [Fintype ι], ∀ (κ : Type v) [Fintype κ], ∀ (Q : ℕ), 2 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      ∀ (C : ℝ), 0 ≤ C → (Fintype.card κ : ℝ) ≤ C * (Q : ℝ) ^ 30 →
      ∀ (outer : FiniteLaw ι) (phase : κ → ι → ℝ[X]) (order : κ → ℕ),
      (∀ a, order a < degree) → (∀ a i, (phase a i).natDegree ≤ order a) →
      (∀ a, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree → ∀ I : ArcSet,
        |outer.real (fun i => if (((m : ℝ) * (phase a i).coeff (order a) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0)
          - I.length| ≤ 5 * N ^ (-(4 * rowOmega degree))) →
      ∀ (hZ : 0 < ⌊N ^ (2 : ℝ)⌋₊) (A : ℤ),
      letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊))).real
        (fun p => if ∃ a : κ,
          circleNorm ((phase a p.1).eval (((A + p.2.val : ℤ) : ℝ))) < ((Q : ℝ) ^ 40)⁻¹
          then 1 else 0) ≤ 12 * C / Q := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_uniform_joint_all_degrees hdegree] with N hN hlocal
  intro ι inst κ instκ Q hQ hQheight C hC hcard outer phase order horder hphase hdistribution hZ A
  letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
  have hQtwo : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by linarith
  have hQ40 : (2 : ℝ) ≤ (Q : ℝ) ^ 40 := hQtwo.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hQone (show 1 ≤ 40 by omega))
  have hhalf : ((Q : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hQ40
  have hper (a : κ) := small_circle_mass_of_discrepancy
    (outer.prod (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊)))
    (fun p => (phase a p.1).eval (((A + p.2.val : ℤ) : ℝ)))
    (show 0 ≤ ((Q : ℝ) ^ 40)⁻¹ by positivity) hhalf
    (hlocal ι (order a) (horder a) Q (by omega) hQheight outer (phase a) (hphase a) (hdistribution a) hZ A)
  have hunion := finite_event_union_bound
    (outer.prod (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊)))
    (fun a : κ => fun p => circleNorm ((phase a p.1).eval (((A + p.2.val : ℤ) : ℝ))) < ((Q : ℝ) ^ 40)⁻¹)
    (fun _ => 2 * ((Q : ℝ) ^ 40)⁻¹ + (7 * N ^ (-(3 * rowOmega degree)) + 3 / (Q : ℝ) ^ 60)) hper
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hunion
  apply hunion.trans
  apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
  simpa only [div_eq_mul_inv] using slope_test_union_budget hdegree hN (show 1 ≤ Q by omega) hC hQheight


end
end GelfondSarnak.Transfer.PolynomialRows
