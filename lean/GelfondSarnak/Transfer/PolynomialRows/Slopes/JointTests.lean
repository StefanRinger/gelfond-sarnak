module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.JointAllDegrees

@[expose] public section

/-! One original-measure exceptional event pays every mixed and marginal
slope test at once, with the full `Q^30` index count retained. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- The selected slack pays the complete finite test count before any
conditioning of the original weighted law. -/
theorem slope_test_union_budget {degree Q : ℕ} (hdegree : 1 ≤ degree)
    {N C : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hQheight : (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    C * (Q : ℝ) ^ 30 *
      (2 / (Q : ℝ) ^ 40 + (7 * N ^ (-(3 * rowOmega degree)) + 3 / (Q : ℝ) ^ 60)) ≤
      12 * C / Q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have ho := (rowOmega_bounds hdegree).1
  have hsmall := rowOmega_le_small hdegree
  have hcube := rowOmega_cube_le hdegree
  have hmargin : 31 * rowOmega degree ^ 4 ≤ 3 * rowOmega degree := by
    have hh := mul_le_mul_of_nonneg_right hcube ho.le
    nlinarith [mul_le_mul_of_nonneg_right hsmall ho.le]
  have hpower : (Q : ℝ) ^ 31 ≤ N ^ (31 * rowOmega degree ^ 4) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQheight 31).trans_eq
    rw [rpow_nat_power hNpos.le]
    norm_num
    congr 1
    ring
  have htail : (Q : ℝ) ^ 31 * N ^ (-(3 * rowOmega degree)) ≤ 1 := by
    calc
      _ ≤ N ^ (31 * rowOmega degree ^ 4) * N ^ (-(3 * rowOmega degree)) :=
        mul_le_mul_of_nonneg_right hpower (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (31 * rowOmega degree ^ 4 - 3 * rowOmega degree) := by
        rw [← Real.rpow_add hNpos]; congr 1
      _ ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN (show
          31 * rowOmega degree ^ 4 - 3 * rowOmega degree ≤ 0 by linarith)
  have h40 : (Q : ℝ) ^ 31 / (Q : ℝ) ^ 40 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hQone (by omega))
  have h60 : (Q : ℝ) ^ 31 / (Q : ℝ) ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hQone (by omega))
  apply (le_div_iff₀ hQpos).mpr
  calc
    _ = C * (2 * ((Q : ℝ) ^ 31 / (Q : ℝ) ^ 40) +
      7 * ((Q : ℝ) ^ 31 * N ^ (-(3 * rowOmega degree))) +
      3 * ((Q : ℝ) ^ 31 / (Q : ℝ) ^ 60)) := by ring
    _ ≤ C * 12 := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

/-- Paper: b:sp-marg, b:sp-mix, b:sp-pol, b:mb-slopeleading.
All polynomial-slope failures lie in one explicitly defined original
product-law event of mass at most `12 C/Q`. The statement includes the
quadratic constant-phase case, every positive slope degree, and both
`Q^(-40)` marginal and the smaller `Q^(-50)` mixed thresholds. -/
theorem eventually_joint_slope_test_union {ι κ : Type*} [Fintype ι] [Fintype κ]
    {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (Q : ℕ), 2 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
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
    eventually_joint_all_slope_degrees (ι := ι) hdegree] with N hN hlocal
  intro Q hQ hQheight C hC hcard outer phase order horder hphase hdistribution hZ A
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
    (hlocal (order a) (horder a) Q (by omega) hQheight outer (phase a) (hphase a) (hdistribution a) hZ A)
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
