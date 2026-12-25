module

public import GelfondSarnak.Transfer.PolynomialRows.GeometricBudgets

@[expose] public section

/-! The exact final height and coefficient-error savings from the geometric row scales. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-rows.
The product of all previous integer amplifications fits the stated
`N^(omega^4)` height, and all old coefficient errors fit `Y^(-40 s tau)`.
The proof uses the actual finite products and original error sums. -/
theorem eventually_final_row_budgets (degree stage : ℕ) (hdegree : 1 ≤ degree)
    (zeta tau : ℕ → ℝ) {omega K : ℝ}
    (homega : 0 < omega) (homegaOne : omega ≤ 1) (hK : 1 ≤ K)
    (hzeta : ∀ t ≤ stage, 0 < zeta t) (hsmall : zeta stage ≤ tau stage)
    (hstep : ∀ t < stage, zeta t = (omega ^ 5 / (100 * K)) * zeta (t + 1))
    (htau : ∀ t, 0 < tau t)
    (htauStep : ∀ t, tau t = (100 * (degree : ℝ)) * tau (t + 1)) :
    ∀ᶠ Y : ℝ in atTop,
      eliminationHeight (fun t => Y ^ (zeta t * K)) stage ≤ (Y ^ zeta stage) ^ (omega ^ 4) ∧
      eliminationError (fun t => Y ^ (zeta t * K))
        (fun t => Y ^ (-(99 / 100) * tau t)) stage ≤ Y ^ (-40 * degree * tau stage) := by
  have hprefix := prefix_height_exponent_le zeta homega homegaOne hK stage
    (fun t ht => (hzeta t ht).le) hstep
  have hpow : 0 < omega ^ 4 := by positivity
  have hpowOne : omega ^ 4 ≤ 1 := pow_le_one₀ homega.le homegaOne
  have hheight : K * (∑ t ∈ Finset.range stage, zeta t) < zeta stage * omega ^ 4 := by
    nlinarith [mul_pos (hzeta stage le_rfl) hpow]
  have hzetaBound : zeta stage * omega ^ 4 ≤ tau stage := by
    exact (mul_le_mul_of_nonneg_left hpowOne (hzeta stage le_rfl).le).trans (by simpa using hsmall)
  have hdegreeR : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have htauPos := htau stage
  have herror : K * (∑ t ∈ Finset.range stage, zeta t) -
      (99 / 100) * (100 * (degree : ℝ)) * tau stage < -40 * degree * tau stage := by
    nlinarith [mul_le_mul_of_nonneg_right hdegreeR (htau stage).le]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le ((2 : ℝ) ^ stage) hheight,
    eventually_const_mul_rpow_le ((stage : ℝ) * (2 : ℝ) ^ stage) herror] with Y hY hheightY herrorY
  refine ⟨?_, ?_⟩
  · rw [eliminationHeight_power (zero_lt_one.trans_le hY), ← Real.rpow_mul (by linarith : 0 ≤ Y)]
    exact hheightY
  · exact (eliminationError_power_le hY zeta tau K stage (by linarith : (1 : ℝ) ≤ 100 * degree)
      (fun t => (htau t).le) htauStep).trans herrorY

/-- Weakening the exact stage invariant uses only the two proved
numerical bounds; the original polynomial identities are preserved. -/
theorem RepresentationControl.mono {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    {representation : RowRepresentation rows order active} {degree : ℕ} {Y H E H' E' : ℝ}
    (control : RepresentationControl representation degree Y H E)
    (hY : 0 ≤ Y) (hH : H ≤ H') (hE : E ≤ E') :
    RepresentationControl representation degree Y H' E' := by
  refine ⟨⟨control.height.1.trans hH, fun a v => (control.height.2 a v).trans hH⟩,
    control.integer_degree, control.error_degree, ?_⟩
  intro a i hi
  exact (control.coefficients a i hi).trans
    (div_le_div_of_nonneg_right hE (by positivity))

end
end GelfondSarnak.Transfer.PolynomialRows
