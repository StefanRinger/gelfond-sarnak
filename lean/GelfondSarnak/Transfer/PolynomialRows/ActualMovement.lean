module

public import GelfondSarnak.Transfer.PolynomialRows.ShiftSizes

@[expose] public section

/-! The actual divided-derivative rows and selected identities give coordinate movement. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Evaluation of the normalized row is the original value divided by its assigned denominator
power. -/
theorem normalizedRow_eval {κ : Type*} (rows : κ → ℝ[X]) (order : κ → ℕ)
    (denominator : ℕ) (a : κ) (x : ℝ) :
    (normalizedRow rows order denominator a).eval x = (rows a).eval x / (denominator : ℝ) ^ order a := by
  simp only [normalizedRow, eval_mul, eval_C, div_eq_mul_inv]
  ring

/-- Paper: b:sp-move.
For the actual original derivative list, the selected row identities and
original constraint returns imply every normalized coordinate movement.
The derivative models, their coefficients, and the complete local shift
sizes are derived here, rather than supplied as analytic hypotheses. -/
theorem eventually_actual_row_movement {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree B : ℕ)
    (hdegree : 2 ≤ degree) (hB : degree + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel Position Group degree) ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (polynomial : Position → ℝ[X]) (constant : Group → ℝ),
        (∀ i, (polynomial i).natDegree ≤ degree) →
      ∀ (active : Finset (OriginalLabel Position Group degree))
        (representation : RowRepresentation (originalRows degree polynomial constant) (originalOrder degree) active),
        RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) →
      ∀ (D M R₀ u : ℕ), 1 ≤ D → 1 ≤ M → 1 ≤ R₀ → 1 ≤ u →
        M = D * R₀ → M ∣ D ^ 2 →
        (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
        (R₀ : ℝ) ≤ Y ^ zeta → (u : ℝ) ≤ Y ^ (2 * tau) →
      ∀ (n x t : ℤ), Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 → |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      let b := constraintDenominator degree representation.denominator
      let d := b * D * u
      ConstraintReturns (fun a : active => originalOrder degree a.val) (b * u) d M
        (fun a : active => (normalizedRow (originalRows degree polynomial constant) (originalOrder degree)
          representation.denominator a).eval (n : ℝ))
        (fun a : active => (Y ^ zeta) ^ (-((weightH degree * originalOrder degree a.val : ℕ) : ℝ))) →
      ∀ (v : OriginalLabel Position Group degree) (k : ℕ), 1 ≤ k → k ≤ originalOrder degree v →
        circleNorm ((constraintPrefactor (b * u) d M k : ℝ) *
          ((normalizedRow (originalRows degree polynomial constant) (originalOrder degree)
              representation.denominator v).eval ((n : ℝ) + (x + (d : ℤ) * t : ℤ)) -
            (normalizedRow (originalRows degree polynomial constant) (originalOrder degree)
              representation.denominator v).eval (n : ℝ))) ≤
          (Y ^ zeta) ^ (-3 : ℝ) * (Y ^ zeta) ^ (-((weightH degree * originalOrder degree v : ℕ) : ℝ)) := by
  have hs : 1 ≤ degree := by omega
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_normalized_coordinate_movement degree B hs hB hcard htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_original_derivative_models (Position := Position) (Group := Group) degree hdegree),
    eventually_polynomial_shift_sizes degree B hs hB htau hzeta hsmall]
    with Y hY hmove hmodels hsizes
  intro polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMrelation hMD
    hDHeight hR₀Height huHeight n x t hnLow hnHigh hx ht
  dsimp only
  intro returns v k hk hkOrder
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hmodels' := hmodels polynomial constant hpolynomial active representation Y (Y ^ (-40 * degree * tau))
    hYpos (Real.rpow_nonneg hYpos.le _) control
  choose model hmodelDegree hmodelCoefficient hmodelError using
    fun i : Fin degree => hmodels' v (i.val + 1) (by omega)
  have hsize := hsizes representation.denominator D M u representation.denominator_pos hD hu control.height.1
    hDHeight huHeight x t hx ht
  have hrelation : (constraintDenominator degree representation.denominator * u) * M =
      R₀ * (constraintDenominator degree representation.denominator * D * u) := by
    rw [hMrelation]
    exact constraint_linear_shift_relation _ _ _ _
  exact hmove (originalRows degree polynomial constant) (originalOrder degree) active representation.denominator
    representation.denominator_pos v (originalRows_natDegree degree polynomial constant hpolynomial v)
    (originalOrder_bounds hdegree v).2 model
    (constraintDenominator degree representation.denominator * u)
    (constraintDenominator degree representation.denominator * D * u) M R₀ k hk hkOrder hR₀ hM
    (dvd_mul_right _ _) (constraint_shift_square_dvd _ D M u hMD) hrelation n x t hR₀Height
    (hsize.2.2 k (hkOrder.trans (originalOrder_bounds hdegree v).2)) hx ht hsize.2.1
    hmodelCoefficient (fun i => hmodelError i n ⟨hnLow, hnHigh⟩) returns

end
end GelfondSarnak.Transfer.PolynomialRows
