module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintEvaluation

@[expose] public section

/-! Actual original product support gives the complete coordinate movement. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-move.
On the support of the genuine original product weight, every genuine
polynomial constraint moves by at most `N^(-3)` times its own radius.
All derivative models and original returns are constructed from the
selected identities and this support; neither is an input assumption. -/
theorem eventually_actual_support_movement {Position Group : Type*}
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
      ∀ (D M R₀ u : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M), 1 ≤ R₀ → 1 ≤ u →
      ∀ hMD : M ∣ D ^ 2,
        M = D * R₀ →
        (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
        (R₀ : ℝ) ≤ Y ^ zeta → (u : ℝ) ≤ Y ^ (2 * tau) →
      ∀ (n x t : ℤ), Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 → |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      let order : active → ℕ := fun a => originalOrder degree a.val
      let rows : active → ℝ[X] := fun a => originalRows degree polynomial constant a.val
      let data := constraintCoordinates order degree representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
      let radius := constraintRadius order degree (Y ^ zeta)
      let d := constraintDenominator degree representation.denominator * D * u
      data.weight radius (fun a => (rows a).eval (n : ℝ)) (fun _ => 0) u ≠ 0 →
      ∀ a : ConstraintLabel order,
        ‖data.coordinate (fun v => (rows v).eval ((n + (x + (d : ℤ) * t) : ℤ) : ℝ)) (fun _ => 0) u a -
          data.coordinate (fun v => (rows v).eval (n : ℝ)) (fun _ => 0) u a‖ ≤
            (Y ^ zeta) ^ (-3 : ℝ) * radius a := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_actual_row_movement degree B hdegree hB hcard htau hzeta hsmall] with Y hY hmove
  intro polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMD hMrelation
    hDHeight hR₀Height huHeight n x t hnLow hnHigh hx ht
  dsimp only
  intro hsupport a
  let order : active → ℕ := fun a => originalOrder degree a.val
  let rows : active → ℝ[X] := fun a => originalRows degree polynomial constant a.val
  have hN : 0 < Y ^ zeta := Real.rpow_pos_of_pos (zero_lt_one.trans_le hY) _
  have returns := constraint_polynomial_weight_support rows order degree representation.denominator D M
    representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).1)
    (fun a => (originalOrder_bounds hdegree a.val).2) hMD hN n u hsupport
  rw [constraint_polynomial_coordinate_change]
  exact hmove polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMrelation hMD
    hDHeight hR₀Height huHeight n x t hnLow hnHigh hx ht returns a.1.val (a.2.val + 1) (by omega)
    (Nat.succ_le_iff.mpr a.2.isLt)

end
end GelfondSarnak.Transfer.PolynomialRows
