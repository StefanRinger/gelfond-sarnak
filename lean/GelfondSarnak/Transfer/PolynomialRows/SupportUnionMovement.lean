module

public import GelfondSarnak.Transfer.PolynomialRows.SupportMovement

@[expose] public section

/-! Both directions of the genuine original product support give uniform local movement. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-move.
On the union of the original and translated genuine weight supports,
every actual circle coordinate obeys the required relative movement.
The enlarged real interval is derived from the original point range. -/
theorem eventually_actual_support_union_movement {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree B : ℕ)
    (hdegree : 2 ≤ degree) (hB : degree + 10 ≤ B)
    (hcard : Fintype.card (OriginalLabel Position Group degree) ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (htauSmall : tau ≤ 1 / 100) (hzeta : 0 < zeta)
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
      ∀ (n x t : ℤ), Y ≤ (n : ℝ) → (n : ℝ) ≤ 2 * Y →
        |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 → |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
      let order : active → ℕ := fun a => originalOrder degree a.val
      let rows : active → ℝ[X] := fun a => originalRows degree polynomial constant a.val
      let data := constraintCoordinates order degree representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
      let radius := constraintRadius order degree (Y ^ zeta)
      let d := constraintDenominator degree representation.denominator * D * u
      (data.weight radius (fun a => (rows a).eval (n : ℝ)) (fun _ => 0) u ≠ 0 ∨
        data.weight radius (fun a => (rows a).eval ((n + (x + (d : ℤ) * t) : ℤ) : ℝ)) (fun _ => 0) u ≠ 0) →
      ∀ a : ConstraintLabel order,
        ‖data.coordinate (fun v => (rows v).eval ((n + (x + (d : ℤ) * t) : ℤ) : ℝ)) (fun _ => 0) u a -
          data.coordinate (fun v => (rows v).eval (n : ℝ)) (fun _ => 0) u a‖ ≤
            (Y ^ zeta) ^ (-3 : ℝ) * radius a := by
  have hexp : 3 * tau < (1 : ℝ) := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_actual_support_movement degree B hdegree hB hcard htau hzeta hsmall,
    eventually_polynomial_shift_sizes degree B (by omega) hB htau hzeta hsmall,
    eventually_const_mul_rpow_le 2 hexp] with Y hY hmove hsizes hhalf
  intro polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMD hMrelation
    hDHeight hR₀Height huHeight n x t hnLow hnHigh hx ht
  dsimp only
  intro hsupport a
  let d := constraintDenominator degree representation.denominator * D * u
  let w : ℤ := x + (d : ℤ) * t
  have hsize := hsizes representation.denominator D M u representation.denominator_pos hD hu control.height.1
    hDHeight huHeight x t hx ht
  have hw : |(w : ℝ)| ≤ Y / 2 := by
    rw [Real.rpow_one] at hhalf
    exact hsize.2.1.trans (by linarith)
  have hn : Y / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * Y := by constructor <;> linarith
  have hnw : Y / 2 ≤ ((n + w : ℤ) : ℝ) ∧ ((n + w : ℤ) : ℝ) ≤ 3 * Y := by
    rw [abs_le] at hw
    simp only [Int.cast_add]
    constructor <;> linarith
  rcases hsupport with hleft | hright
  · exact hmove polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMD hMrelation
      hDHeight hR₀Height huHeight n x t hn.1 hn.2 hx ht hleft a
  · have hback : n + w + (-x + (d : ℤ) * (-t)) = n := by dsimp only [w]; ring
    have hh := hmove polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMD hMrelation
      hDHeight hR₀Height huHeight (n + w) (-x) (-t) hnw.1 hnw.2
      (by simpa only [Int.cast_neg, abs_neg] using hx)
      (by simpa only [Int.cast_neg, abs_neg] using ht) hright a
    dsimp only at hh
    change ‖_ - _‖ ≤ _ at hh
    rw [hback, norm_sub_rev] at hh
    exact hh

end
end GelfondSarnak.Transfer.PolynomialRows
