module

public import GelfondSarnak.Transfer.PolynomialRows.SupportUnionMovement

@[expose] public section

/-! The genuine polynomial product weight satisfies the paper movement bound. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The survivor constraint count is bounded by the original sum of assigned orders. -/
theorem originalConstraintLabel_card_le {Position Group : Type*}
    [Fintype Position] [Fintype Group] {degree B : ℕ}
    (active : Finset (OriginalLabel Position Group degree))
    (hcount : ∑ a : OriginalLabel Position Group degree, originalOrder degree a ≤ B) :
    Fintype.card (ConstraintLabel (fun a : active => originalOrder degree a.val)) ≤ B := by
  rw [constraintLabel_card, Finset.sum_coe_sort]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ active) (fun _ _ _ => Nat.zero_le _)).trans hcount

/-- The original number of rows is bounded by the original sum of their positive orders. -/
theorem originalLabel_card_le_order_sum {Position Group : Type*}
    [Fintype Position] [Fintype Group] {degree : ℕ} (hdegree : 2 ≤ degree) :
    Fintype.card (OriginalLabel Position Group degree) ≤
      ∑ a : OriginalLabel Position Group degree, originalOrder degree a := by
  calc
    _ = ∑ _a : OriginalLabel Position Group degree, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun a _ => (originalOrder_bounds hdegree a).1)

/-- The coordinate estimate on the support union controls the weight by
its doubled companion at the unchanged original point. -/
theorem constraint_weight_move {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) {B : ℕ} (hcard : Fintype.card ι ≤ B)
    (radius : ι → ℝ) (hr : ∀ i, 0 < radius i)
    (value value' : κ → ℝ) (target : ι → ℝ) (u : ℕ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (hsmall : epsilon ≤ 1 / 3)
    (hmove : data.weight radius value target u ≠ 0 ∨ data.weight radius value' target u ≠ 0 →
      ∀ i, ‖data.coordinate value' target u i - data.coordinate value target u i‖ ≤ epsilon * radius i) :
    |data.weight radius value' target u - data.weight radius value target u| ≤
      (B : ℝ) * (6 : ℝ) ^ B * epsilon * data.weight (fun i => 2 * radius i) value target u := by
  have hh := productTentWeight_move radius hr (data.coordinate value target u)
    (data.coordinate value' target u) hepsilon hsmall (fun hs i => by
      simpa only [norm_sub_rev] using hmove hs i)
  rw [abs_sub_comm] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (product_move_count_bound hcard) hepsilon)
  exact (productTentWeight_bounds (fun i => 2 * radius i) (fun i => mul_pos (by norm_num) (hr i)) _).1

/-- Paper: b:sp-move.
The actual selected original polynomial weight obeys the complete pointwise
movement bound, with its doubled-radius companion at the original point. -/
theorem eventually_actual_weight_movement {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree B : ℕ)
    (hdegree : 2 ≤ degree) (hB : degree + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel Position Group degree, originalOrder degree a ≤ B)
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
      |data.weight radius (fun a => (rows a).eval ((n + (x + (d : ℤ) * t) : ℤ) : ℝ)) (fun _ => 0) u -
        data.weight radius (fun a => (rows a).eval (n : ℝ)) (fun _ => 0) u| ≤
          (B : ℝ) * (6 : ℝ) ^ B * (Y ^ zeta) ^ (-3 : ℝ) *
            data.weight (fun a => 2 * radius a) (fun a => (rows a).eval (n : ℝ)) (fun _ => 0) u := by
  have hcard := (originalLabel_card_le_order_sum hdegree).trans hcount
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_actual_support_union_movement degree B hdegree hB hcard htau htauSmall hzeta hsmall,
    eventually_const_mul_rpow_le 3 (by linarith : zeta * (-3 : ℝ) < 0)] with Y hY hmove hepsilon
  intro polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMD hMrelation
    hDHeight hR₀Height huHeight n x t hnLow hnHigh hx ht
  dsimp only
  have hN : 0 < Y ^ zeta := Real.rpow_pos_of_pos (zero_lt_one.trans_le hY) _
  have hepsilonSmall : (Y ^ zeta) ^ (-3 : ℝ) ≤ 1 / 3 := by
    rw [Real.rpow_zero] at hepsilon
    rw [← Real.rpow_mul (zero_le_one.trans hY)]
    linarith
  apply constraint_weight_move _ (originalConstraintLabel_card_le active hcount) _
    (constraintRadius_pos _ _ hN) _ _ _ u (Real.rpow_nonneg hN.le _) hepsilonSmall
  exact hmove polynomial constant hpolynomial active representation control D M R₀ u hD hM hR₀ hu hMD hMrelation
    hDHeight hR₀Height huHeight n x t hnLow hnHigh hx ht

end
end GelfondSarnak.Transfer.PolynomialRows
