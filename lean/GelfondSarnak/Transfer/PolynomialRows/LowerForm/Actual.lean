module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Quantitative

@[expose] public section

/-! The genuine selected original weight supplies the full polynomial local affine form. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The unchanged original label of the divided derivative at the specified order. -/
def originalDerivativeLabel {Position Group : Type*} (degree : ℕ) (i : Position)
    (j : ℕ) (hj : 2 ≤ j) (hjs : j ≤ degree) : OriginalLabel Position Group degree :=
  Sum.inl (i, ⟨j - 2, by omega⟩)

/-- The original derivative label has its exact assigned order. -/
theorem originalDerivativeLabel_order {Position Group : Type*} (degree : ℕ) (i : Position)
    (j : ℕ) (hj : 2 ≤ j) (hjs : j ≤ degree) :
    originalOrder degree (originalDerivativeLabel (Group := Group) degree i j hj hjs) = j := by
  simp only [originalDerivativeLabel, originalOrder]
  omega

/-- The actual original derivative row is the corresponding coefficient of the translated
polynomial. -/
theorem originalDerivativeLabel_eval {Position Group : Type*} (degree : ℕ)
    (polynomial : Position → ℝ[X]) (constant : Group → ℝ) (i : Position)
    (j : ℕ) (hj : 2 ≤ j) (hjs : j ≤ degree) (n : ℝ) :
    (originalRows degree polynomial constant (originalDerivativeLabel degree i j hj hjs)).eval n =
      (taylor n (polynomial i)).coeff j := by
  simp only [originalDerivativeLabel, originalRows, taylor_coeff, Nat.sub_add_cancel hj]

/-- Paper: b:sp-lowform.
The genuine selected-row product weight constructs the full local affine
form for every original polynomial position. Congruence is exact at every
integer local time, and the same remainder is bounded on the entire real
interval `|t|≤3N`. -/
theorem eventually_actual_lower_affine_form {Position Group : Type*}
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
      ∀ (D M R u : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M), 1 ≤ R → 1 ≤ u →
      ∀ hMD : M ∣ D ^ 2,
        M = D * R → (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
        (R : ℝ) ≤ Y ^ zeta → (u : ℝ) ≤ Y ^ (2 * tau) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
      let order : active → ℕ := fun a => originalOrder degree a.val
      let data := constraintCoordinates order degree representation.denominator D M
        representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
      let radius := constraintRadius order degree (Y ^ zeta)
      let d := constraintDenominator degree representation.denominator * D * u
      data.weight radius (fun a => (originalRows degree polynomial constant a.val).eval (n : ℝ)) (fun _ => 0) u ≠ 0 →
      ∀ Q : ℝ, 0 < Q → Q ≤ Y ^ zeta →
      ∀ (i : Position) (x z : ℤ), |(x : ℝ)| ≤ 2 * (Y ^ zeta) ^ 2 → |(z : ℝ)| ≤ 2 * (Y ^ zeta) ^ 2 →
        Int.ModEq (R : ℤ) z x →
      ∃ remainder : ℝ[X], remainder.natDegree ≤ degree ∧
        (∀ t : ℤ, ∃ multiple : ℤ,
          (polynomial i).eval ((n : ℝ) + z + (d : ℝ) * t) = (polynomial i).eval ((n : ℝ) + z) +
            (d : ℝ) * (polynomial i).derivative.eval ((n : ℝ) + x) * t +
              remainder.eval (t : ℝ) + (multiple : ℝ) * M) ∧
        (∀ t : ℝ, |t| ≤ 3 * Y ^ zeta → |remainder.eval t| ≤ (Q ^ 10)⁻¹) := by
  have hs : 1 ≤ degree := by omega
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_all_original_returns degree B hs hB hcard htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_quantitative_lower_form degree hs)]
    with Y hY hall hlower
  intro polynomial constant hpolynomial active representation control D M R u hD hM hR hu hMD hMrelation
    hDHeight hRHeight huHeight n hnLow hnHigh
  dsimp only
  intro hsupport Q hQ hQN i x z hx hz hcongruent
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have returns := hall (originalRows degree polynomial constant) (originalOrder degree)
    (fun a => (originalOrder_bounds hdegree a).1) (fun a => (originalOrder_bounds hdegree a).2)
    active representation control D M u hD hM hu hMD hDHeight huHeight n hnLow hnHigh hsupport
  let b := constraintDenominator degree representation.denominator
  let d := b * D * u
  have hrelation : (b * u) * M = R * d := by rw [hMrelation]; exact constraint_linear_shift_relation _ _ _ _
  have hMdiv : M ∣ d ^ 2 := (dvd_mul_right M b).trans (constraint_shift_square_dvd b D M u hMD)
  have hlinear : ∀ j, 2 ≤ j → j ≤ degree → circleNorm ((b * u : ℕ) * (taylor (n : ℝ) (polynomial i)).coeff j) ≤
      (Y ^ zeta) ^ (-((weightH degree * j : ℕ) : ℝ) + 1) := by
    intro j hj hjs
    have hh := returns (originalDerivativeLabel degree i j hj hjs) 1 (by omega)
      (by rw [originalDerivativeLabel_order]; omega)
    simpa only [originalDerivativeLabel_order, originalDerivativeLabel_eval, constraintPrefactor, ite_true, b] using hh
  have hhigher : ∀ j, 2 ≤ j → j ≤ degree → ∀ k, 2 ≤ k → k ≤ j →
      circleNorm ((d : ℝ) ^ k * (taylor (n : ℝ) (polynomial i)).coeff j / M) ≤
        (Y ^ zeta) ^ (-((weightH degree * j : ℕ) : ℝ) + 1) := by
    intro j hj hjs k hk hkj
    have hh := returns (originalDerivativeLabel degree i j hj hjs) k (by omega)
      (by rw [originalDerivativeLabel_order]; exact hkj)
    rw [originalDerivativeLabel_order, originalDerivativeLabel_eval,
      constraintPrefactor_cast hM hMdiv (by omega), if_neg (by omega : k ≠ 1)] at hh
    convert hh using 1 <;> congr 1 <;> ring
  obtain ⟨remainder, hdegreeR, hcongruence, herror⟩ := hlower (taylor (n : ℝ) (polynomial i))
    (by simpa only [natDegree_taylor] using hpolynomial i) (b * u) d M R hM hR hrelation
    (lower_form_modulus_bound degree D R M hMrelation hN hDHeight hRHeight)
    Q hQ hQN x z hx hz hcongruent hlinear hhigher
  refine ⟨remainder, hdegreeR, ?_, herror⟩
  intro t
  obtain ⟨multiple, he⟩ := hcongruence t
  refine ⟨multiple, ?_⟩
  simpa only [taylor_eval, derivative_taylor_eval, add_assoc, add_comm, add_left_comm] using he

end
end GelfondSarnak.Transfer.PolynomialRows
