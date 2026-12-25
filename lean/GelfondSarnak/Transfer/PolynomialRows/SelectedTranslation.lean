module

public import GelfondSarnak.Transfer.PolynomialRows.ActualTranslation

@[expose] public section

/-! # Original row selection and translation at one common threshold -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.Transfer.PolynomialRows

open Classical Filter Parameters Polynomial
open scoped BigOperators

/-- The actual weighted-translation conclusion for one selected row representation. This is a result
property, with the original three uniform variables and no exceptional-count or movement input. -/
def OriginalPolynomialTranslation {Position Group : Type*} [Fintype Position] [Fintype Group]
    (degree : ℕ) (hdegree : 2 ≤ degree) (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    {active : Finset (OriginalLabel Position Group degree)}
    (representation : RowRepresentation (originalRows degree polynomial constant) (originalOrder degree) active)
    (sample : Finset ℤ) (Y tau zeta : ℝ) : Prop :=
  ∀ (D M R : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hR : 1 ≤ R) (hMD : M ∣ D ^ 2),
    M = D * R → (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) → (R : ℝ) ≤ Y ^ zeta →
    ∀ (U X T : ℕ) [NeZero U] [NeZero X] [NeZero T], U = ⌊Y ^ (2 * tau)⌋₊ →
    (X : ℝ) ≤ (Y ^ zeta) ^ 2 → (T : ℝ) ≤ (Y ^ zeta) ^ 2 →
    ∀ (A : ℤ) (L : ℕ),
    (∀ n ∈ Finset.range L, A + (n : ℤ) ∈ sample) →
    (∀ n ∈ Finset.range L, Y ≤ ((A + (n : ℤ) : ℤ) : ℝ) ∧ ((A + (n : ℤ) : ℤ) : ℝ) ≤ 2 * Y) →
    (L : ℝ) ≤ 2 * Y → ∀ G : ℤ → ℂ, (∀ n, ‖G n‖ ≤ 1) →
    let order : active → ℕ := fun a => originalOrder degree a.val
    let data := constraintCoordinates order degree representation.denominator D M
      representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
    let radius := constraintRadius order degree (Y ^ zeta)
    let value := fun (n : ℤ) (a : active) => (originalRows degree polynomial constant a.val).eval (n : ℝ)
    let law := (FiniteLaw.uniform (Fin U)).prod
      ((FiniteLaw.uniform (Fin X)).prod (FiniteLaw.uniform (Fin T)))
    ‖(Y : ℂ)⁻¹ * intervalSum A L G - (Y : ℂ)⁻¹ *
      intervalSum A L (fun n => law.complex (fun point =>
        (data.drawWeight radius value (fun _ _ => 0) n point : ℂ) *
          G (n + originalPolynomialShift degree representation.denominator D point)))‖ ≤
      (Y ^ zeta) ^ (-(1 : ℝ))

/-- Both genuine weight means of the same selected representation, at the original good centers. -/
def OriginalPolynomialConstraintMeans {Position Group : Type*} [Fintype Position] [Fintype Group]
    (degree B : ℕ) (hdegree : 2 ≤ degree) (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    {active : Finset (OriginalLabel Position Group degree)}
    (representation : RowRepresentation (originalRows degree polynomial constant) (originalOrder degree) active)
    (sample : Finset ℤ) (Y tau zeta : ℝ) : Prop :=
  ∀ (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hMD : M ∣ D ^ 2),
    (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
  ∀ n ∈ sample,
    n ∉ originalBadSet (originalRows degree polynomial constant) active sample
      ⌊(Y ^ zeta) ^ (weightF degree B : ℝ)⌋₊ (Y ^ (-tau)) → ∀ A : ℤ,
    let order : active → ℕ := fun a => originalOrder degree a.val
    let data := constraintCoordinates order degree representation.denominator D M
      representation.denominator_pos hD hM (fun a => (originalOrder_bounds hdegree a.val).2) hMD
    let radius := constraintRadius order degree (Y ^ zeta)
    let value := fun a : active => (originalRows degree polynomial constant a.val).eval (n : ℝ)
    ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊ (fun u => (data.weight radius value (fun _ => 0) u : ℂ)) - 1‖ ≤
      2 * (Y ^ zeta) ^ (-(10 * (weightG degree B : ℝ))) ∧
    ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
      (fun u => (data.weight (fun i => 2 * radius i) value (fun _ => 0) u : ℂ)) - 1‖ ≤
      2 * (Y ^ zeta) ^ (-(10 * (weightG degree B : ℝ)))

/-- Paper: b:sp-rows, b:sp-trans. The actual original row-selection algorithm and the
complete original-measure translation share one threshold before all polynomial coefficients
and the chosen stage. -/
theorem eventually_original_selection_with_translation {Position Group : Type*}
    [Fintype Position] [Fintype Group] (degree B : ℕ)
    (hdegree : 2 ≤ degree) (hB : degree + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel Position Group degree, originalOrder degree a ≤ B)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau degree (Fintype.card (OriginalLabel Position Group degree)) /
      (10000 * B * rowHeightExponent degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (polynomial : Position → ℝ[X]) (constant : Group → ℝ),
      (∀ i, (polynomial i).natDegree ≤ degree) →
      ∀ sample : Finset ℤ, (∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ∃ (stage : ℕ) (active : Finset (OriginalLabel Position Group degree))
        (representation : RowRepresentation (originalRows degree polynomial constant) (originalOrder degree) active),
        let zeta := rowZeta degree B (Fintype.card (OriginalLabel Position Group degree)) terminal stage
        let N := Y ^ zeta
        let tau := rowTau degree stage
        let exceptional := originalBadSet (originalRows degree polynomial constant) active sample
          ⌊N ^ (weightF degree B : ℝ)⌋₊ (Y ^ (-tau))
        stage ≤ Fintype.card (OriginalLabel Position Group degree) ∧
        stage + active.card = Fintype.card (OriginalLabel Position Group degree) ∧
        RepresentationControl representation degree Y (N ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) ∧
        (exceptional.card : ℝ) ≤ (3 : ℝ) ^ B * Y * N ^ (-(10 * (weightG degree B : ℝ))) ∧
        (∀ n ∈ sample, n ∉ exceptional →
          RowNonresonance (fun a : active => (originalRows degree polynomial constant a.val).eval (n : ℝ))
            (N ^ (weightF degree B : ℝ)) (Y ^ (-tau))) ∧
        OriginalPolynomialConstraintMeans degree B hdegree polynomial constant representation sample Y tau zeta ∧
        OriginalPolynomialTranslation degree hdegree polynomial constant representation sample Y tau zeta := by
  let stages := Fintype.card (OriginalLabel Position Group degree)
  have hper (stage : Fin (stages + 1)) :=
    eventually_actual_polynomial_translation degree B hdegree hB hcount
      (rowTau_pos (by omega) stage.val) (rowTau_le_first (by omega) stage.val)
      (rowZeta_pos (by omega) B stages hterminal stage.val)
      (rowZeta_weight_margin (by omega) hB hterminal hterminalBound (by have := stage.isLt; omega))
  filter_upwards [eventually_original_selection_with_means degree B hdegree hB hcount hterminal hterminalBound,
    eventually_all.mpr hper] with Y hselection htranslation
  intro polynomial constant hpolynomial sample hsample
  obtain ⟨stage, active, representation, hstage, hremaining, control, hbad, hgood, hmeans⟩ :=
    hselection polynomial constant hpolynomial sample hsample
  simp only [neg_mul] at hbad
  refine ⟨stage, active, representation, hstage, hremaining, control, hbad, hgood, hmeans, ?_⟩
  intro D M R hD hM hR hMD hMR hDbound hRbound U X T instU instX instT hU hX hT A L hinterval hcenters hL G hG
  exact htranslation ⟨stage, by dsimp only [stages]; omega⟩ polynomial constant hpolynomial active representation control
    D M R hD hM hR hMD hMR hDbound hRbound U X T hU hX hT sample A L hinterval hcenters hL hbad G hG

end GelfondSarnak.Transfer.PolynomialRows
