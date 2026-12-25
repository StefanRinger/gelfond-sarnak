module

public import GelfondSarnak.Transfer.PolynomialRows.WeightMovement
public import GelfondSarnak.Transfer.PolynomialRows.ConstraintMeans

@[expose] public section

/-! # The actual original row selection and both unchanged weight means -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
open Polynomial Filter Parameters

/-- Paper: b:sp-rows, b:sp-avoid, b:sp-adm. The actual finite
row selection supplies its common denominator and its original bad set
together with both true weight means at every original good center.
The threshold precedes all polynomial coefficients, the selected stage,
the survivor set and the grid moduli. Thus choosing the surviving rows
does not introduce a later, data-dependent threshold. -/
theorem eventually_original_selection_with_means {Position Group : Type*}
    [Fintype Position] [Fintype Group] (cutoff B : ℕ)
    (hcutoff : 2 ≤ cutoff) (hB : cutoff + 10 ≤ B)
    (hcount : ∑ a : OriginalLabel Position Group cutoff, originalOrder cutoff a ≤ B)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau cutoff (Fintype.card (OriginalLabel Position Group cutoff)) /
      (10000 * B * rowHeightExponent cutoff B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (polynomial : Position → ℝ[X]) (constant : Group → ℝ),
        (∀ i, (polynomial i).natDegree ≤ cutoff) →
      ∀ sample : Finset ℤ, (∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ∃ (stage : ℕ) (active : Finset (OriginalLabel Position Group cutoff))
        (representation : RowRepresentation (originalRows cutoff polynomial constant) (originalOrder cutoff) active),
        let N := Y ^ rowZeta cutoff B (Fintype.card (OriginalLabel Position Group cutoff)) terminal stage
        let tau := rowTau cutoff stage
        let exceptional := originalBadSet (originalRows cutoff polynomial constant) active sample
          ⌊N ^ (weightF cutoff B : ℝ)⌋₊ (Y ^ (-tau))
        stage ≤ Fintype.card (OriginalLabel Position Group cutoff) ∧
        stage + active.card = Fintype.card (OriginalLabel Position Group cutoff) ∧
        RepresentationControl representation cutoff Y (N ^ (rowOmega cutoff ^ 4))
          (Y ^ (-40 * cutoff * tau)) ∧
        (exceptional.card : ℝ) ≤ (3 : ℝ) ^ B * Y * N ^ (-10 * (weightG cutoff B : ℝ)) ∧
        (∀ n ∈ sample, n ∉ exceptional →
          RowNonresonance (fun a : active => (originalRows cutoff polynomial constant a.val).eval (n : ℝ))
            (N ^ (weightF cutoff B : ℝ)) (Y ^ (-tau))) ∧
        ∀ (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hMD : M ∣ D ^ 2),
          (D : ℝ) ≤ N ^ ((weightC cutoff : ℝ) + 1) →
        ∀ n ∈ sample, n ∉ exceptional → ∀ A : ℤ,
          let order : active → ℕ := fun a => originalOrder cutoff a.val
          let data := constraintCoordinates order cutoff representation.denominator D M
            representation.denominator_pos hD hM (fun a => (originalOrder_bounds hcutoff a.val).2) hMD
          let radius := constraintRadius order cutoff N
          let value := fun a : active => (originalRows cutoff polynomial constant a.val).eval (n : ℝ)
          ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊ (fun u => (data.weight radius value (fun _ => 0) u : ℂ)) - 1‖ ≤
            2 * N ^ (-(10 * (weightG cutoff B : ℝ))) ∧
          ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
            (fun u => (data.weight (fun i => 2 * radius i) value (fun _ => 0) u : ℂ)) - 1‖ ≤
            2 * N ^ (-(10 * (weightG cutoff B : ℝ))) := by
  let stages := Fintype.card (OriginalLabel Position Group cutoff)
  have hcard : Fintype.card (OriginalLabel Position Group cutoff) ≤ B :=
    (originalLabel_card_le_order_sum hcutoff).trans hcount
  have horders (active : Finset (OriginalLabel Position Group cutoff)) :
      ∑ a : active, originalOrder cutoff a.val ≤ B := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ active)
      (fun _ _ _ => Nat.zero_le _)).trans hcount
  have hper (stage : Fin (stages + 1)) (active : Finset (OriginalLabel Position Group cutoff)) :=
    eventually_paper_constraint_means (fun a : active => originalOrder cutoff a.val) cutoff B
      (by omega) hB (fun a => (originalOrder_bounds hcutoff a.val).1)
      (fun a => (originalOrder_bounds hcutoff a.val).2) (horders active)
      (rowTau_pos (by omega) stage.val)
      (rowZeta_pos (by omega) B stages hterminal stage.val)
      (rowZeta_weight_margin (by omega) hB hterminal hterminalBound (by have := stage.isLt; omega))
  have hall := eventually_all.mpr (fun stage : Fin (stages + 1) =>
    eventually_all.mpr (hper stage))
  filter_upwards [eventually_paper_row_selection (κ := OriginalLabel Position Group cutoff)
    cutoff B (by omega) hB hcard hterminal hterminalBound, hall] with Y hselection hmeans
  intro polynomial constant hpolynomial sample hsample
  obtain ⟨stage, active, representation, hstage, hremaining, control, _, hbad, hgood⟩ :=
    hselection (originalRows cutoff polynomial constant) (originalOrder cutoff)
      (originalRows_natDegree cutoff polynomial constant hpolynomial) sample hsample
  refine ⟨stage, active, representation, hstage, hremaining, control, hbad, hgood, ?_⟩
  intro D M hD hM hMD hDheight n hn hgoodn A
  exact hmeans ⟨stage, by dsimp only [stages]; omega⟩ active
    representation.denominator D M representation.denominator_pos hD hM hMD control.height.1 hDheight
    (fun a : active => (originalRows cutoff polynomial constant a.val).eval (n : ℝ))
    (hgood n hn hgoodn) (fun _ => 0) A

end GelfondSarnak.Transfer.PolynomialRows
