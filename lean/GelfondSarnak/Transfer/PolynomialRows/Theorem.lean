module

public import GelfondSarnak.Transfer.PolynomialRows.ExceptionalBudget

@[expose] public section

/-! Original polynomial-row selection with the exact geometric scales and original bad-set bound. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-rows.
The final coefficient invariant is the displayed absolute polynomial
coefficient power, including its original degree index. -/
theorem representation_error_coeff_power {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    {representation : RowRepresentation rows order active} {degree : ℕ} {Y H tau : ℝ}
    (hY : 0 < Y)
    (control : RepresentationControl representation degree Y H (Y ^ (-40 * (degree : ℝ) * tau)))
    (a : κ) (i : ℕ) (hi : i ≤ degree) :
    |(representation.error a).coeff i| ≤ Y ^ (-(i : ℝ) - 40 * degree * tau) := by
  have hh := control.coefficients a i hi
  rw [← Real.rpow_natCast Y i, ← Real.rpow_sub hY] at hh
  convert hh using 1
  congr 1
  ring

/-- Paper: b:sp-adm, b:sp-rows.
For all sufficiently large original intervals, the exact finite removal
construction produces original surviving rows, a common positive integer
denominator, order-preserving integer coefficients, integer polynomial
parts, and coefficient errors at the paper's stated scales. The full
exceptional set is fixed on the original sample, has the required weight
budget, and its complement satisfies every original surviving-row test.
All thresholds are uniform in the polynomial coefficients and the sample. -/
theorem eventually_paper_row_selection {κ : Type*} [Fintype κ]
    (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    (hcard : Fintype.card κ ≤ B) {terminal : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau degree (Fintype.card κ) /
      (10000 * B * rowHeightExponent degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (rows : κ → ℝ[X]) (order : κ → ℕ),
      (∀ a, (rows a).natDegree ≤ degree) →
      ∀ sample : Finset ℤ, (∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ∃ (stage : ℕ) (survivors : Finset κ)
        (representation : RowRepresentation rows order survivors),
        let N := Y ^ rowZeta degree B (Fintype.card κ) terminal stage
        let tau := rowTau degree stage
        let exceptional := originalBadSet rows survivors sample ⌊N ^ (weightF degree B : ℝ)⌋₊ (Y ^ (-tau))
        stage ≤ Fintype.card κ ∧ stage + survivors.card = Fintype.card κ ∧
        RepresentationControl representation degree Y (N ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * (degree : ℝ) * tau)) ∧
        StoppingScale rows survivors sample ⌊N ^ (weightF degree B : ℝ)⌋₊ (Y ^ (-tau))
          (N ^ (-(rowDensityExponent degree B : ℝ)) * Y) ∧
        (exceptional.card : ℝ) ≤ (3 : ℝ) ^ B * Y * N ^ (-10 * (weightG degree B : ℝ)) ∧
        ∀ n ∈ sample, n ∉ exceptional →
          RowNonresonance (fun a : survivors => (rows a).eval (n : ℝ))
            (N ^ (weightF degree B : ℝ)) (Y ^ (-tau)) := by
  let zeta := rowZeta degree B (Fintype.card κ) terminal
  let tau := rowTau degree
  have hB1 : 1 ≤ B := by omega
  have hzeta (t : ℕ) : 0 < zeta t := rowZeta_pos hdegree B (Fintype.card κ) hterminal t
  have hsmall (t : ℕ) (ht : t ≤ Fintype.card κ) :
      zeta t * rowDensityExponent degree B * inverseExponent degree ≤ tau t / 100 :=
    rowZeta_inverse_margin hdegree hB1 hterminal hterminalBound ht
  have hK₁ : (0 : ℝ) < rowDensityExponent degree B := by
    have hp := weight_parameters_pos hdegree hB
    have hn : 0 < rowDensityExponent degree B := by unfold rowDensityExponent; omega
    exact_mod_cast hn
  have hK : (rowDensityExponent degree B : ℝ) * inverseExponent degree + weightF degree B ≤
      rowHeightExponent degree B := by
    exact_mod_cast (rowHeightExponent_margin degree B).le
  have hselect := eventually_select_original_rows (κ := κ) degree zeta tau
    (fun t _ => hzeta t) (fun t _ => rowTau_pos hdegree t) (fun t _ => rowTau_le_one hdegree t)
    hK₁ (Nat.cast_nonneg (weightF degree B)) hK hsmall
  have hbudgets := (eventually_all_finset (Finset.range (Fintype.card κ + 1))).mpr
    (fun stage hstage => eventually_final_row_budgets degree stage hdegree zeta tau
      (rowOmega_bounds hdegree).1 (rowOmega_bounds hdegree).2
      (by exact_mod_cast rowHeightExponent_one degree B)
      (fun t _ => hzeta t)
      (rowZeta_le_tau hdegree hB1 hterminal hterminalBound (by have := Finset.mem_range.mp hstage; omega))
      (fun t ht => rowZeta_step degree B (Fintype.card κ) terminal (by have := Finset.mem_range.mp hstage; omega))
      (rowTau_pos hdegree) (rowTau_step hdegree))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hselect, hbudgets] with Y hY hselectY hbudgetsY
  intro rows order hrows sample hsample
  obtain ⟨stage, survivors, representation, hstage, hcount, control, hstop⟩ := hselectY rows order hrows sample hsample
  have hfinal := hbudgetsY stage (Finset.mem_range.mpr (by omega))
  let N := Y ^ zeta stage
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hN : 1 ≤ N := Real.one_le_rpow hY (hzeta stage).le
  have hscale : N ^ (weightF degree B : ℝ) = Y ^ (zeta stage * weightF degree B) :=
    (Real.rpow_mul hYpos.le _ _).symm
  have hdensity : N ^ (-(rowDensityExponent degree B : ℝ)) =
      Y ^ (-zeta stage * rowDensityExponent degree B) := row_density_scale hYpos.le _ _
  have hstopActual : StoppingScale rows survivors sample ⌊N ^ (weightF degree B : ℝ)⌋₊
      (Y ^ (-tau stage)) (N ^ (-(rowDensityExponent degree B : ℝ)) * Y) := by
    rwa [hscale, hdensity]
  refine ⟨stage, survivors, representation, hstage, hcount,
    control.mono hYpos.le hfinal.1 hfinal.2, hstopActual,
    originalBadSet_count_paper rows survivors sample degree B hcard hYpos.le hN hstopActual, ?_⟩
  intro n hn hgood
  exact survivor_nonresonance rows survivors sample (by positivity : 0 ≤ N ^ (weightF degree B : ℝ))
    (Y ^ (-tau stage)) n hn hgood

end
end GelfondSarnak.Transfer.PolynomialRows
