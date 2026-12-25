module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Actual

@[expose] public section

/-! One genuine normalized constraint law works simultaneously for every
admissible leading phase; it is chosen before the phases and their tests. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters Drawing

/-- Paper: b:sp-avoid, b:sp-lin, a:fejer, b:sp-pol.
The original product weight determines one probability law before every
slope, frequency, arc and later finite test family. Its normalization is
exact, and every genuine linear-avoidance phase has the full discrepancy
bound under that same law. Empty later test families are included. -/
theorem eventually_actual_constraint_law {κ : Type*} [Fintype κ]
    (order : κ → ℕ) (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ degree)
    (hcount : ∑ a, order a ≤ B) {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (denominator D M : ℕ)
      (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M) (hMD : M ∣ D ^ 2),
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega degree ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
      ∀ value : κ → ℝ,
        RowNonresonance value ((Y ^ zeta) ^ (weightF degree B : ℝ)) (Y ^ (-tau)) →
      ∀ (target : ConstraintLabel order → ℝ) (A : ℤ),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
        let radius := constraintRadius order degree (Y ^ zeta)
        let weight := data.weight radius value target
        ∃ p : FiniteLaw (Fin U),
          (∀ i, p.weight i = weight (A + i.val) / ∑ j : Fin U, weight (A + j.val)) ∧
          ∀ beta : ℝ,
            (∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega degree) →
              LinearRowAvoidance value (fun a => linearConstraintMultiplier degree denominator (order a))
                ((Y ^ zeta) ^ (40 * (weightG degree B : ℝ))) ((z : ℝ) * beta)
                (Y ^ (-(3 * tau / 2)))) →
            ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ (Y ^ zeta) ^ rowOmega degree → ∀ I : ArcSet,
              |p.real (fun i => if (((m : ℝ) * beta * ((A + i.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)
                ∈ I.carrier then 1 else 0) - I.length| ≤
                  5 * (Y ^ zeta) ^ (-(4 * rowOmega degree)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (show 0 < 2 * tau by positivity),
    (tendsto_rpow_atTop hzeta).eventually (eventually_slope_discrepancy_budget hdegree hB),
    eventually_paper_constraint_means order degree B hdegree hB horderPos horder hcount htau hzeta hsmall,
    eventually_actual_weighted_slope_discrepancy order degree B hdegree hB horderPos horder hcount htau hzeta hsmall]
    with Y hY hU hbudget hmeans hslopes
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight value tests target A
  let U := ⌊Y ^ (2 * tau)⌋₊
  let N := Y ^ zeta
  let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
  let radius := constraintRadius order degree N
  let weight := data.weight radius value target
  have hNpos : 0 < N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hY) _
  have hw : ∀ i : Fin U, 0 ≤ intervalWeight A U weight i := by
    intro i
    exact (productTentWeight_bounds radius (constraintRadius_pos order degree hNpos)
      (data.coordinate value target (A + i.val))).1
  have hmeanRaw := (hmeans denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight
    value tests target A).1
  have hmean : ‖intervalMean A U (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2 :=
    hmeanRaw.trans hbudget.2.1
  have hpos : 0 < ∑ i, intervalWeight A U weight i := intervalWeight_mass_pos A hU.1 weight hmean
  let p := normalizedLaw (intervalWeight A U weight) hw hpos
  refine ⟨p, fun i => rfl, ?_⟩
  intro beta avoid m hm hmHeight I
  obtain ⟨other, hother, hdisc⟩ := hslopes denominator D M hdenominator hD hM hMD
    hdenominatorHeight hDHeight value tests beta avoid target A
  have hreal (f : Fin U → ℝ) : p.real f = other.real f := by
    unfold FiniteLaw.real
    apply Finset.sum_congr rfl
    intro i _
    rw [hother]
    rfl
  rw [hreal]
  exact hdisc m hm hmHeight I

end
end GelfondSarnak.Transfer.PolynomialRows
