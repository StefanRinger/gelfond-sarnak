module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Budget

@[expose] public section

/-! Weighted equidistribution of actual polynomial-transfer slopes on the
original integer interval, with the exact paper truncation and test ranges. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters Drawing

/-- The multiplier range needed by Fejer is contained in the original
linear-avoidance range, uniformly in the tested slope multiple. -/
theorem slope_fourier_multiplier_bound {degree : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) {m k : ℤ}
    (hm : |(m : ℝ)| ≤ N ^ rowOmega degree)
    (hk : |k| < (⌊N ^ (8 * rowOmega degree)⌋₊ : ℤ)) :
    |((k * m : ℤ) : ℝ)| ≤ N ^ (10 * rowOmega degree) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hkReal : |(k : ℝ)| ≤ N ^ (8 * rowOmega degree) := by
    have hh : |(k : ℝ)| < (⌊N ^ (8 * rowOmega degree)⌋₊ : ℝ) := by exact_mod_cast hk
    exact hh.le.trans (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
  calc
    _ = |(k : ℝ)| * |(m : ℝ)| := by simp only [Int.cast_mul, abs_mul]
    _ ≤ N ^ (8 * rowOmega degree) * N ^ rowOmega degree :=
      mul_le_mul hkReal hm (abs_nonneg _) (Real.rpow_nonneg hNpos.le _)
    _ = N ^ (9 * rowOmega degree) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by nlinarith [(rowOmega_bounds hdegree).1])

/-- Paper: b:sp-lin, a:fejer, b:sp-pol.
For every admissible original row point, the genuine normalized product
weight gives discrepancy at most `5 N^(-4ω)` for every tested slope multiple.
The law retains the actual original interval and all arc endpoint atoms. -/
theorem eventually_actual_weighted_slope_discrepancy {κ : Type*} [Fintype κ]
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
      ∀ beta : ℝ,
        (∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega degree) →
          LinearRowAvoidance value (fun a => linearConstraintMultiplier degree denominator (order a))
            ((Y ^ zeta) ^ (40 * (weightG degree B : ℝ))) ((z : ℝ) * beta)
            (Y ^ (-(3 * tau / 2)))) →
      ∀ (target : ConstraintLabel order → ℝ) (A : ℤ),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
        let radius := constraintRadius order degree (Y ^ zeta)
        let weight := data.weight radius value target
        ∃ p : FiniteLaw (Fin U),
          (∀ i, p.weight i = weight (A + i.val) / ∑ j : Fin U, weight (A + j.val)) ∧
          ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ (Y ^ zeta) ^ rowOmega degree → ∀ I : ArcSet,
          |p.real (fun i => if (((m : ℝ) * beta * ((A + i.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)
            ∈ I.carrier then 1 else 0) - I.length| ≤
              5 * (Y ^ zeta) ^ (-(4 * rowOmega degree)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_floor_rpow_bounds (show 0 < 2 * tau by positivity),
    (tendsto_rpow_atTop hzeta).eventually (eventually_slope_discrepancy_budget hdegree hB),
    eventually_paper_constraint_means order degree B hdegree hB horderPos horder hcount htau hzeta hsmall,
    eventually_paper_constraint_twisted_mean order degree B hdegree hB horderPos horder hcount htau hzeta hsmall]
    with Y hY hU hbudget hmeans htwists
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight value tests beta avoid target A
  let U := ⌊Y ^ (2 * tau)⌋₊
  let N := Y ^ zeta
  let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
  let radius := constraintRadius order degree N
  let weight := data.weight radius value target
  have hN : 1 ≤ N := Real.one_le_rpow hY hzeta.le
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hw : ∀ i : Fin U, 0 ≤ intervalWeight A U weight i := by
    intro i
    exact (productTentWeight_bounds radius (constraintRadius_pos order degree hNpos)
      (data.coordinate value target (A + i.val))).1
  have hmeanRaw := (hmeans denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight
    value tests target A).1
  have hmean : ‖intervalMean A U (fun u => (weight u : ℂ)) - 1‖ ≤ 1 / 2 :=
    hmeanRaw.trans hbudget.2.1
  have hpos : 0 < ∑ i, intervalWeight A U weight i := intervalWeight_mass_pos A hU.1 weight hmean
  refine ⟨normalizedLaw (intervalWeight A U weight) hw hpos, fun i => rfl, ?_⟩
  intro m hm hmHeight I
  have hdisc := intervalWeight_arc_discrepancy A hU.1 hbudget.1 weight hw hmean hpos ((m : ℝ) * beta)
    (by positivity : 0 ≤ 2 * N ^ (-(10 * (weightG degree B : ℝ)))) ?_ I
  · apply hdisc.trans
    simpa only [show (2 : ℝ) * (2 * N ^ (-(10 * (weightG degree B : ℝ)))) =
      4 * N ^ (-(10 * (weightG degree B : ℝ))) by ring] using hbudget.2.2
  · intro k hk hkH
    have hz : k * m ≠ 0 := mul_ne_zero hk hm
    have hzHeight := slope_fourier_multiplier_bound hdegree hN hmHeight hkH
    have havoid := avoid (k * m) hz hzHeight
    have hfloor : (⌊N ^ (40 * (weightG degree B : ℝ))⌋₊ : ℝ) ≤
        N ^ (40 * (weightG degree B : ℝ)) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have havoidFloor : LinearRowAvoidance value
        (fun a => linearConstraintMultiplier degree denominator (order a))
        (⌊N ^ (40 * (weightG degree B : ℝ))⌋₊ : ℝ) ((k * m : ℤ) * beta)
        (Y ^ (-(3 * tau / 2))) := by
      intro f hf
      exact havoid f (fun a => (hf a).trans hfloor)
    have hh := htwists denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight
      value tests (((k * m : ℤ) : ℝ) * beta) havoidFloor target A
    simpa only [Int.cast_mul, mul_assoc] using hh

end
end GelfondSarnak.Transfer.PolynomialRows
