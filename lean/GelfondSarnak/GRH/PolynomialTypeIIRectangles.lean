import GelfondSarnak.Arithmetic.Bilinear

/-! # The first two actual Type II Cauchy--Schwarz steps

The column coefficients retain precisely their squared norm. Bounded
row coefficients disappear before any geometric-sum argument. The
remaining fourth moment is the exact sum of unweighted rectangle phases
of the original kernel, so its support is not replaced by a larger box.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators ComplexConjugate

/-- Paper: a:classical-typeII-second. The square of each actual
row correlation is the exact four-corner rectangle expansion. -/
theorem rowCorrelation_square_eq_rectangle {Row Column : Type*}
    (columns : Finset Column) (kernel : Row → Column → ℂ) (first second : Row) :
    ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2 =
      (∑ firstColumn ∈ columns, ∑ secondColumn ∈ columns,
        kernel first firstColumn * conj (kernel second firstColumn) *
          conj (kernel first secondColumn) * kernel second secondColumn).re := by
  have hnorm (value : ℂ) : ‖value‖ ^ 2 = (value * conj value).re := by
    simpa [Complex.mul_re, Complex.normSq_apply] using
      (Complex.normSq_eq_norm_sq value).symm
  rw [hnorm]
  congr 1
  simp only [Arithmetic.rowCorrelation, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro firstColumn hfirstColumn
  apply Finset.sum_congr rfl
  intro secondColumn hsecondColumn
  ring

/-- Paper: a:classical-typeII-first, a:classical-typeII-second.
The first two Cauchy--Schwarz steps remove every bounded row coefficient
and retain the exact column squared norm. The resulting rectangle energy
uses the original kernel and all of its actual cutoffs. -/
theorem bilinear_fourth_moment_le_rectangles {Row Column : Type*}
    (rows : Finset Row) (columns : Finset Column)
    (kernel : Row → Column → ℂ) (rowWeight : Row → ℂ)
    (columnWeight : Column → ℂ)
    (hrow : ∀ row ∈ rows, ‖rowWeight row‖ ≤ 1) :
    ‖∑ row ∈ rows, ∑ column ∈ columns,
        rowWeight row * columnWeight column * kernel row column‖ ^ 4 ≤
      (∑ column ∈ columns, ‖columnWeight column‖ ^ 2) ^ 2 *
        (rows.card : ℝ) ^ 2 *
        ∑ first ∈ rows, ∑ second ∈ rows,
          ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2 := by
  classical
  let correlationMass : ℝ := ∑ first ∈ rows, ∑ second ∈ rows,
    ‖Arithmetic.rowCorrelation columns kernel first second‖
  let columnEnergy : ℝ := ∑ column ∈ columns, ‖columnWeight column‖ ^ 2
  have hmass : 0 ≤ correlationMass :=
    Finset.sum_nonneg (fun first _ => Finset.sum_nonneg (fun second _ => norm_nonneg _))
  have henergy : 0 ≤ columnEnergy := Finset.sum_nonneg (fun column _ => sq_nonneg _)
  have hbilinear := Arithmetic.bilinear_bound_of_correlations rows columns kernel
    rowWeight columnWeight correlationMass hmass hrow le_rfl
  have hfourth := pow_le_pow_left₀ (norm_nonneg _) hbilinear 4
  have hcauchy : correlationMass ^ 2 ≤ (rows.card : ℝ) ^ 2 *
      ∑ first ∈ rows, ∑ second ∈ rows,
        ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2 := by
    have hinner (first : Row) :
        (∑ second ∈ rows, ‖Arithmetic.rowCorrelation columns kernel first second‖) ^ 2 ≤
          (rows.card : ℝ) *
            ∑ second ∈ rows, ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq rows (fun _ => (1 : ℝ))
          (fun second => ‖Arithmetic.rowCorrelation columns kernel first second‖)
    have houter : correlationMass ^ 2 ≤ (rows.card : ℝ) *
        ∑ first ∈ rows,
          (∑ second ∈ rows, ‖Arithmetic.rowCorrelation columns kernel first second‖) ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        correlationMass] using
        Finset.sum_mul_sq_le_sq_mul_sq rows (fun _ => (1 : ℝ))
          (fun first => ∑ second ∈ rows,
            ‖Arithmetic.rowCorrelation columns kernel first second‖)
    calc
      _ ≤ (rows.card : ℝ) * ∑ first ∈ rows,
          (∑ second ∈ rows, ‖Arithmetic.rowCorrelation columns kernel first second‖) ^ 2 := houter
      _ ≤ (rows.card : ℝ) * ∑ first ∈ rows,
          ((rows.card : ℝ) *
            ∑ second ∈ rows, ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun first _ => hinner first))
          (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc
    _ ≤ (Real.sqrt correlationMass * Real.sqrt columnEnergy) ^ 4 := hfourth
    _ = (Real.sqrt correlationMass ^ 2) ^ 2 *
        (Real.sqrt columnEnergy ^ 2) ^ 2 := by ring
    _ = correlationMass ^ 2 * columnEnergy ^ 2 := by
      rw [Real.sq_sqrt hmass, Real.sq_sqrt henergy]
    _ ≤ ((rows.card : ℝ) ^ 2 *
        ∑ first ∈ rows, ∑ second ∈ rows,
          ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2) * columnEnergy ^ 2 :=
      mul_le_mul_of_nonneg_right hcauchy (sq_nonneg _)
    _ = _ := by ring

/-- Paper: a:classical-typeII-second. Summing the exact correlation
expansion leaves only the four genuine kernel values at each rectangle. -/
theorem rectangleEnergy_eq_fourCorners {Row Column : Type*}
    (rows : Finset Row) (columns : Finset Column) (kernel : Row → Column → ℂ) :
    (∑ first ∈ rows, ∑ second ∈ rows,
      ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2) =
      (∑ first ∈ rows, ∑ second ∈ rows,
        ∑ firstColumn ∈ columns, ∑ secondColumn ∈ columns,
          kernel first firstColumn * conj (kernel second firstColumn) *
            conj (kernel first secondColumn) * kernel second secondColumn).re := by
  simp only [Complex.re_sum, rowCorrelation_square_eq_rectangle]

/-- Paper: a:classical-typeII-second. A bound for the actual rectangle
energy yields the norm form required by the weight transfer. In
particular, the arbitrary column coefficients keep their squared norm
and no supremum bound is substituted for it. -/
theorem bilinear_l2_of_rectangle_bound {Row Column : Type*}
    (rows : Finset Row) (columns : Finset Column)
    (kernel : Row → Column → ℂ) (rowWeight : Row → ℂ)
    (columnWeight : Column → ℂ)
    (hrow : ∀ row ∈ rows, ‖rowWeight row‖ ≤ 1)
    (constant height error : ℝ) (hconstant : 0 ≤ constant)
    (hheight : 0 ≤ height) (herror : 0 ≤ error)
    (hrectangle : (∑ first ∈ rows, ∑ second ∈ rows,
        ‖Arithmetic.rowCorrelation columns kernel first second‖ ^ 2) ≤
      constant * (rows.card : ℝ) ^ 2 * height ^ 2 * error ^ 4) :
    ‖∑ row ∈ rows, ∑ column ∈ columns,
        rowWeight row * columnWeight column * kernel row column‖ ≤
      Real.sqrt (Real.sqrt constant) * (rows.card : ℝ) * Real.sqrt height * error *
        Real.sqrt (∑ column ∈ columns, ‖columnWeight column‖ ^ 2) := by
  let columnEnergy : ℝ := ∑ column ∈ columns, ‖columnWeight column‖ ^ 2
  let target : ℝ := Real.sqrt (Real.sqrt constant) * (rows.card : ℝ) *
    Real.sqrt height * error * Real.sqrt columnEnergy
  have henergy : 0 ≤ columnEnergy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have htarget : 0 ≤ target := by dsimp [target]; positivity
  have htargetSquare : target ^ 2 =
      Real.sqrt constant * (rows.card : ℝ) ^ 2 * height * error ^ 2 * columnEnergy := by
    simp only [target, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg constant),
      Real.sq_sqrt hheight, Real.sq_sqrt henergy]
  have htargetFourth : target ^ 4 =
      columnEnergy ^ 2 * (rows.card : ℝ) ^ 2 *
        (constant * (rows.card : ℝ) ^ 2 * height ^ 2 * error ^ 4) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, htargetSquare]
    simp only [mul_pow, Real.sq_sqrt hconstant]
    ring
  have hfourth := bilinear_fourth_moment_le_rectangles rows columns kernel
    rowWeight columnWeight hrow
  have hbound :
      ‖∑ row ∈ rows, ∑ column ∈ columns,
        rowWeight row * columnWeight column * kernel row column‖ ^ 4 ≤ target ^ 4 := by
    rw [htargetFourth]
    exact hfourth.trans (mul_le_mul_of_nonneg_left hrectangle (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) htarget).mp
  apply (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
  simpa only [← pow_mul] using hbound

end

end GelfondSarnak.GRH
