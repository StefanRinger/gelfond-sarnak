import GelfondSarnak.Local.UpperCellPopulationElimination
import GelfondSarnak.Local.AffineSpecialCase

/-! # Exact first-stage twist removal for bounded retained cell populations -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local

/-- Paper: b:sp-iteration and b:thm-window-transfer. The original polynomial twist is removed
exactly while an actual cell population advances. Assigned tables are unit
only on their cells; retained tables remain bounded and may vanish. The
original future pool, signed copies, laws, and endpoint error are unchanged. -/
theorem upper_cell_population_elimination_twist {κ ι : Type*} [Fintype ι] {vars degree B Q : ℕ}
    (length : Fin vars → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (Qa base : κ → ℕ) (table : κ → ℕ → ℂ) (phase : κ → ℤ → ℝ)
    (hQretained : ∀ j ∈ remainingUpperWindows windows owner (stage + 1), 0 < Qa j)
    (hbound : ∀ j ∈ remainingUpperWindows windows owner (stage + 1),
      ∀ v, v < Qa j → ‖table j v‖ ≤ 1)
    (hunit : ∀ j ∈ assignedUpperWindows windows owner stage,
      ∀ v, v < Qa j → ‖table j v‖ = 1)
    (hQ : 4 ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ length current) (hdegree : 1 ≤ degree)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B)))
    (twist : Polynomial ℝ) (htwist : twist.natDegree < (p :: ps).length)
    (hmargin : ((p :: ps).length + 1) * B ≤ length current)
    (U : ℝ) (hU : 1 ≤ U)
    (slope : ι × κ → MvPolynomial (Fin vars) ℝ)
    (hslope : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      (slope pair).totalDegree ≤ degree - 1)
    (inputs : UpperUniformPool length → Fin vars → ℤ)
    (hinputs : ∀ x j, |(inputs x j : ℝ)| ≤ U)
    (c v : ι × κ → UpperUniformPool length → ℝ)
    (g : ι × κ → UpperUniformPool length → Polynomial ℝ)
    (hQa : ∀ j ∈ assignedUpperWindows windows owner stage, 4 ≤ Qa j)
    (hsmall : ∀ j ∈ assignedUpperWindows windows owner stage, Qa j ≤ Q)
    (hlarge : ∀ j ∈ assignedUpperWindows windows owner stage, Q ≤ base j * Qa j)
    (hsize : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      2 * (slope pair).support.card + base pair.2 ≤ Q)
    (hgdeg : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x, (g pair x).natDegree ≤ degree)
    (hform : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x (y : ℤ), |(y : ℝ)| ≤ 3 * length current → ∃ n : ℤ,
        phase pair.2 ((state.fix current 0).eval (upperPoolInput length x) + state.coefficient current * y + (copies pair.1).offset) =
          c pair x + v pair x * (y : ℝ) + (g pair x).eval (y : ℝ) + n)
    (hg : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x (y : ℝ), |y| ≤ 3 * length current → |(g pair x).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (direction : ι × κ → Fin (p :: ps).length)
    (hlaws : ∀ pair (hi : pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)),
      (p :: ps).get (direction pair) = selectedUpperLaw hB hQ U hU (slope pair) (hslope pair hi))
    (hvalues : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x, v pair x = MvPolynomial.eval (fun j => (inputs x j : ℝ)) (slope pair)) :
    ‖(upperUniformLaw length hpos).complex (fun x =>
      e (twist.eval (state.eval (upperPoolInput length x) : ℝ)) *
        upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage,
          upperOriginalCellWindow Qa table phase j z) (state.eval (upperPoolInput length x)))‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), upperOriginalCellWindow Qa table phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
        (2 : ℝ) ^ ((p :: ps).length - 1) *
          (160 * ((degree : ℝ) + 1) * (2 * (slope pair).support.card + base pair.2) / Q)) +
      vdError (p :: ps).length B (length current) := by
  let future := upperUniformLaw length hpos
  let V := upperOriginalCellWindow Qa table phase
  let origin (x : UpperUniformPool length) := (state.fix current 0).eval (upperPoolInput length x)
  let T (x : UpperUniformPool length) := scaledTaylor twist (origin x : ℝ) (state.coefficient current : ℝ) 1
  let baseResidual (x : UpperUniformPool length) (y : ℤ) :=
    upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), V j z)
      (origin x + state.coefficient current * y)
  let residual (x : UpperUniformPool length) (y : ℤ) := e ((T x).eval (y : ℝ)) * baseResidual x y
  have hTeval (x : UpperUniformPool length) (y : ℤ) :
      (T x).eval (y : ℝ) = twist.eval ((origin x + state.coefficient current * y : ℤ) : ℝ) := by
    simp only [T, scaledTaylor_eval, div_one, Int.cast_add, Int.cast_mul]
  let factors := (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)
  let actualPhase (pair : ι × κ) (x : UpperUniformPool length) (y : ℤ) :=
    phase pair.2 (origin x + state.coefficient current * y + (copies pair.1).offset)
  have hresidual : ∀ x y, ‖residual x y‖ ≤ 1 := by
    intro x y
    simp only [residual, norm_mul, norm_e, one_mul]
    apply norm_upperCopyProduct_le_one
    intro z
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j hj => norm_cellValue_le_one (hQretained j hj) (table j) (hbound j hj) (phase j z))
  have hm : |((0 : ℤ) : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ length current := by
    simp only [Int.cast_zero, abs_zero, zero_add]
    exact_mod_cast hmargin
  have hstep := selected_upper_cellValue_elimination hQ (hpos current) hB hL hdegree future p ps 0 hm
    factors residual hresidual (fun pair => Qa pair.2) (fun pair => base pair.2)
    (fun pair => (copies pair.1).parity) (fun pair => table pair.2)
    (fun pair hp => hunit pair.2 (Finset.mem_product.1 hp).2) U hU slope hslope inputs hinputs
    actualPhase c v g (fun pair hp => hQa pair.2 (Finset.mem_product.1 hp).2)
    (fun pair hp => hsmall pair.2 (Finset.mem_product.1 hp).2)
    (fun pair hp => hlarge pair.2 (Finset.mem_product.1 hp).2)
    hsize hgdeg hform hg direction hlaws hvalues
  have hstart : (fun x => intervalMean 0 (length current) (fun y => residual x y *
      ∏ pair ∈ factors, upperCellFactor (Qa pair.2) (table pair.2)
        (copies pair.1).parity (actualPhase pair x) y)) =
      (fun x => intervalMean 0 (length current) (fun y =>
        e (twist.eval ((origin x + state.coefficient current * y : ℤ) : ℝ)) *
          upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage, V j z)
            (origin x + state.coefficient current * y))) := by
    funext x
    congr 1
    funext y
    change (e ((T x).eval (y : ℝ)) * baseResidual x y) * _ = _
    rw [hTeval, mul_assoc]
    congr 1
    exact (upper_population_factorization copies windows owner stage V
      (origin x + state.coefficient current * y)).symm
  rw [hstart] at hstep
  have hresample := upperUniformLaw_resample length hpos state current
    (fun z => e (twist.eval (z : ℝ)) *
      upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage, V j z) z)
  rw [← hresample] at hstep
  have hremove (draw : DrawSamples B (p :: ps).length) (x : UpperUniformPool length) (y : ℤ) :
      complexCube (residual x) (drawVector draw) y = complexCube (baseResidual x) (drawVector draw) y := by
    exact complexCube_remove_twist draw (T x)
      ((scaledTaylor_natDegree twist (origin x : ℝ) (state.coefficient current : ℝ) 1).trans_lt htwist)
      (baseResidual x) y
  simp_rw [hremove] at hstep
  have hend : (fun draw : DrawSamples B (p :: ps).length =>
      (letI : Nonempty (Fin (length current)) := ⟨⟨0,hpos current⟩⟩;
        (FiniteLaw.uniform (Fin (length current))).real (fun y =>
          ‖future.complex (fun x => complexCube (baseResidual x) (drawVector draw) (0 + y.val))‖))) =
      (fun draw => future.real (fun y => ‖future.complex (fun x =>
        upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
          (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), V j z)
          ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) := by
    funext draw
    simpa only [zero_add] using upper_population_cube_update length hpos state current copies (drawVector draw)
      (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), V j z)
  rw [hend] at hstep
  exact hstep

end GelfondSarnak.Local
