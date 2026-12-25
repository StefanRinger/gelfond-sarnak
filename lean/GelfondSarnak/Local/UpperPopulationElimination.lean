module

public import GelfondSarnak.Local.UpperPool
public import GelfondSarnak.Local.SelectedUpperElimination

@[expose] public section

/-! # Elimination of the actual assigned signed-copy population -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The literal digit factor attached to one original window. -/
def upperOriginalWindow {κ : Type*} (q Qa : κ → ℕ) (w : κ → ℕ → ℝ)
    (phase : κ → ℤ → ℝ) (j : κ) (z : ℤ) : ℂ := digitWindow (q j) (Qa j) (w j) (phase j z)

/-- Paper: b:sp-iteration. Every original window has unit complex modulus, at every integer
translate. -/
theorem upperOriginalWindow_norm {κ : Type*} (q Qa : κ → ℕ) (w : κ → ℕ → ℝ)
    (phase : κ → ℤ → ℝ) (j : κ) (z : ℤ) : ‖upperOriginalWindow q Qa w phase j z‖ = 1 :=
  norm_digitWindow _ _ _ _

/-- Paper: b:sp-iteration.
An entire actual window population advances by one original adaptive stage. The result uses the same
full future interval pool, the exact expanded signed copies, and the original draw-before-uniform
order. All pair errors are proved from the displayed affine forms and the selected polynomial laws.
-/
theorem upper_population_elimination {κ ι : Type*} [Fintype ι] {vars degree B Q : ℕ}
    (length : Fin vars → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (q Qa base : κ → ℕ) (w : κ → ℕ → ℝ) (phase : κ → ℤ → ℝ)
    (hQ : 4 ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ length current) (hdegree : 1 ≤ degree)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B)))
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
      upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage,
        upperOriginalWindow q Qa w phase j z) (state.eval (upperPoolInput length x)))‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), upperOriginalWindow q Qa w phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
        (2 : ℝ) ^ ((p :: ps).length - 1) *
          (160 * ((degree : ℝ) + 1) * (2 * (slope pair).support.card + base pair.2) / Q)) +
      vdError (p :: ps).length B (length current) := by
  let future := upperUniformLaw length hpos
  let V := upperOriginalWindow q Qa w phase
  let origin (x : UpperUniformPool length) := (state.fix current 0).eval (upperPoolInput length x)
  let residual (x : UpperUniformPool length) (y : ℤ) :=
    upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), V j z)
      (origin x + state.coefficient current * y)
  let factors := (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)
  let actualPhase (pair : ι × κ) (x : UpperUniformPool length) (y : ℤ) :=
    phase pair.2 (origin x + state.coefficient current * y + (copies pair.1).offset)
  have hresidual : ∀ x y, ‖residual x y‖ = 1 := by
    intro x y
    apply norm_upperCopyProduct
    intro z
    simp only [norm_prod, V, upperOriginalWindow_norm, Finset.prod_const_one]
  have hm : |((0 : ℤ) : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ length current := by
    simp only [Int.cast_zero, abs_zero, zero_add]
    exact_mod_cast hmargin
  have hstep := selected_upper_digit_window_elimination hQ (hpos current) hB hL hdegree future p ps 0 hm
    factors residual hresidual (fun pair => q pair.2) (fun pair => Qa pair.2) (fun pair => base pair.2)
    (fun pair => (copies pair.1).parity) (fun pair => w pair.2) U hU slope hslope inputs hinputs
    actualPhase c v g (fun pair hp => hQa pair.2 (Finset.mem_product.1 hp).2)
    (fun pair hp => hsmall pair.2 (Finset.mem_product.1 hp).2)
    (fun pair hp => hlarge pair.2 (Finset.mem_product.1 hp).2)
    hsize hgdeg hform hg direction hlaws hvalues
  have hstart : (fun x => intervalMean 0 (length current) (fun y => residual x y *
      ∏ pair ∈ factors, upperDigitFactor (q pair.2) (Qa pair.2) (w pair.2)
        (copies pair.1).parity (actualPhase pair x) y)) =
      (fun x => intervalMean 0 (length current) (fun y =>
        upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage, V j z)
          (origin x + state.coefficient current * y))) := by
    funext x
    congr 1
    funext y
    exact (upper_population_factorization copies windows owner stage V
      (origin x + state.coefficient current * y)).symm
  rw [hstart, ← upperUniformLaw_resample length hpos state current] at hstep
  have hend : (fun draw : DrawSamples B (p :: ps).length =>
      (letI : Nonempty (Fin (length current)) := ⟨⟨0,hpos current⟩⟩;
        (FiniteLaw.uniform (Fin (length current))).real (fun y =>
          ‖future.complex (fun x => complexCube (residual x) (drawVector draw) (0 + y.val))‖))) =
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
