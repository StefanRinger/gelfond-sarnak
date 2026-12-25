module

public import GelfondSarnak.Local.UpperTwistPopulation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local

/-- Paper: b:sp-iteration.
An entire actual window population advances by one original adaptive stage. The result uses the same
full future interval pool, the exact expanded signed copies, and the original draw-before-uniform
order. All pair errors are proved from the displayed affine forms and the selected polynomial laws.
-/
theorem upper_population_elimination_twist_list {κ ι : Type*} [Fintype ι] {vars degree B Q : ℕ}
    (length : Fin vars → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (q Qa base : κ → ℕ) (w : κ → ℕ → ℝ) (phase : κ → ℤ → ℝ)
    (hQ : 4 ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ length current) (hdegree : 1 ≤ degree)
    (laws : List (FiniteLaw (Fin B))) (hne : laws ≠ [])
    (twist : Polynomial ℝ) (htwist : twist.natDegree < laws.length)
    (hmargin : (laws.length + 1) * B ≤ length current)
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
    (direction : ι × κ → Fin laws.length)
    (hlaws : ∀ pair (hi : pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)),
      laws.get (direction pair) = selectedUpperLaw hB hQ U hU (slope pair) (hslope pair hi))
    (hvalues : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x, v pair x = MvPolynomial.eval (fun j => (inputs x j : ℝ)) (slope pair)) :
    ‖(upperUniformLaw length hpos).complex (fun x =>
      e (twist.eval (state.eval (upperPoolInput length x) : ℝ)) *
        upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage,
          upperOriginalWindow q Qa w phase j z) (state.eval (upperPoolInput length x)))‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), upperOriginalWindow q Qa w phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
        (2 : ℝ) ^ (laws.length - 1) *
          (160 * ((degree : ℝ) + 1) * (2 * (slope pair).support.card + base pair.2) / Q)) +
      vdError laws.length B (length current) := by
  cases laws with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
    exact upper_population_elimination_twist length hpos state current copies windows owner stage q Qa base w phase
      hQ hB hL hdegree p ps twist htwist hmargin U hU slope hslope inputs hinputs c v g hQa hsmall hlarge hsize
      hgdeg hform hg direction hlaws hvalues

end GelfondSarnak.Local
