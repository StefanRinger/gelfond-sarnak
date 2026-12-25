import GelfondSarnak.Local.UpperSelectedPopulation
import GelfondSarnak.Local.UpperCellTwistPopulation

/-! # Selected laws for bounded retained cell populations

The case of a nonempty list and the family of derivative laws (`List.ofFn`) use the original
allocation and active-input geometry. Only finite cell values replace the digit values;
every original law and error is retained.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:sp-iteration and b:thm-window-transfer. A nonempty list of the actual original laws
advances the cell population with its unchanged twist, future pool, copies,
and error. Surviving cells remain bounded and assigned cells are unit. -/
theorem upper_cell_population_elimination_twist_list {κ ι : Type*} [Fintype ι] {vars degree B Q : ℕ}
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
          upperOriginalCellWindow Qa table phase j z) (state.eval (upperPoolInput length x)))‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), upperOriginalCellWindow Qa table phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
        (2 : ℝ) ^ (laws.length - 1) *
          (160 * ((degree : ℝ) + 1) * (2 * (slope pair).support.card + base pair.2) / Q)) +
      vdError laws.length B (length current) := by
  cases laws with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
    exact upper_cell_population_elimination_twist length hpos state current copies windows owner stage
      Qa base table phase hQretained hbound hunit hQ hB hL hdegree p ps twist htwist hmargin U hU slope hslope inputs hinputs c v g hQa hsmall hlarge hsize
      hgdeg hform hg direction hlaws hvalues


/-- Paper: b:sp-iteration and b:thm-window-transfer. The actual derivative slopes construct the
original selected-law family before the cell population advances. The
family, allocation, affine forms, future inputs, and List.ofFn law are
unchanged; no support or contraction estimate is supplied as a premise. -/
theorem upper_cell_population_selected_twist {κ ι : Type*} [Fintype ι] {vars degree B Q a : ℕ}
    (length : Fin vars → ℕ) (hpos : ∀ j, 0 < length j)
    (state : UpperLinearState (Fin vars)) (current : Fin vars)
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (Qa base : κ → ℕ) (table : κ → ℕ → ℂ)
    (hQretained : ∀ j ∈ remainingUpperWindows windows owner (stage + 1), 0 < Qa j)
    (hbound : ∀ j ∈ remainingUpperWindows windows owner (stage + 1),
      ∀ v, v < Qa j → ‖table j v‖ ≤ 1)
    (hunit : ∀ j ∈ assignedUpperWindows windows owner stage,
      ∀ v, v < Qa j → ‖table j v‖ = 1)
    (P : κ → Polynomial ℝ) (hP : ∀ j, (P j).natDegree ≤ degree) (M : κ → ℝ)
    (hQ : 4 ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ length current) (hdegree : 1 ≤ degree)
    (twist : Polynomial ℝ) (htwist : twist.natDegree < a)
    (ha : 0 < a) (hcard : ((Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)).card ≤ a)
    (hmargin : (a + 1) * B ≤ length current) (U : ℝ) (hU : 1 ≤ U)
    (hfuture : ∀ j, (state.fix current 0).coefficient j ≠ 0 → (length j : ℝ) ≤ U)
    (hQa : ∀ j ∈ assignedUpperWindows windows owner stage, 4 ≤ Qa j)
    (hsmall : ∀ j ∈ assignedUpperWindows windows owner stage, Qa j ≤ Q)
    (hlarge : ∀ j ∈ assignedUpperWindows windows owner stage, Q ≤ base j * Qa j)
    (hsize : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      2 * (upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2)).support.card + base pair.2 ≤ Q)
    (haffine : ∀ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
      ∀ x : UpperUniformPool length, UpperPolynomialAffineAt (P pair.2) (M pair.2)
        ((state.fix current 0).eval (upperPoolInput length x) + (copies pair.1).offset)
        (state.coefficient current) degree (length current) Q) :
    let assigned := (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)
    let family := upperPopulationLawFamily assigned a state current copies P hP M hB hQ U hU
    let laws := List.ofFn family
    let phase := fun j (z : ℤ) => (P j).eval (z : ℝ) / M j
    ‖(upperUniformLaw length hpos).complex (fun x =>
      e (twist.eval (state.eval (upperPoolInput length x) : ℝ)) *
        upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage,
          upperOriginalCellWindow Qa table phase j z) (state.eval (upperPoolInput length x)))‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw => (upperUniformLaw length hpos).real (fun y =>
        ‖(upperUniformLaw length hpos).complex (fun x =>
          upperCopyProduct (expandedUpperCopies copies (state.coefficient current) (drawVector draw))
            (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), upperOriginalCellWindow Qa table phase j z)
            ((state.fix current ((y current).val : ℤ)).eval (upperPoolInput length x)))‖)) +
      (∑ pair ∈ assigned, (2 : ℝ) ^ (laws.length - 1) *
        (160 * ((degree : ℝ) + 1) *
          (2 * (upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2)).support.card + base pair.2) / Q)) +
      vdError laws.length B (length current) := by
  dsimp only
  let assigned := (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage)
  let slope (pair : ι × κ) := upperPrefixSlope state current (copies pair.1) (P pair.2) (M pair.2)
  let family := upperPopulationLawFamily assigned a state current copies P hP M hB hQ U hU
  let laws := List.ofFn family
  have hlen : laws.length = a := List.length_ofFn
  have hne : laws ≠ [] := by intro hh; have := congrArg List.length hh; simp only [hlen, List.length_nil] at this; omega
  let origin (pair : ι × κ) (x : UpperUniformPool length) :=
    (state.fix current 0).eval (upperPoolInput length x) + (copies pair.1).offset
  let inputs (x : UpperUniformPool length) := (state.fix current 0).activeInput (upperPoolInput length x)
  let c (pair : ι × κ) (x : UpperUniformPool length) := (P pair.2).eval (origin pair x : ℝ) / M pair.2
  let v (pair : ι × κ) (x : UpperUniformPool length) :=
    (state.coefficient current : ℝ) * (P pair.2).derivative.eval (origin pair x : ℝ) / M pair.2
  let g (pair : ι × κ) (x : UpperUniformPool length) : Polynomial ℝ :=
    if hp : pair ∈ assigned then (haffine pair hp x).choose else 0
  let direction (pair : ι × κ) : Fin laws.length :=
    Fin.cast hlen.symm (allocatedUpperDirection assigned ha hcard pair)
  refine upper_cell_population_elimination_twist_list length hpos state current copies windows owner stage
    Qa base table (fun j z => (P j).eval (z : ℝ) / M j) hQretained hbound hunit
    hQ hB hL hdegree laws hne twist (by simpa only [hlen] using htwist)
    (by simpa only [hlen] using hmargin)
    U hU slope (fun pair _ => upperPrefixSlope_degree state current _ _ (hP pair.2) _) inputs
    (fun x j => (state.fix current 0).activeInput_bound length (zero_le_one.trans hU) hfuture x j)
    c v g hQa hsmall hlarge hsize ?_ ?_ ?_ direction ?_ ?_
  · intro pair hp x
    have hp' : pair ∈ assigned := hp
    change (g pair x).natDegree ≤ degree
    dsimp only [g]
    rw [dif_pos hp']
    exact (haffine pair hp' x).choose_spec.1
  · intro pair hp x y hy
    have hp' : pair ∈ assigned := hp
    obtain ⟨m, hm⟩ := (haffine pair hp' x).choose_spec.2.1 y hy
    refine ⟨m, ?_⟩
    change (P pair.2).eval
      (((state.fix current 0).eval (upperPoolInput length x) + state.coefficient current * y + (copies pair.1).offset : ℤ) : ℝ) / M pair.2 = _
    rw [show (state.fix current 0).eval (upperPoolInput length x) + state.coefficient current * y + (copies pair.1).offset =
      origin pair x + state.coefficient current * y by dsimp only [origin]; ring]
    change _ = c pair x + v pair x * (y : ℝ) + (g pair x).eval (y : ℝ) + m
    dsimp only [g]
    rw [dif_pos hp']
    exact hm
  · intro pair hp x y hy
    have hp' : pair ∈ assigned := hp
    change |(g pair x).eval y| ≤ _
    dsimp only [g]
    rw [dif_pos hp']
    exact (haffine pair hp' x).choose_spec.2.2 y hy
  · intro pair hp
    change laws.get (Fin.cast hlen.symm (allocatedUpperDirection assigned ha hcard pair)) = _
    have heq : laws.get (Fin.cast hlen.symm (allocatedUpperDirection assigned ha hcard pair)) =
        family (allocatedUpperDirection assigned ha hcard pair) := by
      simp only [laws, List.get_ofFn]
      congr 1
    rw [heq]
    exact upperPopulationLawFamily_assigned assigned ha hcard state current copies P hP M hB hQ U hU pair hp
  · intro pair hp x
    exact (upperPrefixSlope_eval state current (copies pair.1) (P pair.2) (M pair.2)
      (upperPoolInput length x)).symm

end GelfondSarnak.Local
