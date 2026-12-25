module

public import GelfondSarnak.Local.UpperSelectedPopulation
public import GelfondSarnak.Local.UpperDrawPool

@[expose] public section

/-! # The complete original causal upper sampling model -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Probability

/-- The concrete data used to construct the original upper sampling process. The fields
contain actual polynomials, lengths and coefficients. -/
structure UpperIterationModel (κ : Type*) where
  stages : ℕ
  vars : ℕ
  degree : ℕ
  degree_pos : 1 ≤ degree
  radix : ℕ
  radix_ge : 4 ≤ radix
  length : Fin vars → ℕ
  length_pos : ∀ j, 0 < length j
  original : UpperLinearState (Fin vars)
  current : ℕ → Fin vars
  directions : ℕ → ℕ
  directions_pos : ∀ n, 0 < directions n
  drawLength : ℕ → ℕ
  drawLength_pos : ∀ n, 0 < drawLength n
  futureRadius : ℕ → ℝ
  futureRadius_ge : ∀ n, 1 ≤ futureRadius n
  windows : Finset κ
  owner : κ → ℕ
  base : κ → ℕ
  windowRadix : κ → ℕ
  comparisonBase : κ → ℕ
  weight : κ → ℕ → ℝ
  polynomial : κ → Polynomial ℝ
  polynomial_degree : ∀ j, (polynomial j).natDegree ≤ degree
  modulus : κ → ℝ
  twist : Polynomial ℝ
  twist_degree : twist.natDegree < directions 0

namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- One common original draw space, retaining each stage's own length and direction count. -/
abbrev DrawPool := UpperDrawPool model.stages model.directions model.drawLength

/-- The original common uniform space contains precisely the unmodified interval coordinates. -/
abbrev UniformPool := UpperUniformPool model.length

/-- Every future step is the same coefficient from the initial original input form. -/
def step (n : ℕ) : ℤ := model.original.coefficient (model.current n)

/-- The actual original difference vector read from one chronological stage draw. -/
def readDraw (n : ℕ) (draw : model.DrawPool) : Fin (model.directions n) → ℤ :=
  upperDrawPoolVector model.stages model.directions model.drawLength n draw

/-- Signed copies are formed from the literal original preceding pair draws. -/
def copies (n : ℕ) (h : History model.DrawPool n) : UpperCopyIndex model.directions n → UpperCopy :=
  upperHistoryCopies model.directions model.step model.readDraw n h

/-- The future affine form fixes only the preceding original uniform coordinates. -/
def state (n : ℕ) (h : History model.UniformPool n) : UpperLinearState (Fin model.vars) :=
  upperHistoryState model.current (fun n y => ((y (model.current n)).val : ℤ)) model.original n h

/-- Current ordinary factors are the actual copies of the original windows assigned to this stage.
-/
def assigned (n : ℕ) : Finset (UpperCopyIndex model.directions n × κ) :=
  Finset.univ.product (assignedUpperWindows model.windows model.owner n)

/-- The law of each original direction is constructed from its actual prefix derivative slope. -/
def family (n : ℕ) (d : History model.DrawPool n) (u : History model.UniformPool n) :
    Fin (model.directions n) → FiniteLaw (Fin (model.drawLength n)) :=
  upperPopulationLawFamily (model.assigned n) (model.directions n) (model.state n u) (model.current n)
    (model.copies n d) model.polynomial model.polynomial_degree model.modulus
    (model.drawLength_pos n) model.radix_ge (model.futureRadius n) (model.futureRadius_ge n)

/-- The original adaptive kernel uses only the completed prefix, then samples all current direction
pairs independently. -/
def kernel : CausalDrawingKernel model.DrawPool model.UniformPool := fun n d u =>
  if hn : n < model.stages then
    upperStagePoolLaw model.stages model.directions model.drawLength
      (fun e _ => model.drawLength_pos e) n hn (model.family n d u)
  else FiniteLaw.dirac (upperDrawPoolBase model.stages model.directions model.drawLength
    (fun e _ => model.drawLength_pos e))

/-- Every stage uses the same original independent uniform pool and reads only its current
coordinate. -/
def uniforms (_n : ℕ) : FiniteLaw model.UniformPool := upperUniformLaw model.length model.length_pos

/-- Literal polynomial digit factors, with original signed digit weights already included. -/
def window (j : κ) (z : ℤ) : ℂ :=
  upperOriginalWindow model.base model.windowRadix model.weight
    (fun j z => (model.polynomial j).eval (z : ℝ) / model.modulus j) j z

/-- Only the initial state retains the original polynomial twist. -/
def stageTwist (n : ℕ) : Polynomial ℝ := if n = 0 then model.twist else 0

/-- The actual complex mean over every still-future original interval.
Earlier fixed coordinates have zero affine coefficients and therefore integrate out without changing
any probability. -/
def value (n : ℕ) (h : History model.DrawPool n × History model.UniformPool n) : ℝ :=
  ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
    e ((model.stageTwist n).eval ((model.state n h.2).eval (upperPoolInput model.length x) : ℝ)) *
      upperCopyProduct (model.copies n h.1)
        (fun z => ∏ j ∈ remainingUpperWindows model.windows model.owner n, model.window j z)
        ((model.state n h.2).eval (upperPoolInput model.length x)))‖

/-- Paper: b:sp-iteration. Each actual complex population mean stays in the unit interval before
Jensen. -/
theorem value_bounds (n : ℕ) (h : History model.DrawPool n × History model.UniformPool n) :
    0 ≤ model.value n h ∧ model.value n h ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply FiniteLaw.norm_complex_le_const
  intro x
  rw [norm_mul, norm_e, one_mul]
  apply le_of_eq
  apply norm_upperCopyProduct
  intro z
  simp only [norm_prod, window, upperOriginalWindow_norm, Finset.prod_const_one]

/-- Paper: b:sp-iteration. The first state is exactly the original twisted full window product,
without any changed normalization. -/
theorem value_initial :
    model.value 0 (PUnit.unit, PUnit.unit) =
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        e (model.twist.eval (model.original.eval (upperPoolInput model.length x) : ℝ)) *
          ∏ j ∈ model.windows, model.window j (model.original.eval (upperPoolInput model.length x)))‖ := by
  unfold value
  simp only [stageTwist, if_pos rfl, ite_true, state, upperHistoryState, copies,
    remainingUpperWindows_zero, upperHistoryCopies_initial]

/-- Paper: b:sp-iteration. The actual current leaf coefficient is untouched by all preceding fixed
uniform variables. -/
theorem state_current_coefficient (n : ℕ) (h : History model.UniformPool n)
    (hfresh : ∀ i, i < n → model.current i ≠ model.current n) :
    (model.state n h).coefficient (model.current n) = model.step n :=
  upperHistoryState_future_coefficient model.current _ model.original n h (model.current n) hfresh

/-- Paper: b:sp-iteration. The terminal mean retains exactly the prescribed original lower window
population, with the original twist already removed. -/
theorem value_terminal (hpos : 0 < model.stages) (lower : Finset κ)
    (hlower : remainingUpperWindows model.windows model.owner model.stages = lower)
    (h : History model.DrawPool model.stages × History model.UniformPool model.stages) :
    model.value model.stages h =
      ‖(upperUniformLaw model.length model.length_pos).complex (fun x =>
        upperCopyProduct (model.copies model.stages h.1) (fun z => ∏ j ∈ lower, model.window j z)
          ((model.state model.stages h.2).eval (upperPoolInput model.length x)))‖ := by
  simp only [value, stageTwist, if_neg (Nat.ne_of_gt hpos), Polynomial.eval_zero, e_zero, one_mul, hlower]

end UpperIterationModel
end GelfondSarnak.Local
