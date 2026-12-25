module

public import GelfondSarnak.Local.UpperIterationModel
public import GelfondSarnak.Local.UpperStageCounts
public import GelfondSarnak.Local.UpperWindowSchedule
public import GelfondSarnak.Local.OriginalPoolState
public import GelfondSarnak.Local.OriginalMeanSubstitution

@[expose] public section

/-! # The literal nonlinear original data instantiate the causal upper model -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Fixed original direction counts precede every scale and all digit weights. -/
def originalUpperDirections {shape : LocalShape} (fixed : LocalFixed shape) (n : ℕ) : ℕ :=
  upperStageDirectionCap (localWindowCap fixed) shape.twistDegree n

/-- Genuine stages read successive original leaf coordinates. The unused
tail is assigned coordinate zero only to make the schedule total. -/
def originalUpperCurrent {shape : LocalShape} (fixed : LocalFixed shape) (n : ℕ) :
    OriginalUpperPoolIndex fixed :=
  if hn : n < leafCount fixed then (⟨n, hn⟩ : Fin (leafCount fixed)).succ else 0

/-- The exact nonlinear drawing length prescribed in the original paper. -/
def originalUpperDrawLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) (n : ℕ) : ℕ :=
  localRadix fixed (localEpsilon fixed) N ^ (2 * leafDifferenceExponent shape.degree (leafCount fixed) n)

/-- The exact next-leaf radius, including the final `Q^300` inner interval. -/
def originalUpperRadius {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) (n : ℕ) : ℝ :=
  (localRadix fixed (localEpsilon fixed) N : ℝ) ^ leafExponent shape.degree (leafCount fixed) (n + 1)

/-- Paper: b:sp-iteration. Each real original stage reads its
literal leaf coordinate in the common pool. -/
theorem originalUpperCurrent_eq {shape : LocalShape} (fixed : LocalFixed shape)
    (n : ℕ) (hn : n < leafCount fixed) :
    originalUpperCurrent fixed n = (⟨n, hn⟩ : Fin (leafCount fixed)).succ := by
  simp only [originalUpperCurrent, dif_pos hn]

/-- Paper: b:sp-iteration. No genuine upper stage repeats a
previously fixed original leaf variable. -/
theorem originalUpperCurrent_fresh {shape : LocalShape} (fixed : LocalFixed shape)
    {n : ℕ} (hn : n < leafCount fixed) (i : ℕ) (hi : i < n) :
    originalUpperCurrent fixed i ≠ originalUpperCurrent fixed n := by
  rw [originalUpperCurrent_eq fixed i (hi.trans hn), originalUpperCurrent_eq fixed n hn]
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_succ] at hv
  omega

/-- Paper: b:sp-iteration. Every stage has a nonzero direction
budget that also annihilates the original polynomial twist. -/
theorem originalUpperDirections_gt_twist {shape : LocalShape} (fixed : LocalFixed shape) (n : ℕ) :
    shape.twistDegree < originalUpperDirections fixed n :=
  upperStageDirectionCap_gt_twist _ _ _

/-- Paper: b:local-window. The original common radix reaches the
required lower bound at a threshold independent of data and weights. -/
theorem eventually_originalUpper_radix {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, 4 ≤ localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventual_local_radix_bounds fixed] with N hN
  exact ((hN.2 fixed.reference.2.1).2.2).trans
    (localBaseRadix_le_selected fixed (localEpsilon fixed) N fixed.reference.2.1)

/-- The original nonlinear upper model. Its kernel is constructed by
`UpperIterationModel.kernel`; neither a drawing law nor a contraction
estimate is supplied as a field or assumption here. -/
def originalUpperModel {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) : UpperIterationModel (OriginalWindowIndex shape) where
  stages := leafCount fixed
  vars := leafCount fixed + 1
  degree := shape.degree
  degree_pos := shape.degree_pos
  radix := localRadix fixed (localEpsilon fixed) N
  radix_ge := hQ
  length := originalUpperPoolLength fixed N
  length_pos := originalUpperPoolLength_pos fixed N
  original := originalUpperState fixed hs grid datum x
  current := originalUpperCurrent fixed
  directions := originalUpperDirections fixed
  directions_pos n := by have := originalUpperDirections_gt_twist fixed n; omega
  drawLength := originalUpperDrawLength fixed N
  drawLength_pos n := pow_pos (by omega) _
  futureRadius := originalUpperRadius fixed N
  futureRadius_ge n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
  windows := originalFullWindows fixed (localEpsilon fixed) N
  owner := originalScheduledOwner grid
  base j := shape.base j.1.2.1
  windowRadix j := localBaseRadix fixed (localEpsilon fixed) N j.1.2.1
  comparisonBase j := shape.base j.1.2.1
  weight j digit := (-1 : ℝ) ^ j.1.1.val * weights j.1.2.1 j.1.2.2 digit
  polynomial j := datum.polynomial j.1
  polynomial_degree j := (datum.exactDegree j.1).le
  modulus j := (localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 : ℝ) ^ j.2
  twist := datum.twist
  twist_degree := datum.twistDegree_le.trans_lt (originalUpperDirections_gt_twist fixed 0)

/-- Paper: b:sp-iteration. Every model factor is literally its
original signed digit window at the same integer argument. -/
theorem originalUpperModel_window {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (j : OriginalWindowIndex shape) (z : ℤ) :
    (originalUpperModel fixed hs grid weights datum x hQ).window j z =
      originalWindowFunction fixed (localEpsilon fixed) N weights datum j z := rfl

/-- Paper: b:sp-iteration. The actual model starts with precisely
the original twist and complete original window population in its original pool. -/
theorem originalUpperModel_initial {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) :
    (originalUpperModel fixed hs grid weights datum x hQ).value 0 (PUnit.unit, PUnit.unit) =
      ‖(upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
        (fun z => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
          ((originalUpperState fixed hs grid datum x).eval (upperPoolInput (originalUpperPoolLength fixed N) z)))‖ := by
  rw [UpperIterationModel.value_initial]
  rfl

/-- Paper: b:sp-iteration. At the nonlinear terminal stage all
and only the original lower windows remain. -/
theorem originalUpperModel_terminal_windows {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a) :
    remainingUpperWindows (originalUpperModel fixed hs grid weights datum x hQ).windows
      (originalUpperModel fixed hs grid weights datum x hQ).owner
      (originalUpperModel fixed hs grid weights datum x hQ).stages = originalLowerWindows grid := by
  have hcount : originalUpperStageCount fixed = leafCount fixed := by
    rw [originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)]
  simpa only [originalUpperModel, hcount] using originalScheduledOwner_terminal grid hheight

end GelfondSarnak.Local
