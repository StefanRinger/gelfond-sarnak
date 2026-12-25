import GelfondSarnak.Local.AffineOriginalStep
import GelfondSarnak.Local.AffineEpsilonPool

/-! # The actual affine upper step at the supplied epsilon

The unique stage assigns every original upper window and retains every
original lower window. The laws, twist, original integer state and full
original interval pool are unchanged. The original fixed-epsilon tree
owner is replaced only by its literal one-stage affine schedule.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The actual affine stage removes upper windows at stage zero and
retains all original lower windows with terminal marker one. -/
def affineScheduledOwnerAtEpsilon {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (j : OriginalWindowIndex shape) : ℕ :=
  if j ∈ originalLowerWindows grid then 1 else 0

/-- Paper: b:sp-iteration. The single affine stage removes
exactly the original upper population at the supplied epsilon. -/
theorem affine_assigned_atEpsilon {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a) :
    assignedUpperWindows (originalFullWindows fixed epsilon N)
      (affineScheduledOwnerAtEpsilon grid) 0 = originalUpperWindows grid := by
  ext j
  simp only [assignedUpperWindows, Finset.mem_filter,
    original_windows_partition grid hheight, Finset.mem_union,
    affineScheduledOwnerAtEpsilon]
  by_cases hj : j ∈ originalLowerWindows grid
  · have hn : j ∉ originalUpperWindows grid := fun hk =>
      Finset.disjoint_left.mp (original_windows_disjoint grid) hj hk
    simp [hj, hn]
  · simp [hj]

/-- Paper: b:sp-iteration. The exact terminal affine population
is the complete original lower population, without an additional factor. -/
theorem affine_terminal_population_atEpsilon {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a) :
    remainingUpperWindows (originalFullWindows fixed epsilon N)
      (affineScheduledOwnerAtEpsilon grid) 1 = originalLowerWindows grid := by
  ext j
  simp only [remainingUpperWindows, Finset.mem_filter,
    original_windows_partition grid hheight, Finset.mem_union,
    affineScheduledOwnerAtEpsilon]
  by_cases hj : j ∈ originalLowerWindows grid <;> simp [hj]

/-- The actual terminal affine cube mean, retaining the original x
sample and every original inner t average. -/
def affineTerminalValueAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (draw : DrawSamples (localRadix fixed epsilon N ^ 200) a)
    (y : UpperUniformPool (affinePoolLengthAtEpsilon fixed epsilon N)) : ℝ :=
  ‖(upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N) (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).complex
    (fun x => upperCopyProduct (expandedUpperCopies affineInitialCopy 1 (drawVector draw))
      (fun z => ∏ j ∈ originalLowerWindows grid,
        originalWindowFunction fixed epsilon N weights datum j z)
      (((affineOriginalState datum).fix 1 ((y 1).val : ℤ)).eval
        (upperPoolInput (affinePoolLengthAtEpsilon fixed epsilon N) x)))‖

/-- Paper: b:sp-iteration. The genuine one-stage affine
elimination uses the same original Q^200 laws whose offset marginals were
proved from mixed root tests. The original twist disappears, and the
terminal product is precisely the unchanged original lower population. -/
theorem affine_upper_step_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a)
    (hbase : ∀ a, 2 + shape.base a ≤ localRadix fixed epsilon N)
    (p : FiniteLaw (AffineOriginalDrawSample fixed epsilon N))
    (ps : List (FiniteLaw (AffineOriginalDrawSample fixed epsilon N)))
    (htwist : datum.twist.natDegree < (p :: ps).length)
    (hmargin : ((p :: ps).length + 1) * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed epsilon N ^ 6 *
      localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hQa : ∀ a, 4 ≤ localBaseRadix fixed epsilon N a)
    (direction : OriginalWindowIndex shape → Fin (p :: ps).length)
    (hlaws : ∀ j (hj : j ∈ originalUpperWindows grid), (p :: ps).get (direction j) =
      selectedAffineOriginalLaw grid datum hs hroot hQ j hj) :
    ‖localInnerMean fixed epsilon N weights datum‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun draw =>
        (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N) (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
          (affineTerminalValueAtEpsilon fixed hN grid weights datum draw)) +
      (∑ j ∈ originalUpperWindows grid, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (320 * (2 + (shape.base j.1.2.1 : ℝ)) / localRadix fixed epsilon N)) +
      vdError (p :: ps).length (localRadix fixed epsilon N ^ 200) (localOuterLength N) := by
  let length := affinePoolLengthAtEpsilon fixed epsilon N
  let state := affineOriginalState datum
  let Q := localRadix fixed epsilon N
  let Qa (j : OriginalWindowIndex shape) := localBaseRadix fixed epsilon N j.1.2.1
  let phase (j : OriginalWindowIndex shape) (z : ℤ) := (datum.polynomial j.1).eval (z : ℝ) / (Qa j : ℝ) ^ j.2
  let origin (x : UpperUniformPool length) : ℝ := ((state.fix 1 0).eval (upperPoolInput length x) : ℝ)
  have hassigned := affine_assigned_atEpsilon grid hheight
  have hterminal : remainingUpperWindows (originalFullWindows fixed epsilon N)
      (affineScheduledOwnerAtEpsilon grid) 1 = originalLowerWindows grid := by
    exact affine_terminal_population_atEpsilon grid hheight
  have hcoef : state.coefficient 1 = 1 := by
    change (affineOriginalState datum).coefficient 1 = 1
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have hlen : length 1 = localOuterLength N := by
    change affinePoolLengthAtEpsilon fixed epsilon N 1 = _
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have h := upper_population_elimination_twist_support length (affinePoolLengthAtEpsilon_pos fixed epsilon hN)
    state 1 affineInitialCopy (originalFullWindows fixed epsilon N) (affineScheduledOwnerAtEpsilon grid) 0
    (fun j => shape.base j.1.2.1) Qa (fun j => shape.base j.1.2.1)
    (fun j digit => (-1 : ℝ) ^ j.1.1.val * weights j.1.2.1 j.1.2.2 digit) phase hQ
    (pow_pos (by omega : 0 < Q) 200) (by simpa only [hlen] using hinterval) (by decide : 1 ≤ (1 : ℕ))
    p ps datum.twist htwist (by simpa only [hlen] using hmargin) (fun _ => 1)
    (fun pair x => (datum.polynomial pair.2.1).eval (origin x) / (Qa pair.2 : ℝ) ^ pair.2.2)
    (fun pair _ => datum.leading pair.2.1.1 / (Qa pair.2 : ℝ) ^ pair.2.2)
    (fun _ _ => 0)
    (fun j _ => hQa j.1.2.1)
    (fun j _ => localBaseRadix_le_selected fixed _ _ j.1.2.1)
    (fun j _ => localBaseRadix_original_comparison fixed _ _ j.1.2.1)
    (fun pair _ => by simpa only [mul_one] using hbase pair.2.1.2.1)
    (fun _ _ _ => by simp)
    (by
      intro pair _ x y _
      refine ⟨0, ?_⟩
      simp only [phase, affineInitialCopy, hcoef, one_mul, add_zero,
        Polynomial.eval_zero, Int.cast_zero]
      rw [Int.cast_add]
      exact affine_original_phase_shift datum hs pair.2.1 (origin x) (y : ℝ) ((Qa pair.2 : ℝ) ^ pair.2.2))
    (fun _ _ _ _ _ => by simp only [Polynomial.eval_zero, abs_zero]; positivity)
    (fun pair => direction pair.2)
    (by
      intro draw hdraw pair hpair x
      have hj : pair.2 ∈ originalUpperWindows grid := by
        simpa only [hassigned] using (Finset.mem_product.1 hpair).2
      simpa only [Nat.cast_one, mul_one, Qa] using selectedAffineOriginalLaw_list_support grid datum hs hroot hQ
        pair.2 hj (p :: ps) (direction pair.2) (hlaws pair.2 hj) draw hdraw)
  have hstart := affine_localInnerMean_eq_pool_atEpsilon fixed epsilon hN weights datum
  simp only [remainingUpperWindows_zero, upperCopyProduct_affineInitial] at h
  simp only [hterminal, hcoef, hlen, hassigned] at h
  change ‖localInnerMean fixed epsilon N weights datum‖ ^ _ ≤ _
  rw [hstart]
  convert h using 1
  · rfl
  · congr 1
    congr 1
    symm
    calc
      _ = ∑ _ : PUnit.{1}, ∑ j ∈ originalUpperWindows grid,
          (2 : ℝ) ^ ((p :: ps).length - 1) *
            (160 * ((1 : ℝ) + 1) * (2 * (1 : ℝ) + (shape.base j.1.2.1 : ℝ)) /
              localRadix fixed epsilon N) := by
        simpa only [Nat.cast_one, Finset.product_eq_sprod] using Finset.sum_product (Finset.univ : Finset PUnit.{1})
          (originalUpperWindows grid) (fun pair : PUnit.{1} × OriginalWindowIndex shape =>
            (2 : ℝ) ^ ((p :: ps).length - 1) *
              (160 * ((1 : ℝ) + 1) * (2 * (1 : ℝ) + (shape.base pair.2.1.2.1 : ℝ)) /
                localRadix fixed epsilon N))
      _ = _ := by
        simp only [Finset.univ_unique, Finset.sum_singleton]
        apply Finset.sum_congr rfl
        intro j _
        norm_num

end GelfondSarnak.Local
