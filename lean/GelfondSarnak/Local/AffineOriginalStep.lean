module

public import GelfondSarnak.Local.AffineOriginalPool
public import GelfondSarnak.Local.SelectedAffineOriginalLaw
public import GelfondSarnak.Local.UpperTwistPopulationSupport
public import GelfondSarnak.Local.UpperWindowSchedule
public import GelfondSarnak.Local.OriginalGridComparison

@[expose] public section

/-! # The single affine upper step with its actual original mixed-test laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The unique unshifted, unconjugated original factor copy. -/
def affineInitialCopy (_ : PUnit.{1}) : UpperCopy := ⟨0, 0⟩

/-- Paper: b:sp-iteration. The initial singleton copy population
is exactly the original factor. -/
theorem upperCopyProduct_affineInitial (f : ℤ → ℂ) (z : ℤ) :
    upperCopyProduct affineInitialCopy f z = f z := by
  simp [upperCopyProduct, affineInitialCopy, conjugatePow]

/-- Paper: b:sp-aff. Every original degree-one phase has zero
residual and its exact original leading coefficient as slope. -/
theorem affine_original_phase_shift {shape : LocalShape} (datum : LocalDatum shape)
    (hs : shape.degree = 1) (label : LocalLabel shape) (z y M : ℝ) :
    (datum.polynomial label).eval (z + y) / M =
      (datum.polynomial label).eval z / M + datum.leading label.1 / M * y := by
  have hP : (datum.polynomial label).natDegree ≤ 1 := by rw [datum.exactDegree, hs]
  have heq := Polynomial.eq_X_add_C_of_natDegree_le_one hP
  have hlead : (datum.polynomial label).coeff 1 = datum.leading label.1 := by
    rw [← hs, ← datum.exactDegree label]
    exact datum.leading_eq label
  rw [heq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hlead]
  ring

/-- Paper: b:sp-iteration. The affine single stage removes all
and only the actual original upper windows. -/
theorem affine_original_assigned {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (hs : shape.degree = 1)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a) :
    assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N)
      (originalScheduledOwner grid) 0 = originalUpperWindows grid := by
  rw [originalScheduledOwner_assigned grid hheight 0 (by simp [originalUpperStageCount, hs])]
  simp [assignedUpperWindows, originalWindowOwner, hs]

/-- The actual terminal affine cube mean, retaining the original x
sample and every original inner t average. -/
def affineOriginalTerminalValue {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (draw : DrawSamples (localRadix fixed (localEpsilon fixed) N ^ 200) a)
    (y : UpperUniformPool (affineOriginalPoolLength fixed N)) : ℝ :=
  ‖(upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).complex
    (fun x => upperCopyProduct (expandedUpperCopies affineInitialCopy 1 (drawVector draw))
      (fun z => ∏ j ∈ originalLowerWindows grid,
        originalWindowFunction fixed (localEpsilon fixed) N weights datum j z)
      (((affineOriginalState datum).fix 1 ((y 1).val : ℤ)).eval
        (upperPoolInput (affineOriginalPoolLength fixed N) x)))‖

/-- Paper: b:sp-iteration. The genuine one-stage affine
elimination uses the same original Q^200 laws whose offset marginals were
proved from mixed root tests. The original twist disappears, and the
terminal product is precisely the unchanged original lower population. -/
theorem affine_original_upper_step {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (hbase : ∀ a, 2 + shape.base a ≤ localRadix fixed (localEpsilon fixed) N)
    (p : FiniteLaw (AffineOriginalDrawSample fixed (localEpsilon fixed) N))
    (ps : List (FiniteLaw (AffineOriginalDrawSample fixed (localEpsilon fixed) N)))
    (htwist : datum.twist.natDegree < (p :: ps).length)
    (hmargin : ((p :: ps).length + 1) * localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed (localEpsilon fixed) N ^ 6 *
      localRadix fixed (localEpsilon fixed) N ^ 200 ≤ localOuterLength N)
    (hQa : ∀ a, 4 ≤ localBaseRadix fixed (localEpsilon fixed) N a)
    (direction : OriginalWindowIndex shape → Fin (p :: ps).length)
    (hlaws : ∀ j (hj : j ∈ originalUpperWindows grid), (p :: ps).get (direction j) =
      selectedAffineOriginalLaw grid datum hs hroot hQ j hj) :
    ‖localInnerMean fixed (localEpsilon fixed) N weights datum‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun draw =>
        (upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).real
          (affineOriginalTerminalValue fixed hN grid weights datum draw)) +
      (∑ j ∈ originalUpperWindows grid, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (320 * (2 + (shape.base j.1.2.1 : ℝ)) / localRadix fixed (localEpsilon fixed) N)) +
      vdError (p :: ps).length (localRadix fixed (localEpsilon fixed) N ^ 200) (localOuterLength N) := by
  let length := affineOriginalPoolLength fixed N
  let state := affineOriginalState datum
  let Q := localRadix fixed (localEpsilon fixed) N
  let Qa (j : OriginalWindowIndex shape) := localBaseRadix fixed (localEpsilon fixed) N j.1.2.1
  let phase (j : OriginalWindowIndex shape) (z : ℤ) := (datum.polynomial j.1).eval (z : ℝ) / (Qa j : ℝ) ^ j.2
  let origin (x : UpperUniformPool length) : ℝ := ((state.fix 1 0).eval (upperPoolInput length x) : ℝ)
  have hassigned := affine_original_assigned grid hs hheight
  have hterminal : remainingUpperWindows (originalFullWindows fixed (localEpsilon fixed) N)
      (originalScheduledOwner grid) 1 = originalLowerWindows grid := by
    simpa only [originalUpperStageCount, if_pos hs] using originalScheduledOwner_terminal grid hheight
  have hcoef : state.coefficient 1 = 1 := by
    change (affineOriginalState datum).coefficient 1 = 1
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have hlen : length 1 = localOuterLength N := by
    change affineOriginalPoolLength fixed N 1 = _
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have h := upper_population_elimination_twist_support length (affineOriginalPoolLength_pos fixed hN)
    state 1 affineInitialCopy (originalFullWindows fixed (localEpsilon fixed) N) (originalScheduledOwner grid) 0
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
  have hstart := affine_localInnerMean_eq_pool fixed hN weights datum
  simp only [remainingUpperWindows_zero, upperCopyProduct_affineInitial] at h
  simp only [hterminal, hcoef, hlen, hassigned] at h
  change ‖localInnerMean fixed (localEpsilon fixed) N weights datum‖ ^ _ ≤ _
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
              localRadix fixed (localEpsilon fixed) N) := by
        simpa only [Nat.cast_one, Finset.product_eq_sprod] using Finset.sum_product (Finset.univ : Finset PUnit.{1})
          (originalUpperWindows grid) (fun pair : PUnit.{1} × OriginalWindowIndex shape =>
            (2 : ℝ) ^ ((p :: ps).length - 1) *
              (160 * ((1 : ℝ) + 1) * (2 * (1 : ℝ) + (shape.base pair.2.1.2.1 : ℝ)) /
                localRadix fixed (localEpsilon fixed) N))
      _ = _ := by
        simp only [Finset.univ_unique, Finset.sum_singleton]
        apply Finset.sum_congr rfl
        intro j _
        norm_num

end GelfondSarnak.Local
