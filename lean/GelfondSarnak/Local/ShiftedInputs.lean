module

public import GelfondSarnak.Local.OriginalSample
public import GelfondSarnak.Local.OriginalTranslationBounds
public import GelfondSarnak.Parameters.InputCausality

@[expose] public section

/-! # Exact original inputs at every upper cube vertex -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter
open scoped BigOperators

/-- A leaf shift changes no root or internal coordinate and fits inside one additional original leaf
interval. -/
def AdmissibleLeafShift {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (shift : ℕ → ℤ) : Prop :=
  (∀ j, j ≤ (parameterTree fixed).processed.length → shift j = 0) ∧
  ∀ i : Fin (parameterTree fixed).created.length,
    (parameterTree fixed).processed.length < i.val + 1 →
      |(shift (i.val + 1) : ℝ)| ≤ originalNodeInputLength fixed N i

/-- The actual cube argument uses the original selected steps on the original integer input plus a
leaf displacement. -/
def shiftedTreePoint {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) (shift : ℕ → ℤ) : ℤ :=
  actualTreeTranslation fixed hs grid datum x +
    ∑ i : Fin (parameterTree fixed).created.length,
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
        shift (i.val + 1)

/-- Paper: b:sp-subs, b:sp-lowform. Every full upper cube vertex has the same selected steps,
because only leaf inputs are changed. -/
theorem actualTreeSteps_add_leafShift {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x shift : ℕ → ℤ)
    (hzero : ∀ j, j ≤ (parameterTree fixed).processed.length → shift j = 0) (length : ℕ) :
    actualTreeSteps fixed hs grid datum (fun j => x j + shift j) length =
      actualTreeSteps fixed hs grid datum x length := by
  apply actualTreeSteps_internal_input_congr fixed hs grid datum _ x length
  intro j hj
  rw [hzero j hj.le, add_zero]

/-- Paper: b:sp-lowform. The final cube point is exactly the original tree translation evaluated at
its enlarged leaf coordinates. -/
theorem shiftedTreePoint_eq_translation {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x shift : ℕ → ℤ)
    (hzero : ∀ j, j ≤ (parameterTree fixed).processed.length → shift j = 0) :
    shiftedTreePoint fixed hs grid datum x shift =
      actualTreeTranslation fixed hs grid datum (fun j => x j + shift j) := by
  unfold shiftedTreePoint actualTreeTranslation
  rw [actualTreeSteps_add_leafShift fixed hs grid datum x shift hzero]
  dsimp only
  rw [hzero 0 (Nat.zero_le _), add_zero]
  simp only [mul_add, Finset.sum_add_distrib, add_assoc]

/-- Paper: b:sp-lowform. Adding any admissible cube displacement keeps every original sample in the
exact enlarged original input box. -/
theorem shiftedSampleInput_bounds {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (shift : ℕ → ℤ) (hshift : AdmissibleLeafShift fixed N shift) :
    OriginalTreeInputBounds fixed N (fun j => originalSampleInput fixed N v j + shift j) := by
  have hv := originalSampleInput_bounds fixed N v
  constructor
  · simpa only [hshift.1 0 (Nat.zero_le _), add_zero] using hv.1
  · intro i
    by_cases hi : i.val + 1 ≤ (parameterTree fixed).processed.length
    · simpa only [hshift.1 _ hi, add_zero] using hv.2 i
    · have hinput : |(originalSampleInput fixed N v (i.val + 1) : ℝ)| ≤ originalNodeInputLength fixed N i := by
        rw [show i.val + 1 = i.succ.val from rfl, originalSampleInput_index, Int.cast_natCast,
          abs_of_nonneg (show (0 : ℝ) ≤ (v i.succ).val from Nat.cast_nonneg _)]
        exact_mod_cast (v i.succ).isLt.le
      rw [Int.cast_add, if_neg hi]
      have h := (abs_add_le _ _).trans (add_le_add hinput (hshift.2 i (by omega)))
      linarith

/-- Paper: b:sp-lowform. Every actual upper cube point remains congruent to its original root input
modulo the original return modulus. -/
theorem shiftedTreePoint_modEq {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x shift : ℕ → ℤ)
    (hzero : ∀ j, j ≤ (parameterTree fixed).processed.length → shift j = 0) :
    Int.ModEq (datum.returnModulus : ℤ) (shiftedTreePoint fixed hs grid datum x shift) (x 0) := by
  rw [shiftedTreePoint_eq_translation fixed hs grid datum x shift hzero]
  simpa only [hzero 0 (Nat.zero_le _), add_zero] using
    actualTreeTranslation_modEq fixed hs grid datum (fun j => x j + shift j)

/-- Paper: b:sp-lowform. The original root tests and return-modulus bound put every cube vertex in
the whole affine-input domain, uniformly over all cube patterns. -/
theorem eventually_shiftedTreePoint_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum →
      (datum.returnModulus : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      ∀ (v : OriginalTreeSample fixed N) (shift : ℕ → ℤ), AdmissibleLeafShift fixed N shift →
        |(shiftedTreePoint fixed hs grid datum (originalSampleInput fixed N v) shift : ℝ)| ≤ 2 * N ^ (2 : ℕ) := by
  filter_upwards [eventually_original_translation_bound fixed hs] with N hbound
  intro grid datum hroot hR v shift hshift
  rw [shiftedTreePoint_eq_translation fixed hs grid datum _ shift hshift.1]
  exact hbound grid datum hroot hR _ (shiftedSampleInput_bounds fixed N v shift hshift)

/-- Paper: b:sp-lowform. The all-zero pattern is exactly the original substituted point, without any
residual displacement. -/
@[simp] theorem shiftedTreePoint_zero {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ) :
    shiftedTreePoint fixed hs grid datum x (fun _ => 0) = actualTreeTranslation fixed hs grid datum x := by
  simp [shiftedTreePoint]

/-- Paper: b:sp-lowform. The all-zero pattern satisfies every original leaf displacement budget. -/
theorem admissibleLeafShift_zero {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :
    AdmissibleLeafShift fixed N (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro i _
  simp

end GelfondSarnak.Local
