module

public import GelfondSarnak.Local.OriginalInputBoxes
public import GelfondSarnak.Probability.DependentIndependent
public import GelfondSarnak.Local.SubstitutionAverage

@[expose] public section

/-! # The unmodified product of all original integer intervals -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter
open scoped BigOperators

/-- Root and all created nodes, in their original creation numbering. -/
abbrev OriginalInputIndex {shape : LocalShape} (fixed : LocalFixed shape) :=
  Fin ((parameterTree fixed).created.length + 1)

/-- The literal original length at each root or node coordinate. -/
def originalInputLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (k : OriginalInputIndex fixed) : ℕ :=
  Fin.cases (localOuterLength N) (originalNodeInputLength fixed N) k

/-- The original sample retains every coordinate in its own finite interval. -/
abbrev OriginalTreeSample {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :=
  (k : OriginalInputIndex fixed) → Fin (originalInputLength fixed N k)

/-- The zero-based integer reader, matching the original local hypotheses exactly. -/
def originalSampleInput {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (j : ℕ) : ℤ :=
  if h : j < (parameterTree fixed).created.length + 1 then (v ⟨j, h⟩).val else 0

/-- The actual independent uniform product, with no restriction or renormalization. -/
def originalTreeLaw {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) : FiniteLaw (OriginalTreeSample fixed N) :=
  FiniteLaw.independentPi (fun k =>
    letI : Nonempty (Fin (originalInputLength fixed N k)) := ⟨⟨0, hpos k⟩⟩
    FiniteLaw.uniform (Fin (originalInputLength fixed N k)))

/-- Paper: b:sp-subs. The root interval is exactly the original outer interval. -/
@[simp] theorem originalInputLength_zero {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) :
    originalInputLength fixed N 0 = localOuterLength N := rfl

/-- Paper: b:sp-subs. Each nonroot coordinate uses its actual internal or leaf interval. -/
@[simp] theorem originalInputLength_succ {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (i : Fin (parameterTree fixed).created.length) :
    originalInputLength fixed N i.succ = originalNodeInputLength fixed N i := rfl

/-- Paper: b:sp-subs. The original integer reader preserves every finite coordinate exactly. -/
@[simp] theorem originalSampleInput_index {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (k : OriginalInputIndex fixed) :
    originalSampleInput fixed N v k.val = (v k).val := by
  simp only [originalSampleInput, dif_pos k.isLt]

/-- Paper: b:sp-subs. Resampling a coordinate changes precisely its integer input and no other one.
-/
theorem originalSampleInput_update {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (k : OriginalInputIndex fixed)
    (z : Fin (originalInputLength fixed N k)) :
    originalSampleInput fixed N (Function.update v k z) =
      Function.update (originalSampleInput fixed N v) k.val (z.val : ℤ) := by
  funext j
  by_cases hj : j = k.val
  · subst j
    simp only [originalSampleInput_index, Function.update_self]
  · rw [Function.update_of_ne hj]
    unfold originalSampleInput
    split_ifs with h
    · rw [Function.update_of_ne (by intro heq; exact hj (congrArg Fin.val heq))]
    · rfl

/-- Paper: b:sp-subs. The original root and node intervals are nonempty once the real scale and the
actual radix are at least one. -/
theorem originalInputLength_pos {shape : LocalShape} (fixed : LocalFixed shape) {N : ℝ}
    (hN : 1 ≤ N) (hQ : 0 < localRadix fixed (localEpsilon fixed) N)
    (k : OriginalInputIndex fixed) : 0 < originalInputLength fixed N k := by
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [originalInputLength_zero, localOuterLength, Int.floor_toNat]
    exact Nat.floor_pos.2 (one_le_pow₀ hN)
  · rw [originalInputLength_succ, originalNodeInputLength]
    split_ifs
    · exact Nat.floor_pos.2 (Real.one_le_rpow hN
        (mul_nonneg (by norm_num) (treeNodeScale_pos fixed (i.val + 1)).le))
    · exact pow_pos hQ _

/-- Paper: b:sp-subs. A single fixed scale threshold makes the whole original product law available.
-/
theorem eventually_originalInputLength_pos {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ k, 0 < originalInputLength fixed N k := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  intro k
  apply originalInputLength_pos fixed hN _ k
  unfold localRadix
  exact pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _

/-- Paper: b:sp-subs. Every unmodified uniform sample satisfies the actual original input boxes,
including all leaf coordinates. -/
theorem originalSampleInput_bounds {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) : OriginalTreeInputBounds fixed N (originalSampleInput fixed N v) := by
  constructor
  · rw [show (0 : ℕ) = (0 : OriginalInputIndex fixed).val from rfl, originalSampleInput_index]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (v 0).val from Nat.cast_nonneg _)]
    have hv : ((v 0).val : ℝ) ≤ localOuterLength N := by
      exact_mod_cast (v 0).isLt.le
    exact hv.trans (by simpa only [localOuterLength, Int.floor_toNat] using Nat.floor_le (sq_nonneg N))
  · intro i
    rw [show i.val + 1 = i.succ.val from rfl, originalSampleInput_index]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (v i.succ).val from Nat.cast_nonneg _)]
    have hv : ((v i.succ).val : ℝ) ≤ originalNodeInputLength fixed N i := by
      exact_mod_cast (v i.succ).isLt.le
    split_ifs <;> nlinarith [show (0 : ℝ) ≤ originalNodeInputLength fixed N i from Nat.cast_nonneg _]

/-- Paper: b:sp-subs. Coordinate Fubini uses the literal original interval mean and leaves all other
sample laws unchanged. -/
theorem originalTreeLaw_resample {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) (k : OriginalInputIndex fixed)
    (f : (ℕ → ℤ) → ℂ) :
    (originalTreeLaw fixed N hpos).complex (fun v => f (originalSampleInput fixed N v)) =
      (originalTreeLaw fixed N hpos).complex (fun v =>
        intervalMean 0 (originalInputLength fixed N k)
          (fun z => f (Function.update (originalSampleInput fixed N v) k.val z))) := by
  unfold originalTreeLaw
  rw [FiniteLaw.independentPi_resample_complex _ k]
  apply congrArg (FiniteLaw.complex _)
  funext v
  rw [intervalMean_eq_uniform 0 (hpos k)]
  apply congrArg (FiniteLaw.complex _)
  funext z
  rw [originalSampleInput_update]
  simp only [zero_add]

end GelfondSarnak.Local
