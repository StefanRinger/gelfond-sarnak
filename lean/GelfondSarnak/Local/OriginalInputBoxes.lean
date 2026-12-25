module

public import GelfondSarnak.Local.ActualAffineForm

@[expose] public section

/-! # The original integer boxes imply all numerical subtree inputs -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The literal integer interval length at an internal node and at a leaf. -/
def originalNodeInputLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (i : Fin (parameterTree fixed).created.length) : ℕ :=
  if i.val + 1 ≤ (parameterTree fixed).processed.length then
    ⌊N ^ (2 * treeNodeScale fixed (i.val + 1))⌋₊
  else actualUpperLeafLength fixed N (i.val - (parameterTree fixed).processed.length)

/-- The original root and internal boxes, with precisely the enlarged
factor-two leaf boxes used in the paper. -/
def OriginalTreeInputBounds {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (x : ℕ → ℤ) : Prop :=
  |(x 0 : ℝ)| ≤ N ^ (2 : ℕ) ∧
    ∀ i : Fin (parameterTree fixed).created.length,
      |(x (i.val + 1) : ℝ)| ≤
        (if i.val + 1 ≤ (parameterTree fixed).processed.length then 1 else 2) *
          (originalNodeInputLength fixed N i : ℝ)

/-- Paper: b:sp-subs, b:sp-aff. The original leaf exponent is exactly
five times its deterministic upper difference scale. -/
theorem original_leaf_scale_identity {shape : LocalShape} (fixed : LocalFixed shape)
    (i : Fin (parameterTree fixed).created.length)
    (hi : (parameterTree fixed).processed.length < i.val + 1) :
    5 * treeNodeScale fixed (i.val + 1) = localEpsilon fixed *
      leafExponent shape.degree (leafCount fixed) (i.val - (parameterTree fixed).processed.length) := by
  have hlen := congrArg List.length (parameterTree_queue_partition fixed)
  simp only [List.length_append, List.length_map] at hlen
  have he : i.val - (parameterTree fixed).processed.length < leafCount fixed := by
    unfold leafCount
    omega
  rw [treeNodeScale, dif_neg (by omega : i.val + 1 ≠ 0), dif_neg (by omega : ¬ i.val + 1 ≤ (parameterTree fixed).processed.length),
    leafExponent_eq_ten_difference _ _ he]
  have hidx : i.val + 1 - (parameterTree fixed).processed.length - 1 = i.val - (parameterTree fixed).processed.length := by omega
  rw [hidx]
  push_cast
  ring

/-- Paper: b:sp-subs, b:sp-aff. Original rounded internal intervals
and actual radix-power leaf intervals satisfy every numerical input bound. -/
theorem eventually_original_tree_inputs {shape : LocalShape} (fixed : LocalFixed shape) :
    ∀ᶠ N : ℝ in atTop, ∀ x : ℕ → ℤ,
      OriginalTreeInputBounds fixed N x →
      ∀ i : Fin (parameterTree fixed).created.length,
        |(x (i.val + 1) : ℝ)| ≤ treeInputBound fixed N i := by
  filter_upwards [eventual_local_radix_bounds fixed, eventually_ge_atTop (1 : ℝ)] with N hradix hN
  intro x hx i
  have hh := hx.2 i
  unfold originalNodeInputLength at hh
  unfold treeInputBound
  split_ifs with hi
  · simp only [hi, ite_true, one_mul] at hh
    exact hh.trans (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hN) _))
  · simp only [hi, ite_false, actualUpperLeafLength, Nat.cast_pow] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      (localRadix fixed (localEpsilon fixed) N : ℝ) ^ leafExponent shape.degree (leafCount fixed) (i.val - (parameterTree fixed).processed.length) ≤
          (N ^ localEpsilon fixed) ^ leafExponent shape.degree (leafCount fixed) (i.val - (parameterTree fixed).processed.length) :=
        pow_le_pow_left₀ (by positivity) hradix.1 _
      _ = N ^ (5 * treeNodeScale fixed (i.val + 1)) := by
        rw [rpow_nat_power (zero_le_one.trans hN), original_leaf_scale_identity fixed i (by omega)]

/-- Paper: b:sp-aff. The literal original boxes suffice for the
complete upper affine form, including its whole real remainder interval. -/
theorem eventually_original_upper_affine_form {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ),
      OriginalTreeInputBounds fixed N x →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) →
      ∀ (i : Fin (parameterTree fixed).created.length), (treeNode fixed i).order = 1 →
      ∀ height, height ∈ nodeHeightRange grid (treeNode fixed i) → ∀ (P : Polynomial ℝ),
      NodePolynomial datum (treeNode fixed i) P → ∀ e : ℕ,
      let z := actualUpperLeafPoint fixed hs grid datum x t i
      let D := (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℝ)
      let M := (localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height
      ∃ g : Polynomial ℝ, g.natDegree ≤ shape.degree ∧
        (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
          P.eval z / M + D * P.derivative.eval z / M * (y : ℝ) + g.eval (y : ℝ) + n) ∧
        ∀ y : ℝ, |y| ≤ 3 * (actualUpperLeafLength fixed N e : ℝ) →
          |g.eval y| ≤ ((localRadix fixed (localEpsilon fixed) N : ℝ) ^ 10)⁻¹ := by
  filter_upwards [eventually_original_tree_inputs fixed, eventually_actual_upper_affine_form fixed hs] with N hbox haff
  intro grid datum hroot x hx
  exact haff grid datum hroot x (hbox x hx)

end GelfondSarnak.Local
