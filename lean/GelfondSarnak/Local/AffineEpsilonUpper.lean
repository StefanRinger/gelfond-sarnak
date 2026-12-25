import GelfondSarnak.Local.AffineEpsilonTerminal
import GelfondSarnak.Local.OriginalUpperModel
import GelfondSarnak.Local.OriginalUpperNonempty
import GelfondSarnak.Local.AffineOriginalInputs

/-! # The actual affine upper estimate at the supplied epsilon

The original independent drawing laws and original factors are retained.
The fixed error coefficient uses the true epsilon-dependent window cap.
No old cap or old radius is identified with its smaller-epsilon value.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-iteration. The same affine estimate holds for
the literal nonempty law list, with no change in its original distribution. -/
theorem affine_upper_list_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed epsilon N a)
    (hbase : ∀ a, 2 + shape.base a ≤ localRadix fixed epsilon N)
    (laws : List (FiniteLaw (AffineOriginalDrawSample fixed epsilon N)))
    (hne : laws ≠ []) (htwist : datum.twist.natDegree < laws.length)
    (hmargin : (laws.length + 1) * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed epsilon N ^ 6 *
      localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hQa : ∀ a, 4 ≤ localBaseRadix fixed epsilon N a)
    (direction : OriginalWindowIndex shape → Fin laws.length)
    (hlaws : ∀ j (hj : j ∈ originalUpperWindows grid), laws.get (direction j) =
      selectedAffineOriginalLaw grid datum hs hroot hQ j hj) :
    ‖localInnerMean fixed epsilon N weights datum‖ ^ (2 ^ laws.length) ≤
      (drawProductLaw laws).real (fun draw =>
        (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N) (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).real
          (affineTerminalValueAtEpsilon fixed hN grid weights datum draw)) +
      (∑ j ∈ originalUpperWindows grid, (2 : ℝ) ^ (laws.length - 1) *
        (320 * (2 + (shape.base j.1.2.1 : ℝ)) / localRadix fixed epsilon N)) +
      vdError laws.length (localRadix fixed epsilon N ^ 200) (localOuterLength N) := by
  cases laws with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
      exact affine_upper_step_atEpsilon fixed hs hN grid weights datum hroot hQ hheight hbase
        p ps htwist hmargin hinterval hQa direction hlaws

/-- The fixed coefficient for the entire actual affine upper error. -/
def affineUpperErrorAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ) (a : ℕ) : ℝ :=
  (localWindowCapAtEpsilon fixed epsilon : ℝ) * (2 : ℝ) ^ (a - 1) *
    (320 * (2 + (localBaseCap shape : ℝ))) + 6 * ((2 : ℝ) ^ a - 1)

/-- Paper: b:sp-iteration. The complete affine upper error
constant is nonnegative and depends only on the fixed data and copy count. -/
theorem affineUpperErrorAtEpsilon_nonneg {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ) (a : ℕ) :
    0 ≤ affineUpperErrorAtEpsilon fixed epsilon a := by
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  unfold affineUpperErrorAtEpsilon
  positivity

/-- Paper: b:sp-iteration. The original upper window sum and
the exact van der Corput boundary error have one fixed O(1/Q) bound. -/
theorem affineUpperErrorAtEpsilon_bound {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (a : ℕ)
    (hQ : 0 < localRadix fixed epsilon N) (hZ : 0 < localOuterLength N)
    (hcard : (originalUpperWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon)
    (hinterval : localRadix fixed epsilon N ^ 6 *
      localRadix fixed epsilon N ^ 200 ≤ localOuterLength N) :
    (∑ j ∈ originalUpperWindows grid, (2 : ℝ) ^ (a - 1) *
      (320 * (2 + (shape.base j.1.2.1 : ℝ)) / localRadix fixed epsilon N)) +
      vdError a (localRadix fixed epsilon N ^ 200) (localOuterLength N) ≤
        affineUpperErrorAtEpsilon fixed epsilon a / localRadix fixed epsilon N := by
  let Q := localRadix fixed epsilon N
  let C : ℝ := (2 : ℝ) ^ (a - 1) * (320 * (2 + (localBaseCap shape : ℝ)) / Q)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (j : OriginalWindowIndex shape) : (2 : ℝ) ^ (a - 1) *
      (320 * (2 + (shape.base j.1.2.1 : ℝ)) / Q) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast Nat.add_le_add_left (localBaseCap_ge shape j.1.2.1) 2
  have hsum := Finset.sum_le_sum (s := originalUpperWindows grid) (fun j _ => hterm j)
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right
    (show ((originalUpperWindows grid).card : ℝ) ≤ localWindowCapAtEpsilon fixed epsilon by exact_mod_cast hcard) hC)
  have hratio : Q ^ 200 * Q ≤ localOuterLength N := by
    calc
      _ = Q * Q ^ 200 := Nat.mul_comm _ _
      _ ≤ Q ^ 6 * Q ^ 200 := Nat.mul_le_mul_right _ (by
        simpa only [pow_one] using Nat.pow_le_pow_right hQ (by omega : 1 ≤ 6))
      _ ≤ _ := hinterval
  have hvd := vdError_le_inverse_radix hQ hZ hratio (a := a)
  calc
    _ ≤ (localWindowCapAtEpsilon fixed epsilon : ℝ) * C + 6 * ((2 : ℝ) ^ a - 1) / Q := add_le_add hsum' hvd
    _ = _ := by unfold affineUpperErrorAtEpsilon; dsimp only [C, Q]; ring

/-- Paper: b:sp-iteration. The actual original affine family
gives the complete one-stage upper bound under its untouched independent
pair law, with precisely the original t and x intervals. -/
theorem affine_upper_family_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon N : ℝ} (hN : 1 ≤ N)
    (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (hQ : 4 ≤ localRadix fixed epsilon N)
    (hheight : ∀ b, grid.lowerHeight b ≤ localUpperHeight fixed epsilon N b)
    (hbase : ∀ b, 2 + shape.base b ≤ localRadix fixed epsilon N)
    (hQa : ∀ b, 4 ≤ localBaseRadix fixed epsilon N b)
    {a : ℕ} (ha : 0 < a) (htwist : shape.twistDegree < a)
    (hcard : (originalUpperWindows grid).card ≤ a)
    (hcount : (originalUpperWindows grid).card ≤ localWindowCapAtEpsilon fixed epsilon)
    (hmargin : (a + 1) * localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (hinterval : localRadix fixed epsilon N ^ 6 *
      localRadix fixed epsilon N ^ 200 ≤ localOuterLength N)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid) :
    let family := affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affinePoolLengthAtEpsilon_pos fixed epsilon hN 1⟩⟩
    ‖localInnerMean fixed epsilon N weights datum‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
        (FiniteLaw.uniform (Fin (localOuterLength N))).real
          (fun x => affinePairTerminalAtEpsilon fixed grid weights datum pairs (x.val : ℤ))) +
      affineUpperErrorAtEpsilon fixed epsilon a / localRadix fixed epsilon N := by
  dsimp only
  let family := affineOriginalFamily grid datum hs hroot hQ a fallback hfallback
  let laws := List.ofFn family
  have hlen : laws.length = a := List.length_ofFn
  have hne : laws ≠ [] := by intro hh; have := congrArg List.length hh; simp only [hlen, List.length_nil] at this; omega
  let direction (j : OriginalWindowIndex shape) : Fin laws.length :=
    Fin.cast hlen.symm (allocatedUpperDirection (originalUpperWindows grid) ha hcard j)
  have hlaws (j : OriginalWindowIndex shape) (hj : j ∈ originalUpperWindows grid) :
      laws.get (direction j) = selectedAffineOriginalLaw grid datum hs hroot hQ j hj := by
    have heq : laws.get (direction j) = family (allocatedUpperDirection (originalUpperWindows grid) ha hcard j) := by
      simp only [laws, direction, List.get_ofFn]
      congr 1
    rw [heq]
    exact affineOriginalFamily_assigned grid datum hs hroot hQ ha hcard fallback hfallback j hj
  have h := affine_upper_list_atEpsilon fixed hs hN grid weights datum hroot hQ hheight hbase laws hne
    (by simpa only [hlen] using datum.twistDegree_le.trans_lt htwist)
    (by simpa only [hlen] using hmargin) hinterval hQa direction hlaws
  have hd := affineTerminalValueAtEpsilon_ofFn fixed hN grid weights datum family
  change (drawProductLaw laws).real _ = _ at hd
  rw [hd] at h
  simp only [hlen] at h
  have herr := affineUpperErrorAtEpsilon_bound fixed grid a (by omega)
    (affinePoolLengthAtEpsilon_pos fixed epsilon hN 1) hcount hinterval
  exact h.trans (by rw [add_assoc]; exact add_le_add le_rfl herr)

end GelfondSarnak.Local
