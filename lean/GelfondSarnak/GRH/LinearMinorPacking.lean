import GelfondSarnak.Inverse.Packing
import GelfondSarnak.Inverse.Counting
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite reciprocal-distance packing for the linear minor arcs

Points in each absolute-distance bin are split by the sign of their
canonical real representative. Each side contains at most two separated
points. Summing the resulting reciprocal bounds uses the actual finite
harmonic sum and treats zero distance separately.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- The capped reciprocal distance, taking the full height at distance zero. -/
def truncatedReciprocal (height distance : ℝ) : ℝ :=
  if distance = 0 then height else min height distance⁻¹

/-- The actual circle-distance kernel used by the rational approximation sum. -/
def linearMinorKernel (height phase : ℝ) : ℝ :=
  truncatedReciprocal height (circleNorm phase)

/-- Paper: a:classical-rational-sum. The capped reciprocal is
nonnegative at every nonnegative distance and height. -/
theorem truncatedReciprocal_nonneg {height distance : ℝ}
    (hheight : 0 ≤ height) (hdistance : 0 ≤ distance) :
    0 ≤ truncatedReciprocal height distance := by
  unfold truncatedReciprocal
  split_ifs
  · exact hheight
  · exact le_min hheight (inv_nonneg.mpr hdistance)

/-- Paper: a:classical-rational-sum. The cap remains valid at zero. -/
theorem truncatedReciprocal_le_height (height distance : ℝ) :
    truncatedReciprocal height distance ≤ height := by
  unfold truncatedReciprocal
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Paper: a:classical-rational-sum. Away from zero the reciprocal
bound is valid without a lower bound on the chosen cap. -/
theorem truncatedReciprocal_le_inv (height : ℝ) {distance : ℝ} (hdistance : 0 < distance) :
    truncatedReciprocal height distance ≤ distance⁻¹ := by
  simp only [truncatedReciprocal, if_neg hdistance.ne']
  exact min_le_right _ _

/-- Paper: a:classical-rational-sum. At most four separated real
representatives occupy one absolute-distance bin of width `1/scale`. -/
theorem separated_absolute_bin_card_le_four {ι : Type*} (indices : Finset ι)
    (value : ι → ℝ) (scale : ℝ) (hscale : 0 < scale) (bin : ℕ)
    (hbin : ∀ i ∈ indices, ⌊scale * |value i|⌋₊ = bin)
    (hseparation : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      1 / scale ≤ |value i - value j|) : (indices.card : ℝ) ≤ 4 := by
  classical
  let positive := indices.filter (fun i => 0 ≤ value i)
  let negative := indices.filter (fun i => ¬0 ≤ value i)
  have hgap : 0 < 1 / scale := one_div_pos.mpr hscale
  have hbounds (i : ι) (hi : i ∈ indices) :
      (bin : ℝ) / scale ≤ |value i| ∧ |value i| ≤ ((bin : ℝ) + 1) / scale := by
    have hlower : (bin : ℝ) ≤ scale * |value i| := by
      rw [← hbin i hi]
      exact Nat.floor_le (mul_nonneg hscale.le (abs_nonneg _))
    have hupper : scale * |value i| ≤ (bin : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one (scale * |value i|)
      rw [hbin i hi] at h
      exact h.le
    exact ⟨(div_le_iff₀ hscale).mpr (by nlinarith),
      (le_div_iff₀ hscale).mpr (by nlinarith)⟩
  have hpositive : (positive.card : ℝ) ≤ 2 := by
    have hcount := card_mul_gap_le positive value ((bin : ℝ) / scale)
      (((bin : ℝ) + 1) / scale) (1 / scale) hgap.le
      (div_le_div_of_nonneg_right (by linarith) hscale.le)
      (fun i hi => by
        have hs := Finset.mem_filter.mp hi
        simpa only [abs_of_nonneg hs.2] using hbounds i hs.1)
      (fun i hi j hj hij => hseparation i (Finset.mem_filter.mp hi).1
        j (Finset.mem_filter.mp hj).1 hij)
    have hwidth : ((bin : ℝ) + 1) / scale - (bin : ℝ) / scale + 1 / scale =
        2 * (1 / scale) := by ring
    rw [hwidth] at hcount
    nlinarith [hcount]
  have hnegative : (negative.card : ℝ) ≤ 2 := by
    have hcount := card_mul_gap_le negative value (-(((bin : ℝ) + 1) / scale))
      (-((bin : ℝ) / scale)) (1 / scale) hgap.le
      (by have h := div_le_div_of_nonneg_right (show (bin : ℝ) ≤ (bin : ℝ) + 1 by linarith)
              hscale.le; linarith)
      (fun i hi => by
        have hs := Finset.mem_filter.mp hi
        have hb := hbounds i hs.1
        rw [abs_of_neg (lt_of_not_ge hs.2)] at hb
        constructor <;> linarith)
      (fun i hi j hj hij => hseparation i (Finset.mem_filter.mp hi).1
        j (Finset.mem_filter.mp hj).1 hij)
    have hwidth : -((bin : ℝ) / scale) - (-(((bin : ℝ) + 1) / scale)) + 1 / scale =
        2 * (1 / scale) := by ring
    rw [hwidth] at hcount
    nlinarith [hcount]
  have hpartition : positive.card + negative.card = indices.card :=
    Finset.card_filter_add_card_filter_not (s := indices) (p := fun i => 0 ≤ value i)
  have hpartitionReal : (positive.card : ℝ) + (negative.card : ℝ) = indices.card := by
    exact_mod_cast hpartition
  linarith

/-- Paper: a:classical-rational-sum. Finite separated representatives
have the actual harmonic reciprocal-distance bound, including the cap at zero. -/
theorem separated_reciprocal_sum_le {ι : Type*} (indices : Finset ι)
    (value : ι → ℝ) (denominator : ℕ) (hdenominator : 1 ≤ denominator)
    (height : ℝ) (hheight : 0 ≤ height)
    (hvalues : ∀ i ∈ indices, |value i| ≤ 1 / 2)
    (hseparation : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      1 / (2 * (denominator : ℝ)) ≤ |value i - value j|) :
    (∑ i ∈ indices, truncatedReciprocal height |value i|) ≤
      4 * height + 8 * (denominator : ℝ) * (1 + Real.log (denominator : ℝ)) := by
  classical
  let scale : ℝ := 2 * (denominator : ℝ)
  let bucket : ι → ℕ := fun i => ⌊scale * |value i|⌋₊
  let fibers : ℕ → Finset ι := fun bin => indices.filter (fun i => bucket i = bin)
  let cost : ℕ → ℝ := fun bin => if bin = 0 then height else scale / (bin : ℝ)
  have hdenominatorReal : (0 : ℝ) < denominator := by
    exact_mod_cast (show 0 < denominator by omega)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hbucket (i : ι) (hi : i ∈ indices) : bucket i ≤ denominator := by
    have hfloor := Nat.floor_le (mul_nonneg hscale.le (abs_nonneg (value i)))
    change ((bucket i : ℕ) : ℝ) ≤ scale * |value i| at hfloor
    have hreal : ((bucket i : ℕ) : ℝ) ≤ denominator := by
      dsimp [scale] at hfloor
      nlinarith [hvalues i hi]
    exact_mod_cast hreal
  have hcard (bin : ℕ) : ((fibers bin).card : ℝ) ≤ 4 :=
    separated_absolute_bin_card_le_four (fibers bin) value scale hscale bin
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi j hj hij => hseparation i (Finset.mem_filter.mp hi).1
        j (Finset.mem_filter.mp hj).1 hij)
  have hcost (bin : ℕ) : 0 ≤ cost bin := by
    dsimp [cost]
    split_ifs
    · exact hheight
    · exact div_nonneg hscale.le (Nat.cast_nonneg _)
  have hpoint (bin : ℕ) (i : ι) (hi : i ∈ fibers bin) :
      truncatedReciprocal height |value i| ≤ cost bin := by
    by_cases hzero : bin = 0
    · simpa only [cost, if_pos hzero] using truncatedReciprocal_le_height height |value i|
    · have hbinPositive : (0 : ℝ) < bin := by exact_mod_cast Nat.pos_of_ne_zero hzero
      have hfloor : (bin : ℝ) ≤ scale * |value i| := by
        rw [← (Finset.mem_filter.mp hi).2]
        exact Nat.floor_le (mul_nonneg hscale.le (abs_nonneg _))
      have hdistance : 0 < |value i| := by nlinarith
      have hinverse : |value i|⁻¹ ≤ scale / (bin : ℝ) := by
        apply (le_div_iff₀ hbinPositive).mpr
        apply (inv_mul_le_iff₀ hdistance).mpr
        nlinarith
      exact (truncatedReciprocal_le_inv height hdistance).trans
        (by simpa only [cost, if_neg hzero] using hinverse)
  have hpartition : (∑ i ∈ indices, truncatedReciprocal height |value i|) =
      ∑ bin ∈ Finset.range (denominator + 1),
        ∑ i ∈ fibers bin, truncatedReciprocal height |value i| := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbucket i hi))
  rw [hpartition]
  calc
    _ ≤ ∑ bin ∈ Finset.range (denominator + 1), 4 * cost bin := by
      apply Finset.sum_le_sum
      intro bin _
      calc
        _ ≤ ∑ _i ∈ fibers bin, cost bin := Finset.sum_le_sum (fun i hi => hpoint bin i hi)
        _ = ((fibers bin).card : ℝ) * cost bin := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard bin) (hcost bin)
    _ = 4 * height + 8 * (denominator : ℝ) * (harmonic denominator : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [cost, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false,
        if_pos rfl, Nat.cast_add, Nat.cast_one]
      rw [← Finset.mul_sum]
      have hsum : (∑ bin ∈ Finset.range denominator, scale / ((bin : ℝ) + 1)) =
          scale * (harmonic denominator : ℝ) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
          Nat.cast_add, Nat.cast_one, div_eq_mul_inv, Finset.mul_sum]
      rw [hsum]
      dsimp [scale]
      ring
    _ ≤ _ := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log denominator) (by positivity))

/-- Paper: a:classical-rational-sum. Canonical nearest-integer lifts
turn circle separation into real separation, preserving every kernel value. -/
theorem circle_separated_kernel_sum_le {ι : Type*} (indices : Finset ι)
    (phase : ι → ℝ) (denominator : ℕ) (hdenominator : 1 ≤ denominator)
    (height : ℝ) (hheight : 0 ≤ height)
    (hseparation : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      1 / (2 * (denominator : ℝ)) ≤ circleNorm (phase i - phase j)) :
    (∑ i ∈ indices, linearMinorKernel height (phase i)) ≤
      4 * height + 8 * (denominator : ℝ) * (1 + Real.log (denominator : ℝ)) := by
  let representative : ι → ℝ := fun i => phase i - (round (phase i) : ℝ)
  have hnorm (i : ι) : |representative i| = circleNorm (phase i) :=
    (circleNorm_eq_abs_sub_round _).symm
  have hseparated : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      1 / (2 * (denominator : ℝ)) ≤ |representative i - representative j| := by
    intro i hi j hj hij
    have heq : circleNorm (representative i - representative j) = circleNorm (phase i - phase j) := by
      have hrewrite : representative i - representative j =
          (phase i - phase j) - ((round (phase i) - round (phase j) : ℤ) : ℝ) := by
        dsimp [representative]
        push_cast
        ring
      rw [hrewrite, circleNorm_sub_int]
    exact (hseparation i hi j hj hij).trans
      (heq ▸ circleNorm_le_abs (representative i - representative j))
  have h := separated_reciprocal_sum_le indices representative denominator hdenominator height hheight
    (fun i _ => abs_sub_round (phase i)) hseparated
  simpa only [hnorm, linearMinorKernel] using h

end
end GelfondSarnak.GRH
