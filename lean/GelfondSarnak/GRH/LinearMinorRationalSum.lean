import GelfondSarnak.GRH.LinearMinorPacking
import GelfondSarnak.Stability.GridCounting

/-!
# The actual rational approximation sum

Indices with the same quotient by half the reduced denominator have
separated circle images. The finite packing bound is summed over these
actual quotient fibers, with the endpoint block retained explicitly.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-rational-sum. Within one half-denominator
block, a genuine reduced rational approximation gives circle separation
at least half the reciprocal denominator. -/
theorem rational_same_block_circle_separated (approximation : ℚ)
    (hdenominator : 2 ≤ approximation.den) (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2)
    (first second : ℕ)
    (hblock : first / (approximation.den / 2) = second / (approximation.den / 2))
    (hne : first ≠ second) :
    1 / (2 * (approximation.den : ℝ)) ≤
      circleNorm (alpha * (first : ℝ) - alpha * (second : ℝ)) := by
  let width : ℕ := approximation.den / 2
  have hwidth : 0 < width := by dsimp [width]; omega
  have hfirst : first % width < width := Nat.mod_lt _ hwidth
  have hsecond : second % width < width := Nat.mod_lt _ hwidth
  have hwidthDen : width ≤ approximation.den := Nat.div_le_self _ _
  have hremainder : first % width ≠ second % width := by
    intro heq
    have hf := Nat.mod_add_div first width
    have hs := Nat.mod_add_div second width
    change first / width = second / width at hblock
    rw [hblock, heq] at hf
    exact hne (hf.symm.trans hs)
  have hgrid := Stability.rational_grid_circle_separated approximation
    (hfirst.trans_le hwidthDen) (hsecond.trans_le hwidthDen) hremainder
  have hdenominatorReal : (0 : ℝ) < approximation.den := by exact_mod_cast approximation.den_pos
  have hwidthReal : (width : ℝ) ≤ (approximation.den : ℝ) / 2 := by
    simpa only [Nat.cast_ofNat] using
      (Nat.cast_div_le : ((approximation.den / 2 : ℕ) : ℝ) ≤ (approximation.den : ℝ) / (2 : ℕ))
  have hfirstReal : ((first % width : ℕ) : ℝ) < width := by exact_mod_cast hfirst
  have hsecondReal : ((second % width : ℕ) : ℝ) < width := by exact_mod_cast hsecond
  have hdifference : |((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ)| ≤
      (approximation.den : ℝ) / 2 := by
    have hfzero : (0 : ℝ) ≤ ((first % width : ℕ) : ℝ) := Nat.cast_nonneg _
    have hszero : (0 : ℝ) ≤ ((second % width : ℕ) : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herror : |((approximation : ℝ) - alpha) *
      (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ))| ≤ 1 / (2 * (approximation.den : ℝ)) := by
    rw [abs_mul, abs_sub_comm]
    calc
      _ ≤ (1 / (approximation.den : ℝ) ^ 2) * ((approximation.den : ℝ) / 2) :=
        mul_le_mul happroximation hdifference (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hdenominatorReal.ne']
  have htriangle : circleNorm ((approximation : ℝ) *
      (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ))) ≤
      circleNorm (alpha * (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ))) +
        1 / (2 * (approximation.den : ℝ)) := by
    have hrewrite : (approximation : ℝ) * (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ)) =
        alpha * (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ)) +
          ((approximation : ℝ) - alpha) *
            (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ)) := by ring
    rw [hrewrite]
    exact (circleNorm_add_le _ _).trans
      (add_le_add le_rfl ((circleNorm_le_abs _).trans herror))
  have hhalf : 1 / (approximation.den : ℝ) = 2 * (1 / (2 * (approximation.den : ℝ))) := by ring
  have hremGap : 1 / (2 * (approximation.den : ℝ)) ≤
      circleNorm (alpha * (((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ))) := by
    rw [hhalf] at hgrid
    linarith
  have hfirstIdentity : ((first % width : ℕ) : ℝ) + (width : ℝ) * ((first / width : ℕ) : ℝ) = first := by
    exact_mod_cast Nat.mod_add_div first width
  have hsecondIdentity : ((second % width : ℕ) : ℝ) + (width : ℝ) * ((second / width : ℕ) : ℝ) = second := by
    exact_mod_cast Nat.mod_add_div second width
  have hquotient : ((first / width : ℕ) : ℝ) = ((second / width : ℕ) : ℝ) := by exact_mod_cast hblock
  rw [hquotient] at hfirstIdentity
  have hremainders : (first : ℝ) - second = ((first % width : ℕ) : ℝ) - ((second % width : ℕ) : ℝ) := by
    linarith
  rw [← hremainders] at hremGap
  simpa only [mul_sub] using hremGap

/-- Paper: a:classical-rational-sum. The exact finite quotient-block
bound retains the last incomplete block and applies to any subset of the range. -/
theorem rational_linear_kernel_sum_le (approximation : ℚ)
    (hdenominator : 2 ≤ approximation.den) (alpha : ℝ)
    (happroximation : |alpha - (approximation : ℝ)| ≤ 1 / (approximation.den : ℝ) ^ 2)
    (height : ℝ) (hheight : 0 ≤ height) (indices : Finset ℕ) (upper : ℕ)
    (hindices : ∀ n ∈ indices, n ≤ upper) :
    (∑ n ∈ indices, linearMinorKernel height (alpha * (n : ℝ))) ≤
      ((upper / (approximation.den / 2) + 1 : ℕ) : ℝ) *
        (4 * height + 8 * (approximation.den : ℝ) *
          (1 + Real.log (approximation.den : ℝ))) := by
  classical
  let width : ℕ := approximation.den / 2
  let fibers : ℕ → Finset ℕ := fun block => indices.filter (fun n => n / width = block)
  have hwidth : 0 < width := by dsimp [width]; omega
  have hpartition : (∑ n ∈ indices, linearMinorKernel height (alpha * (n : ℝ))) =
      ∑ block ∈ Finset.range (upper / width + 1),
        ∑ n ∈ fibers block, linearMinorKernel height (alpha * (n : ℝ)) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hindices n hn)))
  rw [hpartition]
  calc
    _ ≤ ∑ _block ∈ Finset.range (upper / width + 1),
        (4 * height + 8 * (approximation.den : ℝ) *
          (1 + Real.log (approximation.den : ℝ))) := by
      apply Finset.sum_le_sum
      intro block _
      apply circle_separated_kernel_sum_le (fibers block) (fun n => alpha * (n : ℝ))
        approximation.den (by omega) height hheight
      intro first hfirst second hsecond hne
      exact rational_same_block_circle_separated approximation hdenominator alpha happroximation
        first second ((Finset.mem_filter.mp hfirst).2.trans (Finset.mem_filter.mp hsecond).2.symm) hne
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl

/-- Paper: a:classical-rational-sum. Half-denominator quotient blocks
cost at most three times the usual real block count. -/
theorem half_denominator_block_count_le (denominator upper : ℕ) (hdenominator : 2 ≤ denominator) :
    ((upper / (denominator / 2) + 1 : ℕ) : ℝ) ≤
      3 * ((upper : ℝ) / (denominator : ℝ) + 1) := by
  have hhalf : 0 < denominator / 2 := by omega
  have hdenominatorReal : (0 : ℝ) < denominator := by exact_mod_cast (show 0 < denominator by omega)
  have hhalfReal : (0 : ℝ) < (denominator / 2 : ℕ) := by exact_mod_cast hhalf
  have hlength : (denominator : ℝ) ≤ 3 * ((denominator / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show denominator ≤ 3 * (denominator / 2) by omega)
  have hdivision : (upper : ℝ) / ((denominator / 2 : ℕ) : ℝ) ≤
      3 * (upper : ℝ) / (denominator : ℝ) := by
    apply (div_le_div_iff₀ hhalfReal hdenominatorReal).mpr
    have h := mul_le_mul_of_nonneg_left hlength (Nat.cast_nonneg upper)
    nlinarith
  have hcast : ((upper / (denominator / 2) : ℕ) : ℝ) ≤
      (upper : ℝ) / ((denominator / 2 : ℕ) : ℝ) := Nat.cast_div_le
  simp only [Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv] at hdivision hcast ⊢
  nlinarith

end
end GelfondSarnak.GRH
