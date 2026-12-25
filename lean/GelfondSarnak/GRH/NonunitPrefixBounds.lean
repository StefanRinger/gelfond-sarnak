import GelfondSarnak.GRH.DivisorProgressions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

/-!
# All residue classes from unit-class prefix estimates

The Mobius reduction pays at most one modulus factor. Liouville uses
the smaller reduced modulus and pays no additional factor. These are
finite arithmetic implications, independent of GRH and of analysis.
-/

set_option autoImplicit false

open scoped BigOperators Classical ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

noncomputable section

/-- The actual finite prefix in one residue class. -/
def residuePrefixSum (coefficients : ℕ → ℂ) (N modulus : ℕ) (residue : ZMod modulus) : ℂ :=
  ∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n

/-- Paper: a:grh-progression. Factoring the fixed gcd is an exact
bijection on a progression prefix. -/
theorem residuePrefixSum_divisor (coefficients : ℕ → ℂ)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) {N : ℕ} (hN : 0 < N) :
    residuePrefixSum coefficients N modulus residue =
      ∑ m ∈ (Finset.range ((N - 1) / Nat.gcd residue.val modulus + 1)).filter
        (fun m => ((Nat.gcd residue.val modulus * m : ℕ) : ZMod modulus) = residue),
          coefficients (Nat.gcd residue.val modulus * m) := by
  have hdivides (n : ℕ) (_hn : n < N) (hn : (n : ZMod modulus) = residue) :
      Nat.gcd residue.val modulus ∣ n := by
    rw [← gcd_eq_residue_gcd residue hn]
    exact Nat.gcd_dvd_left n modulus
  have heq := sum_prefix_divisor coefficients (fun n : ℕ => (n : ZMod modulus) = residue)
    (Nat.gcd_pos_of_pos_right residue.val (Nat.pos_of_ne_zero (NeZero.ne modulus))) hN hdivides
  unfold residuePrefixSum
  convert heq using 1 <;>
    apply Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) <;>
      intro n hn <;> rfl

/-- Paper: a:grh-progression. Exact Liouville prefix reduction to one
unit class for the reduced modulus. -/
theorem liouville_residuePrefixSum_divisor
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) {N : ℕ} (hN : 0 < N) :
    residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) N modulus residue =
      (ArithmeticFunction.liouville (Nat.gcd residue.val modulus) : ℂ) *
        residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ))
          ((N - 1) / Nat.gcd residue.val modulus + 1)
          (modulus / Nat.gcd residue.val modulus)
          (((residue.val / Nat.gcd residue.val modulus : ℕ) :
            ZMod (modulus / Nat.gcd residue.val modulus))) := by
  let divisor := Nat.gcd residue.val modulus
  have hdivisor : 0 < divisor :=
    Nat.gcd_pos_of_pos_right residue.val (Nat.pos_of_ne_zero (NeZero.ne modulus))
  have hgate (m : ℕ) : ((divisor * m : ℕ) : ZMod modulus) = residue ↔
      (m : ZMod (modulus / divisor)) =
        ((residue.val / divisor : ℕ) : ZMod (modulus / divisor)) := by
    simpa only [ZMod.natCast_zmod_val] using
      (multiplied_residue_iff (m := m) hdivisor.ne'
        (Nat.gcd_dvd_right residue.val modulus) (Nat.gcd_dvd_left residue.val modulus))
  rw [residuePrefixSum_divisor _ residue hN, residuePrefixSum, Finset.mul_sum]
  apply Finset.sum_congr
  · ext m
    simp only [Finset.mem_filter]
    exact and_congr Iff.rfl (by simpa only [divisor] using hgate m)
  · intro m _
    rw [ArithmeticFunction.liouville_apply_mul]
    push_cast
    rfl

/-- Paper: a:grh-progression. Uniform Liouville unit-class estimates
for all smaller moduli imply the estimate on every original class. -/
theorem liouville_all_residue_prefix_le
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (N : ℕ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (estimate : ∀ reduced : ℕ, 1 ≤ reduced → reduced ≤ modulus →
      ∀ unitResidue : ZMod reduced, IsUnit unitResidue →
        ∀ M : ℕ, M ≤ N →
          ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ))
            M reduced unitResidue‖ ≤ bound) :
    ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ))
      N modulus residue‖ ≤ bound := by
  by_cases hNzero : N = 0
  · subst N
    simpa [residuePrefixSum] using hbound
  have hN : 0 < N := Nat.pos_of_ne_zero hNzero
  let divisor := Nat.gcd residue.val modulus
  have hmodulus : 0 < modulus := Nat.pos_of_ne_zero (NeZero.ne modulus)
  have hdivisor : 0 < divisor := Nat.gcd_pos_of_pos_right residue.val hmodulus
  have hreduced : 1 ≤ modulus / divisor :=
    Nat.div_pos (Nat.le_of_dvd hmodulus (Nat.gcd_dvd_right residue.val modulus)) hdivisor
  have hnorm : ‖(ArithmeticFunction.liouville divisor : ℂ)‖ ≤ 1 := by
    rw [ArithmeticFunction.liouville_apply hdivisor.ne']
    norm_cast
    simp
  rw [liouville_residuePrefixSum_divisor residue hN, norm_mul]
  exact (mul_le_mul hnorm
    (estimate (modulus / divisor) hreduced (Nat.div_le_self _ _) _
      (reduced_residue_isUnit hmodulus residue.val) _ (divisor_prefix_cutoff_le hN))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul bound)

/-- The unit residue classes left by the Mobius gcd reduction. -/
def moebiusResidueFiber {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) : Finset (ZMod modulus) :=
  Finset.univ.filter (fun unitResidue => IsUnit unitResidue ∧
    (Nat.gcd residue.val modulus : ZMod modulus) * unitResidue = residue)

/-- Paper: a:grh-progression. The remaining Mobius unit classes are
at most the original modulus in number. -/
theorem moebiusResidueFiber_card_le {modulus : ℕ} [NeZero modulus]
    (residue : ZMod modulus) : (moebiusResidueFiber residue).card ≤ modulus := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card])

/-- Paper: a:grh-progression. The Mobius nonunit prefix is exactly a
bounded scalar times a sum over actual unit-class prefixes. -/
theorem moebius_residuePrefixSum_divisor
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) {N : ℕ} (hN : 0 < N) :
    residuePrefixSum (fun n : ℕ => (μ n : ℂ)) N modulus residue =
      (μ (Nat.gcd residue.val modulus) : ℂ) *
        ∑ unitResidue ∈ moebiusResidueFiber residue,
          residuePrefixSum (fun n : ℕ => (μ n : ℂ))
            ((N - 1) / Nat.gcd residue.val modulus + 1) modulus unitResidue := by
  let divisor := Nat.gcd residue.val modulus
  let cutoff := (N - 1) / divisor + 1
  have hdivisor : 0 < divisor :=
    Nat.gcd_pos_of_pos_right residue.val (Nat.pos_of_ne_zero (NeZero.ne modulus))
  rw [residuePrefixSum_divisor _ residue hN]
  have hpoint (m : ℕ) :
      (if ((divisor * m : ℕ) : ZMod modulus) = residue then (μ (divisor * m) : ℂ) else 0) =
        (if IsUnit (m : ZMod modulus) ∧ (divisor : ZMod modulus) * (m : ZMod modulus) = residue
          then (μ divisor : ℂ) * (μ m : ℂ) else 0) := by
    by_cases hclass : ((divisor * m : ℕ) : ZMod modulus) = residue
    · have hclass' : (divisor : ZMod modulus) * (m : ZMod modulus) = residue := by
        simpa only [Nat.cast_mul] using hclass
      have hgcd : Nat.gcd (divisor * m) modulus = divisor := gcd_eq_residue_gcd residue hclass
      have hfactor := moebius_gcd_factor modulus (divisor * m) (NeZero.ne modulus)
      rw [hgcd, Nat.mul_div_cancel_left m hdivisor] at hfactor
      by_cases hcoprime : Nat.Coprime m modulus
      · simp only [if_pos hcoprime, mul_one] at hfactor
        have hunit := (ZMod.isUnit_iff_coprime m modulus).mpr hcoprime
        rw [if_pos hclass, if_pos ⟨hunit, hclass'⟩]
        exact_mod_cast hfactor
      · simp only [if_neg hcoprime, mul_zero] at hfactor
        have hnotunit : ¬ IsUnit (m : ZMod modulus) := by
          intro hunit
          exact hcoprime ((ZMod.isUnit_iff_coprime m modulus).mp hunit)
        rw [if_pos hclass, if_neg (fun h => hnotunit h.1)]
        exact_mod_cast hfactor
    · have hclass' : ¬ (divisor : ZMod modulus) * (m : ZMod modulus) = residue := by
        simpa only [Nat.cast_mul] using hclass
      simp only [if_neg hclass, hclass', and_false, ↓reduceIte]
  have heq : (∑ m ∈ (Finset.range cutoff).filter
      (fun m => ((divisor * m : ℕ) : ZMod modulus) = residue), (μ (divisor * m) : ℂ)) =
      (μ divisor : ℂ) * ∑ m ∈ (Finset.range cutoff).filter
        (fun m : ℕ => IsUnit (m : ZMod modulus) ∧
          (divisor : ZMod modulus) * (m : ZMod modulus) = residue), (μ m : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun m _ => hpoint m)
  rw [heq]
  congr 1
  symm
  simpa only [residuePrefixSum, moebiusResidueFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    using (Finset.sum_fiberwise_eq_sum_filter (Finset.range cutoff) (moebiusResidueFiber residue)
      (fun m : ℕ => (m : ZMod modulus)) (fun m : ℕ => (μ m : ℂ)))

/-- Paper: a:grh-progression. The Mobius reduction incurs at most
one modulus factor and works uniformly over all shorter prefixes. -/
theorem moebius_all_residue_prefix_le
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (N : ℕ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (estimate : ∀ unitResidue : ZMod modulus, IsUnit unitResidue →
      ∀ M : ℕ, M ≤ N →
        ‖residuePrefixSum (fun n : ℕ => (μ n : ℂ)) M modulus unitResidue‖ ≤ bound) :
    ‖residuePrefixSum (fun n : ℕ => (μ n : ℂ)) N modulus residue‖ ≤
      (modulus : ℝ) * bound := by
  by_cases hNzero : N = 0
  · subst N
    simp only [residuePrefixSum, Finset.range_zero, Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  have hN : 0 < N := Nat.pos_of_ne_zero hNzero
  have hnorm : ‖(μ (Nat.gcd residue.val modulus) : ℂ)‖ ≤ 1 := by
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  rw [moebius_residuePrefixSum_divisor residue hN, norm_mul]
  apply (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans
  rw [one_mul]
  calc
    _ ≤ ∑ unitResidue ∈ moebiusResidueFiber residue,
        ‖residuePrefixSum (fun n : ℕ => (μ n : ℂ))
          ((N - 1) / Nat.gcd residue.val modulus + 1) modulus unitResidue‖ := norm_sum_le _ _
    _ ≤ ∑ _unitResidue ∈ moebiusResidueFiber residue, bound := by
      apply Finset.sum_le_sum
      intro unitResidue hunit
      exact estimate unitResidue (Finset.mem_filter.mp hunit).2.1 _ (divisor_prefix_cutoff_le hN)
    _ ≤ (modulus : ℝ) * bound := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hbound
      exact_mod_cast moebiusResidueFiber_card_le residue

end

end GelfondSarnak.GRH
