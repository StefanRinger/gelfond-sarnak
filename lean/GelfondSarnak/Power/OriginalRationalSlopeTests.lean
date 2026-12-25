import GelfondSarnak.Power.SimultaneousSlopeChoice
import GelfondSarnak.Power.Separation

/-! # Original rational slope tests on the actual common modulus

Divisibility by the original common modulus makes each marginal or mixed
test an actual integer torus character. Distinct groups use their real
separate coordinates. Within one group the original rational
noncancellation is exactly the needed nonzero condition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The actual integer coefficients after multiplying both original
rational slope denominators into the same common modulus. -/
def originalRationalSlopeVector {Group : Type*}
    (modulus firstDenominator secondDenominator : ℕ) (first second : Group)
    (k l : ℤ) : Group → ℤ := by
  classical
  exact fun group =>
    (if group = first then k * ((modulus / firstDenominator : ℕ) : ℤ) else 0) +
      (if group = second then l * ((modulus / secondDenominator : ℕ) : ℤ) else 0)

/-- Paper: b:sp-marg, b:sp-mix. The actual common-modulus
integer vector gives exactly the original marginal or mixed real phase. -/
theorem originalRationalSlopeVector_phase {Group : Type*} [Fintype Group]
    {modulus firstDenominator secondDenominator : ℕ}
    (hmodulus : 0 < modulus) (hfirst : 0 < firstDenominator)
    (hsecond : 0 < secondDenominator)
    (hfirstDvd : firstDenominator ∣ modulus) (hsecondDvd : secondDenominator ∣ modulus)
    (first second : Group) (k l : ℤ) (slope : Group → ℝ) :
    (∑ group, (originalRationalSlopeVector modulus firstDenominator secondDenominator
      first second k l group : ℝ) * (slope group / (modulus : ℝ))) =
      (k : ℝ) * slope first / (firstDenominator : ℝ) +
        (l : ℝ) * slope second / (secondDenominator : ℝ) := by
  have hm : (modulus : ℝ) ≠ 0 := by exact_mod_cast hmodulus.ne'
  have hf : (firstDenominator : ℝ) ≠ 0 := by exact_mod_cast hfirst.ne'
  have hs : (secondDenominator : ℝ) ≠ 0 := by exact_mod_cast hsecond.ne'
  simp only [originalRationalSlopeVector, Int.cast_add, add_mul,
    apply_ite (Int.cast (R := ℝ)), Int.cast_mul, Int.cast_natCast, Int.cast_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_add_distrib,
    Finset.sum_eq_single first (fun _ _ hb => if_neg hb) (fun h => False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single second (fun _ _ hb => if_neg hb) (fun h => False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte]
  rw [Nat.cast_div hfirstDvd hf, Nat.cast_div hsecondDvd hs]
  field_simp [hm, hf, hs]

/-- Paper: b:sp-marg, b:sp-mix. The actual coefficient vector
is nonzero whenever the tested frequency is nonzero and the original
same-group rational numerator does not cancel. Distinct groups require
no additional condition on the second frequency. -/
theorem originalRationalSlopeVector_ne_zero {Group : Type*}
    {modulus firstDenominator secondDenominator : ℕ}
    (hmodulus : 0 < modulus) (hfirst : 0 < firstDenominator)
    (hsecond : 0 < secondDenominator)
    (hfirstDvd : firstDenominator ∣ modulus) (hsecondDvd : secondDenominator ∣ modulus)
    (first second : Group) {k l : ℤ} (hk : k ≠ 0)
    (hsame : first = second →
      (k : ℝ) / (firstDenominator : ℝ) + (l : ℝ) / (secondDenominator : ℝ) ≠ 0) :
    originalRationalSlopeVector modulus firstDenominator secondDenominator first second k l ≠ 0 := by
  have hm : (modulus : ℝ) ≠ 0 := by exact_mod_cast hmodulus.ne'
  have hf : (firstDenominator : ℝ) ≠ 0 := by exact_mod_cast hfirst.ne'
  have hs : (secondDenominator : ℝ) ≠ 0 := by exact_mod_cast hsecond.ne'
  have hkReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  intro hzero
  have hz := congrArg (fun z : ℤ => (z : ℝ)) (congrFun hzero first)
  by_cases hsameGroup : first = second
  · have hvalue : (modulus : ℝ) *
        ((k : ℝ) / (firstDenominator : ℝ) + (l : ℝ) / (secondDenominator : ℝ)) = 0 := by
      simp only [originalRationalSlopeVector, hsameGroup, ↓reduceIte, Pi.zero_apply,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at hz
      rw [Nat.cast_div hfirstDvd hf, Nat.cast_div hsecondDvd hs] at hz
      rw [← hz]
      ring
    exact (mul_ne_zero hm (hsame hsameGroup)) hvalue
  · have hvalue : (k : ℝ) * ((modulus : ℝ) / (firstDenominator : ℝ)) = 0 := by
      simp only [originalRationalSlopeVector, hsameGroup, ↓reduceIte, add_zero, Pi.zero_apply,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at hz
      rw [Nat.cast_div hfirstDvd hf] at hz
      exact hz
    exact (mul_ne_zero hkReal (div_ne_zero hm hf)) hvalue

/-- Paper: b:sp-marg, b:sp-mix. One actual real slope vector
satisfies all original marginal and mixed rational tests simultaneously.
The denominators divide the same original modulus, and each same-group
condition is the literal rational noncancellation from the grid geometry. -/
theorem exists_original_rational_slopes {Group Test : Type*}
    [Fintype Group] [Fintype Test] (modulus : ℕ) (hmodulus : 0 < modulus)
    (firstDenominator secondDenominator : Test → ℕ)
    (hfirst : ∀ test, 0 < firstDenominator test)
    (hsecond : ∀ test, 0 < secondDenominator test)
    (hfirstDvd : ∀ test, firstDenominator test ∣ modulus)
    (hsecondDvd : ∀ test, secondDenominator test ∣ modulus)
    (first second : Test → Group) (k l : Test → ℤ) (hk : ∀ test, k test ≠ 0)
    (hsame : ∀ test, first test = second test →
      (k test : ℝ) / (firstDenominator test : ℝ) +
        (l test : ℝ) / (secondDenominator test : ℝ) ≠ 0)
    (radius : Test → ℝ) (hradius : ∀ test, 0 ≤ radius test)
    (hbudget : (∑ test, 2 * radius test) < 1) :
    ∃ slope : Group → ℝ,
      (∀ group, slope group ∈ Ico 0 (modulus : ℝ)) ∧
      ∀ test, radius test < circleNorm
        ((k test : ℝ) * slope (first test) / (firstDenominator test : ℝ) +
          (l test : ℝ) * slope (second test) / (secondDenominator test : ℝ)) := by
  let coefficient := fun test => originalRationalSlopeVector modulus
    (firstDenominator test) (secondDenominator test) (first test) (second test) (k test) (l test)
  have hcoefficient (test : Test) : coefficient test ≠ 0 :=
    originalRationalSlopeVector_ne_zero hmodulus (hfirst test) (hsecond test)
      (hfirstDvd test) (hsecondDvd test) (first test) (second test) (hk test) (hsame test)
  obtain ⟨slope, hbox, htests⟩ := exists_real_slopes_avoiding_integer_tests
    (modulus : ℝ) (by exact_mod_cast hmodulus) coefficient hcoefficient radius hradius hbudget
  refine ⟨slope, hbox, ?_⟩
  intro test
  have heq := originalRationalSlopeVector_phase hmodulus (hfirst test) (hsecond test)
    (hfirstDvd test) (hsecondDvd test) (first test) (second test) (k test) (l test) slope
  simpa only [coefficient, heq] using htests test

end GelfondSarnak.PowerTransfer
