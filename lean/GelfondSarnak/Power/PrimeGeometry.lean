import GelfondSarnak.Geometry.RelationBounds

/-! # Logarithmic prime geometry for the nonintegral-power input

Logarithmic sums over the primes of the outer variable. The sums run over the actual primes; the
arithmetic relation estimates need no separation hypothesis for the primes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators

private theorem factorization_log_nonneg (n p : ℕ) :
    0 ≤ (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  by_cases hp : p.Prime
  · exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem factorization_prime_power_pos (n p : ℕ) :
    0 < p ^ n.factorization p := by
  by_cases hp : p.Prime
  · exact pow_pos hp.pos _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem sum_factorization_log_support (n : ℕ) :
    ∑ p ∈ n.factorization.support,
      (n.factorization p : ℝ) * Real.log (p : ℝ) = Real.log (n : ℝ) := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  have hproduct : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
  have hlogproduct (S : Finset ℕ) :
      Real.log ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℝ) =
        ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hp0 : (0 : ℝ) < (p ^ n.factorization p : ℕ) := by
        exact_mod_cast factorization_prime_power_pos n p
      have hS0 : (0 : ℝ) < (∏ ell ∈ S, ell ^ n.factorization ell : ℕ) := by
        exact_mod_cast Finset.prod_pos (fun ell _ => factorization_prime_power_pos n ell)
      rw [Finset.prod_insert hp, Nat.cast_mul, Real.log_mul hp0.ne' hS0.ne',
        Finset.sum_insert hp, ih]
      simp only [Nat.cast_pow, Real.log_pow]
  rw [← hlogproduct n.factorization.support, hproduct]

/-- Paper: b:mb-powerseparation. Summing all prime contributions gives the
logarithm, including the harmless zero and unit conventions. -/
theorem sum_factorization_log_eq (n : ℕ) (S : Finset ℕ)
    (hS : n.factorization.support ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) = Real.log (n : ℝ) := by
  classical
  calc
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ n.factorization.support,
          (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      symm
      apply Finset.sum_subset hS
      intro p _ hp
      simp only [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]
    _ = Real.log (n : ℝ) := sum_factorization_log_support n

/-- Paper: b:mb-powerseparation. An arbitrary finite collection of prime
contributions has total at most the logarithm of the integer. -/
theorem sum_factorization_log_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  classical
  calc
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ S ∪ n.factorization.support,
          (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p _ _
      exact factorization_log_nonneg n p
    _ = Real.log (n : ℝ) :=
      sum_factorization_log_eq n _ Finset.subset_union_right

/-- Paper: b:mb-powerseparation. The prime-proportion vector has mass one. -/
theorem sum_primeProportion_eq_one {q : ℕ} (hq : 2 ≤ q) (S : Finset ℕ)
    (hS : q.factorization.support ⊆ S) :
    ∑ p ∈ S, TestGeometry.primeProportion q p = 1 := by
  simp only [TestGeometry.primeProportion]
  rw [← Finset.sum_div, sum_factorization_log_eq q S hS]
  exact div_self (Real.log_pos (by exact_mod_cast hq)).ne'

/-- Paper: b:mb-powerseparation. The logarithmic prime-proportion
distance uses the union of the two actual finite prime supports. -/
def primeL1Separation (q r : ℕ) : ℝ :=
  ∑ p ∈ q.factorization.support ∪ r.factorization.support,
    |TestGeometry.primeProportion q p - TestGeometry.primeProportion r p|

/-- Paper: b:mb-powerseparation. Multiplicatively independent bases have
strictly positive logarithmic prime-proportion distance. -/
theorem primeL1Separation_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hindep : ¬ MultiplicativelyDependent q r) : 0 < primeL1Separation q r := by
  classical
  obtain ⟨p, _, hp⟩ := TestGeometry.exists_primeProportion_ne hq hr hindep
  have hpS : p ∈ q.factorization.support ∪ r.factorization.support := by
    by_contra h
    have hq0 : q.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (fun hpq => h (Finset.mem_union.mpr (Or.inl hpq)))
    have hr0 : r.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (fun hpr => h (Finset.mem_union.mpr (Or.inr hpr)))
    exact hp (by simp [TestGeometry.primeProportion, hq0, hr0])
  exact (abs_pos.mpr (sub_ne_zero.mpr hp)).trans_le
    (Finset.single_le_sum (fun ell _ => abs_nonneg
      (TestGeometry.primeProportion q ell - TestGeometry.primeProportion r ell)) hpS)

/-- Paper: b:mb-powerseparation. A small exact rational relation bounds
the entire logarithmic prime-exponent difference by twice its height. -/
theorem mixed_relation_prime_l1_bound {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    {k l : ℤ} (hl : l ≠ 0) {B : ℝ} (hB : 0 < B)
    (hk : |(k : ℝ)| ≤ B) (hlB : |(l : ℝ)| ≤ B)
    (hrel : k * (T : ℤ) + l * (P : ℤ) = 0) (S : Finset ℕ) :
    ∑ p ∈ S, |(P.factorization p : ℝ) * Real.log (p : ℝ) -
      (T.factorization p : ℝ) * Real.log (p : ℝ)| ≤ 2 * Real.log B := by
  obtain ⟨hk0, heq⟩ := TestGeometry.mixed_relation_abs_products hP hT hl hrel
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  have hlpos : 0 < l.natAbs := Int.natAbs_pos.mpr hl
  have hkB : (k.natAbs : ℝ) ≤ B := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hk
  have hlB' : (l.natAbs : ℝ) ≤ B := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hlB
  have hklog : Real.log (k.natAbs : ℝ) ≤ Real.log B :=
    Real.log_le_log (by exact_mod_cast hkpos) hkB
  have hllog : Real.log (l.natAbs : ℝ) ≤ Real.log B :=
    Real.log_le_log (by exact_mod_cast hlpos) hlB'
  have hpoint (p : ℕ) :
      |(P.factorization p : ℝ) * Real.log (p : ℝ) -
        (T.factorization p : ℝ) * Real.log (p : ℝ)| ≤
        (k.natAbs.factorization p : ℝ) * Real.log (p : ℝ) +
          (l.natAbs.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hfactor := congrArg (fun n : ℕ => (n.factorization p : ℝ)) heq
    simp only [Nat.factorization_mul hkpos.ne' hT.ne',
      Nat.factorization_mul hlpos.ne' hP.ne', Finsupp.add_apply, Nat.cast_add] at hfactor
    have hweighted := congrArg (fun x : ℝ => x * Real.log (p : ℝ)) hfactor
    have hkpart := factorization_log_nonneg k.natAbs p
    have hlpart := factorization_log_nonneg l.natAbs p
    rw [abs_le]
    constructor <;> nlinarith
  calc
    ∑ p ∈ S, |(P.factorization p : ℝ) * Real.log (p : ℝ) -
        (T.factorization p : ℝ) * Real.log (p : ℝ)| ≤
        ∑ p ∈ S, ((k.natAbs.factorization p : ℝ) * Real.log (p : ℝ) +
          (l.natAbs.factorization p : ℝ) * Real.log (p : ℝ)) :=
      Finset.sum_le_sum (fun p _ => hpoint p)
    _ = (∑ p ∈ S, (k.natAbs.factorization p : ℝ) * Real.log (p : ℝ)) +
        ∑ p ∈ S, (l.natAbs.factorization p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_add_distrib
    _ ≤ Real.log (k.natAbs : ℝ) + Real.log (l.natAbs : ℝ) :=
      add_le_add (sum_factorization_log_le _ _) (sum_factorization_log_le _ _)
    _ ≤ 2 * Real.log B := by linarith

/-- Paper: b:mb-powerseparation. An exact relation between two grid
powers forces their fixed prime-proportion gap below three logarithmic heights. -/
theorem mixed_relation_l1_obstruction {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (a b : ℕ) {k l : ℤ} (hl : l ≠ 0) {B : ℝ} (hB : 0 < B)
    (hk : |(k : ℝ)| ≤ B) (hlB : |(l : ℝ)| ≤ B)
    (hrel : k * ((r ^ b : ℕ) : ℤ) + l * ((q ^ a : ℕ) : ℤ) = 0) :
    Real.log ((r ^ b : ℕ) : ℝ) * primeL1Separation q r ≤ 3 * Real.log B := by
  classical
  let S := q.factorization.support ∪ r.factorization.support
  let x := Real.log ((q ^ a : ℕ) : ℝ)
  let y := Real.log ((r ^ b : ℕ) : ℝ)
  have hP : 0 < q ^ a := pow_pos (by omega) _
  have hT : 0 < r ^ b := pow_pos (by omega) _
  have hy : 0 ≤ y := Real.log_nonneg (by exact_mod_cast hT)
  have hsum : ∑ p ∈ S, TestGeometry.primeProportion q p = 1 :=
    sum_primeProportion_eq_one hq S Finset.subset_union_left
  have hheight : |x - y| ≤ Real.log B :=
    (TestGeometry.mixed_relation_log_bounds hP hT hl hB hk hlB hrel).1
  have hparts := mixed_relation_prime_l1_bound hP hT hl hB hk hlB hrel S
  simp_rw [← TestGeometry.log_power_mul_primeProportion hq a,
    ← TestGeometry.log_power_mul_primeProportion hr b] at hparts
  have hpoint (p : ℕ) :
      y * |TestGeometry.primeProportion q p - TestGeometry.primeProportion r p| ≤
        |x * TestGeometry.primeProportion q p - y * TestGeometry.primeProportion r p| +
          |x - y| * TestGeometry.primeProportion q p := by
    have hu := (TestGeometry.primeProportion_bounds hq p).1
    have hid : y * (TestGeometry.primeProportion q p -
        TestGeometry.primeProportion r p) =
        (x * TestGeometry.primeProportion q p - y * TestGeometry.primeProportion r p) -
          (x - y) * TestGeometry.primeProportion q p := by ring
    have htri := abs_sub_le
      (x * TestGeometry.primeProportion q p - y * TestGeometry.primeProportion r p)
      0 ((x - y) * TestGeometry.primeProportion q p)
    simp only [sub_zero, zero_sub, abs_neg] at htri
    rw [← hid, abs_mul, abs_of_nonneg hy, abs_mul, abs_of_nonneg hu] at htri
    exact htri
  have htriangle : y * primeL1Separation q r ≤
      (∑ p ∈ S, |x * TestGeometry.primeProportion q p -
        y * TestGeometry.primeProportion r p|) + |x - y| := by
    calc
      y * primeL1Separation q r =
          ∑ p ∈ S, y * |TestGeometry.primeProportion q p -
            TestGeometry.primeProportion r p| := by
        simp only [primeL1Separation, S, Finset.mul_sum]
      _ ≤ ∑ p ∈ S, (|x * TestGeometry.primeProportion q p -
          y * TestGeometry.primeProportion r p| +
          |x - y| * TestGeometry.primeProportion q p) :=
        Finset.sum_le_sum (fun p _ => hpoint p)
      _ = (∑ p ∈ S, |x * TestGeometry.primeProportion q p -
          y * TestGeometry.primeProportion r p|) + |x - y| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
  change y * primeL1Separation q r ≤ 3 * Real.log B
  change (∑ p ∈ S, |x * TestGeometry.primeProportion q p -
    y * TestGeometry.primeProportion r p|) ≤ 2 * Real.log B at hparts
  linarith

end GelfondSarnak.PowerTransfer
