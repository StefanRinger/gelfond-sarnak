module

public import GelfondSarnak.Geometry.PrimeProportions

@[expose] public section

/-! # The finite positive separation constant of the base family -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-parameters. The maximum difference of two prime-proportion vectors. -/
def primeSeparation (q r : ℕ) : ℝ := ⨆ p : ℕ, |primeProportion q p - primeProportion r p|

/-- Paper: b:mb-parameters. -/
theorem primeProportion_difference_le_one {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (p : ℕ) :
    |primeProportion q p - primeProportion r p| ≤ 1 := by
  obtain ⟨hq0, hq1⟩ := primeProportion_bounds hq p
  obtain ⟨hr0, hr1⟩ := primeProportion_bounds hr p
  rw [abs_le]
  constructor <;> linarith

/-- Paper: b:mb-parameters. -/
theorem primeProportion_difference_bdd {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    BddAbove (Set.range (fun p : ℕ => |primeProportion q p - primeProportion r p|)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact primeProportion_difference_le_one hq hr p

/-- Paper: b:mb-parameters. -/
theorem primeSeparation_bounds {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    0 ≤ primeSeparation q r ∧ primeSeparation q r ≤ 1 := by
  exact ⟨(abs_nonneg _).trans (le_ciSup (primeProportion_difference_bdd hq hr) 0),
    ciSup_le (primeProportion_difference_le_one hq hr)⟩

/-- Paper: b:mb-parameters, b:mb-nonzero. For independent bases the maximum is positive and is
attained at a prime. -/
theorem primeSeparation_attained {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hindep : ¬ MultiplicativelyDependent q r) :
    ∃ p : ℕ, p.Prime ∧ 0 < primeSeparation q r ∧
      primeSeparation q r = |primeProportion q p - primeProportion r p| := by
  classical
  obtain ⟨j, hjprime, hj⟩ := exists_primeProportion_ne hq hr hindep
  let S := q.factorization.support ∪ r.factorization.support
  have hzero (p : ℕ) (hp : p ∉ S) : primeProportion q p = 0 ∧ primeProportion r p = 0 := by
    have hq0 : q.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (fun h => hp (Finset.mem_union.mpr (Or.inl h)))
    have hr0 : r.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (fun h => hp (Finset.mem_union.mpr (Or.inr h)))
    simp [primeProportion, hq0, hr0]
  have hjS : j ∈ S := by
    by_contra h
    obtain ⟨hq0, hr0⟩ := hzero j h
    exact hj (hq0.trans hr0.symm)
  obtain ⟨p, hpS, hmax⟩ := S.exists_max_image
    (fun p => |primeProportion q p - primeProportion r p|) ⟨j, hjS⟩
  have hpos : 0 < |primeProportion q p - primeProportion r p| :=
    (abs_pos.mpr (sub_ne_zero.mpr hj)).trans_le (hmax j hjS)
  have hall (ell : ℕ) : |primeProportion q ell - primeProportion r ell| ≤
      |primeProportion q p - primeProportion r p| := by
    by_cases hell : ell ∈ S
    · exact hmax ell hell
    · obtain ⟨hq0, hr0⟩ := hzero ell hell
      simpa only [hq0, hr0, sub_self, abs_zero] using hpos.le
  have heq : primeSeparation q r = |primeProportion q p - primeProportion r p| :=
    le_antisymm (ciSup_le hall) (le_ciSup (primeProportion_difference_bdd hq hr) p)
  have hp : p.Prime := by
    by_contra hp
    simp [primeProportion, Nat.factorization_eq_zero_of_not_prime _ hp] at hpos
  exact ⟨p, hp, heq ▸ hpos, heq⟩

/-- Paper: b:mb-parameters. This is exactly the minimum defining `Lambda_0`, with the selected entry
equal to one. -/
def baseSeparation {ι : Type*} [Fintype ι] (q : ι → ℕ) (star : ι) : ℝ := by
  classical
  exact ⨅ i : ι, if i = star then (1 : ℝ) else primeSeparation (q i) (q star)

/-- Paper: b:mb-parameters. The finite family separation is positive. -/
theorem baseSeparation_pos {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star)) :
    0 < baseSeparation q star := by
  classical
  letI : Nonempty ι := ⟨star⟩
  let f : ι → ℝ := fun i => if i = star then 1 else primeSeparation (q i) (q star)
  have hf (i : ι) : 0 < f i := by
    by_cases hi : i = star
    · simp [f, hi]
    · obtain ⟨p, hp, hpos, heq⟩ := primeSeparation_attained (hq i) (hq star) (hindep i hi)
      simpa only [f, if_neg hi] using hpos
  obtain ⟨i, hi, hmin⟩ := Finset.univ.exists_min_image f ⟨star, Finset.mem_univ _⟩
  have hbelow : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  have heq : baseSeparation q star = f i := by
    change (⨅ j, f j) = f i
    exact le_antisymm (ciInf_le hbelow i) (le_ciInf (fun j => hmin j (Finset.mem_univ _)))
  rw [heq]
  exact hf i

/-- Paper: b:mb-parameters. The selected entry enforces the bound by one. -/
theorem baseSeparation_le_one {ι : Type*} [Fintype ι] (q : ι → ℕ) (star : ι) :
    baseSeparation q star ≤ 1 := by
  classical
  unfold baseSeparation
  have h := ciInf_le ((Set.finite_range (fun i =>
    if i = star then (1 : ℝ) else primeSeparation (q i) (q star))).bddBelow) star
  simpa using h

/-- Paper: b:mb-nonzero. Every foreign base has a prime witnessing the same fixed separation
constant. -/
theorem exists_prime_baseSeparation {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i) (star i : ι) (hi : i ≠ star)
    (hindep : ¬ MultiplicativelyDependent (q i) (q star)) :
    ∃ p : ℕ, p.Prime ∧ baseSeparation q star ≤ |primeProportion (q i) p - primeProportion (q star) p| := by
  classical
  obtain ⟨p, hp, hpos, heq⟩ := primeSeparation_attained (hq i) (hq star) hindep
  refine ⟨p, hp, ?_⟩
  have h := ciInf_le ((Set.finite_range (fun j =>
    if j = star then (1 : ℝ) else primeSeparation (q j) (q star))).bddBelow) i
  simpa only [baseSeparation, if_neg hi, heq] using h

end GelfondSarnak.TestGeometry
