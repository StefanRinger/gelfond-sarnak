import GelfondSarnak.Arithmetic.TypeI

/-! Passage from uniform Mangoldt interval estimates to prime estimates. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The interval can be inserted as an exact mask in the common positive range. -/
theorem SummationInterval.sum_eq_mask {X : ℝ} (interval : SummationInterval X)
    (hX : 1 ≤ X) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices, f n) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, if n ∈ interval.indices then f n else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter]
  exact ⟨fun hn => ⟨interval.mem_factor_range hX hn, hn⟩, fun hn => hn.2⟩

/-- The same exact interval mask in a prefix range including zero. -/
theorem SummationInterval.sum_eq_range_mask {X : ℝ} (interval : SummationInterval X)
    (hX : 1 ≤ X) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices, f n) =
      ∑ n ∈ Finset.range (⌊2 * X⌋₊ + 1), if n ∈ interval.indices then f n else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hn
    have := (Finset.mem_Icc.mp (interval.mem_factor_range hX hn)).2
    exact ⟨by omega, hn⟩
  · exact fun hn => hn.2

/-- The logarithmically weighted prime sum over the actual interval. -/
def primeIntervalLogSum {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X) : ℂ :=
  ∑ n ∈ interval.indices, if Nat.Prime n then (Real.log (n : ℝ) : ℂ) * f n else 0

/-- Paper: a:weight-transfer.
Prime-power removal holds uniformly over every original interval mask. -/
theorem primeIntervalLogSum_bound {X B : ℝ} (hX : 1 ≤ X) (f : ℕ → ℂ)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1) (interval : SummationInterval X)
    (mangoldt_bound : ‖weightedIntervalSum f interval .vonMangoldt‖ ≤ B) :
    ‖primeIntervalLogSum f interval‖ ≤ B + 2 * Real.sqrt (2 * X) * Real.log (2 * X) := by
  classical
  let N := ⌊2 * X⌋₊
  let masked : ℕ → ℂ := fun n => if n ∈ interval.indices then f n else 0
  have hNpos : 1 ≤ N := by apply Nat.le_floor; norm_num; linarith
  have hNle : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hmasked : ∀ n : ℕ, ‖masked n‖ ≤ 1 := by
    intro n
    dsimp [masked]
    split_ifs
    · exact bounded n
    · simp
  have hmangoldt : mangoldtSum masked N = weightedIntervalSum f interval .vonMangoldt := by
    unfold mangoldtSum weightedIntervalSum
    rw [interval.sum_eq_mask hX]
    apply Finset.sum_congr rfl
    intro n _
    simp [masked, Targets.ArithmeticWeight.value]
  have hprime : primeLogSum masked N = primeIntervalLogSum f interval := by
    unfold primeLogSum primeIntervalLogSum
    rw [Finset.sum_filter, interval.sum_eq_mask hX]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Nat.Prime n <;> by_cases hi : n ∈ interval.indices <;> simp [masked, hn, hi]
  have herror := higherPrimePowers_error masked N hNpos hmasked
  rw [hmangoldt, hprime] at herror
  have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * X) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNle
  calc
    _ = ‖weightedIntervalSum f interval .vonMangoldt -
        (weightedIntervalSum f interval .vonMangoldt - primeIntervalLogSum f interval)‖ := by congr 1; ring
    _ ≤ ‖weightedIntervalSum f interval .vonMangoldt‖ +
        ‖weightedIntervalSum f interval .vonMangoldt - primeIntervalLogSum f interval‖ := norm_sub_le _ _
    _ ≤ B + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := add_le_add mangoldt_bound herror
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul _ hlogN (Real.log_natCast_nonneg N) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNle) (by norm_num)

/-- An initial sum of the masked prime logarithmic sequence is an actual subinterval sum. -/
theorem primeIntervalLogSum_prefix {X : ℝ} (f : ℕ → ℂ)
    (interval : SummationInterval X) (k : ℕ) :
    (∑ n ∈ Finset.range k, if n ∈ interval.indices ∧ Nat.Prime n then
      (Real.log (n : ℝ) : ℂ) * f n else 0) =
      primeIntervalLogSum f (interval.below k) := by
  classical
  unfold primeIntervalLogSum SummationInterval.below
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  tauto

/-- Paper: a:weight-transfer.
Uniform Mangoldt interval bounds imply prime bounds by genuine finite partial
summation, with the prime-power error kept explicit. -/
theorem prime_bound_of_mangoldt {X B : ℝ} (hX : 3 ≤ X) (hB : 0 ≤ B)
    (f : ℕ → ℂ) (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (mangoldt_bound : ∀ interval : SummationInterval X,
      ‖weightedIntervalSum f interval .vonMangoldt‖ ≤ B)
    (interval : SummationInterval X) :
    ‖weightedIntervalSum f interval .prime‖ ≤
      2 * (B + 2 * Real.sqrt (2 * X) * Real.log (2 * X)) := by
  classical
  let g : ℕ → ℂ := fun n => if n ∈ interval.indices ∧ Nat.Prime n then
    (Real.log (n : ℝ) : ℂ) * f n else 0
  let w : ℕ → ℝ := fun n => 1 / Real.log (max X (n : ℝ))
  let B' := B + 2 * Real.sqrt (2 * X) * Real.log (2 * X)
  have hXone : 1 ≤ X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hB' : 0 ≤ B' := by
    have := Real.log_nonneg (by linarith : 1 ≤ 2 * X)
    dsimp [B']
    positivity
  have hprefix : PrefixSumBound g (⌊2 * X⌋₊ + 1) B' := by
    intro k _
    rw [show (∑ n ∈ Finset.range k, g n) = primeIntervalLogSum f (interval.below k) from
      primeIntervalLogSum_prefix f interval k]
    exact primeIntervalLogSum_bound hXone f bounded (interval.below k) (mangoldt_bound _)
  have hanti : Antitone w := by
    intro a b hab
    apply one_div_le_one_div_of_le
    · exact Real.log_pos (lt_of_lt_of_le (by linarith : 1 < X) (le_max_left _ _))
    · exact Real.log_le_log
        (lt_of_lt_of_le (by linarith : 0 < X) (le_max_left _ _))
        (max_le_max_left X (by exact_mod_cast hab))
  have hnonnegative : 0 ≤ w ((⌊2 * X⌋₊ + 1) - 1) := by
    dsimp [w]
    apply div_nonneg zero_le_one
    exact (Real.log_pos (lt_of_lt_of_le (by linarith : 1 < X) (le_max_left _ _))).le
  have hsum := weighted_sum_le_of_antitone w g (⌊2 * X⌋₊ + 1) B' hB' hprefix hanti hnonnegative
  have heq : (∑ n ∈ Finset.range (⌊2 * X⌋₊ + 1), w n • g n) =
      weightedIntervalSum f interval .prime := by
    unfold weightedIntervalSum
    rw [interval.sum_eq_range_mask hXone]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hi : n ∈ interval.indices
    · by_cases hp : Nat.Prime n
      · have hnX := interval.lower n hi
        have hnlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt
          (Real.log_pos (lt_of_lt_of_le (by linarith : 1 < X) hnX))
        have hcast : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnlog
        simp only [w, g, hi, hp, and_self, if_true, max_eq_right hnX,
          Complex.real_smul, Targets.ArithmeticWeight.value, Complex.ofReal_one,
          one_mul, Complex.ofReal_div]
        field_simp
      · simp [w, g, hi, hp, Targets.ArithmeticWeight.value]
    · simp [w, g, hi]
  rw [heq] at hsum
  have hhalf : (1 / 2 : ℝ) ≤ Real.log X := by
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hx := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ X)
    norm_num at ht
    linarith
  have hw : w 0 ≤ 2 := by
    dsimp [w]
    rw [Nat.cast_zero, max_eq_left (by linarith : 0 ≤ X)]
    apply (div_le_iff₀ hlogX).mpr
    linarith
  exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_left hw hB'])

end
end Arithmetic
end GelfondSarnak
