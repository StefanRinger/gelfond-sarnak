import GelfondSarnak.LocalLaws.OstCut
import GelfondSarnak.Arithmetic.PrimeBounds
import GelfondSarnak.PisotNumeration.CCharCaseB

/-!
# The two samples (Paragraph `cllt:o-limit`)

Paper, Appendix `pisot-laws.tex`, Paragraph `cllt:o-limit`: "`n` uniform on `[X]`, or on the
primes `p ≤ X`" (normalized by `⌊X⌋` resp. `π(X)`, see the appendix preamble).

* `ostFullCut`: the cut `[1, X]` with the trivial progression (a copy of
  `LocalLaws.mixedFullCut`);
* `ostWeight`: the weight `1` or `1_prime`;
* `ost_sample_sum`: weighted sums over the full cut are sums over the sample;
* `ost_card_lower`: `X/|sample| ≤ 9 log X` for `X ≥ 3`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- The full cut `[1, X]` with the trivial progression. -/
def ostFullCut (X : ℝ) : ProgressionCut where
  lower := 1
  upper := X
  residue := 0
  modulus := 1
  modulus_pos := le_rfl

theorem ostFullCut_indices {X : ℝ} (hX : 0 ≤ X) :
    (ostFullCut X).indices ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by
  classical
  unfold ProgressionCut.indices
  apply Finset.filter_true_of_mem
  intro n hn
  rw [Finset.mem_Icc] at hn
  refine ⟨by simp only [ostFullCut]; exact_mod_cast hn.1, ?_, ?_⟩
  · simp only [ostFullCut]
    exact (Nat.le_floor_iff hX).mp hn.2
  · simp only [ostFullCut, Nat.cast_one]
    exact Int.modEq_one

/-- The weight of the sample: `1` on `[X]`, `1_prime` on the primes. -/
def ostWeight (prime : Bool) : ArithmeticWeight := if prime then .prime else .unit

theorem ost_sample_sum (prime : Bool) {X : ℝ} (hX : 0 ≤ X) (f : ℕ → ℂ) :
    ∑ n ∈ (ostFullCut X).indices ⌊X⌋₊, ((ostWeight prime).value n : ℂ) * f n =
      ∑ n ∈ ostSample prime X, f n := by
  rw [ostFullCut_indices hX]
  cases prime with
  | false =>
    simp only [ostWeight, ostSample, Bool.false_eq_true, ite_false, ArithmeticWeight.value]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    simp [this]
  | true =>
    simp only [ostWeight, ostSample, ite_true, ArithmeticWeight.value]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp

theorem ostSample_card_false (X : ℝ) : (ostSample false X).card = ⌊X⌋₊ := by
  simp [ostSample]

theorem ostSample_card_true (X : ℝ) : (ostSample true X).card = primeCount ⌊X⌋₊ := by
  simp [ostSample, primeCount]

theorem ost_floor_ge {X : ℝ} (hX : 2 ≤ X) : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one X
  linarith

theorem ostSample_card_pos (prime : Bool) {X : ℝ} (hX : 2 ≤ X) : 0 < (ostSample prime X).card := by
  have h2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  apply Finset.card_pos.mpr
  cases prime with
  | false => exact ⟨1, by simp only [ostSample, Bool.false_eq_true, ite_false, Finset.mem_Icc]; omega⟩
  | true => exact ⟨2, by
      simp only [ostSample, ite_true, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, h2⟩, Nat.prime_two⟩⟩

/-- `X/|sample| ≤ 9 log X` for `X ≥ 3`. -/
theorem ost_card_lower (prime : Bool) {X : ℝ} (hX : 3 ≤ X) :
    X ≤ 9 * Real.log X * (ostSample prime X).card := by
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX
  have hfl := ost_floor_ge (by linarith : (2 : ℝ) ≤ X)
  cases prime with
  | false =>
    rw [ostSample_card_false]
    nlinarith
  | true =>
    rw [ostSample_card_true]
    have h3 : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
    have hpl := Arithmetic.primeCount_lower ⌊X⌋₊ h3
    have hfl0 : (0 : ℝ) < ⌊X⌋₊ := by exact_mod_cast (show 0 < ⌊X⌋₊ by omega)
    have hlogfl : 0 < Real.log (⌊X⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ⌊X⌋₊ by omega))
    have hlogle : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X := Real.log_le_log hfl0 (Nat.floor_le hX0.le)
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    -- `π(⌊X⌋) ≥ (log 2/3)⌊X⌋/log⌊X⌋ ≥ (log 2/3)(X/2)/log X`
    have h1 : (Real.log 2 / 3) * (X / 2) / Real.log X ≤ (primeCount ⌊X⌋₊ : ℝ) := by
      refine le_trans ?_ hpl
      rw [div_le_div_iff₀ (by linarith) hlogfl]
      have hA : (Real.log 2 / 3) * (X / 2) * Real.log (⌊X⌋₊ : ℝ) ≤
          (Real.log 2 / 3) * (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlogfl.le
        exact mul_le_mul_of_nonneg_left hfl (by positivity)
      have hB : (Real.log 2 / 3) * (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) ≤
          (Real.log 2 / 3) * (⌊X⌋₊ : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogle (by positivity)
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    nlinarith

end GelfondSarnak.LocalLaws
