import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From uniform complete-block means to arbitrary initial intervals

For qualitative convergence it is enough to fix one sufficiently long
block, partition the interval into complete blocks of that fixed length,
and bound the one remaining suffix. The block length is fixed before the
outer interval tends to infinity.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators Topology
open Filter

/-- Exact partition into complete consecutive blocks. -/
theorem sum_range_block_decomposition {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (Q m : ℕ) :
    ∑ n ∈ Finset.range (Q * m), f n =
      ∑ j ∈ Finset.range m, ∑ d ∈ Finset.range Q, f (Q * j + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The initial-interval mean uses the full interval length. -/
noncomputable def prefixMean (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, a n) / (N : ℂ)

theorem prefixMean_sub_const (a : ℕ → ℂ) (c : ℂ) {N : ℕ} (hN : 0 < N) :
    prefixMean a N - c = prefixMean (fun n => a n - c) N := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [prefixMean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hNC]

/-- Paper: b:aut-primitive-means. Uniform errors on fixed complete
blocks control every initial interval with one explicit bounded suffix. -/
theorem norm_sum_le_of_uniform_blocks (f : ℕ → ℂ) (B E : ℝ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hf : ∀ n : ℕ, ‖f n‖ ≤ B)
    (Q : ℕ) (hQ : 0 < Q)
    (hblock : ∀ m : ℕ,
      ‖∑ d ∈ Finset.range Q, f (Q * m + d)‖ ≤ (Q : ℝ) * E)
    (N : ℕ) : ‖∑ n ∈ Finset.range N, f n‖ ≤ (N : ℝ) * E + (Q : ℝ) * B := by
  have hfull : ‖∑ n ∈ Finset.range (Q * (N / Q)), f n‖ ≤
      (Q : ℝ) * (N / Q : ℕ) * E := by
    rw [sum_range_block_decomposition]
    calc
      _ ≤ ∑ j ∈ Finset.range (N / Q), ‖∑ d ∈ Finset.range Q, f (Q * j + d)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (N / Q), (Q : ℝ) * E :=
        Finset.sum_le_sum fun j _ => hblock j
      _ = (Q : ℝ) * (N / Q : ℕ) * E := by simp; ring
  have htail : ‖∑ d ∈ Finset.range (N % Q), f (Q * (N / Q) + d)‖ ≤
      (N % Q : ℕ) * B := by
    calc
      _ ≤ ∑ d ∈ Finset.range (N % Q), ‖f (Q * (N / Q) + d)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ Finset.range (N % Q), B := Finset.sum_le_sum fun d _ => hf _
      _ = (N % Q : ℕ) * B := by simp
  have hsplitN : Q * (N / Q) + N % Q = N := by
    have h := Nat.mod_add_div N Q
    omega
  have hsplit : (∑ n ∈ Finset.range N, f n) =
      (∑ n ∈ Finset.range (Q * (N / Q)), f n) +
        ∑ d ∈ Finset.range (N % Q), f (Q * (N / Q) + d) := by
    conv_lhs => rw [← hsplitN, Finset.sum_range_add]
  have hmNat : Q * (N / Q) ≤ N := by omega
  have hm : (Q : ℝ) * (N / Q : ℕ) ≤ (N : ℝ) := by exact_mod_cast hmNat
  have hr : ((N % Q : ℕ) : ℝ) ≤ Q := by exact_mod_cast (Nat.mod_lt N hQ).le
  calc
    ‖∑ n ∈ Finset.range N, f n‖ =
        ‖(∑ n ∈ Finset.range (Q * (N / Q)), f n) +
          ∑ d ∈ Finset.range (N % Q), f (Q * (N / Q) + d)‖ := congrArg norm hsplit
    _ ≤ ‖∑ n ∈ Finset.range (Q * (N / Q)), f n‖ +
        ‖∑ d ∈ Finset.range (N % Q), f (Q * (N / Q) + d)‖ := norm_add_le _ _
    _ ≤ (Q : ℝ) * (N / Q : ℕ) * E + (N % Q : ℕ) * B := add_le_add hfull htail
    _ ≤ (N : ℝ) * E + (Q : ℝ) * B := add_le_add
      (mul_le_mul_of_nonneg_right hm hE) (mul_le_mul_of_nonneg_right hr hB)

theorem norm_prefixMean_le_of_uniform_blocks (f : ℕ → ℂ) (B E : ℝ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hf : ∀ n : ℕ, ‖f n‖ ≤ B)
    (Q : ℕ) (hQ : 0 < Q)
    (hblock : ∀ m : ℕ,
      ‖∑ d ∈ Finset.range Q, f (Q * m + d)‖ ≤ (Q : ℝ) * E)
    (N : ℕ) (hN : 0 < N) : ‖prefixMean f N‖ ≤ E + (Q : ℝ) * B / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [prefixMean, norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((N : ℝ) * E + (Q : ℝ) * B) / N :=
      div_le_div_of_nonneg_right (norm_sum_le_of_uniform_blocks f B E hB hE hf Q hQ hblock N) hNR.le
    _ = E + (Q : ℝ) * B / N := by rw [add_div, mul_div_cancel_left₀ _ hNR.ne']

/-- Paper: b:aut-primitive-means. Arbitrarily accurate uniform fixed block means imply the
actual mean along every initial interval. -/
theorem tendsto_prefixMean_of_uniform_blocks (a : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ B) (c : ℂ)
    (hblocks : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 0 < Q ∧ ∀ m : ℕ,
      ‖∑ d ∈ Finset.range Q, (a (Q * m + d) - c)‖ ≤ (Q : ℝ) * ε) :
    Tendsto (prefixMean a) atTop (nhds c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨Q, hQ, hblock⟩ := hblocks (ε / 2) hhalf
  let C := B + ‖c‖
  have hC : 0 ≤ C := add_nonneg hB (norm_nonneg c)
  have hcenter : ∀ n : ℕ, ‖a n - c‖ ≤ C := fun n =>
    (norm_sub_le _ _).trans (add_le_add (ha n) le_rfl)
  have hfrac : 0 ≤ (Q : ℝ) * C / (ε / 2) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hhalf.le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 + (Q : ℝ) * C / (ε / 2))
  refine ⟨N₀, ?_⟩
  intro N hN
  have hNR : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hNposR : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hdivlt : (Q : ℝ) * C / (ε / 2) < N := by linarith
  have hrem : (Q : ℝ) * C / N < ε / 2 := by
    apply (div_lt_iff₀ hNposR).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hhalf).mp hdivlt
  rw [dist_eq_norm, prefixMean_sub_const a c hNpos]
  have hbound := norm_prefixMean_le_of_uniform_blocks (fun n => a n - c) C (ε / 2)
    hC hhalf.le hcenter Q hQ hblock N hNpos
  linarith

end GelfondSarnak.Automata
