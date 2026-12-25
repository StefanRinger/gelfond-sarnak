import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Round

/-!
# Exponential sums for the minor-arc estimate

Paper, proof of Lemma d:short-projected, display (d:minor-short): "summation by parts using
variation `O(Y/H)`" and the distances `‖(p − p')α‖_𝕋`.

* `ephase β = e(β) = exp(2πiβ)`;
* `norm_sum_ephase_le`: `‖∑_{m=1}^{M} e(βm)‖ ≤ 2/‖e(β) − 1‖`;
* `four_mul_le_norm_ephase_sub_one`: `‖e(β) − 1‖ ≥ 4c` if `|β − z| ≥ c` for all integers `z`;
* `norm_sum_ephase_mul_le`: summation by parts against a weight of variation `v`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Real

/-- `e(β) = exp(2πiβ)`. -/
def ephase (β : ℝ) : ℂ := Complex.exp (↑(2 * π * β) * Complex.I)

theorem ephase_add (a b : ℝ) : ephase (a + b) = ephase a * ephase b := by
  unfold ephase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ephase (β : ℝ) : ‖ephase β‖ = 1 := by
  unfold ephase
  exact Complex.norm_exp_ofReal_mul_I _

theorem ephase_int (z : ℤ) : ephase z = 1 := by
  unfold ephase
  have : (↑(2 * π * (z : ℝ)) * Complex.I : ℂ) = (z : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem ephase_mul_nat (β : ℝ) (m : ℕ) : ephase (β * m) = ephase β ^ m := by
  induction m with
  | zero => simp [ephase]
  | succ m ih =>
    rw [pow_succ, ← ih, ← ephase_add]
    congr 1
    push_cast
    ring

/-- Geometric sums of `e(βm)`, `1 ≤ m ≤ M`. -/
theorem norm_sum_ephase_le (β : ℝ) (M : ℕ) (h : ephase β ≠ 1) :
    ‖∑ m ∈ Finset.Icc 1 M, ephase (β * m)‖ ≤ 2 / ‖ephase β - 1‖ := by
  set z := ephase β with hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  have key : ∀ M : ℕ, (∑ m ∈ Finset.Icc 1 M, ephase (β * m)) * (z - 1) = z ^ (M + 1) - z := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih, ephase_mul_nat]
      ring
  have hsum : ∑ m ∈ Finset.Icc 1 M, ephase (β * m) = (z ^ (M + 1) - z) / (z - 1) := by
    rw [← key M, mul_div_cancel_right₀ _ hz1]
  rw [hsum, norm_div]
  have hn : ‖z ^ (M + 1) - z‖ ≤ 2 := by
    calc ‖z ^ (M + 1) - z‖ ≤ ‖z ^ (M + 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, norm_ephase]; norm_num
  exact div_le_div_of_nonneg_right hn (norm_nonneg _)

/-- `‖e(β) − 1‖ ≥ 4c` when `β` has distance at least `c` from every integer. -/
theorem four_mul_le_norm_ephase_sub_one (β c : ℝ) (h : ∀ z : ℤ, c ≤ |β - z|) :
    4 * c ≤ ‖ephase β - 1‖ := by
  set t := β - round β with ht
  have hct : c ≤ |t| := h (round β)
  have htb : |t| ≤ 1 / 2 := abs_sub_round β
  have he : ephase β = ephase t := by
    have : β = t + (round β : ℤ) := by rw [ht]; ring
    rw [this, ephase_add, ephase_int, mul_one]
  rw [he]
  have hnorm : ‖ephase t - 1‖ = ‖2 * Real.sin (π * t)‖ := by
    unfold ephase
    have : (↑(2 * π * t) * Complex.I : ℂ) = Complex.I * ↑(2 * π * t) := mul_comm _ _
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one]
    congr 3
    ring
  rw [hnorm, Real.norm_eq_abs, abs_mul, abs_two]
  -- `|sin(πt)| ≥ 2|t|`
  have hsin : 2 * |t| ≤ |Real.sin (π * t)| := by
    have h0 : 0 ≤ π * |t| := mul_nonneg pi_pos.le (abs_nonneg t)
    have h1 : π * |t| ≤ π / 2 := by
      have := mul_le_mul_of_nonneg_left htb pi_pos.le
      linarith
    have hj := Real.mul_le_sin h0 h1
    have he2 : 2 / π * (π * |t|) = 2 * |t| := by field_simp
    rw [he2] at hj
    have habs : |Real.sin (π * t)| = Real.sin (π * |t|) := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht0)
          (by have := mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith [abs_of_nonneg ht0])
                pi_pos.le; linarith)
      · rw [abs_of_nonpos ht0, abs_of_nonpos]
        · rw [show π * -t = -(π * t) by ring, Real.sin_neg]
        · have : 0 ≤ Real.sin (π * -t) := Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg pi_pos.le (by linarith))
            (by have := mul_le_mul_of_nonneg_left (show -t ≤ 1 by linarith [abs_of_nonpos ht0])
                  pi_pos.le; linarith)
          rw [show π * -t = -(π * t) by ring, Real.sin_neg] at this
          linarith
    rw [habs]
    exact hj
  linarith

/-- Abel summation: `∑ c_m g_m = A_M g_M − ∑_{m<M} A_m (g_{m+1} − g_m)` with
`A_k = ∑_{m=1}^{k} c_m`. -/
theorem sum_Icc_mul_eq_abel (c g : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, c m * g m =
      (∑ m ∈ Finset.Icc 1 M, c m) * g M -
        ∑ m ∈ Finset.range M, (∑ k ∈ Finset.Icc 1 m, c k) * (g (m + 1) - g m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Summation by parts against a one-bounded weight of variation `v`. -/
theorem norm_sum_ephase_mul_le (β : ℝ) (M : ℕ) (g : ℕ → ℂ) (v : ℝ)
    (hg : ∀ m, ‖g m‖ ≤ 1) (hv : ∀ m, ‖g (m + 1) - g m‖ ≤ v) (h : ephase β ≠ 1) :
    ‖∑ m ∈ Finset.Icc 1 M, ephase (β * m) * g m‖ ≤ (1 + M * v) * (2 / ‖ephase β - 1‖) := by
  rw [sum_Icc_mul_eq_abel]
  set G := 2 / ‖ephase β - 1‖ with hG
  have hA : ∀ k : ℕ, ‖∑ m ∈ Finset.Icc 1 k, ephase (β * (m : ℕ))‖ ≤ G := fun k =>
    norm_sum_ephase_le β k h
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hA 0)
  have hv0 : 0 ≤ v := le_trans (norm_nonneg _) (hv 0)
  calc ‖(∑ m ∈ Finset.Icc 1 M, ephase (β * m)) * g M -
        ∑ m ∈ Finset.range M, (∑ k ∈ Finset.Icc 1 m, ephase (β * k)) * (g (m + 1) - g m)‖
      ≤ ‖(∑ m ∈ Finset.Icc 1 M, ephase (β * m)) * g M‖ +
          ‖∑ m ∈ Finset.range M, (∑ k ∈ Finset.Icc 1 m, ephase (β * k)) * (g (m + 1) - g m)‖ :=
        norm_sub_le _ _
    _ ≤ G * 1 + ∑ m ∈ Finset.range M, G * v := by
        gcongr
        · rw [norm_mul]
          exact mul_le_mul (hA M) (hg M) (norm_nonneg _) hG0
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
          rw [norm_mul]
          exact mul_le_mul (hA m) (hv m) (norm_nonneg _) hG0
    _ = (1 + M * v) * G := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Telescoping the variation: `‖θ(n + k) − θ(n)‖ ≤ k v`. -/
theorem norm_sub_shift_le (θ : ℕ → ℂ) (v : ℝ) (hv : ∀ n, ‖θ (n + 1) - θ n‖ ≤ v) (n k : ℕ) :
    ‖θ (n + k) - θ n‖ ≤ k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖θ (n + (k + 1)) - θ n‖ = ‖(θ (n + k + 1) - θ (n + k)) + (θ (n + k) - θ n)‖ := by
          congr 1; rw [← add_assoc]; ring
      _ ≤ ‖θ (n + k + 1) - θ (n + k)‖ + ‖θ (n + k) - θ n‖ := norm_add_le _ _
      _ ≤ v + k * v := add_le_add (hv _) ih
      _ = ((k + 1 : ℕ) : ℝ) * v := by push_cast; ring

end

end GelfondSarnak.Morphic
