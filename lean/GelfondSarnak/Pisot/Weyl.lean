import Mathlib

/-!
# Characters, geometric sums and finite Weyl averages

The elementary harmonic analysis used in Appendix C (Lemmas `c:ray-tori`, `c:table-modes`,
`d:low-boundary`) and Appendix E: `e(x) = exp(2πix)`, the geometric-sum bound
`|∑_{n<N} e(nθ)| ≤ 2/|e(θ) − 1|`, and the average of a finite trigonometric sum
`∑_i b_i e(nθ_i)` (`sum_trig_sub_le`): up to a bounded error it equals `N` times the sum of the
coefficients with `θ_i ∈ ℤ`, uniformly in the coefficients' phases ("geometric sums vanish
uniformly in the additive constants").
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

/-- `e(x) = exp(2πix)`. -/
def ePhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

theorem ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase; push_cast; rw [mul_add, Complex.exp_add]

theorem ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

theorem ePhase_eq_exp (x : ℝ) : ePhase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ))) := by
  unfold ePhase; push_cast; ring_nf

theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  rw [ePhase_eq_exp, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem ePhase_ne_zero (x : ℝ) : ePhase x ≠ 0 := Complex.exp_ne_zero _

theorem ePhase_neg (x : ℝ) : ePhase (-x) = (ePhase x)⁻¹ := by
  unfold ePhase; push_cast; rw [mul_neg, Complex.exp_neg]

theorem ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * (ePhase y)⁻¹ := by
  rw [sub_eq_add_neg, ePhase_add, ePhase_neg]

theorem ePhase_conj (x : ℝ) : (starRingEnd ℂ) (ePhase x) = ePhase (-x) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem ePhase_nat_mul (n : ℕ) (x : ℝ) : ePhase (n * x) = ePhase x ^ n := by
  induction n with
  | zero => simp [ePhase_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ePhase_add, ih, pow_succ]

theorem ePhase_intCast (m : ℤ) : ePhase m = 1 := by
  rw [ePhase, Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

theorem ePhase_eq_one_iff (x : ℝ) : ePhase x = 1 ↔ ∃ m : ℤ, x = m := by
  constructor
  · intro h
    rw [ePhase, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((x : ℂ)) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hm]; ring
    exact_mod_cast this
  · rintro ⟨m, rfl⟩; exact ePhase_intCast m

theorem ePhase_add_int (x : ℝ) (m : ℤ) : ePhase (x + m) = ePhase x := by
  rw [ePhase_add, ePhase_intCast, mul_one]

theorem ePhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ePhase (∑ i ∈ s, f i) = ∏ i ∈ s, ePhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ePhase_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ePhase_add, ih]

/-- The geometric-sum bound. -/
theorem norm_sum_ePhase_le {θ : ℝ} (hθ : ePhase θ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, ePhase (n * θ)‖ ≤ 2 / ‖ePhase θ - 1‖ := by
  simp_rw [ePhase_nat_mul]
  rw [geom_sum_eq hθ, norm_div]
  have h1 : ‖ePhase θ ^ N - 1‖ ≤ 2 := by
    calc ‖ePhase θ ^ N - 1‖ ≤ ‖ePhase θ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ePhase, one_pow, norm_one]; norm_num
  have h2 : 0 < ‖ePhase θ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hθ)
  exact div_le_div_of_nonneg_right h1 h2.le

/-- Finite Weyl averages: `∑_{n<N} ∑_i b_i e(nθ_i)` equals `N ∑_{θ_i ∈ ℤ} b_i` up to
`∑_{θ_i ∉ ℤ} 2|b_i|/|e(θ_i) − 1|`. -/
theorem sum_trig_sub_le {ι : Type*} (s : Finset ι) (b : ι → ℂ) (θ : ι → ℝ) (N : ℕ) :
    ‖∑ n ∈ range N, ∑ i ∈ s, b i * ePhase (n * θ i) -
        (N : ℂ) * ∑ i ∈ s.filter (fun i => ePhase (θ i) = 1), b i‖ ≤
      ∑ i ∈ s.filter (fun i => ePhase (θ i) ≠ 1), 2 * ‖b i‖ / ‖ePhase (θ i) - 1‖ := by
  classical
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => ePhase (θ i) = 1)]
  have h1 : ∑ i ∈ s.filter (fun i => ePhase (θ i) = 1), ∑ n ∈ range N, b i * ePhase (n * θ i) =
      (N : ℂ) * ∑ i ∈ s.filter (fun i => ePhase (θ i) = 1), b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : ePhase (θ i) = 1 := (Finset.mem_filter.1 hi).2
    simp_rw [ePhase_nat_mul, hi1, one_pow, mul_one, Finset.sum_const, card_range, nsmul_eq_mul]
  rw [h1, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi1 : ePhase (θ i) ≠ 1 := (Finset.mem_filter.1 hi).2
  rw [← Finset.mul_sum, norm_mul]
  calc ‖b i‖ * ‖∑ n ∈ range N, ePhase (n * θ i)‖ ≤ ‖b i‖ * (2 / ‖ePhase (θ i) - 1‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_ePhase_le hi1 N) (norm_nonneg _)
    _ = 2 * ‖b i‖ / ‖ePhase (θ i) - 1‖ := by ring

end

end GelfondSarnak.Pisot
