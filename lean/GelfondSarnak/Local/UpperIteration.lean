module

public import GelfondSarnak.Probability.UniformHistories
public import GelfondSarnak.Probability.Moments
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-! # Exact Jensen iteration in the original draw-before-uniform history law -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Probability
open scoped BigOperators

/-- Paper: `b:sp-iteration`, raising bounded nonnegative quantities to an integer power
costs only that power times the additive error. -/
theorem pow_error_on_unit_interval {x y error : ℝ} (hx : 0 ≤ x) (hxone : x ≤ 1)
    (hy : 0 ≤ y) (hyone : y ≤ 1) (herror : 0 ≤ error) (hxy : x ≤ y + error) (n : ℕ) :
    x ^ n ≤ y ^ n + (n : ℝ) * error := by
  by_cases hle : x ≤ y
  · exact (pow_le_pow_left₀ hx hle n).trans (le_add_of_nonneg_right (by positivity))
  · have hyx : y ≤ x := le_of_lt (lt_of_not_ge hle)
    have habs : |x - y| ≤ error := by rw [abs_of_nonneg (sub_nonneg.2 hyx)]; linarith
    have hmax : max |x| |y| ≤ (1 : ℝ) := by simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using max_le hxone hyone
    have hh := abs_pow_sub_pow_le x y n
    have hb : |x - y| * n * max |x| |y| ^ (n - 1) ≤ error * n := by
      calc
        _ ≤ error * n * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _))
          (pow_le_one₀ (by positivity) hmax) (by positivity) (by positivity)
        _ = _ := mul_one _
    have hsub := (le_abs_self (x ^ n - y ^ n)).trans (hh.trans hb)
    linarith

/-- The accumulated number of van der Corput directions before a stage. -/
def upperDirectionTotal (directions : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, directions j

/-- The exact additive error recurrence produced by repeated Jensen. -/
def upperIterationError (directions : ℕ → ℕ) (error : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (2 : ℝ) ^ directions n * upperIterationError directions error n + error n

/-- Paper: `b:sp-iteration`, all accumulated errors remain nonnegative. -/
theorem upperIterationError_nonneg (directions : ℕ → ℕ) (error : ℕ → ℝ)
    (herror : ∀ n, 0 ≤ error n) (n : ℕ) : 0 ≤ upperIterationError directions error n := by
  induction n with
  | zero => rfl
  | succ n ih => exact add_nonneg (mul_nonneg (by positivity) ih) (herror n)

/-- Paper: `b:sp-iteration`, every original stage error is amplified by at most the final finite
power. -/
theorem upperIterationError_le (directions : ℕ → ℕ) (error : ℕ → ℝ)
    (herror : ∀ n, 0 ≤ error n) (n : ℕ) :
    upperIterationError directions error n ≤
      (2 : ℝ) ^ upperDirectionTotal directions n * ∑ j ∈ Finset.range n, error j := by
  induction n with
  | zero => simp [upperIterationError, upperDirectionTotal]
  | succ n ih =>
    have htwo : (1 : ℝ) ≤ 2 ^ upperDirectionTotal directions (n + 1) := one_le_pow₀ (by norm_num)
    have he := mul_le_mul_of_nonneg_right htwo (herror n)
    have hfirst := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 2 ^ directions n by positivity)
    simp only [upperIterationError, upperDirectionTotal, Finset.sum_range_succ, pow_add] at *
    nlinarith

/-- Paper: `b:sp-iteration`, successive upper-window eliminations compose under the exact original
adaptive law, with each stage drawing before its current uniform variable. -/
theorem causal_elimination_iteration {ι υ : Type*} [Fintype ι] [Fintype υ]
    (uniforms : ℕ → FiniteLaw υ) (kernels : CausalDrawingKernel ι υ)
    (directions : ℕ → ℕ) (error : ℕ → ℝ) (herror : ∀ n, 0 ≤ error n)
    (D : (n : ℕ) → History ι n × History υ n → ℝ)
    (hD : ∀ n h, 0 ≤ D n h ∧ D n h ≤ 1)
    (hstep : ∀ n h, D n h ^ (2 ^ directions n) ≤
      (kernels n h.1 h.2).real (fun draw => (uniforms n).real (fun y => D (n + 1) ((h.1, draw), (h.2, y)))) + error n)
    (n : ℕ) :
    D 0 (PUnit.unit, PUnit.unit) ^ (2 ^ upperDirectionTotal directions n) ≤
      (causalJointLaw uniforms kernels n).real (D n) + upperIterationError directions error n := by
  let base := D 0 (PUnit.unit, PUnit.unit)
  have hbase := hD 0 (PUnit.unit, PUnit.unit)
  have hmean (k : ℕ) : 0 ≤ (causalJointLaw uniforms kernels k).real (D k) ∧
      (causalJointLaw uniforms kernels k).real (D k) ≤ 1 :=
    ⟨FiniteLaw.real_nonneg _ (fun h => (hD k h).1), FiniteLaw.real_le_const _ 1 (fun h => (hD k h).2)⟩
  induction n with
  | zero =>
    simp only [upperDirectionTotal, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, upperIterationError, add_zero]
    have heq : D 0 = fun _ => D 0 (PUnit.unit, PUnit.unit) := by funext h; congr 1
    rw [heq, FiniteLaw.real_const]
  | succ n ih =>
    have hp := pow_error_on_unit_interval (pow_nonneg hbase.1 _)
      (pow_le_one₀ hbase.1 hbase.2) (hmean n).1 (hmean n).2
      (upperIterationError_nonneg directions error herror n) ih (2 ^ directions n)
    have hjensen := (causalJointLaw uniforms kernels n).real_twoPow_le (D n) (fun h => (hD n h).1) (directions n)
    have hs := (causalJointLaw uniforms kernels n).real_mono (hstep n)
    rw [FiniteLaw.real_add, FiniteLaw.real_const, ← causalJointLaw_succ_real] at hs
    have hcombined := hp.trans (add_le_add (hjensen.trans hs) (le_refl _))
    simpa only [upperDirectionTotal, Finset.sum_range_succ, pow_add, ← pow_mul, mul_comm, Nat.cast_pow,
      Nat.cast_ofNat, upperIterationError, add_assoc, add_comm, add_left_comm] using hcombined

end GelfondSarnak.Local
