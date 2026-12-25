module

public import GelfondSarnak.Local.UpperStageCounts

@[expose] public section

/-! # Finite-horizon Jensen iteration with the literal original stage laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Probability

/-- Paper: b:sp-iteration. Only the actual finite stages require elimination estimates. -/
theorem causal_elimination_iteration_finite {ι υ : Type*} [Fintype ι] [Fintype υ]
    (uniforms : ℕ → FiniteLaw υ) (kernels : CausalDrawingKernel ι υ)
    (directions : ℕ → ℕ) (error : ℕ → ℝ) (herror : ∀ n, 0 ≤ error n)
    (D : (n : ℕ) → History ι n × History υ n → ℝ)
    (hD : ∀ n h, 0 ≤ D n h ∧ D n h ≤ 1) (stages : ℕ)
    (hstep : ∀ n, n < stages → ∀ h, D n h ^ (2 ^ directions n) ≤
      (kernels n h.1 h.2).real (fun draw => (uniforms n).real (fun y =>
        D (n + 1) ((h.1, draw), (h.2, y)))) + error n) :
    D 0 (PUnit.unit, PUnit.unit) ^ (2 ^ upperDirectionTotal directions stages) ≤
      (causalJointLaw uniforms kernels stages).real (D stages) + upperIterationError directions error stages := by
  have hbase := hD 0 (PUnit.unit, PUnit.unit)
  have hmean (k : ℕ) : 0 ≤ (causalJointLaw uniforms kernels k).real (D k) ∧
      (causalJointLaw uniforms kernels k).real (D k) ≤ 1 :=
    ⟨FiniteLaw.real_nonneg _ (fun h => (hD k h).1), FiniteLaw.real_le_const _ 1 (fun h => (hD k h).2)⟩
  have hall (n : ℕ) (hn : n ≤ stages) :
      D 0 (PUnit.unit, PUnit.unit) ^ (2 ^ upperDirectionTotal directions n) ≤
        (causalJointLaw uniforms kernels n).real (D n) + upperIterationError directions error n := by
    induction n with
    | zero =>
      simp only [upperDirectionTotal, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, upperIterationError, add_zero]
      have heq : D 0 = fun _ => D 0 (PUnit.unit, PUnit.unit) := by funext h; congr 1
      rw [heq, FiniteLaw.real_const]
    | succ n ih =>
      have hp := pow_error_on_unit_interval (pow_nonneg hbase.1 _) (pow_le_one₀ hbase.1 hbase.2)
        (hmean n).1 (hmean n).2 (upperIterationError_nonneg directions error herror n)
        (ih (by omega)) (2 ^ directions n)
      have hjensen := (causalJointLaw uniforms kernels n).real_twoPow_le (D n) (fun h => (hD n h).1) (directions n)
      have hs := (causalJointLaw uniforms kernels n).real_mono (hstep n (by omega))
      rw [FiniteLaw.real_add, FiniteLaw.real_const, ← causalJointLaw_succ_real] at hs
      have hh := hp.trans (add_le_add (hjensen.trans hs) (le_refl _))
      simpa only [upperDirectionTotal, Finset.sum_range_succ, pow_add, ← pow_mul, mul_comm, Nat.cast_pow,
        Nat.cast_ofNat, upperIterationError, add_assoc, add_comm, add_left_comm] using hh
  exact hall stages le_rfl

/-- Paper: b:sp-iteration. A fixed per-stage error coefficient gives one frequency-independent final
constant times `1/Q`, under the original full causal law. -/
theorem causal_elimination_inverse_radix {ι υ : Type*} [Fintype ι] [Fintype υ]
    (uniforms : ℕ → FiniteLaw υ) (kernels : CausalDrawingKernel ι υ)
    (directions : ℕ → ℕ) (constant : ℕ → ℝ) (hconstant : ∀ n, 0 ≤ constant n)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (D : (n : ℕ) → History ι n × History υ n → ℝ)
    (hD : ∀ n h, 0 ≤ D n h ∧ D n h ≤ 1) (stages : ℕ)
    (hstep : ∀ n, n < stages → ∀ h, D n h ^ (2 ^ directions n) ≤
      (kernels n h.1 h.2).real (fun draw => (uniforms n).real (fun y =>
        D (n + 1) ((h.1, draw), (h.2, y)))) + constant n / Q) :
    D 0 (PUnit.unit, PUnit.unit) ^ (2 ^ upperDirectionTotal directions stages) ≤
      (causalJointLaw uniforms kernels stages).real (D stages) +
        upperIterationError directions constant stages / Q := by
  simpa only [upperIterationError_div] using
    causal_elimination_iteration_finite uniforms kernels directions (fun n => constant n / Q)
      (fun n => div_nonneg (hconstant n) hQ) D hD stages hstep

end GelfondSarnak.Local
