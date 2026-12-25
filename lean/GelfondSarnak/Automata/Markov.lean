import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Markov operators

The mixing proof uses the actual row probabilities, without assuming that
the product automaton is primitive. A positive common matrix power must be
constructed separately from its transition graph.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators Topology
open Filter

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Expected complex output after applying a real transition kernel. -/
noncomputable def markovApply (K : Matrix S S ℝ) (f : S → ℂ) (i : S) : ℂ :=
  ∑ j, (K i j : ℂ) * f j

/-- Paper: b:aut-primitive-means. Transition kernels compose as their
actual matrices; no stationarity assumption enters this identity. -/
theorem markovApply_mul (K L : Matrix S S ℝ) (f : S → ℂ) :
    markovApply (K * L) f = markovApply K (markovApply L f) := by
  funext i
  simp only [markovApply, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Paper: b:aut-primitive-means. Zero steps preserve every output. -/
@[simp] theorem markovApply_one (f : S → ℂ) :
    markovApply (1 : Matrix S S ℝ) f = f := by
  funext i
  unfold markovApply
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Matrix.one_apply, Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Paper: b:aut-primitive-means. Row-stochastic kernels preserve
constant outputs, including their phase. -/
theorem markovApply_const (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (c : ℂ) (i : S) :
    markovApply K (fun _ => c) i = c := by
  have hsum : (∑ j, (K i j : ℂ)) = 1 := by
    exact_mod_cast Matrix.sum_row_of_mem_rowStochastic hK i
  simp only [markovApply, ← Finset.sum_mul, hsum, one_mul]

/-- Paper: b:aut-primitive-means. A nonnegative finite kernel has the
expected supremum norm bound with its exact row mass. -/
theorem markovApply_norm_le (K : Matrix S S ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (r : ℝ) (hmass : ∀ i, ∑ j, K i j = r) (f : S → ℂ)
    (B : ℝ) (hf : ∀ j, ‖f j‖ ≤ B) (i : S) :
    ‖markovApply K f i‖ ≤ r * B := by
  calc
    ‖markovApply K f i‖ ≤ ∑ j, ‖(K i j : ℂ) * f j‖ := norm_sum_le _ _
    _ = ∑ j, K i j * ‖f j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK i j)]
    _ ≤ ∑ j, K i j * B := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (hK i j)
    _ = r * B := by rw [← Finset.sum_mul, hmass]

/-- Paper: b:aut-primitive-means. Markov averaging never enlarges a
uniform distance from a constant output. -/
theorem markovApply_distance_le (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (f : S → ℂ) (c : ℂ)
    (B : ℝ) (hf : ∀ j, ‖f j - c‖ ≤ B) (i : S) :
    ‖markovApply K f i - c‖ ≤ B := by
  have hsub : markovApply K (fun j => f j - c) i = markovApply K f i - c := by
    simp only [markovApply, mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ j, (K i j : ℂ) * c) = c from markovApply_const K hK c i]
  rw [← hsub]
  simpa only [one_mul] using markovApply_norm_le K
    (fun i j => Matrix.nonneg_of_mem_rowStochastic hK)
    1 (Matrix.sum_row_of_mem_rowStochastic hK) (fun j => f j - c) B hf i

/-- Subtract one common positive mass from every entry of a transition row. -/
def markovRemainder (K : Matrix S S ℝ) (ε : ℝ) : Matrix S S ℝ :=
  fun i j => K i j - ε

/-- Paper: b:aut-primitive-means. The common positive part leaves the
same row mass at every starting state. -/
theorem markovRemainder_mass (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (ε : ℝ) (i : S) :
    ∑ j, markovRemainder K ε i j = 1 - Fintype.card S * ε := by
  simp only [markovRemainder, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Matrix.sum_row_of_mem_rowStochastic hK]

/-- The moving common centre in the elementary Doeblin contraction proof. -/
noncomputable def markovCenter (K : Matrix S S ℝ) (ε : ℝ) (f : S → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (ε : ℂ) * (∑ j, markovApply (K ^ n) f j) +
      (1 - (Fintype.card S : ℂ) * ε) * markovCenter K ε f n

/-- Paper: b:aut-primitive-means. Subtracting the moving centre exposes
the genuine nonnegative remainder kernel. -/
theorem markov_center_step (K : Matrix S S ℝ)
    (hK : K ∈ Matrix.rowStochastic ℝ S) (ε : ℝ) (f : S → ℂ) (n : ℕ) (i : S) :
    markovApply (K ^ (n + 1)) f i - markovCenter K ε f (n + 1) =
      markovApply (markovRemainder K ε)
        (fun j => markovApply (K ^ n) f j - markovCenter K ε f n) i := by
  rw [pow_succ', markovApply_mul]
  simp only [markovApply, markovCenter, markovRemainder, Complex.ofReal_sub,
    sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum : (∑ j, (K i j : ℂ)) = 1 := by
    exact_mod_cast Matrix.sum_row_of_mem_rowStochastic hK i
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end GelfondSarnak.Automata
