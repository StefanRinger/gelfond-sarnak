import GelfondSarnak.Automata.DigitWords
import GelfondSarnak.Automata.UniformPaths
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The actual uniform-digit Markov kernel

Matrix powers are identified with counts of actual fixed-length words.
Consequently the common-length paths give a concrete positive lower bound
for every entry of one common matrix power.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace Automaton

open scoped BigOperators

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- The Markov kernel obtained by one uniformly chosen input digit. -/
noncomputable def digitKernel : Matrix S S ℝ := fun s t =>
  (q : ℝ)⁻¹ * ∑ d : Fin q, if M.step d s = t then 1 else 0

/-- The number of fixed-length digit words taking one state to another. -/
noncomputable def wordKernel (n : ℕ) (s t : S) : ℝ :=
  ∑ w : Fin n → Fin q, if M.run (List.ofFn w) s = t then 1 else 0

theorem digitKernel_nonneg (s t : S) : 0 ≤ M.digitKernel s t := by
  unfold digitKernel
  positivity

theorem wordKernel_nonneg (n : ℕ) (s t : S) : 0 ≤ M.wordKernel n s t := by
  unfold wordKernel
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Paper: b:aut-primitive-means. The actual digit kernel has row
sum one, rather than a separately postulated stochastic normalization. -/
theorem digitKernel_row_sum (hq : 0 < q) (s : S) : ∑ t : S, M.digitKernel s t = 1 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [digitKernel, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hqR]

theorem digitKernel_stochastic (hq : 0 < q) :
    M.digitKernel ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨M.digitKernel_nonneg, M.digitKernel_row_sum hq⟩

theorem digitKernel_mul (A : Matrix S S ℝ) (s t : S) :
    (M.digitKernel * A) s t = (q : ℝ)⁻¹ * ∑ d : Fin q, A (M.step d s) t := by
  simp only [Matrix.mul_apply, digitKernel, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp

theorem wordKernel_succ (n : ℕ) (s t : S) :
    M.wordKernel (n + 1) s t = ∑ d : Fin q, M.wordKernel n (M.step d s) t := by
  unfold wordKernel
  calc
    _ = ∑ p : Fin q × (Fin n → Fin q),
        if M.run (List.ofFn p.2) (M.step p.1 s) = t then (1 : ℝ) else 0 := by
      apply Fintype.sum_equiv (wordHeadTailEquiv q n)
      intro w
      simp only [wordHeadTailEquiv, List.ofFn_succ, M.run_cons]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type]

/-- Paper: b:aut-primitive-means. Every matrix power is the normalized
count of the actual words of that length. -/
theorem digitKernel_pow (n : ℕ) (s t : S) :
    (M.digitKernel ^ n) s t = (q : ℝ)⁻¹ ^ n * M.wordKernel n s t := by
  induction n generalizing s with
  | zero => simp [wordKernel, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', M.digitKernel_mul, M.wordKernel_succ]
    simp_rw [ih]
    rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ']

/-- Paper: b:aut-primitive-means. A genuine path contributes one to
the corresponding word count. -/
theorem one_le_wordKernel_of_path (s t : S) (w : List (Fin q)) (hw : M.run w s = t) :
    1 ≤ M.wordKernel w.length s t := by
  classical
  have h := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun v : Fin w.length → Fin q =>
      if M.run (List.ofFn v) s = t then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ w.get)
  simpa only [List.ofFn_get, hw, ite_true, wordKernel] using h

/-- Paper: b:aut-primitive-means. A common length of actual paths
gives the explicit uniform minorization q^(-b). -/
theorem digitKernel_pow_lower_of_paths (b : ℕ)
    (hpaths : ∀ s t : S, ∃ w : List (Fin q), w.length = b ∧ M.run w s = t)
    (s t : S) : (q : ℝ)⁻¹ ^ b ≤ (M.digitKernel ^ b) s t := by
  obtain ⟨w, hwlen, hw⟩ := hpaths s t
  have hwcount : 1 ≤ M.wordKernel b s t := hwlen ▸ M.one_le_wordKernel_of_path s t w hw
  rw [M.digitKernel_pow]
  exact le_mul_of_one_le_right (by positivity) hwcount

/-- Paper: b:aut-primitive-means. The positive-power input for finite
Markov convergence is derived from the primitive transition graph. -/
theorem PrimitivePresentation.digitKernel_minorization (hM : M.PrimitivePresentation) :
    ∃ b : ℕ, 0 < b ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s t : S, ε ≤ (M.digitKernel ^ b) s t := by
  obtain ⟨b, hb, hpaths⟩ := hM.exists_common_path_length M
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from by have := hM.base_ge_two; omega)
  exact ⟨b, hb, (q : ℝ)⁻¹ ^ b, pow_pos (inv_pos.mpr hqR) _,
    M.digitKernel_pow_lower_of_paths b hpaths⟩

end Automaton
end GelfondSarnak.Automata
