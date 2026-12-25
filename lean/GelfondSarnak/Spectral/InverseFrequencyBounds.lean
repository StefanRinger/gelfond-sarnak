import GelfondSarnak.Spectral.TorusPhases
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Fintype.Pi

/-!
# One finite support for inverse-frequency expansions

The frequency formula in scalar strictness consists of an inverse power
applied to one initial frequency and a sum of inverse powers applied to
frequencies in one fixed finite set. Summability of the inverse operator
norms gives a common real norm bound. Since these frequencies are integral
rows, the complete union over all levels is finite.

The operator is explicit. Deriving norm summability from the eigenvalue
definition of an expanding integral matrix, and deriving the frequency
formula from the actual transfer operator, remain separate steps.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- Paper: e:scalar. The real row corresponding to an original
integral Fourier frequency; no frequency quotient is taken. -/
def realFrequency {d : ℕ} (k : Fin d → ℤ) : Fin d → ℝ := fun i => k i

/-- Paper: e:scalar. Integral frequency rows in any fixed real norm
ball form a finite set, uniformly in the level of the transfer iterate. -/
theorem finite_bounded_integer_frequencies (d : ℕ) (R : ℝ) :
    {k : Fin d → ℤ | ‖realFrequency k‖ ≤ R}.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_gt R
  apply (Set.Finite.pi' (fun _ : Fin d =>
    Set.finite_Icc (-(B : ℤ)) (B : ℤ))).subset
  intro k hk i
  have hi : |(k i : ℝ)| ≤ (B : ℝ) := by
    have hn := (norm_le_pi_norm (realFrequency k) i).trans hk
    exact (show |(k i : ℝ)| ≤ R by simpa [realFrequency, Real.norm_eq_abs] using hn).trans hB.le
  constructor
  · exact_mod_cast (abs_le.mp hi).1
  · exact_mod_cast (abs_le.mp hi).2

/-- Paper: e:scalar. The original inverse-frequency sum has a common
norm bound whenever the inverse operator norms are summable. The bound
does not depend on the number of factors or on their choices. -/
theorem inverse_frequency_sum_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E)
    (hL : Summable (fun n : ℕ => ‖L ^ n‖))
    (B₀ B : ℝ) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (n : ℕ) (k₀ : E) (hk₀ : ‖k₀‖ ≤ B₀) (k : ℕ → E)
    (hk : ∀ j ∈ Finset.Icc 1 n, ‖k j‖ ≤ B) :
    ‖(L ^ n) k₀ + ∑ j ∈ Finset.Icc 1 n, (L ^ j) (k j)‖ ≤
      (B₀ + B) * ∑' j : ℕ, ‖L ^ j‖ := by
  have hfirst : ‖(L ^ n) k₀‖ ≤ B₀ * ∑' j : ℕ, ‖L ^ j‖ := by
    calc
      ‖(L ^ n) k₀‖ ≤ ‖L ^ n‖ * ‖k₀‖ := (L ^ n).le_opNorm k₀
      _ ≤ ‖L ^ n‖ * B₀ := mul_le_mul_of_nonneg_left hk₀ (norm_nonneg _)
      _ = B₀ * ‖L ^ n‖ := mul_comm _ _
      _ ≤ B₀ * ∑' j : ℕ, ‖L ^ j‖ :=
        mul_le_mul_of_nonneg_left (hL.le_tsum n (fun _ _ => norm_nonneg _)) hB₀
  have hsum : ‖∑ j ∈ Finset.Icc 1 n, (L ^ j) (k j)‖ ≤
      B * ∑' j : ℕ, ‖L ^ j‖ := by
    calc
      ‖∑ j ∈ Finset.Icc 1 n, (L ^ j) (k j)‖ ≤
          ∑ j ∈ Finset.Icc 1 n, ‖(L ^ j) (k j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 n, B * ‖L ^ j‖ := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          ‖(L ^ j) (k j)‖ ≤ ‖L ^ j‖ * ‖k j‖ := (L ^ j).le_opNorm (k j)
          _ ≤ ‖L ^ j‖ * B := mul_le_mul_of_nonneg_left (hk j hj) (norm_nonneg _)
          _ = B * ‖L ^ j‖ := mul_comm _ _
      _ = B * ∑ j ∈ Finset.Icc 1 n, ‖L ^ j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑' j : ℕ, ‖L ^ j‖ :=
        mul_le_mul_of_nonneg_left
          (hL.sum_le_tsum (Finset.Icc 1 n) (fun _ _ => norm_nonneg _)) hB
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsum).trans_eq (add_mul _ _ _).symm)

/-- Paper: e:scalar. All integral rows described by the original
inverse-frequency formula, with the level quantified inside the set.
The choices in the sum may vary freely at every level. -/
def inverseFrequencyCloud {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (S₀ S : Finset (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {v | ∃ n : ℕ, ∃ k₀ ∈ S₀, ∃ k : ℕ → Fin d → ℤ,
    (∀ j ∈ Finset.Icc 1 n, k j ∈ S) ∧
    realFrequency v = (L ^ n) (realFrequency k₀) +
      ∑ j ∈ Finset.Icc 1 n, (L ^ j) (realFrequency (k j))}

/-- Paper: e:scalar. Summable inverse operator norms and two initial
finite frequency sets yield one finite integral support containing all
levels of the inverse-frequency formula simultaneously. -/
theorem inverseFrequencyCloud_finite {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hL : Summable (fun n : ℕ => ‖L ^ n‖)) (S₀ S : Finset (Fin d → ℤ)) :
    (inverseFrequencyCloud L S₀ S).Finite := by
  let B₀ : ℝ := ∑ k ∈ S₀, ‖realFrequency k‖
  let B : ℝ := ∑ k ∈ S, ‖realFrequency k‖
  apply (finite_bounded_integer_frequencies d ((B₀ + B) * ∑' j : ℕ, ‖L ^ j‖)).subset
  rintro v ⟨n, k₀, hk₀, k, hk, hv⟩
  change ‖realFrequency v‖ ≤ _
  rw [hv]
  apply inverse_frequency_sum_norm_bound L hL B₀ B
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) n (realFrequency k₀)
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) hk₀)
    (fun j => realFrequency (k j))
  intro j hj
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (hk j hj)

/-- Paper: e:scalar. The common finite frequency support can be
provided as a single finite set for the later polynomial-space argument. -/
theorem exists_finite_inverse_frequency_support {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hL : Summable (fun n : ℕ => ‖L ^ n‖)) (S₀ S : Finset (Fin d → ℤ)) :
    ∃ Γ : Finset (Fin d → ℤ), ∀ v ∈ inverseFrequencyCloud L S₀ S, v ∈ Γ := by
  classical
  refine ⟨(inverseFrequencyCloud_finite L hL S₀ S).toFinset, ?_⟩
  intro v hv
  exact (inverseFrequencyCloud_finite L hL S₀ S).mem_toFinset.mpr hv

end GelfondSarnak.Spectral
