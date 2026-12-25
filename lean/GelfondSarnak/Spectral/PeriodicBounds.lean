import GelfondSarnak.Spectral.PerronParseval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The finite degree range in the periodic test

The eigenvalue bound below concerns the actual Fourier matrix. It is
obtained from a positive Perron column and a nonzero eigenvector, without
a spectral-radius hypothesis. A geometric tail then excludes all large
total degrees in the comparison appearing in the periodic test.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open Filter
open scoped BigOperators Matrix Topology

/-- Paper: e:period-test. Every entry of an original word Fourier sum
is bounded by its actual letter count on unit letter phases. -/
theorem norm_wordFourier_le_count {A : Type*} [Fintype A] [DecidableEq A]
    (z : A → ℂ) (hz : ∀ a, ‖z a‖ = 1) (w : List A) (j : A) :
    ‖wordFourier z w j‖ ≤ (w.count j : ℝ) := by
  induction w with
  | nil => simp [wordFourier]
  | cons a w ih =>
      change ‖(if a = j then (1 : ℂ) else 0) + z a * wordFourier z w j‖ ≤ _
      calc
        _ ≤ ‖(if a = j then (1 : ℂ) else 0)‖ + ‖z a * wordFourier z w j‖ :=
          norm_add_le _ _
        _ = (if a = j then (1 : ℝ) else 0) + ‖wordFourier z w j‖ := by
          rw [norm_mul, hz, one_mul]
          by_cases h : a = j <;> simp [h]
        _ ≤ (if a = j then (1 : ℝ) else 0) + (w.count j : ℝ) :=
          add_le_add le_rfl ih
        _ = _ := by
          by_cases h : a = j
          · simp [List.count_cons, h, Nat.cast_add, add_comm]
          · simp [List.count_cons, h, Ne.symm h]

/-- Paper: e:period-test. The positive Perron maximum norm bounds every
eigenvalue of the actual iterated Fourier matrix. The supplied eigenvector
is required to be nonzero. -/
theorem fourierMatrix_iterate_eigenvalue_norm_le {d : ℕ}
    (σ : Substitution (Fin d)) (θ : ℝ) (v : Fin d → ℝ)
    (hv : ∀ i, 0 < v i)
    (hPerron : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v)
    (q : ℕ) (z : Fin d → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (ν : ℂ) (w : Fin d → ℂ) (hw : w ≠ 0)
    (heigen : fourierMatrix (iterateSubstitution σ q) z *ᵥ w = ν • w) :
    ‖ν‖ ≤ θ ^ q := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  change w i₀ ≠ 0 at hi₀
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin d => ‖w j‖ / v j) ⟨i₀, Finset.mem_univ i₀⟩
  have hwi : w i ≠ 0 := by
    intro hi
    have hzero : ‖w i₀‖ / v i₀ ≤ 0 := by
      simpa [hi] using hmax i₀ (Finset.mem_univ i₀)
    exact (not_le_of_gt (div_pos (norm_pos_iff.mpr hi₀) (hv i₀))) hzero
  let r : ℝ := ‖w i‖ / v i
  have hdom (j : Fin d) : ‖w j‖ ≤ r * v j :=
    (div_le_iff₀ (hv j)).mp (hmax j (Finset.mem_univ j))
  have hri : r * v i = ‖w i‖ := by
    exact div_mul_cancel₀ _ (hv i).ne'
  have hbound : ‖ν‖ * ‖w i‖ ≤ θ ^ q * ‖w i‖ := by
    calc
      _ = ‖(fourierMatrix (iterateSubstitution σ q) z *ᵥ w) i‖ := by
        rw [heigen]
        simp only [Pi.smul_apply, norm_smul]
      _ ≤ ∑ j : Fin d,
          ‖fourierMatrix (iterateSubstitution σ q) z i j * w j‖ := by
        change ‖∑ j : Fin d, fourierMatrix (iterateSubstitution σ q) z i j * w j‖ ≤ _
        exact norm_sum_le Finset.univ
          (fun j : Fin d => fourierMatrix (iterateSubstitution σ q) z i j * w j)
      _ = ∑ j : Fin d,
          ‖fourierMatrix (iterateSubstitution σ q) z i j‖ * ‖w j‖ := by
        simp_rw [norm_mul]
      _ ≤ ∑ j : Fin d,
          ((iterateSubstitution σ q i).count j : ℝ) * (r * v j) :=
        Finset.sum_le_sum (fun j _ =>
          mul_le_mul (norm_wordFourier_le_count z hz _ j) (hdom j)
            (norm_nonneg _) (Nat.cast_nonneg _))
      _ = r * weightedWordLength v (iterateSubstitution σ q i) := by
        rw [weightedWordLength_eq_count_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = θ ^ q * ‖w i‖ := by
        rw [weightedWordLength_iterate σ θ v hPerron]
        calc
          r * (θ ^ q * v i) = θ ^ q * (r * v i) := by ring
          _ = _ := by rw [hri]
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hwi)).mp hbound

/-- Paper: e:period-test. Every eigenvalue of the original additive
Fourier product has modulus at most the Perron root to its exact level.
The assertion holds at every torus point, before periodicity is imposed. -/
theorem additiveFourierProduct_eigenvalue_norm_le {d : ℕ}
    (σ : Substitution (Fin d)) (θ : ℝ) (hPerron : IsPositivePerronValue σ θ)
    (q : ℕ) (z : Fin d → FrequencyCircle) (ν : ℂ) (w : Fin d → ℂ)
    (hw : w ≠ 0) (heigen : additiveFourierProduct σ q z *ᵥ w = ν • w) :
    ‖ν‖ ≤ θ ^ q := by
  obtain ⟨_, v, hv, hMv⟩ := hPerron
  exact fourierMatrix_iterate_eigenvalue_norm_le σ θ v hv hMv q
    (fun i => fourier 1 (z i)) (fun _ => Circle.norm_coe _) ν w hw heigen

/-- Paper: e:period-test. A fixed positive comparison level eventually
dominates every bounded coefficient times a contracting geometric power. -/
theorem exists_geometric_degree_cutoff (C ε ρ : ℝ)
    (hε : 0 < ε) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * ρ ^ k < ε := by
  have ht : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul C
  exact Filter.eventually_atTop.mp (ht.eventually_lt_const hε)

/-- Paper: e:period-test. Only finitely many total degrees can fail the
periodic comparison. The bound is uniform in every actual eigenpair at
the specified level and point. The contraction factors are the stable
root moduli and the inverse unstable root moduli, each raised to the
period, when this theorem is applied to the paper's test. -/
theorem periodic_test_high_degrees_excluded {d : ℕ} {ι : Type*} [Fintype ι]
    (σ : Substitution (Fin d)) (θ : ℝ) (hPerron : IsPositivePerronValue σ θ)
    (q : ℕ) (z : Fin d → FrequencyCircle)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hrρ : ∀ i, r i ≤ ρ) :
    ∃ K : ℕ, ∀ a : ι → ℕ, K ≤ ∑ i, a i →
      ∀ (ν : ℂ) (w : Fin d → ℂ), w ≠ 0 →
        additiveFourierProduct σ q z *ᵥ w = ν • w →
          ‖ν‖ * (∏ i, r i ^ a i) < θ ^ ((q : ℝ) / 2) := by
  have hθ : 0 < θ := lt_trans zero_lt_one hPerron.1
  obtain ⟨K, hK⟩ := exists_geometric_degree_cutoff (θ ^ q)
    (θ ^ ((q : ℝ) / 2)) ρ (Real.rpow_pos_of_pos hθ _) hρ₀ hρ₁
  refine ⟨K, ?_⟩
  intro a ha ν w hw heigen
  have hprod : (∏ i, r i ^ a i) ≤ ρ ^ (∑ i, a i) := by
    calc
      _ ≤ ∏ i, ρ ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hr i) _)
          (fun i _ => pow_le_pow_left₀ (hr i) (hrρ i) (a i))
      _ = _ := Finset.prod_pow_eq_pow_sum Finset.univ a ρ
  calc
    _ ≤ θ ^ q * ρ ^ (∑ i, a i) :=
      mul_le_mul (additiveFourierProduct_eigenvalue_norm_le σ θ hPerron q z ν w hw heigen)
        hprod (Finset.prod_nonneg (fun i _ => pow_nonneg (hr i) _)) (pow_nonneg hθ.le _)
    _ < _ := hK _ ha

end GelfondSarnak.Spectral
