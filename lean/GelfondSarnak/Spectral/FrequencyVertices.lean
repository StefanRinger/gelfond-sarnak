import GelfondSarnak.Spectral.FiniteExposure
import GelfondSarnak.Spectral.InverseFrequencyBounds
import Mathlib.Analysis.Convex.Exposed

/-!
# Original frequency vertices and the actual Newton polytope

Every additive functional on the original integral frequency lattice
extends to an actual continuous real linear functional. A uniquely
exposed original frequency is then an exposed point, hence an extreme
point, of the convex hull of the original real frequency set. Thus
bounds on the actual Newton-polytope vertices imply exactly the exposed
coefficient bounds used in scalar strictness.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- The actual real continuous linear extension of an additive
functional on the original integral frequency lattice. -/
def frequencyRealFunctional {d : ℕ} (ell : (Fin d → ℤ) →+ ℝ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, ell (Pi.single i (1 : ℤ)) • ContinuousLinearMap.proj i

/-- Paper: e:scalar, exposed-vertex step. The continuous real
functional extends the original lattice functional exactly on every
original integral frequency. -/
theorem frequencyRealFunctional_apply {d : ℕ}
    (ell : (Fin d → ℤ) →+ ℝ) (k : Fin d → ℤ) :
    frequencyRealFunctional ell (realFrequency k) = ell k := by
  classical
  have hk : (∑ i : Fin d, k i • Pi.single i (1 : ℤ)) = k := by
    ext j
    simp [Pi.single_apply, smul_eq_mul]
  calc
    frequencyRealFunctional ell (realFrequency k) =
        ∑ i : Fin d, ell (Pi.single i (1 : ℤ)) * (k i : ℝ) := by
      simp [frequencyRealFunctional, realFrequency]
    _ = ∑ i : Fin d, ell (k i • Pi.single i (1 : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
    _ = ell (∑ i : Fin d, k i • Pi.single i (1 : ℤ)) := (map_sum ell _ _).symm
    _ = ell k := congrArg ell hk

/-- The actual Newton polytope of one original integral frequency set. -/
def frequencyNewtonPolytope {d : ℕ} (S : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (realFrequency '' (↑S : Set _))

private theorem convex_unique_upper_halfspace {E : Type*}
    [AddCommGroup E] [Module ℝ E] (ell : E →ₗ[ℝ] ℝ) (v : E) :
    Convex ℝ {x : E | ell x ≤ ell v ∧ (ell v ≤ ell x → x = v)} := by
  intro x hx y hy a b ha hb hab
  have hsum : a * ell v + b * ell v = ell v := by
    rw [← add_mul, hab, one_mul]
  have hax := mul_le_mul_of_nonneg_left hx.1 ha
  have hby := mul_le_mul_of_nonneg_left hy.1 hb
  have hmap : ell (a • x + b • y) = a * ell x + b * ell y := by
    simp only [map_add, map_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hmap]
    linarith
  · intro hrev
    rw [hmap] at hrev
    have haxeq : a • x = a • v := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hxv : x = v := hx.2 (by nlinarith)
        rw [hxv]
    have hbyeq : b • y = b • v := by
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hyv : y = v := hy.2 (by nlinarith)
        rw [hyv]
    rw [haxeq, hbyeq, ← add_smul, hab, one_smul]

/-- Paper: e:scalar, exposed-vertex step. An original frequency
uniquely exposed on the finite support is an actual exposed point of
the original Newton polytope, for its continuous real linear extension. -/
theorem isExposedFrequency_mem_exposedPoints {d : ℕ}
    (S : Finset (Fin d → ℤ)) (ell : (Fin d → ℤ) →+ ℝ)
    (k : Fin d → ℤ) (hk : IsExposedFrequency S ell k) :
    realFrequency k ∈ (frequencyNewtonPolytope S).exposedPoints ℝ := by
  have hsupport : realFrequency '' (↑S : Set _) ⊆
      {x : Fin d → ℝ | frequencyRealFunctional ell x ≤ frequencyRealFunctional ell (realFrequency k) ∧
        (frequencyRealFunctional ell (realFrequency k) ≤ frequencyRealFunctional ell x →
          x = realFrequency k)} := by
    rintro x ⟨a, ha, rfl⟩
    simp only [Set.mem_setOf_eq, frequencyRealFunctional_apply]
    exact ⟨(hk.2 a ha).1, fun h => congrArg realFrequency ((hk.2 a ha).2 h)⟩
  have hhull := convexHull_min hsupport
    (convex_unique_upper_halfspace (frequencyRealFunctional ell).toLinearMap (realFrequency k))
  refine ⟨subset_convexHull ℝ _ ⟨k, hk.1, rfl⟩, frequencyRealFunctional ell, ?_⟩
  intro x hx
  exact hhull hx

/-- Paper: e:scalar, exposed-vertex step. Every lattice-exposed
frequency used by the coefficient proof is a genuine extreme point
of the original Newton polytope. -/
theorem isFrequencyVertex_mem_extremePoints {d : ℕ}
    (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) (hk : IsFrequencyVertex S k) :
    realFrequency k ∈ (frequencyNewtonPolytope S).extremePoints ℝ := by
  obtain ⟨ell, hell⟩ := hk
  exact exposedPoints_subset_extremePoints (isExposedFrequency_mem_exposedPoints S ell k hell)

/-- Paper: e:scalar, exposed-vertex step. The paper's bound on
the actual Newton-polytope vertex coefficients supplies the coefficient
bound in the original exposed-frequency contradiction. -/
theorem frequency_vertex_bound_of_newton_vertices {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (B : ℝ)
    (hB : ∀ k, realFrequency k ∈ (frequencyNewtonPolytope S).extremePoints ℝ → ‖c k‖ ≤ B) :
    ∀ k, IsFrequencyVertex S k → ‖c k‖ ≤ B := by
  intro k hk
  exact hB k (isFrequencyVertex_mem_extremePoints S k hk)

end GelfondSarnak.Spectral
