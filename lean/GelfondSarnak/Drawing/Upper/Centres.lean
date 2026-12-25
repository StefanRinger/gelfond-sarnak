module

public import GelfondSarnak.Drawing.Upper.Law
public import GelfondSarnak.Fourier.TentIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! # Choosing common centres for products of circle tents -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Fourier MeasureTheory Set
open scoped BigOperators

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [volume_eq_haar]
  infer_instance

/-- Paper: b:sp-upperdraw. The product weight is independent of every later polynomial argument. -/
def tentWeight {m B : ℕ} (rho : ℝ) (c : Fin m → ℝ)
    (u : Fin m → UnitAddCircle) (p : Fin B) : ℝ :=
  ∏ j, circleTent rho (((p.val : ℝ) * c j : ℝ) - u j)

/-- Paper: b:sp-lowerdraw. A single circle tent used as a finite sampling weight. -/
def singleTentWeight {B : ℕ} (rho v : ℝ) (u : UnitAddCircle) (p : Fin B) : ℝ :=
  circleTent rho (((p.val : ℝ) * v : ℝ) - u)

/-- Paper: b:sp-upperdraw. -/
theorem tentWeight_nonneg {m B : ℕ} (rho : ℝ) (c : Fin m → ℝ)
    (u : Fin m → UnitAddCircle) (p : Fin B) : 0 ≤ tentWeight rho c u p :=
  Finset.prod_nonneg (fun _ _ => circleTent_nonneg _ _)

/-- Paper: b:sp-upperdraw. -/
theorem tentWeight_le_one {m B : ℕ} {rho : ℝ} (hrho : 0 < rho) (c : Fin m → ℝ)
    (u : Fin m → UnitAddCircle) (p : Fin B) : tentWeight rho c u p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => circleTent_nonneg _ _)
    (fun _ _ => circleTent_le_one hrho _)

/-- Paper: b:sp-upperdraw. -/
theorem continuous_tentWeight {m B : ℕ} (rho : ℝ) (c : Fin m → ℝ) (p : Fin B) :
    Continuous (fun u : Fin m → UnitAddCircle => tentWeight rho c u p) := by
  apply continuous_finset_prod
  intro j hj
  apply (continuous_circleTent rho).comp
  fun_prop

/-- Paper: b:sp-upperdraw. -/
theorem continuous_weightMean_tentWeight {m B : ℕ} (rho : ℝ) (c : Fin m → ℝ) :
    Continuous (fun u : Fin m → UnitAddCircle => weightMean (B := B) (tentWeight rho c u)) := by
  apply Continuous.const_mul
  apply continuous_finset_sum
  intro p hp
  exact continuous_tentWeight rho c p

/-- Paper: b:sp-upperdraw. Independent Haar centres have exact product mean. -/
theorem integral_tentWeight {m B : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (hrhoHalf : rho ≤ 1 / 2) (c : Fin m → ℝ) (p : Fin B) :
    (∫ u : Fin m → UnitAddCircle, tentWeight rho c u p) = rho ^ m := by
  unfold tentWeight
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (x : UnitAddCircle) => circleTent rho (((p.val : ℝ) * c j : ℝ) - x))]
  simp_rw [integral_sub_left_eq_self, integral_circleTent hrho hrhoHalf]
  simp

/-- Paper: b:sp-upperdraw. Averaging the finite mean over all centres gives `rho^m`. -/
theorem integral_weightMean_tentWeight {m B : ℕ} (hB : 0 < B) {rho : ℝ}
    (hrho : 0 < rho) (hrhoHalf : rho ≤ 1 / 2) (c : Fin m → ℝ) :
    (∫ u : Fin m → UnitAddCircle, weightMean (B := B) (tentWeight rho c u)) = rho ^ m := by
  unfold weightMean
  rw [integral_const_mul, integral_finset_sum]
  · simp_rw [integral_tentWeight hrho hrhoHalf]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hB.ne'), one_mul]
  · intro p hp
    exact (continuous_tentWeight rho c p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Paper: b:sp-upperdraw. A common vector of centres attains at least the Haar mean. -/
theorem exists_tentCentres {m B : ℕ} (hB : 0 < B) {rho : ℝ}
    (hrho : 0 < rho) (hrhoHalf : rho ≤ 1 / 2) (c : Fin m → ℝ) :
    ∃ u : Fin m → UnitAddCircle, rho ^ m ≤ weightMean (B := B) (tentWeight rho c u) := by
  let f : (Fin m → UnitAddCircle) → ℝ := fun u => weightMean (B := B) (tentWeight rho c u)
  have hf : Continuous f := continuous_weightMean_tentWeight rho c
  obtain ⟨u, hu, hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hf.continuousOn
  refine ⟨u, ?_⟩
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : (∫ v, f v) ≤ f u := by
    have h := integral_mono hi (integrable_const (f u)) (fun v => hmax (mem_univ v))
    simpa using h
  exact (integral_weightMean_tentWeight hB hrho hrhoHalf c).symm.trans_le hle

/-- Paper: b:sp-lowerdraw. The single-centre specialization has normalizer at least `rho`. -/
theorem exists_tentCentre {B : ℕ} (hB : 0 < B) {rho : ℝ}
    (hrho : 0 < rho) (hrhoHalf : rho ≤ 1 / 2) (v : ℝ) :
    ∃ u : UnitAddCircle, rho ≤ weightMean (B := B) (singleTentWeight rho v u) := by
  obtain ⟨u, hu⟩ := exists_tentCentres hB hrho hrhoHalf (fun _ : Fin 1 => v)
  refine ⟨u 0, ?_⟩
  simpa [weightMean, tentWeight, singleTentWeight] using hu

end GelfondSarnak.Drawing
