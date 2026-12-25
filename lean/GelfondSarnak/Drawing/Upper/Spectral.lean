module

public import GelfondSarnak.Drawing.Upper.Support

@[expose] public section

/-! # Absolutely summable Fourier kernels preserve linear exponential-sum bounds -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Fourier AddCircle
open scoped BigOperators

/-- Paper: b:sp-upperdraw. The uniform complex average on `[B]`. -/
def sampleMean {B : ℕ} (H : Fin B → ℂ) : ℂ := (B : ℂ)⁻¹ * ∑ p, H p

/-- Paper: b:sp-upperdraw. Uniform averages twisted by arbitrary real linear phases. -/
def linearSampleMean {B : ℕ} (H : Fin B → ℂ) (xi : ℝ) : ℂ :=
  sampleMean (fun p => H p * e (xi * p.val))

/-- Paper: b:sp-upperdraw. The supremum over all linear twists in the paper. -/
def linearPeak {B : ℕ} (H : Fin B → ℂ) : ℝ := ⨆ xi : ℝ, ‖linearSampleMean H xi‖

/-- Paper: b:sp-upperdraw. The linear supremum is bounded by the uniform mean absolute value. -/
theorem linearSampleMean_bounded {B : ℕ} (H : Fin B → ℂ) :
    BddAbove (Set.range (fun xi : ℝ => ‖linearSampleMean H xi‖)) := by
  refine ⟨‖(B : ℂ)⁻¹‖ * ∑ p, ‖H p‖, ?_⟩
  rintro _ ⟨xi, rfl⟩
  unfold linearSampleMean sampleMean
  dsimp only
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖∑ p, H p * e (xi * p.val)‖ ≤ ∑ p, ‖H p * e (xi * p.val)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, norm_e, mul_one]

/-- Paper: b:sp-upperdraw. -/
theorem linearSampleMean_le_peak {B : ℕ} (H : Fin B → ℂ) (xi : ℝ) :
    ‖linearSampleMean H xi‖ ≤ linearPeak H := le_ciSup (linearSampleMean_bounded H) xi

/-- Paper: b:sp-upperdraw. -/
theorem linearPeak_nonneg {B : ℕ} (H : Fin B → ℂ) : 0 ≤ linearPeak H :=
  (norm_nonneg _).trans (linearSampleMean_le_peak H 0)

/-- Paper: b:sp-upperdraw. Multiplying by a linear phase only shifts the testing frequency. -/
theorem linearSampleMean_twist {B : ℕ} (H : Fin B → ℂ) (xi zeta : ℝ) :
    linearSampleMean (fun p => H p * e (xi * p.val)) zeta =
      linearSampleMean H (xi + zeta) := by
  unfold linearSampleMean sampleMean
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [add_mul, e_add]
  ring

/-- Paper: b:sp-upperdraw. A Fourier mode of a shifted circle sample is a linear phase times a unit
scalar. -/
theorem fourier_sample_mean {B : ℕ} (H : Fin B → ℂ) (v : ℝ) (u : UnitAddCircle) (n : ℤ) :
    sampleMean (fun p => fourier n ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u) * H p) =
      fourier (-n) u * linearSampleMean H ((n : ℝ) * v) := by
  unfold linearSampleMean sampleMean
  dsimp only
  simp_rw [fourier_sub_argument, fourier_real_argument]
  calc
    _ = (B : ℂ)⁻¹ * ∑ p, fourier (-n) u * (H p * e (((n : ℝ) * v) * p.val)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have he : (n : ℝ) * ((p.val : ℝ) * v) = ((n : ℝ) * v) * p.val := by ring
      rw [he]
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Paper: b:sp-upperdraw. Absolute Fourier mass one preserves every uniform linear-phase bound. -/
theorem spectral_weight_bound {B : ℕ} (a : ℤ → ℂ) (K : UnitAddCircle → ℂ)
    (hseries : ∀ x, HasSum (fun n : ℤ => a n * fourier n x) (K x))
    (hmass : HasSum (fun n : ℤ => ‖a n‖) 1)
    (v : ℝ) (u : UnitAddCircle) (H : Fin B → ℂ) (C : ℝ)
    (hbound : ∀ xi : ℝ, ‖linearSampleMean H xi‖ ≤ C) :
    ‖sampleMean (fun p => K ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u) * H p)‖ ≤ C := by
  have hsum : HasSum
      (fun n : ℤ => ∑ p : Fin B, (a n * fourier n ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u)) * H p)
      (∑ p : Fin B, K ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u) * H p) :=
    hasSum_sum (fun p hp => (hseries ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u)).mul_right (H p))
  have hscaled := hsum.mul_left (B : ℂ)⁻¹
  have hmode (n : ℤ) : (B : ℂ)⁻¹ *
      (∑ p : Fin B, (a n * fourier n ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u)) * H p) =
      a n * (fourier (-n) u * linearSampleMean H ((n : ℝ) * v)) := by
    rw [← fourier_sample_mean H v u n]
    unfold sampleMean
    dsimp only
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  have hfinal : HasSum
      (fun n : ℤ => a n * (fourier (-n) u * linearSampleMean H ((n : ℝ) * v)))
      (sampleMean (fun p => K ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u) * H p)) :=
    hscaled.congr_fun (fun n => (hmode n).symm)
  have hmassC : HasSum (fun n : ℤ => ‖a n‖ * C) C := by
    simpa only [one_mul] using hmass.mul_right C
  apply hfinal.norm_le_of_bounded hmassC
  intro n
  have hunit : ‖fourier (-n) u‖ = 1 := Circle.norm_coe _
  rw [norm_mul, norm_mul, hunit, one_mul]
  exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)

/-- Paper: b:sp-upperdraw. Products of such kernels retain Fourier mass at most one. -/
theorem spectral_product_bound (a : ℤ → ℂ) (K : UnitAddCircle → ℂ)
    (hseries : ∀ x, HasSum (fun n : ℤ => a n * fourier n x) (K x))
    (hmass : HasSum (fun n : ℤ => ‖a n‖) 1)
    (m B : ℕ) (c : Fin m → ℝ) (u : Fin m → UnitAddCircle) (H : Fin B → ℂ) (C : ℝ)
    (hbound : ∀ xi : ℝ, ‖linearSampleMean H xi‖ ≤ C) :
    ‖sampleMean (fun p => (∏ j, K ((((p.val : ℝ) * c j : ℝ) : UnitAddCircle) - u j)) * H p)‖ ≤ C := by
  induction m generalizing H with
  | zero =>
    simpa [linearSampleMean, sampleMean] using hbound 0
  | succ m ih =>
    let tailWeight (p : Fin B) : ℂ := ∏ j : Fin m, K ((((p.val : ℝ) * c j.succ : ℝ) : UnitAddCircle) - u j.succ)
    have htail (xi : ℝ) :
        ‖linearSampleMean (fun p => tailWeight p * H p) xi‖ ≤ C := by
      have h := ih (fun j => c j.succ) (fun j => u j.succ)
        (fun p => H p * e (xi * p.val))
        (fun zeta => by rw [linearSampleMean_twist]; exact hbound _)
      simpa only [linearSampleMean, tailWeight, mul_assoc] using h
    have h := spectral_weight_bound a K hseries hmass (c 0) (u 0)
      (fun p => tailWeight p * H p) C htail
    simpa only [Fin.prod_univ_succ, tailWeight, mul_assoc] using h

end GelfondSarnak.Drawing
