module

public import GelfondSarnak.Drawing.Upper.Spectral
public import GelfondSarnak.Fourier.TentTail

@[expose] public section

/-! # Tent Fourier bounds along arbitrary finite real phases -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Fourier Drawing
open scoped BigOperators

/-- A finite average with a real phase that need not be linear in the integer index. -/
def phaseSampleMean {L : ℕ} (phase : Fin L → ℝ) (H : Fin L → ℂ) (xi : ℝ) : ℂ :=
  sampleMean (fun p => H p * e (xi * phase p))

/-- Paper: `b:sp-step`, shifting the Fourier parameter commutes with the fixed sampled phase. -/
theorem phaseSampleMean_twist {L : ℕ} (phase : Fin L → ℝ) (H : Fin L → ℂ) (xi zeta : ℝ) :
    phaseSampleMean phase (fun p => H p * e (xi * phase p)) zeta =
      phaseSampleMean phase H (xi + zeta) := by
  unfold phaseSampleMean sampleMean
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [add_mul, e_add]
  ring

/-- Paper: `b:sp-step`, a circle Fourier mode is the corresponding real-phase twist. -/
theorem fourier_phase_mean {L : ℕ} (phase : Fin L → ℝ) (H : Fin L → ℂ) (v : ℝ) (n : ℤ) :
    sampleMean (fun p => fourier n ((v * phase p : ℝ) : UnitAddCircle) * H p) =
      phaseSampleMean phase H ((n : ℝ) * v) := by
  unfold phaseSampleMean sampleMean
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [fourier_real_argument]
  rw [mul_comm (e _)]
  congr 2
  ring

/-- Paper: `b:sp-step`, absolute Fourier mass one preserves every bound on twists by the same
sampled phase. -/
theorem phase_spectral_weight_bound {L : ℕ} (a : ℤ → ℂ) (K : UnitAddCircle → ℂ)
    (hseries : ∀ x, HasSum (fun n : ℤ => a n * fourier n x) (K x))
    (hmass : HasSum (fun n : ℤ => ‖a n‖) 1)
    (phase : Fin L → ℝ) (v : ℝ) (H : Fin L → ℂ) (C : ℝ)
    (hbound : ∀ xi : ℝ, ‖phaseSampleMean phase H xi‖ ≤ C) :
    ‖sampleMean (fun p => K ((v * phase p : ℝ) : UnitAddCircle) * H p)‖ ≤ C := by
  have hsum : HasSum
      (fun n : ℤ => ∑ p : Fin L, (a n * fourier n ((v * phase p : ℝ) : UnitAddCircle)) * H p)
      (∑ p : Fin L, K ((v * phase p : ℝ) : UnitAddCircle) * H p) :=
    hasSum_sum (fun p _ => (hseries ((v * phase p : ℝ) : UnitAddCircle)).mul_right (H p))
  have hmode (n : ℤ) : (L : ℂ)⁻¹ *
      (∑ p : Fin L, (a n * fourier n ((v * phase p : ℝ) : UnitAddCircle)) * H p) =
      a n * phaseSampleMean phase H ((n : ℝ) * v) := by
    rw [← fourier_phase_mean phase H v n]
    unfold sampleMean
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  have hfinal : HasSum (fun n : ℤ => a n * phaseSampleMean phase H ((n : ℝ) * v))
      (sampleMean (fun p => K ((v * phase p : ℝ) : UnitAddCircle) * H p)) :=
    (hsum.mul_left (L : ℂ)⁻¹).congr_fun (fun n => (hmode n).symm)
  have hmassC : HasSum (fun n : ℤ => ‖a n‖ * C) C := by
    simpa only [one_mul] using hmass.mul_right C
  apply hfinal.norm_le_of_bounded hmassC
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)

/-- Paper: `b:sp-step`, a product of genuine tent kernels along the same monomial phase has no
Fourier-mass loss. -/
theorem phase_tent_product_bound {m L : ℕ} {rho : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (phase : Fin L → ℝ) (c : Fin m → ℝ) (H : Fin L → ℂ) (C : ℝ)
    (hbound : ∀ xi : ℝ, ‖phaseSampleMean phase H xi‖ ≤ C) :
    ‖sampleMean (fun p => (∏ j, (circleTent rho ((c j * phase p : ℝ) : UnitAddCircle) : ℂ)) * H p)‖ ≤ C := by
  have hmass : HasSum (fun n : ℤ => ‖(tentCoefficient rho n : ℂ)‖) 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentCoefficient_nonneg hrho _)]
      using hasSum_tentCoefficient_one hrho hhalf
  induction m generalizing H with
  | zero =>
    simpa [phaseSampleMean] using hbound 0
  | succ m ih =>
    let tailWeight (p : Fin L) : ℂ :=
      ∏ j : Fin m, (circleTent rho ((c j.succ * phase p : ℝ) : UnitAddCircle) : ℂ)
    have htail (xi : ℝ) : ‖phaseSampleMean phase (fun p => tailWeight p * H p) xi‖ ≤ C := by
      have hh := ih (fun j => c j.succ) (fun p => H p * e (xi * phase p))
        (fun zeta => by rw [phaseSampleMean_twist]; exact hbound _)
      simpa only [phaseSampleMean, tailWeight, mul_assoc] using hh
    have hh := phase_spectral_weight_bound (fun n => (tentCoefficient rho n : ℂ))
      (fun x => (circleTent rho x : ℂ)) (hasSum_circleTent hrho hhalf) hmass
      phase (c 0) (fun p => tailWeight p * H p) C htail
    simpa only [Fin.prod_univ_succ, tailWeight, mul_assoc] using hh

/-- Paper: `b:sp-step`, the norm of an actual normalized finite average is bounded by the common
pointwise bound. -/
theorem norm_sampleMean_le {L : ℕ} (hL : 0 < L) (H : Fin L → ℂ) (C : ℝ)
    (hH : ∀ p, ‖H p‖ ≤ C) : ‖sampleMean H‖ ≤ C := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  unfold sampleMean
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (L : ℝ)⁻¹ * ∑ p, ‖H p‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (L : ℝ)⁻¹ * ∑ _p : Fin L, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hH p)) (by positivity)
    _ = C := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Paper: `b:sp-step`, the finite tent truncation pays only its actual Fourier coefficient mass. -/
theorem phase_tentPolynomial_bound {L cutoff : ℕ} {rho : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (phase : Fin L → ℝ) (v : ℝ) (H : Fin L → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℤ, |n| ≤ cutoff → ‖phaseSampleMean phase H ((n : ℝ) * v)‖ ≤ C) :
    ‖sampleMean (fun p => tentPolynomial rho cutoff ((v * phase p : ℝ) : UnitAddCircle) * H p)‖ ≤ C := by
  have heq : sampleMean (fun p => tentPolynomial rho cutoff ((v * phase p : ℝ) : UnitAddCircle) * H p) =
      ∑ n ∈ Finset.Icc (-(cutoff : ℤ)) cutoff,
        (tentCoefficient rho n : ℂ) * phaseSampleMean phase H ((n : ℝ) * v) := by
    simp only [tentPolynomial, sampleMean, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    have hh := fourier_phase_mean phase H v n
    unfold sampleMean at hh
    rw [← hh]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [heq]
  calc
    _ ≤ ∑ n ∈ Finset.Icc (-(cutoff : ℤ)) cutoff,
        ‖(tentCoefficient rho n : ℂ) * phaseSampleMean phase H ((n : ℝ) * v)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc (-(cutoff : ℤ)) cutoff, tentCoefficient rho n * C := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tentCoefficient_nonneg hrho n)]
      exact mul_le_mul_of_nonneg_left (hbound n (abs_le.2 (Finset.mem_Icc.1 hn)))
        (tentCoefficient_nonneg hrho n)
    _ = (∑ n ∈ Finset.Icc (-(cutoff : ℤ)) cutoff, tentCoefficient rho n) * C :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (sum_tentCoefficient_le_one hrho hhalf (Finset.Icc (-(cutoff : ℤ)) cutoff)) hC

/-- Paper: `b:sp-step`, the root's single genuine tent has the required quantitative truncation
error. -/
theorem phase_single_tent_bound {L cutoff : ℕ} (hL : 0 < L) (hcutoff : 1 ≤ cutoff)
    {rho : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (phase : Fin L → ℝ) (v : ℝ) (H : Fin L → ℂ) (hH : ∀ p, ‖H p‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℤ, |n| ≤ cutoff → ‖phaseSampleMean phase H ((n : ℝ) * v)‖ ≤ C) :
    ‖sampleMean (fun p => (circleTent rho ((v * phase p : ℝ) : UnitAddCircle) : ℂ) * H p)‖ ≤
      C + 2 / (rho * cutoff) := by
  have happrox : ‖sampleMean (fun p =>
      ((circleTent rho ((v * phase p : ℝ) : UnitAddCircle) : ℂ) -
        tentPolynomial rho cutoff ((v * phase p : ℝ) : UnitAddCircle)) * H p)‖ ≤ 2 / (rho * cutoff) := by
    apply norm_sampleMean_le hL
    intro p
    rw [norm_mul]
    exact (mul_le_mul (norm_circleTent_sub_polynomial hrho hhalf cutoff hcutoff _) (hH p)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have heq : sampleMean (fun p => (circleTent rho ((v * phase p : ℝ) : UnitAddCircle) : ℂ) * H p) =
      sampleMean (fun p => tentPolynomial rho cutoff ((v * phase p : ℝ) : UnitAddCircle) * H p) +
      sampleMean (fun p => ((circleTent rho ((v * phase p : ℝ) : UnitAddCircle) : ℂ) -
        tentPolynomial rho cutoff ((v * phase p : ℝ) : UnitAddCircle)) * H p) := by
    unfold sampleMean
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [heq]
  exact (norm_add_le _ _).trans
    (add_le_add (phase_tentPolynomial_bound hrho hhalf phase v H C hC hbound) happrox)

end GelfondSarnak.Parameters
