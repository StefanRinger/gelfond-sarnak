module

public import GelfondSarnak.Geometry.CommonModulus

@[expose] public section

/-! # Exact residue identities for the selected and foreign lower windows -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open scoped BigOperators

/-- Paper: b:mb-residue. Divisibility is the exact criterion needed to erase a foreign rational
residue. -/
theorem circleNorm_nat_quotient_zero {D T : ℕ} (hT : 0 < T) (hdiv : T ∣ D) :
    circleNorm ((D : ℝ) / T) = 0 := by
  apply (circleNorm_eq_zero_iff _).mpr
  refine ⟨(D / T : ℕ), ?_⟩
  rw [Int.cast_natCast, Nat.cast_div hdiv (by exact_mod_cast hT.ne')]

/-- Paper: b:mb-residue. Every divisor of a foreign bottom modulus has zero step residue. -/
theorem foreign_step_residue {D M T : ℕ} (hT : 0 < T) (hTM : T ∣ M) (hMD : M ∣ D) :
    circleNorm ((D : ℝ) / T) = 0 := circleNorm_nat_quotient_zero hT (hTM.trans hMD)

/-- Paper: b:mb-residue. The inverse multiplier leaves precisely the desired selected-base residue.
-/
theorem selected_step_residue {Mstar f R L T : ℕ} (hf : 0 < f) (hR : 0 < R)
    (hL : 0 < L) (hT : 0 < T) (hRM : R ∣ Mstar) (hTM : T ∣ Mstar)
    (hmod : Nat.ModEq R (L * f) 1) :
    circleNorm (((L * (Mstar * f) / R : ℕ) : ℝ) / T -
      ((Mstar / T : ℕ) : ℝ) / R) = 0 := by
  obtain ⟨k, hk⟩ := inverse_multiplier_eq hf hL hmod
  have hdiv : R ∣ L * (Mstar * f) :=
    (hRM.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have hRreal : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hTreal : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hreal : (L : ℝ) * f = 1 + (R : ℝ) * k := by exact_mod_cast hk
  apply (circleNorm_eq_zero_iff _).mpr
  refine ⟨((Mstar / T) * k : ℕ), ?_⟩
  rw [Nat.cast_div hdiv hRreal, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_div hTM hTreal]
  push_cast
  rw [Nat.cast_div hTM hTreal]
  field_simp
  linear_combination (Mstar : ℝ) * hreal

/-- Paper: b:mb-residue. The selected rational identity is unchanged when the common multiple is
supplied as its exact quotient. -/
theorem selected_lcm_step_residue {ι : Type*} [Fintype ι]
    (M : ι → ℕ) (hM : ∀ i, 0 < M i) (star : ι) {R L T : ℕ}
    (hR : 0 < R) (hL : 0 < L) (hT : 0 < T) (hRM : R ∣ M star) (hTM : T ∣ M star)
    (hmod : Nat.ModEq R (L * (bottomLCM M / M star)) 1) :
    circleNorm (((L * bottomLCM M / R : ℕ) : ℝ) / T -
      ((M star / T : ℕ) : ℝ) / R) = 0 := by
  have hf : 0 < bottomLCM M / M star :=
    Nat.div_pos (Nat.le_of_dvd (bottomLCM_pos M hM) (bottom_dvd_lcm M star)) (hM star)
  have h := selected_step_residue hf hR hL hT hRM hTM hmod
  simpa only [Nat.mul_div_cancel' (bottom_dvd_lcm M star)] using h

/-- Paper: b:mb-commonmodulus. The least common multiple is bounded by the product of the finitely
many lower moduli. -/
theorem bottomLCM_le_prod {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) : bottomLCM M ≤ ∏ i, M i := by
  apply Nat.le_of_dvd (Finset.prod_pos (fun i _ => hM i))
  exact Finset.lcm_dvd_prod _ _

/-- Paper: b:mb-commonmodulus. Multiplying by the positive inverse costs at most one copy of `R`. -/
theorem common_modulus_size {ι : Type*} [Fintype ι] (M : ι → ℕ)
    (hM : ∀ i, 0 < M i) {L R : ℕ} (hLR : L ≤ R) :
    L * bottomLCM M ≤ R * ∏ i, M i := Nat.mul_le_mul hLR (bottomLCM_le_prod M hM)

/-- Paper: b:mb-weightcoordinates. The exact prefactor relation used in the translated row
calculation. -/
theorem translation_prefactor_identity {R D M0 b u : ℕ} (hR : 0 < R) (hD : 0 < D)
    (hM0 : M0 = R * D) (i : ℕ) :
    (b : ℝ) * u * ((b * D * u : ℕ) : ℝ) ^ i =
      (R : ℝ) * ((b * D * u : ℕ) : ℝ) ^ (i + 1) / M0 := by
  rw [hM0, pow_succ]
  push_cast
  field_simp

end GelfondSarnak.TestGeometry
