import GelfondSarnak.SpectralGap.GapAsm3

/-!
# The iterated symbol is the long Fourier product

Paper: e:period-test (proof). The matrices `gapItMat` produced by iterating the transfer
operator are, at eigencoordinates of real vectors,
`θ^{-qn/2} J⁻¹ B_{qn}(z* + r(P_s y + M^{-qn} P_u X)) J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators ComplexConjugate

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)

/-- Paper: e:period-test (proof). The exact identity for the iterates. -/
theorem gap_mat_identity (hd : 2 ≤ d) (θ : ℝ) (q : ℕ) (zs : GapT d)
    (hz : (incidenceTorusAction σ)^[q] zs = zs) (J : Matrix (Fin d) (Fin d) ℂ) (hJ : IsUnit J)
    (r : ℝ) (Bop : (GapS σ → ℕ) → (GapU σ → ℕ) → Matrix (Fin d) (Fin d) ℂ)
    (hPsi : ∀ V : Fin d → ℝ,
      gapItPsi Bop (fun α : GapS σ => gapXi hirr α.1 (gapOfReal V))
        (fun α : GapU σ => gapXi hirr α.1 (gapOfReal V)) =
      ((gapSθ θ q : ℝ) : ℂ) • (J⁻¹ * additiveFourierProduct σ q (zs + gapPi (r • V)) * J))
    (y : Fin d → ℝ) (n : ℕ) (X : Fin d → ℝ) :
    gapItMat Bop (gapSv σ q) (gapUv σ q) (fun α : GapS σ => gapXi hirr α.1 (gapOfReal y)) n
        (fun α : GapU σ => gapXi hirr α.1 (gapOfReal X)) =
      ((gapSθ θ q ^ n : ℝ) : ℂ) • (J⁻¹ * additiveFourierProduct σ (q * n)
        (zs + gapPi (r • gapRn σ hirr (q * n) y X)) * J) := by
  have hJd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 hJ
  induction n generalizing X with
  | zero =>
      simp only [gapItMat, pow_zero, Nat.mul_zero, additiveFourierProduct_zero, Matrix.mul_one,
        Matrix.nonsing_inv_mul J hJd, Complex.ofReal_one, one_smul]
  | succ n ih =>
      set X' := gapMinv σ hirr q *ᵥ X
      have hx : (fun α : GapU σ => gapUv σ q α * gapXi hirr α.1 (gapOfReal X)) =
          fun α : GapU σ => gapXi hirr α.1 (gapOfReal X') := by
        funext α; rw [gapXi_gapMinv]; rfl
      set V := gapRealIncidence σ ^ (q * n) *ᵥ gapRn σ hirr (q * n + q) y X
      have hVs : (fun α : GapS σ => gapSv σ q α ^ n * gapXi hirr α.1 (gapOfReal y)) =
          fun α : GapS σ => gapXi hirr α.1 (gapOfReal V) := by
        funext α
        rw [gapXi_incidence_gapRn σ hirr hd, if_pos α.2, gapSv, ← pow_mul]
      have hVu : (fun α : GapU σ => gapXi hirr α.1 (gapOfReal X')) =
          fun α : GapU σ => gapXi hirr α.1 (gapOfReal V) := by
        funext α
        rw [gapXi_incidence_gapRn σ hirr hd, if_neg (not_lt.2 α.2.le)]
      have hR : gapRn σ hirr (q * n) y X' = gapRn σ hirr (q * (n + 1)) y X := by
        rw [gapRn_minv σ hirr hd, Nat.mul_succ]
      have hw : zs + gapPi (r • V) = (incidenceTorusAction σ)^[q * n]
          (zs + gapPi (r • gapRn σ hirr (q * (n + 1)) y X)) := by
        rw [gap_iterate_near_periodic σ q n zs hz, Matrix.mulVec_smul, Nat.mul_succ]
      show gapItPsi Bop (fun α => gapSv σ q α ^ n * gapXi hirr α.1 (gapOfReal y))
          (fun α => gapUv σ q α * gapXi hirr α.1 (gapOfReal X)) *
          gapItMat Bop (gapSv σ q) (gapUv σ q) (fun α : GapS σ => gapXi hirr α.1 (gapOfReal y)) n
            (fun α => gapUv σ q α * gapXi hirr α.1 (gapOfReal X)) = _
      rw [hx, ih X', hVs, hVu, hPsi V, hR, hw]
      set w := zs + gapPi (r • gapRn σ hirr (q * (n + 1)) y X)
      rw [show q * (n + 1) = q * n + q from Nat.mul_succ q n, additiveFourierProduct_add σ (q * n) q w]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      · push_cast; ring
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc J (J⁻¹), Matrix.mul_nonsing_inv J hJd, Matrix.one_mul]

end GelfondSarnak.Spectral
