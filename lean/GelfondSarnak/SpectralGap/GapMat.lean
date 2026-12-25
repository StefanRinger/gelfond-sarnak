import GelfondSarnak.SpectralGap.GapFamBase
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Positive semidefinite `d × d` matrices

Paper: e:overlap-lemma. Elementary facts about positive matrices used in the overlap lemma:
a factorization `A = Xᴴ X`, and `0 ≤ tr(A B) ≤ tr A · tr B` for positive `A, B`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ}

/-- Positive semidefinite matrices, as a quadratic form condition. -/
def GapMatPSD (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin d → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re

theorem gapF2_mul_le (X Y : Matrix (Fin d) (Fin d) ℂ) : gapF2 (X * Y) ≤ gapF2 X * gapF2 Y := by
  unfold gapF2
  have h : ∀ i j, ‖(X * Y) i j‖ ^ 2 ≤ (∑ k, ‖X i k‖ ^ 2) * ∑ k, ‖Y k j‖ ^ 2 := by
    intro i j
    rw [Matrix.mul_apply]
    calc ‖∑ k, X i k * Y k j‖ ^ 2 ≤ (∑ k, ‖X i k‖ * ‖Y k j‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ i, ∑ j, ‖(X * Y) i j‖ ^ 2 ≤ ∑ i, ∑ j, (∑ k, ‖X i k‖ ^ 2) * ∑ k, ‖Y k j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (∑ i, ∑ k, ‖X i k‖ ^ 2) * ∑ j, ∑ k, ‖Y k j‖ ^ 2 := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm (f := fun j k => ‖Y k j‖ ^ 2)]

theorem gap_mat_factor {A : Matrix (Fin d) (Fin d) ℂ} (hA : GapMatPSD A) :
    ∃ X : Matrix (Fin d) (Fin d) ℂ, A = Xᴴ * X := by
  obtain ⟨hH, hq⟩ := hA
  have hev : ∀ i, 0 ≤ hH.eigenvalues i := fun i => by
    rw [hH.eigenvalues_eq]; exact hq _
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D : Matrix (Fin d) (Fin d) ℂ := diagonal fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  refine ⟨D * star U, ?_⟩
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hDD : Dᴴ * D = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simp only [D, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext i
    simp only [Pi.star_apply, Function.comp_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev i)]; rfl
  rw [conjTranspose_mul, show (star U)ᴴ = U from star_star U, Matrix.mul_assoc,
    ← Matrix.mul_assoc Dᴴ, hDD, ← Matrix.mul_assoc]
  exact hs

theorem gap_trace_mul_eq {A B : Matrix (Fin d) (Fin d) ℂ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : A = Xᴴ * X) (hY : B = Yᴴ * Y) : (Matrix.trace (A * B)).re = gapF2 (Y * Xᴴ) := by
  rw [← gapF2_eq_trace', hX, hY, conjTranspose_mul, conjTranspose_conjTranspose]
  have : Xᴴ * X * (Yᴴ * Y) = Xᴴ * (X * Yᴴ * Y) := by simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Paper: e:overlap-lemma. `tr(A B) ≥ 0` for positive matrices. -/
theorem gap_trace_mul_nonneg {A B : Matrix (Fin d) (Fin d) ℂ} (hA : GapMatPSD A)
    (hB : GapMatPSD B) : 0 ≤ (Matrix.trace (A * B)).re := by
  obtain ⟨X, hX⟩ := gap_mat_factor hA
  obtain ⟨Y, hY⟩ := gap_mat_factor hB
  rw [gap_trace_mul_eq hX hY]; exact gapF2_nonneg _

theorem gapF2_conjTranspose (X : Matrix (Fin d) (Fin d) ℂ) : gapF2 Xᴴ = gapF2 X := by
  unfold gapF2
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

/-- Paper: e:overlap-lemma. `tr(A B) ≤ tr A · tr B` for positive matrices. -/
theorem gap_trace_mul_le {A B : Matrix (Fin d) (Fin d) ℂ} (hA : GapMatPSD A)
    (hB : GapMatPSD B) :
    (Matrix.trace (A * B)).re ≤ (Matrix.trace A).re * (Matrix.trace B).re := by
  obtain ⟨X, hX⟩ := gap_mat_factor hA
  obtain ⟨Y, hY⟩ := gap_mat_factor hB
  rw [gap_trace_mul_eq hX hY, hX, hY, gapF2_eq_trace', gapF2_eq_trace', mul_comm]
  exact (gapF2_mul_le _ _).trans (le_of_eq (by rw [gapF2_conjTranspose]))

theorem gap_trace_re_nonneg_of_psd {A : Matrix (Fin d) (Fin d) ℂ} (hA : GapMatPSD A) :
    0 ≤ (Matrix.trace A).re := by
  obtain ⟨X, hX⟩ := gap_mat_factor hA
  rw [hX, gapF2_eq_trace']; exact gapF2_nonneg _

/-- The zero block of a positive kernel is a positive matrix. -/
theorem gapMatPSD_of_kernel {β : Type*} {F : β → β → Matrix (Fin d) (Fin d) ℂ}
    (h : GapPSD (fun p q : β × Fin d => F p.1 q.1 p.2 q.2)) (b : β) : GapMatPSD (F b b) := by
  classical
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    rw [conjTranspose_apply, h.herm (b, j) (b, i)]
    simp
  · have hs := h (Finset.univ.map ⟨fun i : Fin d => (b, i), fun i j hij => by
      simpa using hij⟩) (fun p => x p.2)
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at hs
    have : star x ⬝ᵥ (F b b *ᵥ x) =
        ∑ i, ∑ j, conj (x i) * F b b i j * x j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [this]
    exact (Complex.nonneg_iff.1 hs).1

theorem gapMatPSD_conj (A B : Matrix (Fin d) (Fin d) ℂ) (hA : GapMatPSD A) :
    GapMatPSD (Bᴴ * A * B) := by
  obtain ⟨X, hX⟩ := gap_mat_factor hA
  have : Bᴴ * A * B = (X * B)ᴴ * (X * B) := by
    rw [hX, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [this]
  refine ⟨isHermitian_conjTranspose_mul_self _, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have : star ((X * B) *ᵥ x) ⬝ᵥ ((X * B) *ᵥ x) = ∑ i, ((‖((X * B) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.conj_mul']; push_cast; rfl
  rw [this, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simp only [Complex.ofReal_re]; positivity

theorem gapMatPSD_smul {A : Matrix (Fin d) (Fin d) ℂ} (hA : GapMatPSD A) {c : ℝ} (hc : 0 ≤ c) :
    GapMatPSD (c • A) := by
  refine ⟨?_, fun x => ?_⟩
  · exact IsHermitian.smul hA.1 (IsSelfAdjoint.all c)
  · rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg hc (hA.2 x)

end GelfondSarnak.Spectral
