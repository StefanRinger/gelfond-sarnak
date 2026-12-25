import GelfondSarnak.SpectralGap.WitRadius
import GelfondSarnak.SpectralGap.WitCyclotomic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The incidence polynomial, its roots and the cyclotomic Fourier matrices

Glue between the matrix statements of the periodic test and the polynomial statements of
e:degree and e:nonunit-zero-test.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial
open scoped BigOperators Matrix ComplexConjugate

variable {d : ℕ}

/-- The rational incidence polynomial. -/
def witP (σ : Substitution (Fin d)) : ℚ[X] := (rationalIncidence σ).charpoly

theorem witP_monic (σ : Substitution (Fin d)) : (witP σ).Monic := Matrix.charpoly_monic _

theorem witP_natDegree (σ : Substitution (Fin d)) : (witP σ).natDegree = d := by
  rw [witP, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem witComplex_eq_map (σ : Substitution (Fin d)) :
    complexIncidence σ = (rationalIncidence σ).map (algebraMap ℚ ℂ) := by
  ext i j; simp [complexIncidence, rationalIncidence]

theorem witCharpoly_complex (σ : Substitution (Fin d)) :
    (complexIncidence σ).charpoly = (witP σ).map (algebraMap ℚ ℂ) := by
  rw [witComplex_eq_map, Matrix.charpoly_map, witP]

theorem witMem_roots (σ : Substitution (Fin d)) (α : ℂ) :
    α ∈ incidenceRoots σ ↔ aeval α (witP σ) = 0 := by
  rw [incidenceRoots, Multiset.mem_toFinset, witCharpoly_complex,
    mem_roots (Polynomial.map_ne_zero (witP_monic σ).ne_zero), IsRoot.def, eval_map_algebraMap]

theorem witSpectrum_iff (σ : Substitution (Fin d)) (ν : ℂ) :
    ν ∈ spectrum ℂ (complexIncidence σ) ↔ aeval ν (witP σ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, witCharpoly_complex, IsRoot.def,
    eval_map_algebraMap]

/-- An eigenvalue with a nonzero eigenvector lies in the spectrum. -/
theorem witSpectrum_of_eigen (B : Matrix (Fin d) (Fin d) ℂ) (ν : ℂ) (w : Fin d → ℂ)
    (hw : w ≠ 0) (h : B *ᵥ w = ν • w) : ν ∈ spectrum ℂ B := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, h, sub_self]

theorem witPerron_root (σ : Substitution (Fin d)) (hd : 0 < d) (θ : ℝ)
    (hθ : IsPositivePerronValue σ θ) :
    aeval (θ : ℂ) (witP σ) = 0 := by
  obtain ⟨-, v, hv, hev⟩ := hθ
  rw [← witSpectrum_iff]
  refine witSpectrum_of_eigen _ _ (fun i => (v i : ℂ)) ?_ ?_
  · intro h
    have := congrFun h ⟨0, hd⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (hv _).ne' this
  · funext i
    have := congrFun hev i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
    simp only [complexIncidence, Matrix.map_apply]
    exact_mod_cast this

theorem witCoeff_zero (σ : Substitution (Fin d)) :
    |(witP σ).coeff 0| = |(rationalIncidence σ).det| := by
  rw [Matrix.det_eq_sign_charpoly_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    witP]

theorem witDet_int (σ : Substitution (Fin d)) :
    ∃ k : ℤ, (rationalIncidence σ).det = k := by
  refine ⟨((incidenceMatrix σ).map (Nat.cast : ℕ → ℤ)).det, ?_⟩
  have : rationalIncidence σ = ((incidenceMatrix σ).map (Nat.cast : ℕ → ℤ)).map
      (Int.castRingHom ℚ) := by
    ext i j; simp [rationalIncidence]
  rw [this]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).symm

theorem witDet_ne_zero (σ : Substitution (Fin d)) (hd : 2 ≤ d) (hirr : IrreducibleIncidence σ) :
    (rationalIncidence σ).det ≠ 0 := by
  intro h0
  have hc : (witP σ).coeff 0 = 0 := by
    have := witCoeff_zero σ
    rw [h0, abs_zero, abs_eq_zero] at this
    exact this
  obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hc
  have hirr' : Irreducible (witP σ) := hirr
  rcases hirr'.isUnit_or_isUnit hQ with h | h
  · exact not_isUnit_X h
  · have h1 := congrArg natDegree hQ
    rw [natDegree_mul X_ne_zero h.ne_zero, natDegree_X, natDegree_eq_zero_of_isUnit h,
      witP_natDegree] at h1
    omega

theorem witRoot_ne_zero (σ : Substitution (Fin d)) (hd : 2 ≤ d) (hirr : IrreducibleIncidence σ)
    (α : ℂ) (hα : aeval α (witP σ) = 0) : α ≠ 0 := by
  intro h
  rw [h, aeval_def, eval₂_at_zero] at hα
  have hc : (witP σ).coeff 0 = 0 := (algebraMap ℚ ℂ).injective (by rw [hα, map_zero])
  apply witDet_ne_zero σ hd hirr
  have := witCoeff_zero σ
  rw [hc, abs_zero, eq_comm, abs_eq_zero] at this
  exact this

theorem witWordFourier_ones {A : Type*} [Fintype A] [DecidableEq A] (w : List A) (k : A) :
    wordFourier (fun _ => (1 : ℂ)) w k = (w.count k : ℂ) := by
  induction w with
  | nil => simp [wordFourier]
  | cons a w ih =>
    rw [wordFourier, ih, one_mul, List.count_cons]
    by_cases h : a = k <;> simp [h, add_comm]

theorem witB_zero (σ : Substitution (Fin d)) :
    additiveFourierProduct σ 1 0 = complexIncidence σ := by
  ext i k
  simp only [additiveFourierProduct, iterateSubstitution_one, Pi.zero_apply, fourier_eval_zero]
  change wordFourier (fun _ => (1 : ℂ)) (σ i) k = _
  rw [witWordFourier_ones]
  simp [complexIncidence, incidenceMatrix]

theorem witPhase_mem (ℓ : ℕ) [NeZero ℓ] (x : ZMod ℓ) :
    (fourier 1 (ZMod.toAddCircle x : FrequencyCircle) : ℂ) ∈ witCyc ℓ := by
  rw [witPhase_eq, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : Complex.exp (2 * Real.pi * Complex.I * x.val / ℓ) = witZeta ℓ ^ x.val := by
    rw [witZeta, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [h]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _

theorem witEntries_mem (σ : Substitution (Fin d)) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (a : Fin d → ZMod ℓ) (i k : Fin d) :
    additiveFourierProduct σ n (witPoint a) i k ∈ witCyc ℓ := by
  change wordFourier (fun b => (fourier 1 (witPoint a b) : ℂ)) (iterateSubstitution σ n i) k ∈ _
  generalize iterateSubstitution σ n i = w
  induction w with
  | nil => exact zero_mem _
  | cons b w ih =>
    refine add_mem ?_ (mul_mem (witPhase_mem ℓ (a b)) ih)
    split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- Removing the eigenvalue one from the characteristic polynomial over a subfield. -/
theorem witCharpoly_factor (K : IntermediateField ℚ ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ i k, B i k ∈ K) (h1 : (1 : ℂ) ∈ spectrum ℂ B) (ν : ℂ) (hν : ν ∈ spectrum ℂ B)
    (hν1 : ν ≠ 1) (hd : 1 ≤ d) :
    ∃ R : ℂ[X], (∀ n, R.coeff n ∈ K) ∧ R ≠ 0 ∧ R.natDegree < d ∧ R.eval ν = 0 := by
  set BK : Matrix (Fin d) (Fin d) K := fun i k => ⟨B i k, hB i k⟩ with hBK
  have hmap : B = BK.map (algebraMap K ℂ) := by ext i k; rfl
  have hchar : B.charpoly = BK.charpoly.map (algebraMap K ℂ) := by
    rw [hmap, Matrix.charpoly_map]
  have hroot1 : IsRoot BK.charpoly 1 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, IsRoot.def, eval_map_algebraMap] at h1
    rw [IsRoot.def]
    apply (algebraMap K ℂ).injective
    rw [map_zero, ← h1, aeval_def, eval₂_at_one]
  set RK := BK.charpoly /ₘ (X - C 1) with hRK
  have hfac : (X - C 1) * RK = BK.charpoly := mul_divByMonic_eq_iff_isRoot.mpr hroot1
  have hRKmon : RK.Monic :=
    (monic_X_sub_C (1 : K)).of_mul_monic_left (by rw [hfac]; exact BK.charpoly_monic)
  have hRKdeg : RK.natDegree = d - 1 := by
    rw [hRK, natDegree_divByMonic _ (monic_X_sub_C 1), Matrix.charpoly_natDegree_eq_dim,
      natDegree_X_sub_C, Fintype.card_fin]
  refine ⟨RK.map (algebraMap K ℂ), fun n => by rw [coeff_map]; exact (RK.coeff n).2,
    (hRKmon.map _).ne_zero, by rw [natDegree_map, hRKdeg]; omega, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, ← hfac, Polynomial.map_mul, IsRoot.def,
    eval_mul] at hν
  have : eval ν (Polynomial.map (algebraMap K ℂ) (X - C 1)) ≠ 0 := by
    simp [sub_eq_zero, hν1]
  exact (mul_eq_zero.mp hν).resolve_left this

end GelfondSarnak.Spectral
