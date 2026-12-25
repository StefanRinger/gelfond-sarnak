import GelfondSarnak.Spectral.IntegerFrequencySeparation
import GelfondSarnak.Spectral.CirclePolynomialLogBound

/-!
# Actual affine restrictions of torus trigonometric polynomials

An integral direction separates the original finite frequencies. One
common integer shift turns every affine restriction into a genuine
one-variable polynomial. The shift has unit modulus and therefore
preserves every pointwise norm, including at zeros.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Polynomial
open scoped BigOperators

/-- The original scalar frequency along an integral direction. -/
def integerLineFrequency {d : ℕ} (v k : Fin d → ℤ) : ℤ := ∑ i, k i * v i

/-- The actual affine circle through a point of the original letter torus. -/
def torusAffineLine {d : ℕ} (v : Fin d → ℤ) (x : Fin d → FrequencyCircle)
    (t : FrequencyCircle) : Fin d → FrequencyCircle := fun i => x i + v i • t

/-- Paper: e:scalar. Finite sums of original circle frequencies
correspond exactly to products of their original Fourier characters. -/
theorem fourier_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (t : FrequencyCircle) : fourier (∑ i ∈ S, f i) t = ∏ i ∈ S, fourier (f i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, fourier_zero, Finset.prod_empty]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, fourier_add, ih]

/-- Paper: e:scalar. Every original torus character restricts to
its exact scalar frequency, with an unchanged unit basepoint factor. -/
theorem torusPhase_affineLine {d : ℕ} (v k : Fin d → ℤ)
    (x : Fin d → FrequencyCircle) (t : FrequencyCircle) :
    torusPhase k (torusAffineLine v x t) =
      torusPhase k x * fourier (integerLineFrequency v k) t := by
  change (∏ i, fourier (k i) (x i + v i • t)) =
    (∏ i, fourier (k i) (x i)) * fourier (∑ i, k i * v i) t
  rw [fourier_finset_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
    mul_zsmul]

/-- Paper: e:scalar. Nonnegative original Fourier frequencies are
ordinary powers of the first circle character. -/
theorem fourier_nat_eq_pow (n : ℕ) (t : FrequencyCircle) :
    fourier (n : ℤ) t = (fourier 1 t) ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, fourier_zero, pow_zero]
  | succ n ih => rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]

/-- Paper: e:scalar. One common integer shift and degree cap
work for every original affine restriction of a fixed finite support. -/
theorem exists_affine_frequency_shift {d : ℕ} (S : Finset (Fin d → ℤ))
    (v : Fin d → ℤ) :
    ∃ M : ℤ, ∃ N : ℕ, ∀ k ∈ S,
      0 ≤ integerLineFrequency v k + M ∧
        (integerLineFrequency v k + M).toNat ≤ N := by
  classical
  have hf : (integerLineFrequency v '' (↑S : Set _)).Finite := S.finite_toSet.image _
  obtain ⟨m, hm⟩ := hf.bddBelow
  obtain ⟨n, hn⟩ := hf.bddAbove
  refine ⟨-m, (n - m).toNat, fun k hk => ?_⟩
  have hmk := hm (Set.mem_image_of_mem _ hk)
  have hnk := hn (Set.mem_image_of_mem _ hk)
  constructor
  · omega
  · apply Int.toNat_le_toNat
    omega

/-- The genuine one-variable polynomial of the actual affine restriction. -/
def affineRestrictionPolynomial {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) (M : ℤ)
    (x : Fin d → FrequencyCircle) : ℂ[X] :=
  ∑ k ∈ S, monomial (integerLineFrequency v k + M).toNat (c k * torusPhase k x)

/-- Paper: e:scalar. The original affine restriction equals its
polynomial representative times the exact unit Fourier shift. -/
theorem affineRestrictionPolynomial_eval {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) (M : ℤ)
    (hshift : ∀ k ∈ S, 0 ≤ integerLineFrequency v k + M)
    (x : Fin d → FrequencyCircle) (t : FrequencyCircle) :
    (affineRestrictionPolynomial S c v M x).eval (fourier 1 t) =
      (∑ k ∈ S, c k * torusPhase k (torusAffineLine v x t)) * fourier M t := by
  simp only [affineRestrictionPolynomial, eval_finset_sum, eval_monomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← fourier_nat_eq_pow, Int.toNat_of_nonneg (hshift k hk), fourier_add,
    torusPhase_affineLine]
  ring

/-- Paper: e:scalar. The shift leaves the full original pointwise
norm unchanged, with no exceptional zero set removed. -/
theorem affineRestrictionPolynomial_norm {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) (M : ℤ)
    (hshift : ∀ k ∈ S, 0 ≤ integerLineFrequency v k + M)
    (x : Fin d → FrequencyCircle) (t : FrequencyCircle) :
    ‖(affineRestrictionPolynomial S c v M x).eval (fourier 1 t)‖ =
      ‖∑ k ∈ S, c k * torusPhase k (torusAffineLine v x t)‖ := by
  rw [affineRestrictionPolynomial_eval S c v M hshift, norm_mul,
    show ‖fourier M t‖ = 1 from Circle.norm_coe _, mul_one]

/-- Paper: e:scalar. The common original frequency cap bounds
the degree of every basepoint polynomial. -/
theorem affineRestrictionPolynomial_degree_le {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) (M : ℤ) (N : ℕ)
    (hdegree : ∀ k ∈ S, (integerLineFrequency v k + M).toNat ≤ N)
    (x : Fin d → FrequencyCircle) :
    (affineRestrictionPolynomial S c v M x).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_monomial_le _).trans (hdegree k hk)

/-- Paper: e:scalar. Separation gives each original coefficient
exactly once in every basepoint polynomial. -/
theorem affineRestrictionPolynomial_coeff {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (v : Fin d → ℤ) (M : ℤ)
    (hsep : Set.InjOn (integerLineFrequency v) (↑S : Set _))
    (hshift : ∀ k ∈ S, 0 ≤ integerLineFrequency v k + M)
    (x : Fin d → FrequencyCircle) (k : Fin d → ℤ) (hk : k ∈ S) :
    (affineRestrictionPolynomial S c v M x).coeff
      (integerLineFrequency v k + M).toNat = c k * torusPhase k x := by
  classical
  simp only [affineRestrictionPolynomial, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l hl hlk
    apply if_neg
    intro he
    have hi : integerLineFrequency v l + M = integerLineFrequency v k + M := by
      have hc := congrArg (fun n : ℕ => (n : ℤ)) he
      simpa only [Int.toNat_of_nonneg (hshift l hl),
        Int.toNat_of_nonneg (hshift k hk)] using hc
    exact hlk (hsep hl hk (by omega))
  · exact fun h => False.elim (h hk)

end GelfondSarnak.Spectral
