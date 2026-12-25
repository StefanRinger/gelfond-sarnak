import GelfondSarnak.Spectral.ScalarVertexObstruction
import GelfondSarnak.Spectral.ScalarTransferBridge

/-!
# The obstruction for the original squared-modulus identity

Complex conjugation negates the original frequency set and conjugates
its original coefficients. The exposed-coefficient contradiction is
therefore applicable directly to the original identity
`|D|² h = growth * h ∘ A`.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate

/-- The actual conjugate of an original continuous complex function. -/
def torusConjugate {d : ℕ} (D : C((Fin d → FrequencyCircle), ℂ)) :
    C((Fin d → FrequencyCircle), ℂ) :=
  ⟨fun x => conj (D x), continuous_star.comp D.continuous⟩

/-- Paper: e:scalar. The original squared modulus is the actual
product of the original polynomial with its complex conjugate. -/
theorem complexSquaredNorm_eq_mul_conjugate {d : ℕ}
    (D : C((Fin d → FrequencyCircle), ℂ)) :
    complexSquaredNorm D = D * torusConjugate D := by
  ext x
  change (‖D x‖ ^ 2 : ℝ) = D x * conj (D x)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Paper: e:scalar. The actual conjugate polynomial has the
negated original frequency support and conjugated original coefficients. -/
theorem torusConjugate_polynomial {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusConjugate (torusPolynomial S c) =
      torusPolynomial (S.image Neg.neg) (fun k => conj (c (-k))) := by
  classical
  ext x
  simp only [torusConjugate, ContinuousMap.coe_mk, torusPolynomial,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_image]
  · simp only [neg_neg, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [show torusPhase (-k) x = conj (torusPhase k x) from UnitAddTorus.mFourier_neg]
  · intro a _ b _ hab
    exact neg_injective hab

/-- Paper: e:scalar, exposed-vertex step. Negating an original
finite support preserves exposed vertices and reverses the exposing
functional. -/
theorem isFrequencyVertex_neg_image {d : ℕ}
    (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ)
    (hk : IsFrequencyVertex (S.image Neg.neg) k) :
    IsFrequencyVertex S (-k) := by
  classical
  obtain ⟨ell, hk⟩ := hk
  refine ⟨-ell, ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hk.1
    simpa only [← he, neg_neg] using ha
  · intro a ha
    have hh := hk.2 (-a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    refine ⟨?_, ?_⟩
    · simpa only [AddMonoidHom.neg_apply, map_neg, neg_neg] using hh.1
    · intro hrev
      have he : -a = k := hh.2 (by
        simpa only [AddMonoidHom.neg_apply, map_neg, neg_neg] using hrev)
      exact neg_eq_iff_eq_neg.mp he

/-- Paper: e:scalar. Removing zero entries from a finite displayed
coefficient table retains the original continuous polynomial exactly. -/
theorem torusPolynomial_filter_nonzero {d : ℕ}
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusPolynomial S c = torusPolynomial (S.filter (fun k => c k ≠ 0)) c := by
  classical
  unfold torusPolynomial
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : c k = 0
  · simp only [hk, ne_eq, not_true_eq_false, if_false]
    exact zero_smul ℂ (torusPhase k)
  · simp [hk]

/-- Paper: e:scalar, exposed-vertex step. The actual original
identity `|D|² h = growth * h ∘ A` is impossible when the exposed
coefficient bound of `D` has square strictly below the growth. -/
theorem original_squared_polynomial_identity_vertex_obstruction {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (S U : Finset (Fin d → ℤ)) (hS : S.Nonempty) (hU : U.Nonempty)
    (c a : (Fin d → ℤ) → ℂ)
    (hc : ∀ k ∈ S, c k ≠ 0) (ha : ∀ k ∈ U, a k ≠ 0)
    (B growth : ℝ) (hB : 0 ≤ B)
    (hcvertex : ∀ k, IsFrequencyVertex S k → ‖c k‖ ≤ B)
    (hgap : B ^ 2 < growth)
    (hidentity : complexSquaredNorm (torusPolynomial S c) * torusPolynomial U a =
      (growth : ℂ) • originalMatrixPullback M (torusPolynomial U a)) : False := by
  classical
  have hb : ∀ k ∈ S.image Neg.neg, conj (c (-k)) ≠ 0 := by
    rintro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simp only [neg_neg]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (hc j hj)
  have hbvertex : ∀ k, IsFrequencyVertex (S.image Neg.neg) k → ‖conj (c (-k))‖ ≤ B := by
    intro k hk
    simpa only [Complex.norm_conj] using hcvertex (-k) (isFrequencyVertex_neg_image S k hk)
  apply original_polynomial_identity_vertex_obstruction M hdet
    S (S.image Neg.neg) U hS (hS.image Neg.neg) hU
    c (fun k => conj (c (-k))) a hc hb ha B B growth hB hB hcvertex hbvertex
      (by simpa only [pow_two] using hgap)
  rw [← torusConjugate_polynomial, ← mul_assoc, ← complexSquaredNorm_eq_mul_conjugate]
  exact hidentity

end GelfondSarnak.Spectral
