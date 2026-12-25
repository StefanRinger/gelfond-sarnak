import GelfondSarnak.Spectral.PolynomialProductSupport
import GelfondSarnak.Spectral.FrequencyVertices

/-!
# The original scalar identity for arbitrary finite Fourier support

The actual Haar Fourier supports and coefficients, rather than supplied
coefficient tables, supply the exposed-vertex contradiction. The bound
is imposed precisely at extreme points of the original Newton polytope.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- Paper: e:scalar. The Newton polytope of the actual original
Haar Fourier support of a continuous torus function. -/
def torusNewtonPolytope {d : ℕ} (D : C((Fin d → FrequencyCircle), ℂ)) :
    Set (Fin d → ℝ) :=
  convexHull ℝ (realFrequency '' Function.support (torusFourierCoeff D))

/-- Paper: e:scalar. A nonzero original continuous function with
finite Haar Fourier support has a nonempty actual frequency support. -/
theorem nonempty_finite_fourier_support {d : ℕ}
    (D : C((Fin d → FrequencyCircle), ℂ))
    (hD : (Function.support (torusFourierCoeff D)).Finite) (hne : D ≠ 0) :
    hD.toFinset.Nonempty := by
  classical
  by_contra h
  have he : hD.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  apply hne
  rw [finite_torusFourier_expansion D hD, he, Finset.sum_empty]

/-- Paper: e:scalar, exposed-vertex step. The original identity
`|D|² h = growth * h ∘ A` is impossible for nonzero finite Fourier
polynomials when the bound on the actual Newton-polytope vertex
coefficients of `D` has square strictly below the growth. -/
theorem original_scalar_polynomial_identity_impossible {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (D H : C((Fin d → FrequencyCircle), ℂ))
    (hD : (Function.support (torusFourierCoeff D)).Finite) (hDne : D ≠ 0)
    (hH : (Function.support (torusFourierCoeff H)).Finite) (hHne : H ≠ 0)
    (B growth : ℝ)
    (hvertex : ∀ k, realFrequency k ∈ (torusNewtonPolytope D).extremePoints ℝ →
      ‖torusFourierCoeff D k‖ ≤ B)
    (hgap : B ^ 2 < growth)
    (hidentity : ∀ x, complexSquaredNorm D x * H x =
      (growth : ℂ) * H (integerTorusHom M x)) : False := by
  classical
  let S := hD.toFinset
  let U := hH.toFinset
  have hS : S.Nonempty := nonempty_finite_fourier_support D hD hDne
  have hU : U.Nonempty := nonempty_finite_fourier_support H hH hHne
  have hDS : D = torusPolynomial S (torusFourierCoeff D) := finite_torusFourier_expansion D hD
  have hHU : H = torusPolynomial U (torusFourierCoeff H) := finite_torusFourier_expansion H hH
  have hpolytope : frequencyNewtonPolytope S = torusNewtonPolytope D := by
    simp only [frequencyNewtonPolytope, torusNewtonPolytope, S, hD.coe_toFinset]
  have hcvertex : ∀ k, IsFrequencyVertex S k → ‖torusFourierCoeff D k‖ ≤ B := by
    apply frequency_vertex_bound_of_newton_vertices
    intro k hk
    exact hvertex k (hpolytope ▸ hk)
  obtain ⟨v, hv⟩ := exists_frequency_vertex S hS
  have hB : 0 ≤ B := (norm_nonneg _).trans (hcvertex v hv)
  have hid : complexSquaredNorm D * H = (growth : ℂ) • originalMatrixPullback M H := by
    ext x
    exact hidentity x
  apply original_squared_polynomial_identity_vertex_obstruction M hdet S U hS hU
    (torusFourierCoeff D) (torusFourierCoeff H)
    (fun k hk => hD.mem_toFinset.mp hk) (fun k hk => hH.mem_toFinset.mp hk)
    B growth hB hcvertex hgap
  simpa only [← hDS, ← hHU] using hid

end GelfondSarnak.Spectral
