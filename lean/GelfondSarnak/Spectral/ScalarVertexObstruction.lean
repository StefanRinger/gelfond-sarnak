import GelfondSarnak.Spectral.ExposedMatrixPullback

/-!
# The original exposed-coefficient obstruction

An original polynomial identity `D₁ * D₂ * h = growth * h ∘ A`
is impossible when the product of the exposed-coefficient bounds of
`D₁` and `D₂` is smaller than `growth`. The proof chooses a maximal
exposed coefficient of the original `h`, transports that frequency by
the actual matrix, and compares the unique original product coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- Paper: e:scalar, exposed-vertex step. Every original nonzero
coefficient of a triple product lies below the sum of the three original
support heights for any additive functional. -/
theorem polynomial_triple_product_frequency_height {d : ℕ}
    (S T U : Finset (Fin d → ℤ)) (c b a : (Fin d → ℤ) → ℂ)
    (ell : (Fin d → ℤ) →+ ℝ) (B C D : ℝ)
    (hS : ∀ j ∈ S, ell j ≤ B) (hT : ∀ j ∈ T, ell j ≤ C)
    (hU : ∀ j ∈ U, ell j ≤ D) (k : Fin d → ℤ)
    (hk : torusFourierCoeff
      (torusPolynomial S c * (torusPolynomial T b * torusPolynomial U a)) k ≠ 0) :
    ell k ≤ B + C + D := by
  obtain ⟨j, hj, hrest⟩ := torusFourierCoeff_polynomial_mul_nonzero S c
    (torusPolynomial T b * torusPolynomial U a) k hk
  have hinner := polynomial_product_frequency_height T U b a ell C D hT hU (k - j) hrest
  rw [map_sub] at hinner
  have houter := hS j hj
  linarith

/-- Paper: e:scalar, exposed-vertex step. The actual identity
between the original triple product and the original matrix pullback
is impossible when the two exposed coefficient bounds have product
strictly below the growth. This is the coefficient contradiction, with
no assumed Newton-polytope identity or formal coefficient surrogate. -/
theorem original_polynomial_identity_vertex_obstruction {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (S T U : Finset (Fin d → ℤ))
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty)
    (c b a : (Fin d → ℤ) → ℂ)
    (hc : ∀ k ∈ S, c k ≠ 0) (hb : ∀ k ∈ T, b k ≠ 0)
    (ha : ∀ k ∈ U, a k ≠ 0)
    (B C growth : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcvertex : ∀ k, IsFrequencyVertex S k → ‖c k‖ ≤ B)
    (hbvertex : ∀ k, IsFrequencyVertex T k → ‖b k‖ ≤ C)
    (hgap : B * C < growth)
    (hidentity : torusPolynomial S c * (torusPolynomial T b * torusPolynomial U a) =
      (growth : ℂ) • originalMatrixPullback M (torusPolynomial U a)) : False := by
  classical
  have hgrowth : 0 < growth := lt_of_le_of_lt (mul_nonneg hB hC) hgap
  obtain ⟨v, hvvertex, hvpos, hvmax⟩ := exists_maximal_exposed_coefficient U hU a ha
  obtain ⟨ell₀, hv⟩ := hvvertex
  let V := U.image (integerFrequencyPullback M)
  let W := (S ∪ T) ∪ (U ∪ V)
  have hSW : S ⊆ W := by intro k hk; simp only [W, Finset.mem_union]; exact Or.inl (Or.inl hk)
  have hTW : T ⊆ W := by intro k hk; simp only [W, Finset.mem_union]; exact Or.inl (Or.inr hk)
  have hUW : U ⊆ W := by intro k hk; simp only [W, Finset.mem_union]; exact Or.inr (Or.inl hk)
  have hVW : V ⊆ W := by intro k hk; simp only [W, Finset.mem_union]; exact Or.inr (Or.inr hk)
  obtain ⟨ell, hinj, href⟩ := exists_frequency_exposing_refinement W
    (adjugateExposingFunctional M ell₀)
  obtain ⟨k, hk⟩ := exists_exposed_frequency_of_injOn S hS ell (hinj.mono hSW)
  obtain ⟨l, hl⟩ := exists_exposed_frequency_of_injOn T hT ell (hinj.mono hTW)
  obtain ⟨m, hm⟩ := exists_exposed_frequency_of_injOn U hU ell (hinj.mono hUW)
  have hw : IsExposedFrequency V ell (integerFrequencyPullback M v) :=
    isExposedFrequency_of_refinement W V hVW _ ell href _
      (isExposedFrequency_matrix_image M hdet U ell₀ v hv)
  let s := k + l + m
  have hcoeff : torusFourierCoeff
      (torusPolynomial S c * (torusPolynomial T b * torusPolynomial U a)) s =
        c k * (b l * a m) :=
    torusFourierCoeff_exposed_triple_product S T U c b a ell k l m hk hl hm
  have hsnonzero : torusFourierCoeff
      (torusPolynomial S c * (torusPolynomial T b * torusPolynomial U a)) s ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (hc k hk.1) (mul_ne_zero (hb l hl.1) (ha m hm.1))
  have hsimage : s ∈ V := by
    apply torusFourierCoeff_originalMatrixPullback_nonzero M U a s
    intro hz
    apply hsnonzero
    rw [hidentity, torusFourierCoeff_smul, hz, mul_zero]
  have hleftheight : ell s ≤ ell (integerFrequencyPullback M v) := (hw.2 s hsimage).1
  have hrightnonzero : torusFourierCoeff
      (torusPolynomial S c * (torusPolynomial T b * torusPolynomial U a))
        (integerFrequencyPullback M v) ≠ 0 := by
    rw [hidentity, torusFourierCoeff_smul,
      torusFourierCoeff_originalMatrixPullback_image M hdet U a v hv.1]
    exact mul_ne_zero (by exact_mod_cast hgrowth.ne') (ha v hv.1)
  have hrightheight : ell (integerFrequencyPullback M v) ≤ ell s := by
    have hh := polynomial_triple_product_frequency_height S T U c b a ell
      (ell k) (ell l) (ell m) (fun j hj => (hk.2 j hj).1)
      (fun j hj => (hl.2 j hj).1) (fun j hj => (hm.2 j hj).1)
      (integerFrequencyPullback M v) hrightnonzero
    simpa only [s, map_add] using hh
  have hs : s = integerFrequencyPullback M v := (hw.2 s hsimage).2 hrightheight
  have hnorm : growth * ‖a v‖ = ‖c k‖ * (‖b l‖ * ‖a m‖) := by
    have he : (growth : ℂ) * a v = c k * (b l * a m) := by
      rw [← hcoeff, hs, hidentity, torusFourierCoeff_smul,
        torusFourierCoeff_originalMatrixPullback_image M hdet U a v hv.1]
    have hn := congrArg norm he
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgrowth.le] using hn
  have hck := hcvertex k ⟨ell, hk⟩
  have hbl := hbvertex l ⟨ell, hl⟩
  have ham := hvmax m ⟨ell, hm⟩
  have hbound : growth * ‖a v‖ ≤ B * C * ‖a v‖ := by
    rw [hnorm]
    calc
      ‖c k‖ * (‖b l‖ * ‖a m‖) ≤ B * (C * ‖a v‖) :=
        mul_le_mul hck (mul_le_mul hbl ham (norm_nonneg _) hC)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
      _ = B * C * ‖a v‖ := (mul_assoc _ _ _).symm
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hgap hvpos)) hbound

end GelfondSarnak.Spectral
