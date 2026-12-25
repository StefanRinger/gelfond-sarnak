import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Drawing.Upper.Statement

/-!
# The leaf tent laws

Paper: c:tent-draw. At a leaf `e`, the current slopes are polynomials in the future
integer variables (bounded by `U = Y_{e+1}`) of degree at most `s - 1`, listed through `b'`
real coefficients `c_j` (`Drawing.listedPolynomial`). On `p ∈ [B_e]` take the tent product
`∏_j (1 - ‖c_j p - τ_j‖/η)_+`, `η = Q^{-24} U^{-(s-1)}`. Integration over the centres gives
centres with mean at least `η^{b'}`; the normalized law

* has slope displacement at most `2 b' Q^{-24}` between any two support points at every
  future integer value bounded by `U` (and `2η` for every single coefficient);
* satisfies `|𝔼_p H(p)| ≤ η^{-b'} sup_ξ |B^{-1} ∑_{p ∈ [B]} H(p) e(ξ p)|` for every `H`
  (c:tent-draw).

The proof reuses the integer-base drawing law `Drawing.exists_tentCentres`,
`Drawing.normalized_tentWeight_fourier_bound` and `Drawing.tentWeight_support_polynomial`;
here `Q` is real and the radius carries `Q^{-24}`. Draws are indexed by `Fin B`, i.e.
`p ∈ {0, …, B-1}`; the shift to `{1, …, B}` does not change linear peaks
(`Drawing.norm_positive_linearSampleMean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Drawing
open scoped BigOperators

/-- The leaf radius `η = Q^{-24} U^{-(s-1)}`. -/
def cupLeafRadius (Q U : ℝ) (s : ℕ) : ℝ := ((Q ^ 24)⁻¹) * (U ^ (s - 1))⁻¹

theorem cupLeafRadius_pos {Q U : ℝ} (hQ : 0 < Q) (hU : 1 ≤ U) (s : ℕ) :
    0 < cupLeafRadius Q U s := by
  unfold cupLeafRadius
  have : 0 < U := by linarith
  positivity

theorem cupLeafRadius_le_half {Q U : ℝ} (hQ : 2 ≤ Q) (hU : 1 ≤ U) (s : ℕ) :
    cupLeafRadius Q U s ≤ 1 / 2 := by
  unfold cupLeafRadius
  have hQ24 : 2 ≤ Q ^ 24 := by
    calc (2 : ℝ) ≤ Q := hQ
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 24 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUinv : (U ^ (s - 1))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (one_le_pow₀ hU)
  have hQinv : (Q ^ 24)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hQ24
  calc (Q ^ 24)⁻¹ * (U ^ (s - 1))⁻¹ ≤ (1 / 2) * 1 :=
        mul_le_mul hQinv hUinv (by positivity) (by norm_num)
    _ = 1 / 2 := by norm_num

/-- Paper: c:tent-draw. The normalized leaf tent law: its centres depend only on the listed
coefficients, its mean is at least `η^{b'}`, independent draws displace every slope by at
most `2 b' Q^{-24}`, and every expectation is dominated by `η^{-b'}` times the linear peak. -/
theorem cup_tent_draw {b' k B s : ℕ} (hB : 0 < B) {Q U : ℝ} (hQ : 2 ≤ Q) (hU : 1 ≤ U)
    (c : Fin b' → ℝ) (alpha : Fin b' → Fin k → ℕ) (hdegree : ∀ j, ∑ i, alpha j i ≤ s - 1) :
    ∃ (τ : Fin b' → UnitAddCircle) (law : FiniteLaw (Fin B)),
      cupLeafRadius Q U s ^ b' ≤ weightMean (B := B) (tentWeight (cupLeafRadius Q U s) c τ) ∧
      (∀ p, law.weight p = tentWeight (cupLeafRadius Q U s) c τ p /
        ∑ p' : Fin B, tentWeight (cupLeafRadius Q U s) c τ p') ∧
      (∀ p p' : Fin B, 0 < law.weight p → 0 < law.weight p' →
        (∀ j, circleNorm (((p.val : ℝ) - p'.val) * c j) ≤ 2 * cupLeafRadius Q U s) ∧
        ∀ z : Fin k → ℤ, (∀ i, |(z i : ℝ)| ≤ U) →
          circleNorm (((p.val : ℝ) - p'.val) * listedPolynomial c alpha z) ≤
            2 * (b' : ℝ) * (Q ^ 24)⁻¹) ∧
      ∀ H : Fin B → ℂ, ‖law.complex H‖ ≤ (cupLeafRadius Q U s ^ b')⁻¹ * linearPeak H := by
  set rho := cupLeafRadius Q U s with hrho_def
  have hQpos : 0 < Q := by linarith
  have hrho : 0 < rho := cupLeafRadius_pos hQpos hU s
  have hrhoHalf : rho ≤ 1 / 2 := cupLeafRadius_le_half hQ hU s
  obtain ⟨u, hmean⟩ := exists_tentCentres (m := b') hB hrho hrhoHalf c
  have hpos : 0 < ∑ p : Fin B, tentWeight rho c u p :=
    (weightMean_pos_iff hB _).mp ((pow_pos hrho b').trans_le hmean)
  let law := normalizedLaw (tentWeight rho c u) (tentWeight_nonneg rho c u) hpos
  refine ⟨u, law, hmean, fun p => rfl, ?_, ?_⟩
  · intro p p' hp hp'
    have hpw : tentWeight rho c u p ≠ 0 :=
      ((normalizedLaw_weight_pos_iff _ _ _ p).mp hp).ne'
    have hpw' : tentWeight rho c u p' ≠ 0 :=
      ((normalizedLaw_weight_pos_iff _ _ _ p').mp hp').ne'
    refine ⟨fun j => tentWeight_support_coefficients hrho c u p p' hpw hpw' j, ?_⟩
    intro z hz
    have h := tentWeight_support_polynomial hrho hU c alpha hdegree u p p' hpw hpw' z hz
    have hUne : U ^ (s - 1) ≠ 0 := (pow_pos (by linarith) _).ne'
    convert h using 1
    rw [hrho_def, cupLeafRadius]
    field_simp
  · intro H
    exact normalized_tentWeight_fourier_bound hB hrho hrhoHalf c u hmean hpos H

end GelfondSarnak.PisotNumeration
