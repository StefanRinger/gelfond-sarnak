import GelfondSarnak.PisotNumeration.CCubeOrbit

/-!
# The cosine factor of the orbit average (`c:cube`)

Paper, Appendix `pisot.tex`, proof of `c:cube`: each active center contributes a factor
`|1 + e(±a_v)|/2 = |cos(π a_v)| ≤ exp(−2‖a_v‖²)` to the orbit average (`ccube_orbit_avg`).
`ccube_flip_factor_le` bounds the integrand pointwise: `∏_v |1 + φ_v(x)|/2 ≤ exp(−2 ∑ ‖a_v‖²)`,
the sum over the centers `v ∈ S` provided `x` is good and of nonzero type at every `v ∈ S`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open MeasureTheory

variable {X : Type*} {N : ℕ}

theorem ccube_half_norm_le_one (t : ℝ) : ‖1 + eR t‖ / 2 ≤ 1 := by
  have h := norm_add_le (1 : ℂ) (eR t)
  rw [norm_one, ccube_norm_eR] at h
  linarith

theorem ccube_flipPhase_factor_le [AddCommGroup X] (t : Fin N → X) (fw bw : Fin N → Set X)
    (G : X → ℂ) (a : Fin N → ℝ) (v : Fin N) (x : X) :
    ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2 ≤ 1 ∧
      (CCubeGood t fw bw G a x → x ∈ fw v ∪ bw v →
        ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2 ≤ Real.exp (-2 * distZ (a v) ^ 2)) := by
  classical
  unfold ccubeFlipPhase
  by_cases h1 : CCubeGood t fw bw G a x ∧ x ∈ fw v
  · simp only [h1]
    exact ⟨ccube_half_norm_le_one _, fun _ _ => ccube_half_norm_le _⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : CCubeGood t fw bw G a x ∧ x ∈ bw v
    · simp only [h2, and_self, ↓reduceIte, ccube_norm_one_add_eR_neg]
      exact ⟨ccube_half_norm_le_one _, fun _ _ => ccube_half_norm_le _⟩
    · simp only [h2, ↓reduceIte]
      refine ⟨by norm_num, fun hg hm => ?_⟩
      rcases hm with hm | hm
      · exact absurd ⟨hg, hm⟩ h1
      · exact absurd ⟨hg, hm⟩ h2

/-- Paper: c:cube (the cosine product). Pointwise bound of the orbit-average integrand. -/
theorem ccube_flip_factor_le [AddCommGroup X] (t : Fin N → X) (fw bw : Fin N → Set X)
    (G : X → ℂ) (a : Fin N → ℝ) (S : Finset (Fin N)) (x : X)
    (hx : CCubeGood t fw bw G a x) (hS : ∀ v ∈ S, x ∈ fw v ∪ bw v) :
    ∏ v, ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2 ≤
      Real.exp (-2 * ∑ v ∈ S, distZ (a v) ^ 2) := by
  classical
  have hnn : ∀ v, 0 ≤ ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2 := fun v => by positivity
  calc ∏ v, ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2
      ≤ ∏ v, (if v ∈ S then Real.exp (-2 * distZ (a v) ^ 2) else 1) := by
        refine Finset.prod_le_prod₀ (fun v _ => hnn v) fun v _ => ?_
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceIte]
          exact (ccube_flipPhase_factor_le t fw bw G a v x).2 hx (hS v hv)
        · simp only [hv, ↓reduceIte]
          exact (ccube_flipPhase_factor_le t fw bw G a v x).1
    _ = ∏ v ∈ S, Real.exp (-2 * distZ (a v) ^ 2) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = Real.exp (-2 * ∑ v ∈ S, distZ (a v) ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]

/-- The integrand of the orbit average is at most `1`. -/
theorem ccube_flip_factor_le_one [AddCommGroup X] (t : Fin N → X) (fw bw : Fin N → Set X)
    (G : X → ℂ) (a : Fin N → ℝ) (x : X) :
    ∏ v, ‖1 + ccubeFlipPhase t fw bw G a v x‖ / 2 ≤ 1 :=
  Finset.prod_le_one₀ (fun v _ => by positivity)
    fun v _ => (ccube_flipPhase_factor_le t fw bw G a v x).1

end GelfondSarnak.PisotNumeration
