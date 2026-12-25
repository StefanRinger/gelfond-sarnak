import GelfondSarnak.Morphic.CenteringSpectral
import GelfondSarnak.Morphic.CenteringCoupling
import GelfondSarnak.Morphic.SpectralTransportProof

/-!
# The centering terms: the inner sums `∑_w (c_w/w) ⟨S^{hw}V, V⟩`

Paper, proof of Proposition d:projected-flatness: "For fixed `u` put `M = H/u`; the remaining
expression is bounded by the modulus of (d:centering-inner)
`∑_{M<w≤ξM} (c_w/w)⟨S^{hw}V, V⟩`, `V = w_u A°` in `η_{Hc/u}` … Therefore (d:arc-mass) holds for
`V` uniformly. … The spectral theorem and Hölder, with `σ_V` of mass at most four, bound
(d:centering-inner) by …"

* `ShortArcsCutoff`: Corollary d:short-arcs for `V = w_u A°`, proved from Lemma
  d:short-projected (`shortArcsCutoff_of`, `ShortArcsReduction.lean`);
* `norm_centerInner_pow4_le`: `|∑_{z∈Z} (c_z/z) E[w conj(A°) S^{kz}(w A°)]|⁴ ≤
  64 (20k + 2) D C (log D)^{−1/100} ∫_𝕋 |Q|⁴` for `Z ⊆ [D, 2D)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate InnerProductSpace
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- Statement, proved (`shortArcsCutoff_of` in `ShortArcsReduction.lean`) from Lemma
d:short-projected for the count twists (`ShortProjected`, proved by `shortProjected_of`) and
`MorphicInputs.HerglotzIsometry` (Paper, Corollary d:short-arcs, used for the cutoff coordinates in
the proof of d:projected-flatness): "For every arc `I` of length `1/M`, `M ≥ 3`,
`σ_{bA°}(I) ≪ (log M)^{−1/100}`. The same holds after conjugation and for integral combinations of
these functions, with a factor equal to the square of their absolute coefficient mass." and "Fourier
inversion of `φ` expresses `w_u` as an integral of permitted periodic multiplicative functions
`b_t(n) = e(tk_u(n)/√v)`, with coefficient mass `‖φ̂‖₁` independent of `B₀, u`. Therefore
(d:arc-mass) holds for `V` uniformly." Stated for `V = w_d A°` with the trapezoidal cutoff
`φ = trapezoid T₀` on every model `η_{c'}` along every subsequence, with one constant for all
heights `c'`, scales `B₀`, moduli `d`, spectral measures and arcs ("All constants after the limit
`j → ∞` below are independent of that set and of `b, c`"). -/
def ShortArcsCutoff : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∀ T₀ : ℝ, 0 < T₀ → ∃ C : ℝ, 0 < C ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ c' : ℝ, 0 < c' → ∀ ξ : Measure ModelPt,
        IsPointLimit (fun j => ⌊c' * N (ψ j)⌋₊)
          (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ →
        ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ) (B : ℝ) (d : ℕ)
          (V : Lp ℂ 2 ξ), (V : ModelPt → ℂ) =ᵐ[ξ]
            (fun ω => (cutoffF (trapezoid T₀) B d ω : ℂ) * projCoordFun ξ hS hA ω) →
        ∀ σ : Measure Circle1, IsSpectralMeasure (koopman hS) V σ →
        ∀ M : ℝ, 3 ≤ M → ∀ x : ℝ,
          σ (arc x (1 / M)) ≤ ENNReal.ofReal (C * Real.log M ^ (-(1 / 100 : ℝ)))

/-- The correlation `E[w conj(A°) S^n(w A°)]` is `⟨V, U^n V⟩` for `V = w A°`. -/
theorem corr_eq_inner {ξ : Measure ModelPt} [IsProbabilityMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ) {w : ModelPt → ℝ}
    {V : Lp ℂ 2 ξ} (hV : (V : ModelPt → ℂ) =ᵐ[ξ]
      (fun ω => (w ω : ℂ) * projCoordFun ξ hS hA ω)) (n : ℕ) :
    ∫ ω, (w ω : ℂ) * conj (projCoordFun ξ hS hA ω) *
        ((w (modelShift^[n] ω) : ℂ) * projCoordFun ξ hS hA (modelShift^[n] ω)) ∂ξ =
      ⟪V, (⇑(koopman hS))^[n] V⟫_ℂ := by
  rw [L2.inner_def]
  have h1 := koopman_iterate_ae_Lp hS V n
  have h2 : (fun ω => (V : ModelPt → ℂ) (modelShift^[n] ω)) =ᵐ[ξ]
      fun ω => (w (modelShift^[n] ω) : ℂ) * projCoordFun ξ hS hA (modelShift^[n] ω) :=
    hV.comp_tendsto (hS.iterate n).quasiMeasurePreserving.tendsto_ae
  refine integral_congr_ae ?_
  filter_upwards [hV, h1, h2] with ω e1 e2 e3
  rw [RCLike.inner_apply, e2, Function.comp_apply, e3, e1, map_mul, Complex.conj_ofReal]
  ring

/-- (centering terms) The inner sum over `z ∈ Z ⊆ [D, 2D)` for fixed `u`, in fourth powers. -/
theorem norm_centerInner_pow4_le (hH : HerglotzIsometry) {ξ : Measure ModelPt}
    [IsProbabilityMeasure ξ] (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ)
    {w : ModelPt → ℝ} (hw : Continuous w) (hw01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) {C : ℝ}
    (hC : 0 ≤ C)
    (harc : ∀ V : Lp ℂ 2 ξ, (V : ModelPt → ℂ) =ᵐ[ξ]
        (fun ω => (w ω : ℂ) * projCoordFun ξ hS hA ω) →
      ∀ σ : Measure Circle1, IsSpectralMeasure (koopman hS) V σ →
      ∀ M : ℝ, 3 ≤ M → ∀ x : ℝ,
        σ (arc x (1 / M)) ≤ ENNReal.ofReal (C * Real.log M ^ (-(1 / 100 : ℝ))))
    {D k : ℕ} (hD : 3 ≤ D) (hk : 1 ≤ k) (Z : Finset ℕ) (hZ : ∀ z ∈ Z, D ≤ z ∧ z < 2 * D)
    (c : ℕ → ℂ) :
    ‖∑ z ∈ Z, c z / (z : ℂ) * ∫ ω, (w ω : ℂ) * conj (projCoordFun ξ hS hA ω) *
        ((w (modelShift^[k * z] ω) : ℂ) * projCoordFun ξ hS hA (modelShift^[k * z] ω)) ∂ξ‖ ^ 4
      ≤ 64 * ((20 * k + 2) * D * (C * Real.log D ^ (-(1 / 100 : ℝ))) *
          ∫ t, ‖weightedRoughFourier Z c k t‖ ^ 4 ∂haarT) := by
  set A := projCoordFun ξ hS hA with hAdef
  have hAm : Measurable A := (Lp.stronglyMeasurable _).measurable
  have hAb : ∀ᵐ ω ∂ξ, ‖A ω‖ ≤ 2 := ae_norm_projCoord_le hS hA
  have hVb : ∀ᵐ ω ∂ξ, ‖(w ω : ℂ) * A ω‖ ≤ 2 := by
    filter_upwards [hAb] with ω h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw01 ω).1]
    nlinarith [(hw01 ω).2, norm_nonneg (A ω)]
  have hVm : MemLp (fun ω => (w ω : ℂ) * A ω) 2 ξ :=
    MemLp.of_bound ((Complex.continuous_ofReal.comp hw).measurable.mul hAm).aestronglyMeasurable
      2 hVb
  set V := hVm.toLp _ with hVdef
  have hV : (V : ModelPt → ℂ) =ᵐ[ξ] fun ω => (w ω : ℂ) * A ω := hVm.coeFn_toLp
  have hVn : ‖V‖ ≤ 2 := by
    have h := Lp.norm_le_of_ae_bound (f := V) (by norm_num : (0 : ℝ) ≤ 2)
      (by filter_upwards [hV, hVb] with ω e h; rw [e]; exact h)
    simpa [measureUnivNNReal] using h
  obtain ⟨σ, hσ⟩ := hH (Lp ℂ 2 ξ) (koopman hS) V
  have hD1 : 1 ≤ D := by omega
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hm : 0 ≤ C * Real.log D ^ (-(1 / 100 : ℝ)) :=
    mul_nonneg hC (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have harcD : ∀ x : ℝ, σ (arc x (1 / (D : ℝ))) ≤
      ENNReal.ofReal (C * Real.log D ^ (-(1 / 100 : ℝ))) :=
    fun x => harc V hV σ hσ D hD3 x
  have key := norm_rough_inner_pow4_le hσ hD1 hk hm harcD Z hZ c
  have e : ∑ z ∈ Z, c z / (z : ℂ) * ∫ ω, (w ω : ℂ) * conj (A ω) *
      ((w (modelShift^[k * z] ω) : ℂ) * A (modelShift^[k * z] ω)) ∂ξ =
      ∑ z ∈ Z, c z / (z : ℂ) * ⟪V, (⇑(koopman hS))^[k * z] V⟫_ℂ :=
    Finset.sum_congr rfl fun z _ => by rw [corr_eq_inner hS hA hV]
  rw [e]
  refine key.trans ?_
  have hint : 0 ≤ ∫ t, ‖weightedRoughFourier Z c k t‖ ^ 4 ∂haarT :=
    integral_nonneg fun t => by positivity
  have hV6 : (‖V‖ ^ 2) ^ 3 ≤ 64 := by
    have := norm_nonneg V
    have h4 : ‖V‖ ^ 2 ≤ 4 := by nlinarith
    calc (‖V‖ ^ 2) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
      _ = 64 := by norm_num
  exact mul_le_mul_of_nonneg_right hV6 (by positivity)

end

end GelfondSarnak.Morphic
