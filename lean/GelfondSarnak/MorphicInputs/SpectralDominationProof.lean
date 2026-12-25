import GelfondSarnak.Morphic.SpectralCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Proof of the spectral domination statement

This file proves the standard statement `SpectralDomination` (module `SpectralFacts`): if
`∫ |P|² dσ₁ ≤ C ∫ |P|² dσ₂` for every analytic trigonometric polynomial
`P(t) = ∑_{k<K} c_k e(kt)`, then `σ₁ ≤ C σ₂`.

The proof avoids the Fejér–Riesz factorization. Every trigonometric polynomial is
`e(-Mt)` times an analytic one, so the hypothesis holds for all trigonometric polynomials
(`exists_shift_of_mem_span`). Trigonometric polynomials are uniformly dense in `C(𝕋, ℂ)`
(Mathlib, `span_fourier_closure_eq_top`), hence the inequality holds for `|f|²` with `f`
continuous, and with `f = √g` for every nonnegative continuous `g`. Closed sets are
decreasing limits of such `g` (Mathlib, `HasOuterApproxClosed`), and finite measures on the
circle are inner regular with respect to closed sets (`WeaklyRegular`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory Filter Topology Finset GelfondSarnak.Morphic
open scoped ENNReal NNReal BoundedContinuousFunction

/-- An analytic trigonometric polynomial `∑_{k<K} c_k e(kt)`. -/
def IsAnalyticPoly (Q : Circle1 → ℂ) : Prop :=
  ∃ (K : ℕ) (c : ℕ → ℂ), ∀ t, Q t = ∑ k ∈ range K, c k * fourier (k : ℤ) t

theorem isAnalyticPoly_zero : IsAnalyticPoly fun _ => 0 := ⟨0, 0, fun t => by simp⟩

theorem isAnalyticPoly_fourier (m : ℕ) : IsAnalyticPoly fun t => fourier (m : ℤ) t := by
  refine ⟨m + 1, fun k => if k = m then 1 else 0, fun t => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, Nat.lt_succ_self, if_true]

theorem sum_range_extend (t : Circle1) {M N : ℕ} (hMN : M ≤ N) (e : ℕ → ℂ) :
    ∑ k ∈ range N, (if k < M then e k else 0) * fourier (k : ℤ) t =
      ∑ k ∈ range M, e k * fourier (k : ℤ) t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [sum_range_add]
  have h1 : ∑ k ∈ range M, (if k < M then e k else 0) * fourier (k : ℤ) t =
      ∑ k ∈ range M, e k * fourier (k : ℤ) t :=
    sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)]
  have h2 : ∑ k ∈ range d, (if M + k < M then e (M + k) else 0) *
      fourier ((M + k : ℕ) : ℤ) t = 0 :=
    sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul]
  rw [h1, h2, add_zero]

theorem IsAnalyticPoly.add {Q R : Circle1 → ℂ} (hQ : IsAnalyticPoly Q) (hR : IsAnalyticPoly R) :
    IsAnalyticPoly fun t => Q t + R t := by
  obtain ⟨K, c, hc⟩ := hQ
  obtain ⟨L, d, hd⟩ := hR
  refine ⟨K + L, fun k => (if k < K then c k else 0) + (if k < L then d k else 0), fun t => ?_⟩
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_extend t (Nat.le_add_right K L), sum_range_extend t (Nat.le_add_left L K),
    hc, hd]

theorem IsAnalyticPoly.smul {Q : Circle1 → ℂ} (hQ : IsAnalyticPoly Q) (a : ℂ) :
    IsAnalyticPoly fun t => a * Q t := by
  obtain ⟨K, c, hc⟩ := hQ
  refine ⟨K, fun k => a * c k, fun t => ?_⟩
  show a * Q t = _
  rw [hc, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem IsAnalyticPoly.mul_fourier {Q : Circle1 → ℂ} (hQ : IsAnalyticPoly Q) (j : ℕ) :
    IsAnalyticPoly fun t => fourier (j : ℤ) t * Q t := by
  obtain ⟨K, c, hc⟩ := hQ
  refine ⟨j + K, fun k => if j ≤ k then c (k - j) else 0, fun t => ?_⟩
  show fourier (j : ℤ) t * Q t = _
  rw [hc, mul_sum, sum_range_add]
  have h1 : ∑ k ∈ range j, (if j ≤ k then c (k - j) else 0) * fourier (k : ℤ) t = 0 :=
    sum_eq_zero fun k hk => by
      rw [if_neg (by have := mem_range.1 hk; omega), zero_mul]
  rw [h1, zero_add]
  refine sum_congr rfl fun k _ => ?_
  simp only
  rw [if_pos (Nat.le_add_right j k), Nat.add_sub_cancel_left]
  push_cast
  rw [fourier_add]
  ring

/-- Every trigonometric polynomial is `e(-Mt)` times an analytic one. -/
theorem exists_shift_of_mem_span {P : C(Circle1, ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    ∃ M : ℕ, IsAnalyticPoly fun t => fourier (M : ℤ) t * P t := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨n.natAbs, ?_⟩
    have hm : ((n + n.natAbs).toNat : ℤ) = n.natAbs + n := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e : (fun t : Circle1 => fourier (n.natAbs : ℤ) t * fourier n t) =
        fun t : Circle1 => fourier (((n + n.natAbs).toNat : ℕ) : ℤ) t := by
      funext t; rw [hm, fourier_add]
    rw [e]
    exact isAnalyticPoly_fourier _
  | zero => exact ⟨0, by simpa using isAnalyticPoly_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    refine ⟨M + M', ?_⟩
    have e : (fun t => fourier ((M + M' : ℕ) : ℤ) t * (x + y) t) =
        fun t => fourier (M' : ℤ) t * (fourier (M : ℤ) t * x t) +
          fourier (M : ℤ) t * (fourier (M' : ℤ) t * y t) := by
      funext t
      rw [ContinuousMap.add_apply]
      push_cast
      rw [fourier_add]
      ring
    rw [e]
    exact (hM.mul_fourier M').add (hM'.mul_fourier M)
  | smul a x _ hx =>
    obtain ⟨M, hM⟩ := hx
    refine ⟨M, ?_⟩
    have e : (fun t => fourier (M : ℤ) t * (a • x) t) =
        fun t => a * (fourier (M : ℤ) t * x t) := by
      funext t; rw [ContinuousMap.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact hM.smul a

theorem norm_fourier_apply (n : ℤ) (t : Circle1) : ‖fourier n t‖ = 1 := Circle.norm_coe _

variable {σ₁ σ₂ : Measure Circle1} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] {C : ℝ}

/-- The hypothesis of `SpectralDomination`. -/
def PolyDominated (σ₁ σ₂ : Measure Circle1) (C : ℝ) : Prop :=
  ∀ (K : ℕ) (c : ℕ → ℂ),
    ∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ₁ ≤
      C * ∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ₂

theorem integral_normSq_le_of_mem_span (h : PolyDominated σ₁ σ₂ C) {P : C(Circle1, ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    ∫ t, ‖P t‖ ^ 2 ∂σ₁ ≤ C * ∫ t, ‖P t‖ ^ 2 ∂σ₂ := by
  obtain ⟨M, K, c, hc⟩ := exists_shift_of_mem_span hP
  have e : ∀ σ : Measure Circle1, ∫ t, ‖P t‖ ^ 2 ∂σ =
      ∫ t, ‖∑ k ∈ Finset.range K, c k * fourier (k : ℤ) t‖ ^ 2 ∂σ := fun σ =>
    integral_congr_ae (Eventually.of_forall fun t => by
      simp only
      rw [← hc t, norm_mul, norm_fourier_apply, one_mul])
  rw [e, e]
  exact h K c

theorem tendsto_integral_normSq {σ : Measure Circle1} [IsFiniteMeasure σ]
    {P : ℕ → C(Circle1, ℂ)} {f : C(Circle1, ℂ)} (hPf : Tendsto P atTop (𝓝 f)) :
    Tendsto (fun k => ∫ t, ‖P k t‖ ^ 2 ∂σ) atTop (𝓝 (∫ t, ‖f t‖ ^ 2 ∂σ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (‖f‖ + 1) ^ 2)
    (Eventually.of_forall fun k => ((P k).continuous.norm.pow 2).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · have hev : ∀ᶠ k in atTop, dist (P k) f < 1 := (Metric.tendsto_nhds.1 hPf) 1 one_pos
    filter_upwards [hev] with k hk
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖P k t‖ ≤ ‖f‖ + 1 := by
      have h2 := (P k).norm_coe_le_norm t
      have h3 := norm_le_insert' (P k) f
      rw [dist_eq_norm] at hk
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · exact Eventually.of_forall fun t =>
      (((continuous_eval_const t).tendsto f).comp hPf).norm.pow 2

theorem integral_normSq_le (h : PolyDominated σ₁ σ₂ C) (f : C(Circle1, ℂ)) :
    ∫ t, ‖f t‖ ^ 2 ∂σ₁ ≤ C * ∫ t, ‖f t‖ ^ 2 ∂σ₂ := by
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
      Set C(Circle1, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨P, hPmem, hPf⟩ := mem_closure_iff_seq_limit.1 hf
  exact le_of_tendsto_of_tendsto' (tendsto_integral_normSq hPf)
    ((tendsto_integral_normSq hPf).const_mul C)
    fun k => integral_normSq_le_of_mem_span h (hPmem k)

theorem integral_nnreal_le (h : PolyDominated σ₁ σ₂ C) (g : Circle1 →ᵇ ℝ≥0) :
    ∫ t, (g t : ℝ) ∂σ₁ ≤ C * ∫ t, (g t : ℝ) ∂σ₂ := by
  let f : C(Circle1, ℂ) := ⟨fun t => ((Real.sqrt (g t : ℝ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (NNReal.continuous_coe.comp g.continuous))⟩
  have e : ∀ t, ‖f t‖ ^ 2 = (g t : ℝ) := fun t => by
    show ‖((Real.sqrt (g t : ℝ) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (NNReal.coe_nonneg _)]
  have := integral_normSq_le h f
  simp only [e] at this
  exact this

theorem measure_isClosed_le (h : PolyDominated σ₁ σ₂ C) (hC : 0 ≤ C) {F : Set Circle1}
    (hF : IsClosed F) : σ₁ F ≤ ENNReal.ofReal C * σ₂ F := by
  have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF σ₁
  have h2 := ENNReal.Tendsto.const_mul (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF σ₂)
    (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
  refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
  have e : ∀ (σ : Measure Circle1) [IsFiniteMeasure σ],
      ∫⁻ x, (hF.apprSeq n x : ℝ≥0∞) ∂σ = ENNReal.ofReal (∫ x, (hF.apprSeq n x : ℝ) ∂σ) := by
    intro σ _
    rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
      ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal σ _).ne]
  rw [e σ₁, e σ₂, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (integral_nnreal_le h _)

/-- Proof of `SpectralDomination`. -/
theorem spectralDomination_holds : SpectralDomination := by
  intro σ₁ σ₂ _ _ C hC h
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul]
  by_contra hlt
  push Not at hlt
  obtain ⟨K, hKs, hK, hlt'⟩ := hs.exists_lt_isClosed_of_ne_top (measure_ne_top σ₁ s) hlt
  have := measure_isClosed_le h hC hK
  have hmono : ENNReal.ofReal C * σ₂ K ≤ ENNReal.ofReal C * σ₂ s :=
    by gcongr
  exact absurd (hlt'.trans_le (this.trans hmono)) (lt_irrefl _)

end

end GelfondSarnak.MorphicInputs
