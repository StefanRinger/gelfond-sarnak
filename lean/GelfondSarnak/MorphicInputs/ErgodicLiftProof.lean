import GelfondSarnak.MorphicInputs.ErgodicLift
import GelfondSarnak.MorphicInputs.BirkhoffProof
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Proof of the lifting statement for ergodic measures

This file proves the standard statement `ErgodicLift` (module `ErgodicLift`): for a continuous
surjection `π : Y → X` of compact metrizable spaces intertwining continuous maps `S` and `T`,
every ergodic `T`-invariant probability `μ` on `X` is the image of an ergodic `S`-invariant
probability on `Y`.

Proof.
1. `exists_generic_point`: `μ` has a generic point `x` (Birkhoff's theorem, proved in
   `BirkhoffProof`, for a countable dense family of `C(X)`, the limit identified by ergodicity).
2. Lift `x` to `y`; a weak limit `ν₀` of the empirical measures of `y` along a subsequence is
   `S`-invariant and projects to `μ`. The fibre `F` of invariant lifts is therefore nonempty, and
   closed in the compact space of probability measures.
3. `exists_lexExtreme`: maximizing the integrals of a dense sequence of `C(Y)` one after the other
   gives `ν* ∈ F` that is extreme in `F` (in the sense of integrals of continuous functions).
4. `ν*` is ergodic: for an invariant set `A` of intermediate mass, the normalized restrictions
   to `A` and `Aᶜ` are invariant and project to measures absolutely continuous to `μ`, hence to
   `μ` (Mathlib, `Ergodic.eq_of_absolutelyContinuous`); extremality forces them to equal `ν*`.

This replaces Krein–Milman (sources in the module `ErgodicLift`) by the lexicographic choice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GelfondSarnak.MorphicInputs

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

section Generic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

theorem integral_birkhoffAverage (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    ∫ x, birkhoffAverage ℝ T g N x ∂μ = ∫ x, g x ∂μ := by
  have hint : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => hC x)
  have hcomp : ∀ n, ∫ x, g (T^[n] x) ∂μ = ∫ x, g x ∂μ := fun n => by
    rw [← integral_map (hT.iterate n).measurable.aemeasurable
      (by rw [(hT.iterate n).map_eq]; exact hg.aestronglyMeasurable), (hT.iterate n).map_eq]
  have hcompi : ∀ n, Integrable (fun x => g (T^[n] x)) μ := fun n =>
    (hT.iterate n).integrable_comp_of_integrable hint
  simp only [birkhoffAverage_eq]
  rw [integral_const_mul, integral_finset_sum _ fun n _ => hcompi n]
  simp only [hcomp, sum_const, card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

/-- Birkhoff's theorem for an ergodic measure: the averages converge a.e. to the integral. -/
theorem ae_tendsto_birkhoffAverage_integral (hT : Ergodic T μ) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun N => birkhoffAverage ℝ T g N x) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hmp := hT.toMeasurePreserving
  have hconv := ae_exists_tendsto_birkhoffAverage hmp hg hC
  set L : X → ℝ := fun x => limUnder atTop (fun N => birkhoffAverage ℝ T g N x) with hL
  have hLt : ∀ᵐ x ∂μ, Tendsto (fun N => birkhoffAverage ℝ T g N x) atTop (𝓝 (L x)) :=
    hconv.mono fun x ⟨l, hl⟩ => tendsto_nhds_limUnder ⟨l, hl⟩
  have hLm : AEMeasurable L μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun N => (measurable_birkhoffAverage hmp.measurable
      hg N).aemeasurable) hLt
  -- invariance of the limit
  have hLT : ∀ᵐ x ∂μ, Tendsto (fun N => birkhoffAverage ℝ T g N (T x)) atTop (𝓝 (L (T x))) :=
    hmp.quasiMeasurePreserving.ae hLt
  have hinv : L ∘ T =ᵐ[μ] L := by
    filter_upwards [hLt, hLT] with x h1 h2
    have h3 := tendsto_birkhoffAverage_shift (S := T) hC x
    have h4 : Tendsto (fun N => birkhoffAverage ℝ T g N (T x)) atTop (𝓝 (L x)) := by
      simpa using h1.add h3
    exact tendsto_nhds_unique h2 h4
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hLm.aestronglyMeasurable hinv
  -- the constant is the integral
  have hbd : ∀ N x, |birkhoffAverage ℝ T g N x| ≤ C := by
    intro N x
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [birkhoffAverage_zero_apply, abs_zero]; exact (abs_nonneg _).trans (hC x)
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [birkhoffAverage_eq, abs_mul, abs_of_pos (inv_pos.2 hNpos), inv_mul_le_iff₀ hNpos]
      calc |∑ n ∈ range N, g (T^[n] x)| ≤ ∑ n ∈ range N, |g (T^[n] x)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ range N, C := sum_le_sum fun n _ => hC _
        _ = N * C := by rw [sum_const, card_range, nsmul_eq_mul]
  have hlimint : Tendsto (fun N => ∫ x, birkhoffAverage ℝ T g N x ∂μ) atTop (𝓝 (∫ x, L x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (measurable_birkhoffAverage hmp.measurable hg N).aestronglyMeasurable)
      (integrable_const C) (fun N => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hbd N x) hLt
  have hconst : Tendsto (fun N => ∫ x, birkhoffAverage ℝ T g N x ∂μ) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (integral_birkhoffAverage hmp hg hC N hN).symm
  have hLint : ∫ x, L x ∂μ = c := by
    rw [integral_congr_ae hc]; simp
  have hcg : c = ∫ x, g x ∂μ := by
    rw [← hLint]; exact tendsto_nhds_unique hlimint hconst
  filter_upwards [hLt, hc] with x h1 h2
  rwa [h2, hcg] at h1

theorem abs_birkhoffAverage_le {g : X → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (N : ℕ) (x : X) :
    |birkhoffAverage ℝ T g N x| ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [birkhoffAverage_zero_apply, abs_zero]; exact (abs_nonneg _).trans (hC x)
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [birkhoffAverage_eq, abs_mul, abs_of_pos (inv_pos.2 hNpos), inv_mul_le_iff₀ hNpos]
    calc |∑ n ∈ range N, g (T^[n] x)| ≤ ∑ n ∈ range N, |g (T^[n] x)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ range N, C := sum_le_sum fun n _ => hC _
      _ = N * C := by rw [sum_const, card_range, nsmul_eq_mul]

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [BorelSpace X]

theorem abs_integral_continuousMap_le (f : C(X, ℝ)) : |∫ x, f x ∂μ| ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x) (C := ‖f‖)
    (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  simpa [Real.norm_eq_abs] using this

/-- An ergodic measure on a compact metrizable space has a generic point. -/
theorem exists_generic_point (hT : Ergodic T μ) :
    ∃ x : X, ∀ f : C(X, ℝ),
      Tendsto (fun N => birkhoffAverage ℝ T f N x) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  have : Countable D := hDc.to_subtype
  have hgood : ∀ᵐ x ∂μ, ∀ d : D, Tendsto (fun N => birkhoffAverage ℝ T (d : C(X, ℝ)) N x)
      atTop (𝓝 (∫ x, (d : C(X, ℝ)) x ∂μ)) := by
    rw [ae_all_iff]
    intro d
    exact ae_tendsto_birkhoffAverage_integral hT (d : C(X, ℝ)).continuous.measurable
      (fun x => by rw [← Real.norm_eq_abs]; exact (d : C(X, ℝ)).norm_coe_le_norm x)
  obtain ⟨x, hx⟩ := hgood.exists
  refine ⟨x, fun f => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hdf, hdD⟩ := Metric.dense_iff.1 hDd f (ε / 3) (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hdf
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hx ⟨d, hdD⟩) (ε / 3) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  simp only at h1
  rw [Real.dist_eq] at h1 ⊢
  have h2 : |birkhoffAverage ℝ T f N x - birkhoffAverage ℝ T d N x| ≤ ‖d - f‖ := by
    rw [← birkhoffAverage_sub_apply]
    refine abs_birkhoffAverage_le (fun y => ?_) N x
    show |f y - d y| ≤ ‖d - f‖
    rw [← Real.norm_eq_abs, norm_sub_rev, ← ContinuousMap.sub_apply]
    exact (d - f).norm_coe_le_norm y
  have h3 : |∫ x, f x ∂μ - ∫ x, d x ∂μ| ≤ ‖d - f‖ := by
    have e : ∫ x, f x ∂μ - ∫ x, d x ∂μ = ∫ x, (f - d) x ∂μ := by
      rw [← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      rfl
    rw [e, norm_sub_rev]
    exact abs_integral_continuousMap_le (f - d)
  calc |birkhoffAverage ℝ T f N x - ∫ x, f x ∂μ|
      ≤ |birkhoffAverage ℝ T f N x - birkhoffAverage ℝ T d N x| +
        |birkhoffAverage ℝ T d N x - ∫ x, d x ∂μ| + |∫ x, d x ∂μ - ∫ x, f x ∂μ| := by
        have := abs_sub_le (birkhoffAverage ℝ T f N x) (birkhoffAverage ℝ T d N x)
          (∫ x, f x ∂μ)
        have := abs_sub_le (birkhoffAverage ℝ T d N x) (∫ x, d x ∂μ) (∫ x, f x ∂μ)
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ x, d x ∂μ)]
        linarith
    _ = ε := by ring

end Generic

section Lift

variable {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The empirical measure `(N+1)⁻¹ ∑_{n ≤ N} δ_{Sⁿ y}`. -/
def empMeasure (S : Y → Y) (y : Y) (N : ℕ) : Measure Y :=
  ((N : ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ range (N + 1), Measure.dirac (S^[n] y)

theorem isProbabilityMeasure_empMeasure (S : Y → Y) (y : Y) (N : ℕ) :
    IsProbabilityMeasure (empMeasure S y N) := by
  constructor
  simp only [empMeasure, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
    measure_univ, sum_const, card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem integral_empMeasure (S : Y → Y) (y : Y) (N : ℕ) (f : C(Y, ℝ)) :
    ∫ z, f z ∂(empMeasure S y N) = birkhoffAverage ℝ S f (N + 1) y := by
  have hint : ∀ n ∈ range (N + 1), Integrable (fun z => f z) (Measure.dirac (S^[n] y)) :=
    fun n _ => (BoundedContinuousFunction.mkOfCompact f).integrable _
  rw [empMeasure, integral_smul_measure, integral_finset_sum_measure hint]
  simp only [integral_dirac, birkhoffAverage_eq, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp)]
  push_cast
  rfl

theorem birkhoffAverage_comp_self (S : Y → Y) (f : Y → ℝ) (N : ℕ) (y : Y) :
    birkhoffAverage ℝ S (fun z => f (S z)) N y = birkhoffAverage ℝ S f N (S y) := by
  simp only [birkhoffAverage_eq]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← Function.iterate_succ_apply' S n y, Function.iterate_succ_apply]

theorem birkhoffAverage_semiconj {S : Y → Y} {T : X → X} {π : Y → X}
    (hc : ∀ y, π (S y) = T (π y)) (g : X → ℝ) (N : ℕ) (y : Y) :
    birkhoffAverage ℝ S (fun z => g (π z)) N y = birkhoffAverage ℝ T g N (π y) := by
  have hsc : Function.Semiconj π S T := hc
  simp only [birkhoffAverage_eq]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [(hsc.iterate_right n) y]

/-- `ν` is an `S`-invariant lift of `μ`, tested on continuous functions. -/
def IsInvLift (S : Y → Y) (π : Y → X) (μ : Measure X) (ν : ProbabilityMeasure Y) : Prop :=
  (∀ f : C(Y, ℝ), ∫ z, f (S z) ∂(ν : Measure Y) = ∫ z, f z ∂(ν : Measure Y)) ∧
    ∀ g : C(X, ℝ), ∫ z, g (π z) ∂(ν : Measure Y) = ∫ x, g x ∂μ

theorem isClosed_isInvLift {S : Y → Y} {π : Y → X} (hS : Continuous S) (hπ : Continuous π)
    (μ : Measure X) : IsClosed {ν : ProbabilityMeasure Y | IsInvLift S π μ ν} := by
  have e : {ν : ProbabilityMeasure Y | IsInvLift S π μ ν} =
      (⋂ f : C(Y, ℝ), {ν : ProbabilityMeasure Y |
        ∫ z, (f.comp ⟨S, hS⟩) z ∂(ν : Measure Y) = ∫ z, f z ∂(ν : Measure Y)}) ∩
      ⋂ g : C(X, ℝ), {ν : ProbabilityMeasure Y |
        ∫ z, (g.comp ⟨π, hπ⟩) z ∂(ν : Measure Y) = ∫ x, g x ∂μ} := by
    ext ν; simp [IsInvLift]
  rw [e]
  refine (isClosed_iInter fun f => isClosed_eq ?_ ?_).inter
    (isClosed_iInter fun g => isClosed_eq ?_ continuous_const)
  · exact ProbabilityMeasure.continuous_integral_continuousMap _
  · exact ProbabilityMeasure.continuous_integral_continuousMap _
  · exact ProbabilityMeasure.continuous_integral_continuousMap _

/-- An invariant lift exists: a weak limit of empirical measures over a lift of a generic
point. -/
theorem exists_isInvLift {S : Y → Y} {T : X → X} {π : Y → X} (hS : Continuous S)
    (hπ : Continuous π) (hsurj : Function.Surjective π) (hc : ∀ y, π (S y) = T (π y))
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ) :
    ∃ ν : ProbabilityMeasure Y, IsInvLift S π μ ν := by
  obtain ⟨x, hx⟩ := exists_generic_point hμ
  obtain ⟨y, rfl⟩ := hsurj x
  let P : ℕ → ProbabilityMeasure Y := fun N =>
    ⟨empMeasure S y N, isProbabilityMeasure_empMeasure S y N⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := P) fun _ => Set.mem_univ _
  have hint : ∀ f : C(Y, ℝ), Tendsto (fun k => ∫ z, f z ∂(P (φ k) : Measure Y)) atTop
      (𝓝 (∫ z, f z ∂(ν : Measure Y))) := fun f =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
      (BoundedContinuousFunction.mkOfCompact f)
  have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  refine ⟨ν, fun f => ?_, fun g => ?_⟩
  · have h1 := hint (f.comp ⟨S, hS⟩)
    have h2 := hint f
    have hb : Bornology.IsBounded (Set.range f) := by
      rw [isBounded_iff_forall_norm_le]
      exact ⟨‖f‖, by rintro _ ⟨z, rfl⟩; exact f.norm_coe_le_norm z⟩
    have base := (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb S y).comp hφ1
    have hd : Tendsto (fun k => ∫ z, (f.comp ⟨S, hS⟩) z ∂(P (φ k) : Measure Y) -
        ∫ z, f z ∂(P (φ k) : Measure Y)) atTop (𝓝 0) := by
      refine base.congr fun k => ?_
      simp only [Function.comp, P, ProbabilityMeasure.coe_mk]
      rw [integral_empMeasure, integral_empMeasure,
        show ⇑(f.comp ⟨S, hS⟩) = fun z => f (S z) from rfl, birkhoffAverage_comp_self]
    have := tendsto_nhds_unique (h1.sub h2) hd
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
    linarith
  · have h1 := hint (g.comp ⟨π, hπ⟩)
    have h2 : Tendsto (fun k => ∫ z, (g.comp ⟨π, hπ⟩) z ∂(P (φ k) : Measure Y)) atTop
        (𝓝 (∫ x, g x ∂μ)) := by
      refine ((hx g).comp hφ1).congr fun k => ?_
      simp only [Function.comp, P, ProbabilityMeasure.coe_mk]
      rw [integral_empMeasure, show ⇑(g.comp ⟨π, hπ⟩) = fun z => g (π z) from rfl,
        birkhoffAverage_semiconj hc]
    have := tendsto_nhds_unique h1 h2
    simpa using this

/-- The integral against a finite measure is continuous on `C(Y, ℝ)`. -/
theorem continuous_integral_continuousMap' (ν : Measure Y) [IsProbabilityMeasure ν] :
    Continuous fun f : C(Y, ℝ) => ∫ z, f z ∂ν := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact abs_integral_continuousMap_le (f - g)

/-- Extremality in the sense of integrals of continuous functions. -/
def IsLexExtreme (F : Set (ProbabilityMeasure Y)) (ν : ProbabilityMeasure Y) : Prop :=
  ∀ ν₁ ∈ F, ∀ ν₂ ∈ F, ∀ a : ℝ, 0 < a → a < 1 →
    (∀ f : C(Y, ℝ), ∫ z, f z ∂(ν : Measure Y) =
      a * ∫ z, f z ∂(ν₁ : Measure Y) + (1 - a) * ∫ z, f z ∂(ν₂ : Measure Y)) → ν₁ = ν

/-- A nonempty closed set of probability measures on `Y` contains a lexicographic maximizer
for a dense sequence of test functions, which is extreme. -/
theorem exists_lexExtreme {F : Set (ProbabilityMeasure Y)} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ ν ∈ F, IsLexExtreme F ν := by
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq C(Y, ℝ)
  let J : ProbabilityMeasure Y → ℕ → ℝ := fun ν k => ∫ z, d k z ∂(ν : Measure Y)
  have hJc : ∀ k, Continuous fun ν => J ν k := fun k =>
    ProbabilityMeasure.continuous_integral_continuousMap (d k)
  let Fs : ℕ → Set (ProbabilityMeasure Y) := fun k => Nat.rec F
    (fun k Fk => Fk ∩ ⋂ ν' ∈ Fk, {ν | J ν' k ≤ J ν k}) k
  have hFs0 : Fs 0 = F := rfl
  have hFsS : ∀ k, Fs (k + 1) = Fs k ∩ ⋂ ν' ∈ Fs k, {ν | J ν' k ≤ J ν k} := fun k => rfl
  have hcl : ∀ k, IsClosed (Fs k) := by
    intro k
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [hFsS]
      exact ih.inter (isClosed_biInter fun ν' _ =>
        isClosed_le continuous_const (hJc k))
  have hne' : ∀ k, (Fs k).Nonempty := by
    intro k
    induction k with
    | zero => exact hne
    | succ k ih =>
      obtain ⟨ν, hν, hmax⟩ := (hcl k).isCompact.exists_isMaxOn ih (hJc k).continuousOn
      exact ⟨ν, by rw [hFsS]; exact ⟨hν, Set.mem_iInter₂.2 fun ν' hν' => hmax hν'⟩⟩
  have hsub : ∀ k, Fs (k + 1) ⊆ Fs k := fun k => by rw [hFsS]; exact Set.inter_subset_left
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Fs hsub
    hne' (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hν
  refine ⟨ν, hν 0, fun ν₁ h₁ ν₂ h₂ a ha0 ha1 hcomb => ?_⟩
  -- both stay in every `Fs k` and have the same `J`
  have key : ∀ k, ν₁ ∈ Fs k ∧ ν₂ ∈ Fs k := by
    intro k
    induction k with
    | zero => exact ⟨h₁, h₂⟩
    | succ k ih =>
      have hνk := hν (k + 1)
      rw [hFsS] at hνk
      have hmax := Set.mem_iInter₂.1 hνk.2
      have e1 := hmax ν₁ ih.1
      have e2 := hmax ν₂ ih.2
      have hc := hcomb (d k)
      simp only [Set.mem_setOf_eq, J] at e1 e2
      have q1 : J ν₁ k = J ν k := by simp only [J]; nlinarith
      have q2 : J ν₂ k = J ν k := by simp only [J]; nlinarith
      exact ⟨⟨ih.1, Set.mem_iInter₂.2 fun ν' hν' => by
          have := Set.mem_iInter₂.1 hνk.2 ν' hν'
          simp only [Set.mem_setOf_eq] at this ⊢; rw [q1]; exact this⟩,
        ⟨ih.2, Set.mem_iInter₂.2 fun ν' hν' => by
          have := Set.mem_iInter₂.1 hνk.2 ν' hν'
          simp only [Set.mem_setOf_eq] at this ⊢; rw [q2]; exact this⟩⟩
  have hJ : ∀ k, J ν₁ k = J ν k := by
    intro k
    have hνk := hν (k + 1)
    rw [hFsS] at hνk
    have e1 := Set.mem_iInter₂.1 hνk.2 ν₁ (key k).1
    have e2 := Set.mem_iInter₂.1 hνk.2 ν₂ (key k).2
    have hc := hcomb (d k)
    simp only [Set.mem_setOf_eq, J] at e1 e2 ⊢
    nlinarith
  -- equal integrals of all continuous functions
  have hall : ∀ f : C(Y, ℝ), ∫ z, f z ∂(ν₁ : Measure Y) = ∫ z, f z ∂(ν : Measure Y) := by
    intro f
    have hcl' : IsClosed {f : C(Y, ℝ) | ∫ z, f z ∂(ν₁ : Measure Y) =
        ∫ z, f z ∂(ν : Measure Y)} :=
      isClosed_eq (continuous_integral_continuousMap' _) (continuous_integral_continuousMap' _)
    exact hd.induction_on (p := fun f => ∫ z, f z ∂(ν₁ : Measure Y) =
      ∫ z, f z ∂(ν : Measure Y)) f hcl' hJ
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have := hall (f.toContinuousMap)
  simpa using this

end Lift

section MainTheorems

variable {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem map_eq_of_forall_integral {S : Y → Y} (hS : Continuous S) (ν : Measure Y)
    [IsProbabilityMeasure ν]
    (h : ∀ f : C(Y, ℝ), ∫ z, f (S z) ∂ν = ∫ z, f z ∂ν) : ν.map S = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hS.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h f.toContinuousMap

theorem map_eq_of_forall_integral' {π : Y → X} (hπ : Continuous π) (ν : Measure Y)
    [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ g : C(X, ℝ), ∫ z, g (π z) ∂ν = ∫ x, g x ∂μ) : ν.map π = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact h g.toContinuousMap

/-- The normalized restriction of an invariant lift to an invariant set of positive mass is
again an invariant lift (its projection is absolutely continuous to the ergodic `μ`). -/
theorem isInvLift_restrict {S : Y → Y} {T : X → X} {π : Y → X} (hS : Continuous S)
    (hT : Continuous T) (hπ : Continuous π) (hc : ∀ y, π (S y) = T (π y))
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ)
    (m : Measure Y) [IsProbabilityMeasure m] (hmS : m.map S = m) (hmπ : m.map π = μ)
    {B : Set Y} (hB : MeasurableSet B) (hBinv : S ⁻¹' B = B) (hB0 : m B ≠ 0) :
    IsProbabilityMeasure ((m B)⁻¹ • m.restrict B) ∧
      ((m B)⁻¹ • m.restrict B).map S = (m B)⁻¹ • m.restrict B ∧
      ((m B)⁻¹ • m.restrict B).map π = μ := by
  set ρ : Measure Y := (m B)⁻¹ • m.restrict B with hρ
  have hρp : IsProbabilityMeasure ρ := by
    constructor
    rw [hρ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hB0 (measure_ne_top _ _)]
  have hres : (m.restrict B).map S = m.restrict B := by
    calc (m.restrict B).map S = (m.restrict (S ⁻¹' B)).map S := by rw [hBinv]
      _ = (m.map S).restrict B := (Measure.restrict_map hS.measurable hB).symm
      _ = m.restrict B := by rw [hmS]
  have hρS : ρ.map S = ρ := by
    rw [hρ, Measure.map_smul, hres]
    exact hS.measurable.aemeasurable
  have hTπ : T ∘ π = π ∘ S := funext fun y => (hc y).symm
  have hρT : (ρ.map π).map T = ρ.map π := by
    rw [Measure.map_map hT.measurable hπ.measurable, hTπ,
      ← Measure.map_map hπ.measurable hS.measurable, hρS]
  have hac : ρ.map π ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
    rw [Measure.map_apply hπ.measurable hs, hρ, Measure.smul_apply,
      Measure.restrict_apply (hπ.measurable hs), smul_eq_mul]
    have h1 : m (π ⁻¹' s ∩ B) ≤ m (π ⁻¹' s) := measure_mono Set.inter_subset_left
    have h2 : m (π ⁻¹' s) = 0 := by
      rw [← Measure.map_apply hπ.measurable hs, hmπ, hμs]
    rw [nonpos_iff_eq_zero.1 (h1.trans h2.le), mul_zero]
  exact ⟨hρp, hρS, hμ.eq_of_absolutelyContinuous ⟨hT.measurable, hρT⟩ hac⟩

theorem integral_restrict_smul (m : Measure Y) [IsFiniteMeasure m] {B : Set Y} (f : Y → ℝ) :
    ∫ z, f z ∂((m B)⁻¹ • m.restrict B) = ((m B).toReal)⁻¹ * ∫ z in B, f z ∂m := by
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- Proof of `ErgodicLift`. -/
theorem ergodicLift_holds : ErgodicLift := by
  intro Y X _ _ _ _ _ _ _ _ _ _ S T π hS hT hπ hsurj hc μ hμp hμ
  have := hμp
  obtain ⟨ν, hνF, hext⟩ := exists_lexExtreme (isClosed_isInvLift hS hπ μ)
    (exists_isInvLift hS hπ hsurj hc hμ)
  set m : Measure Y := (ν : Measure Y) with hm
  have hmS : m.map S = m := map_eq_of_forall_integral hS m hνF.1
  have hmπ : m.map π = μ := map_eq_of_forall_integral' hπ m μ hνF.2
  refine ⟨m, inferInstance, ⟨⟨hS.measurable, hmS⟩, ⟨fun A hA hAinv => ?_⟩⟩, hmπ⟩
  rw [eventuallyEmptyOrUniv_iff]
  by_contra hne
  push Not at hne
  have hA0 : m A ≠ 0 := fun h => hne.2 (measure_eq_zero_iff_ae_notMem.1 h)
  have hAc0 : m Aᶜ ≠ 0 := fun h => hne.1 (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx hxA
    exact hx hxA)
  have hAcm : MeasurableSet Aᶜ := hA.compl
  have hAcinv : S ⁻¹' Aᶜ = Aᶜ := by rw [Set.preimage_compl, hAinv]
  obtain ⟨hpA, hSA, hπA⟩ := isInvLift_restrict hS hT hπ hc hμ m hmS hmπ hA hAinv hA0
  obtain ⟨hpB, hSB, hπB⟩ := isInvLift_restrict hS hT hπ hc hμ m hmS hmπ hAcm hAcinv hAc0
  let νA : ProbabilityMeasure Y := ⟨(m A)⁻¹ • m.restrict A, hpA⟩
  let νB : ProbabilityMeasure Y := ⟨(m Aᶜ)⁻¹ • m.restrict Aᶜ, hpB⟩
  have hlift : ∀ (ρ : ProbabilityMeasure Y), (ρ : Measure Y).map S = ρ →
      (ρ : Measure Y).map π = μ → IsInvLift S π μ ρ := by
    intro ρ h1 h2
    refine ⟨fun f => ?_, fun g => ?_⟩
    · rw [← integral_map hS.measurable.aemeasurable f.continuous.aestronglyMeasurable, h1]
    · rw [← integral_map hπ.measurable.aemeasurable g.continuous.aestronglyMeasurable, h2]
  have hFA : IsInvLift S π μ νA := hlift νA hSA hπA
  have hFB : IsInvLift S π μ νB := hlift νB hSB hπB
  -- the weights
  set a : ℝ := (m A).toReal with ha
  have hsum : (m A).toReal + (m Aᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hA, measure_univ, ENNReal.toReal_one]
  have ha0 : 0 < a := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  have hb0 : 0 < (m Aᶜ).toReal := ENNReal.toReal_pos hAc0 (measure_ne_top _ _)
  have ha1 : a < 1 := by linarith
  have hcomb : ∀ f : C(Y, ℝ), ∫ z, f z ∂(ν : Measure Y) =
      a * ∫ z, f z ∂(νA : Measure Y) + (1 - a) * ∫ z, f z ∂(νB : Measure Y) := by
    intro f
    have hfi : Integrable (fun z => f z) m := (BoundedContinuousFunction.mkOfCompact f).integrable _
    show ∫ z, f z ∂m = a * ∫ z, f z ∂((m A)⁻¹ • m.restrict A) +
      (1 - a) * ∫ z, f z ∂((m Aᶜ)⁻¹ • m.restrict Aᶜ)
    rw [integral_restrict_smul, integral_restrict_smul, ← integral_add_compl hA hfi,
      show 1 - a = (m Aᶜ).toReal by linarith]
    have hA' : (m A).toReal ≠ 0 := ha0.ne'
    have hB' : (m Aᶜ).toReal ≠ 0 := hb0.ne'
    rw [ha]
    field_simp
  have heq := hext νA hFA νB hFB a ha0 ha1 hcomb
  have h1 : (νA : Measure Y) Aᶜ = 0 := by
    show ((m A)⁻¹ • m.restrict A) Aᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply hAcm, Set.compl_inter_self, measure_empty,
      smul_zero]
  rw [heq] at h1
  exact hAc0 h1

end MainTheorems

end

end GelfondSarnak.MorphicInputs
