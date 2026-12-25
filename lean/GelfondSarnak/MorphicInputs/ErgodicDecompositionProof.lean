import GelfondSarnak.MorphicInputs.ErgodicDecomposition
import GelfondSarnak.MorphicInputs.ErgodicLiftProof
import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Proof of the finite ergodic decomposition

This file proves the standard statement `FiniteErgodicDecompositionStd`
(`MorphicInputs/ErgodicDecomposition.lean`), used in the proofs of d:ac-transfer and
d:density-power in the paper (Appendix E: "Write `ν = ∑_i a_i ν_i` for the finite ergodic
list. Choose disjoint invariant Borel sets `X_i` …").

The proof follows the classical construction of the ergodic decomposition through conditional
measures (Einsiedler–Ward, GTM 259, §6.1):

* `κ = condExpKernel ν 𝓘` is the kernel of conditional measures of `ν` given the σ-algebra
  `𝓘 = MeasurableSpace.invariants T` of strictly invariant sets (Mathlib).
* For `ν`-almost every `z`, `κ z` is `T`-invariant (`ae_measurePreserving_condKernel`), and the
  Birkhoff averages of `1_B` converge `κ z`-almost everywhere to `κ z (B)` for every `B` in a
  countable generating algebra (`ae_ae_tendsto_condKernel`); by the criterion
  `ergodic_of_tendsto_indicator` the measure `κ z` is ergodic.
* Hence `κ z` lies in the finite list for almost every `z`; the level sets `{z | κ z = μ}` are
  strictly invariant, and `ν` restricted to such a set is a multiple of `μ`
  (`finiteErgodicDecompositionStd_holds`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset ProbabilityTheory
open scoped ENNReal symmDiff

namespace GelfondSarnak.MorphicInputs

noncomputable section

section Criterion

variable {X : Type*} [MeasurableSpace X] {T : X → X}

omit [MeasurableSpace X] in
theorem iterate_mem_iff_of_invariant {s : Set X} (hs : T ⁻¹' s = s) (n : ℕ) (x : X) :
    T^[n] x ∈ s ↔ x ∈ s := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (T x)).trans (Set.ext_iff.mp hs x)

theorem setIntegral_comp_iterate_of_invariant {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {s : Set X} (hsm : MeasurableSet s) (hs : T ⁻¹' s = s) {g : X → ℝ} (hg : Measurable g)
    (n : ℕ) : ∫ x in s, g (T^[n] x) ∂μ = ∫ x in s, g x ∂μ := by
  calc ∫ x in s, g (T^[n] x) ∂μ = ∫ x, s.indicator g (T^[n] x) ∂μ := by
        rw [← integral_indicator hsm]
        congr 1
        funext x
        have hx' := iterate_mem_iff_of_invariant hs n x
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx'.2 hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx'.1 hx)]
    _ = ∫ x, s.indicator g x ∂μ := by
        rw [← integral_map (hT.iterate n).measurable.aemeasurable
          (by rw [(hT.iterate n).map_eq]; exact (hg.indicator hsm).aestronglyMeasurable),
          (hT.iterate n).map_eq]
    _ = ∫ x in s, g x ∂μ := integral_indicator hsm

/-- Birkhoff averages have the same integral as the function over every strictly invariant
set. -/
theorem setIntegral_birkhoffAverage {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {s : Set X} (hsm : MeasurableSet s) (hs : T ⁻¹' s = s)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in s, birkhoffAverage ℝ T g N x ∂μ = ∫ x in s, g x ∂μ := by
  have hint : ∀ n ∈ range N, Integrable (fun x => g (T^[n] x)) (μ.restrict s) := fun n _ =>
    Integrable.of_bound (hg.comp (hT.iterate n).measurable).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC _)
  simp_rw [birkhoffAverage_eq]
  rw [integral_const_mul, integral_finsetSum _ hint]
  simp_rw [setIntegral_comp_iterate_of_invariant hT hsm hs hg]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN', one_mul]

/-- ERGODICITY CRITERION. An invariant probability is ergodic as soon as, for every set `B` of
a measure-dense family, the Birkhoff averages of `1_B` converge almost everywhere to `μ(B)`.
For a strictly invariant `s` and `B` close to `s`, `∫ |1_s − μ(B)| ≤ μ(s ∆ B)`, which forces
`μ(s)(1 − μ(s)) ≤ μ(s ∆ B)`. -/
theorem ergodic_of_tendsto_indicator {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {𝒜 : Set (Set X)} (h𝒜 : μ.MeasureDense 𝒜)
    (hconv : ∀ B ∈ 𝒜, ∀ᵐ x ∂μ, Tendsto (fun N => birkhoffAverage ℝ T (B.indicator 1) N x)
      atTop (𝓝 (μ.real B))) :
    Ergodic T μ := by
  refine ⟨hT, ⟨fun s hsm hs => ?_⟩⟩
  have ha0 : 0 ≤ μ.real s := measureReal_nonneg
  have ha1 : μ.real s ≤ 1 := measureReal_le_one
  have key : ∀ ε, 0 < ε → μ.real s * (1 - μ.real s) ≤ ε := by
    intro ε hε
    obtain ⟨B, hB, hsB⟩ := h𝒜.approx s hsm (measure_ne_top μ s) ε hε
    have hBm : MeasurableSet B := h𝒜.measurable B hB
    have hc0 : 0 ≤ μ.real B := measureReal_nonneg
    have hc1 : μ.real B ≤ 1 := measureReal_le_one
    have hδ : μ.real (s ∆ B) < ε := ENNReal.toReal_lt_of_lt_ofReal hsB
    set fs : X → ℝ := s.indicator 1 with hfs_def
    set fB : X → ℝ := B.indicator 1 with hfB_def
    set fd : X → ℝ := (s ∆ B).indicator 1 with hfd_def
    have hfsm : Measurable fs := measurable_one.indicator hsm
    have hfBm : Measurable fB := measurable_one.indicator hBm
    have hfdm : Measurable fd := measurable_one.indicator (hsm.symmDiff hBm)
    have hind : ∀ (t : Set X) (x : X), |t.indicator (1 : X → ℝ) x| ≤ 1 := fun t x => by
      by_cases hx : x ∈ t
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hfs : ∀ x, |fs x| ≤ 1 := hind s
    have hfB : ∀ x, |fB x| ≤ 1 := hind B
    have hfd : ∀ x, |fd x| ≤ 1 := hind (s ∆ B)
    have hfsT : ∀ n x, fs (T^[n] x) = fs x := fun n x => by
      simp only [hfs_def]
      have hx' := iterate_mem_iff_of_invariant hs n x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx'.2 hx)]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx'.1 hx)]
    have hdiff : ∀ y, |fs y - fB y| = fd y := fun y => by
      simp only [hfs_def, hfB_def, hfd_def]
      by_cases h1 : y ∈ s <;> by_cases h2 : y ∈ B
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (by simp [Set.mem_symmDiff, h1, h2])]
        simp
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (by simp [Set.mem_symmDiff, h1, h2])]
        simp
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (by simp [Set.mem_symmDiff, h1, h2])]
        simp
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (by simp [Set.mem_symmDiff, h1, h2])]
        simp
    have hpt : ∀ N, 1 ≤ N → ∀ x,
        |fs x - birkhoffAverage ℝ T fB N x| ≤ birkhoffAverage ℝ T fd N x := by
      intro N hN x
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have e1 : fs x = (N : ℝ)⁻¹ * ∑ n ∈ range N, fs (T^[n] x) := by
        simp_rw [hfsT]
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      rw [birkhoffAverage_eq, birkhoffAverage_eq, e1, ← mul_sub, ← sum_sub_distrib, abs_mul,
        abs_of_pos (inv_pos.2 hNpos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNpos.le)
      calc |∑ n ∈ range N, (fs (T^[n] x) - fB (T^[n] x))|
          ≤ ∑ n ∈ range N, |fs (T^[n] x) - fB (T^[n] x)| := abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ range N, fd (T^[n] x) := sum_congr rfl fun n _ => hdiff _
    have hint_d : ∀ N, 1 ≤ N → ∫ x, birkhoffAverage ℝ T fd N x ∂μ = μ.real (s ∆ B) := by
      intro N hN
      have h := setIntegral_birkhoffAverage hT MeasurableSet.univ Set.preimage_univ hfdm hfd N hN
      simp only [Measure.restrict_univ] at h
      rw [h]
      exact integral_indicator_one (hsm.symmDiff hBm)
    have hbd2 : ∀ N x, ‖|fs x - birkhoffAverage ℝ T fB N x|‖ ≤ 2 := by
      intro N x
      have h1 := abs_le.1 (hfs x)
      have h2 := abs_le.1 (abs_birkhoffAverage_le (T := T) hfB N x)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hle : ∀ N, 1 ≤ N →
        ∫ x, |fs x - birkhoffAverage ℝ T fB N x| ∂μ ≤ μ.real (s ∆ B) := by
      intro N hN
      rw [← hint_d N hN]
      refine integral_mono ?_ ?_ (hpt N hN)
      · exact Integrable.of_bound
          (continuous_abs.measurable.comp
            (hfsm.sub (measurable_birkhoffAverage hT.measurable hfBm N))).aestronglyMeasurable
          2 (Eventually.of_forall fun x => hbd2 N x)
      · exact Integrable.of_bound
          (measurable_birkhoffAverage hT.measurable hfdm N).aestronglyMeasurable 1
          (Eventually.of_forall fun x => abs_birkhoffAverage_le (T := T) hfd N x)
    have hlim : Tendsto (fun N => ∫ x, |fs x - birkhoffAverage ℝ T fB N x| ∂μ) atTop
        (𝓝 (∫ x, |fs x - μ.real B| ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ)) (fun N => ?_)
        (integrable_const 2) (fun N => Eventually.of_forall fun x => hbd2 N x) ?_
      · exact (continuous_abs.measurable.comp
          (hfsm.sub (measurable_birkhoffAverage hT.measurable hfBm N))).aestronglyMeasurable
      · filter_upwards [hconv B hB] with x hx
        exact (tendsto_const_nhds.sub hx).abs
    have hupper : ∫ x, |fs x - μ.real B| ∂μ ≤ μ.real (s ∆ B) :=
      le_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩)
    have hpt2 : ∀ x, s.indicator (fun _ => 1 - 2 * μ.real B) x + μ.real B ≤ |fs x - μ.real B| := by
      intro x
      by_cases hx : x ∈ s
      · simp only [hfs_def, Set.indicator_of_mem hx, Pi.one_apply]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [hfs_def, Set.indicator_of_notMem hx]
        rw [zero_sub, abs_neg, abs_of_nonneg hc0]
        linarith
    have hI : ∫ x, (s.indicator (fun _ => 1 - 2 * μ.real B) x + μ.real B) ∂μ =
        μ.real s * (1 - 2 * μ.real B) + μ.real B := by
      rw [integral_add ((integrable_const _).indicator hsm) (integrable_const _),
        integral_indicator_const _ hsm, integral_const]
      simp [smul_eq_mul]
    have hlower : μ.real s * (1 - 2 * μ.real B) + μ.real B ≤ ∫ x, |fs x - μ.real B| ∂μ := by
      rw [← hI]
      refine integral_mono (((integrable_const _).indicator hsm).add (integrable_const _)) ?_ hpt2
      refine Integrable.of_bound (continuous_abs.measurable.comp
        (hfsm.sub measurable_const)).aestronglyMeasurable 2
        (Eventually.of_forall fun x => ?_)
      have h1 := abs_le.1 (hfs x)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    nlinarith [sq_nonneg (μ.real s - μ.real B), mul_nonneg hc0 (sub_nonneg.2 hc1)]
  have hzero : μ.real s * (1 - μ.real s) = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by linarith [key ε hε])
      (mul_nonneg ha0 (sub_nonneg.2 ha1))
  rw [eventuallyEmptyOrUniv_iff]
  rcases mul_eq_zero.1 hzero with h0 | h1
  · right
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top μ s)).1 h0)
  · left
    have hc : μ.real sᶜ = 0 := by rw [probReal_compl_eq_one_sub hsm]; linarith
    exact mem_ae_iff.2 ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 hc)

end Criterion

section Decomposition

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] {T : Z → Z}
  {ν : Measure Z} [IsProbabilityMeasure ν]

/-- Integral of the conditional measures `κ z (B)` over a strictly invariant set `s`. -/
theorem setIntegral_condKernel_real {s B : Set Z}
    (hs : MeasurableSet[MeasurableSpace.invariants T] s) (hB : MeasurableSet B) :
    ∫ z in s, (condExpKernel ν (MeasurableSpace.invariants T) z).real B ∂ν = ν.real (s ∩ B) := by
  have hm := MeasurableSpace.invariants_le T
  rw [setIntegral_congr_ae (hm s hs) ((condExpKernel_ae_eq_condExp hm hB).mono fun z hz _ => hz),
    setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hB) hs,
    integral_indicator_const _ hB, smul_eq_mul, mul_one, measureReal_restrict_apply hB,
    Set.inter_comm]

/-- The conditional measures are almost surely `T`-invariant on each measurable set. -/
theorem ae_condKernel_preimage (hT : MeasurePreserving T ν ν) {B : Set Z} (hB : MeasurableSet B) :
    ∀ᵐ z ∂ν, condExpKernel ν (MeasurableSpace.invariants T) z (T ⁻¹' B) =
      condExpKernel ν (MeasurableSpace.invariants T) z B := by
  have hm := MeasurableSpace.invariants_le T
  have hTB : MeasurableSet (T ⁻¹' B) := hT.measurable hB
  have hreal : (fun z => (condExpKernel ν (MeasurableSpace.invariants T) z).real (T ⁻¹' B))
      =ᵐ[ν] (fun z => (condExpKernel ν (MeasurableSpace.invariants T) z).real B) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
      (fun s _ _ => (integrable_toReal_condExpKernel hTB).integrableOn)
      (fun s _ _ => (integrable_toReal_condExpKernel hB).integrableOn)
      (fun s hs _ => ?_)
      (measurable_condExpKernel hTB).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
      (measurable_condExpKernel hB).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
    rw [setIntegral_condKernel_real hs hTB, setIntegral_condKernel_real hs hB]
    have hs' := MeasurableSpace.measurableSet_invariants.1 hs
    have : s ∩ T ⁻¹' B = T ⁻¹' (s ∩ B) := by rw [Set.preimage_inter, hs'.2]
    rw [this]
    exact congrArg ENNReal.toReal (hT.measure_preimage (hs'.1.inter hB).nullMeasurableSet)
  filter_upwards [hreal] with z hz
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hz

/-- On strictly invariant sets the conditional measures are almost surely indicators. -/
theorem ae_condKernel_real_invariant {C : Set Z}
    (hC : MeasurableSet[MeasurableSpace.invariants T] C) :
    ∀ᵐ z ∂ν, (condExpKernel ν (MeasurableSpace.invariants T) z).real C =
      C.indicator (fun _ => (1 : ℝ)) z := by
  have hm := MeasurableSpace.invariants_le T
  have h := condExpKernel_ae_eq_condExp (μ := ν) hm (hm C hC)
  rw [condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hC)
    ((integrable_const (1 : ℝ)).indicator (hm C hC))] at h
  exact h

/-- Almost every conditional measure is carried by a level set of each invariant function. -/
theorem ae_ae_eq_of_measurable_invariants {g : Z → ℝ}
    (hg : Measurable[MeasurableSpace.invariants T] g) :
    ∀ᵐ z ∂ν, ∀ᵐ w ∂(condExpKernel ν (MeasurableSpace.invariants T) z), g w = g z := by
  have hm := MeasurableSpace.invariants_le T
  have hC : ∀ q : ℚ, MeasurableSet[MeasurableSpace.invariants T] (g ⁻¹' Set.Iio (q : ℝ)) :=
    fun q => hg measurableSet_Iio
  have h := ae_all_iff.2 fun q : ℚ => ae_condKernel_real_invariant (ν := ν) (hC q)
  filter_upwards [h] with z hz
  have hq : ∀ q : ℚ, ∀ᵐ w ∂(condExpKernel ν (MeasurableSpace.invariants T) z),
      (g z < q → g w < q) ∧ ((q : ℝ) ≤ g z → (q : ℝ) ≤ g w) := by
    intro q
    have hmq : MeasurableSet (g ⁻¹' Set.Iio (q : ℝ)) := hm _ (hC q)
    by_cases hzq : g z < q
    · have h1 : (condExpKernel ν (MeasurableSpace.invariants T) z).real
          (g ⁻¹' Set.Iio (q : ℝ)) = 1 := by
        rw [hz q, Set.indicator_of_mem (show z ∈ g ⁻¹' Set.Iio (q : ℝ) from hzq)]
      have h2 : condExpKernel ν (MeasurableSpace.invariants T) z (g ⁻¹' Set.Iio (q : ℝ)) = 1 :=
        (ENNReal.toReal_eq_one_iff _).1 h1
      have h3 : condExpKernel ν (MeasurableSpace.invariants T) z
          (g ⁻¹' Set.Iio (q : ℝ))ᶜ = 0 := (prob_compl_eq_zero_iff hmq).2 h2
      filter_upwards [mem_ae_iff.2 h3] with w hw
      exact ⟨fun _ => hw, fun h' => absurd hzq (not_lt.2 h')⟩
    · have h1 : (condExpKernel ν (MeasurableSpace.invariants T) z).real
          (g ⁻¹' Set.Iio (q : ℝ)) = 0 := by
        rw [hz q, Set.indicator_of_notMem (show z ∉ g ⁻¹' Set.Iio (q : ℝ) from hzq)]
      have h2 : condExpKernel ν (MeasurableSpace.invariants T) z (g ⁻¹' Set.Iio (q : ℝ)) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with w hw
      exact ⟨fun h' => absurd h' hzq, fun _ => not_lt.1 hw⟩
  filter_upwards [ae_all_iff.2 hq] with w hw
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact absurd ((hw q).2 hq2.le) (not_le.2 hq1)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    exact absurd ((hw q).1 hq1) (not_lt.2 hq2.le)

/-- A `ν`-almost sure property holds `κ z`-almost surely for `ν`-almost every `z`. -/
theorem ae_ae_condKernel {p : Z → Prop} (h : ∀ᵐ w ∂ν, p w) :
    ∀ᵐ z ∂ν, ∀ᵐ w ∂(condExpKernel ν (MeasurableSpace.invariants T) z), p w := by
  have hm := MeasurableSpace.invariants_le T
  have h' : ∀ᵐ w ∂(condExpKernel ν (MeasurableSpace.invariants T) ∘ₘ ν.trim hm), p w := by
    rw [condExpKernel_comp_trim hm]; exact h
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h')

/-- The Birkhoff averages of `1_B` converge almost surely to the conditional measure of `B`. -/
theorem ae_tendsto_birkhoffAverage_condKernel (hT : MeasurePreserving T ν ν) {B : Set Z}
    (hB : MeasurableSet B) :
    ∀ᵐ z ∂ν, Tendsto (fun N => birkhoffAverage ℝ T (B.indicator 1) N z) atTop
      (𝓝 ((condExpKernel ν (MeasurableSpace.invariants T) z).real B)) := by
  have hm := MeasurableSpace.invariants_le T
  set f : Z → ℝ := B.indicator 1 with hf_def
  have hfm : Measurable f := measurable_one.indicator hB
  have hf1 : ∀ x, |f x| ≤ 1 := fun x => by
    by_cases hx : x ∈ B
    · simp [hf_def, Set.indicator_of_mem hx]
    · simp [hf_def, Set.indicator_of_notMem hx]
  set u : Z → ℝ := fun x => limUnder atTop (fun N => birkhoffAverage ℝ T f N x) with hu_def
  have hconv : ∀ᵐ x ∂ν, Tendsto (fun N => birkhoffAverage ℝ T f N x) atTop (𝓝 (u x)) :=
    (ae_exists_tendsto_birkhoffAverage hT hfm hf1).mono fun x ⟨l, hl⟩ =>
      tendsto_nhds_limUnder ⟨l, hl⟩
  have huT : ∀ x, u (T x) = u x := by
    intro x
    have hsh := tendsto_birkhoffAverage_shift (S := T) hf1 x
    by_cases hx : ∃ l, Tendsto (fun N => birkhoffAverage ℝ T f N x) atTop (𝓝 l)
    · obtain ⟨l, hl⟩ := hx
      have hl' : Tendsto (fun N => birkhoffAverage ℝ T f N (T x)) atTop (𝓝 l) := by
        simpa using hl.add hsh
      simp only [hu_def]
      rw [hl'.limUnder_eq, hl.limUnder_eq]
    · have hx' : ¬ ∃ l, Tendsto (fun N => birkhoffAverage ℝ T f N (T x)) atTop (𝓝 l) := by
        rintro ⟨l, hl⟩
        exact hx ⟨l, by simpa using hl.sub hsh⟩
      simp only [hu_def]
      rw [limUnder_of_not_tendsto hx, limUnder_of_not_tendsto hx']
  have hum : Measurable u :=
    (StronglyMeasurable.limUnder fun N =>
      (measurable_birkhoffAverage hT.measurable hfm N).stronglyMeasurable).measurable
  have hum' : Measurable[MeasurableSpace.invariants T] u := by
    refine MeasurableSpace.measurable_invariants_dom.2 ⟨hum, fun s _ => ?_⟩
    have : u ∘ T = u := funext huT
    rw [this]
  have hu1 : ∀ᵐ x ∂ν, ‖u x‖ ≤ 1 := by
    filter_upwards [hconv] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' hx.abs fun N => abs_birkhoffAverage_le hf1 N x
  have hu_int : Integrable u ν := Integrable.of_bound hum.aestronglyMeasurable 1 hu1
  have hident : u =ᵐ[ν] ν[B.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.invariants T] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hB)
      (fun s _ _ => hu_int.integrableOn) (fun s hs _ => ?_)
      hum'.stronglyMeasurable.aestronglyMeasurable
    have hs' := MeasurableSpace.measurableSet_invariants.1 hs
    have hlim : Tendsto (fun N => ∫ x in s, birkhoffAverage ℝ T f N x ∂ν) atTop
        (𝓝 (∫ x in s, u x ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun N => (measurable_birkhoffAverage hT.measurable hfm N).aestronglyMeasurable)
        (integrable_const 1) (fun N => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_birkhoffAverage_le hf1 N x)
        (ae_restrict_of_ae hconv)
    have hconst : Tendsto (fun N => ∫ x in s, birkhoffAverage ℝ T f N x ∂ν) atTop
        (𝓝 (∫ x in s, f x ∂ν)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (setIntegral_birkhoffAverage hT hs'.1 hs'.2 hfm hf1 N hN).symm
    exact tendsto_nhds_unique hlim hconst
  have h2 := condExpKernel_ae_eq_condExp (μ := ν) hm hB
  filter_upwards [hconv, hident, h2] with x h1 h3 h4
  have h5 : (condExpKernel ν (MeasurableSpace.invariants T) x).real B = u x := h4.trans h3.symm
  rw [h5]
  exact h1

/-- For almost every `z`, the Birkhoff averages of `1_B` converge `κ z`-almost surely to the
constant `κ z (B)`. -/
theorem ae_ae_tendsto_condKernel (hT : MeasurePreserving T ν ν) {B : Set Z}
    (hB : MeasurableSet B) :
    ∀ᵐ z ∂ν, ∀ᵐ w ∂(condExpKernel ν (MeasurableSpace.invariants T) z),
      Tendsto (fun N => birkhoffAverage ℝ T (B.indicator 1) N w) atTop
        (𝓝 ((condExpKernel ν (MeasurableSpace.invariants T) z).real B)) := by
  have h1 := ae_ae_condKernel (ν := ν) (T := T) (ae_tendsto_birkhoffAverage_condKernel hT hB)
  have h2 := ae_ae_eq_of_measurable_invariants (ν := ν)
    (g := fun w => (condExpKernel ν (MeasurableSpace.invariants T) w).real B)
    (measurable_condExpKernel hB).ennreal_toReal
  filter_upwards [h1, h2] with z hz1 hz2
  filter_upwards [hz1, hz2] with w hw1 hw2
  rw [← hw2]
  exact hw1

end Decomposition

/-- Proof of `FiniteErgodicDecompositionStd` (finite ergodic decomposition on a standard
Borel space). The conditional measures `κ z` of `ν` given the invariant σ-algebra are almost
surely invariant, carried by `Y` and ergodic, hence lie in the finite ergodic list; the
pieces are the level sets `{z | κ z = μ}` of positive mass, on which `ν` is `ν(A_μ) • μ`. -/
theorem finiteErgodicDecompositionStd_holds : FiniteErgodicDecompositionStd := by
  classical
  rintro Z _ _ T hTm Y hYm hYinv ⟨S, hSfin, hSall⟩ ν _ hT hνY
  have hm := MeasurableSpace.invariants_le T
  set 𝒜 : Set (Set Z) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Z)
    with h𝒜_def
  have h𝒜c : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜alg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜gen : (inferInstance : MeasurableSpace Z) = MeasurableSpace.generateFrom 𝒜 := by
    rw [h𝒜_def, generateFrom_generateSetAlgebra_eq,
      MeasurableSpace.generateFrom_countableGeneratingSet]
  have h𝒜pi : IsPiSystem 𝒜 := fun s hs t ht _ => h𝒜alg.inter_mem hs ht
  have h𝒜m : ∀ B ∈ 𝒜, MeasurableSet B := fun B hB =>
    (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := ν) h𝒜alg h𝒜gen).measurable
      B hB
  -- the conditional measures are almost surely invariant, carried by `Y` and ergodic
  have hinv : ∀ᵐ z ∂ν, MeasurePreserving T (condExpKernel ν (MeasurableSpace.invariants T) z)
      (condExpKernel ν (MeasurableSpace.invariants T) z) := by
    have h := (ae_ball_iff h𝒜c).2 fun B hB => ae_condKernel_preimage (ν := ν) hT (h𝒜m B hB)
    filter_upwards [h] with z hz
    refine ⟨hTm, ext_of_generate_finite 𝒜 h𝒜gen h𝒜pi (fun B hB => ?_) ?_⟩
    · rw [Measure.map_apply hTm (h𝒜m B hB)]
      exact hz B hB
    · rw [Measure.map_apply hTm MeasurableSet.univ, Set.preimage_univ]
  have hY : ∀ᵐ z ∂ν, condExpKernel ν (MeasurableSpace.invariants T) z Y = 1 := by
    have hYm' : MeasurableSet[MeasurableSpace.invariants T] Y :=
      MeasurableSpace.measurableSet_invariants.2 ⟨hYm, hYinv⟩
    have hYae : ∀ᵐ z ∂ν, z ∈ Y := mem_ae_iff.2 hνY
    filter_upwards [ae_condKernel_real_invariant (ν := ν) hYm', hYae] with z hz hzY
    rw [Set.indicator_of_mem hzY] at hz
    exact (ENNReal.toReal_eq_one_iff _).1 hz
  have herg : ∀ᵐ z ∂ν, Ergodic T (condExpKernel ν (MeasurableSpace.invariants T) z) := by
    have h := (ae_ball_iff h𝒜c).2 fun B hB => ae_ae_tendsto_condKernel (ν := ν) hT (h𝒜m B hB)
    filter_upwards [h, hinv] with z hz hzinv
    exact ergodic_of_tendsto_indicator hzinv
      (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ h𝒜alg h𝒜gen) hz
  -- the finite list of ergodic probabilities on `Y`
  set S' : Set (Measure Z) := {μ | μ ∈ S ∧ IsProbabilityMeasure μ ∧ Ergodic T μ} with hS'_def
  have hS'fin : S'.Finite := hSfin.subset fun μ hμ => hμ.1
  have hgood : ∀ᵐ z ∂ν, condExpKernel ν (MeasurableSpace.invariants T) z ∈ S' := by
    filter_upwards [hY, herg] with z hzY hze
    exact ⟨hSall _ inferInstance hze hzY, inferInstance, hze⟩
  -- level sets of the conditional measures
  set A : Measure Z → Set Z := fun μ =>
    ⋂ B ∈ 𝒜, {z | condExpKernel ν (MeasurableSpace.invariants T) z B = μ B} with hA_def
  have hAm : ∀ μ, MeasurableSet[MeasurableSpace.invariants T] (A μ) := fun μ =>
    MeasurableSet.biInter h𝒜c fun B hB =>
      measurable_condExpKernel (h𝒜m B hB) (measurableSet_singleton (μ B))
  have hAeq : ∀ μ : Measure Z, IsProbabilityMeasure μ → ∀ z ∈ A μ,
      condExpKernel ν (MeasurableSpace.invariants T) z = μ := fun μ _ z hz =>
    ext_of_generate_finite 𝒜 h𝒜gen h𝒜pi (fun B hB => Set.mem_iInter₂.1 hz B hB) (by simp)
  have hAmem : ∀ z, z ∈ A (condExpKernel ν (MeasurableSpace.invariants T) z) := fun z =>
    Set.mem_iInter₂.2 fun B _ => rfl
  set S'' : Set (Measure Z) := {μ | μ ∈ S' ∧ 0 < ν (A μ)} with hS''_def
  have hS''fin : S''.Finite := hS'fin.subset fun μ hμ => hμ.1
  let : Fintype S'' := hS''fin.fintype
  let e : Fin (Fintype.card S'') ≃ S'' := (Fintype.equivFin S'').symm
  refine ⟨Fintype.card S'', fun i => A (e i), fun i => hm _ (hAm _),
    fun i => (MeasurableSpace.measurableSet_invariants.1 (hAm _)).2, ?_, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj => hij (e.injective (Subtype.ext ?_))
    exact (hAeq _ (e i).2.1.2.1 z hzi).symm.trans (hAeq _ (e j).2.1.2.1 z hzj)
  · have hnull : ∀ μ ∈ S', μ ∉ S'' → ν (A μ) = 0 := fun μ hμ hμ' => by
      by_contra h
      exact hμ' ⟨hμ, pos_iff_ne_zero.2 h⟩
    have hae : ∀ᵐ z ∂ν, ∀ μ ∈ S', μ ∉ S'' → z ∉ A μ := by
      refine (eventually_all_finite hS'fin).2 fun μ hμ => ?_
      by_cases h : μ ∈ S''
      · exact Eventually.of_forall fun z h' => absurd h h'
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull μ hμ h)] with z hz _ using hz
    refine mem_ae_iff.1 ?_
    filter_upwards [hgood, hae] with z hz1 hz2
    have hz3 : condExpKernel ν (MeasurableSpace.invariants T) z ∈ S'' := by
      by_contra h
      exact hz2 _ hz1 h (hAmem z)
    refine Set.mem_iUnion.2 ⟨e.symm ⟨_, hz3⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hAmem z
  · intro i
    set μ : Measure Z := (e i : Measure Z) with hμ_def
    have hpos : 0 < ν (A μ) := (e i).2.2
    have hprob : IsProbabilityMeasure μ := (e i).2.1.2.1
    have hergμ : Ergodic T μ := (e i).2.1.2.2
    refine ⟨hpos, ?_⟩
    suffices h : (ν (A μ))⁻¹ • ν.restrict (A μ) = μ by rw [h]; exact hergμ
    ext B hB
    have hreal : ν.real (A μ ∩ B) = ν.real (A μ) * μ.real B := by
      rw [← setIntegral_condKernel_real (hAm μ) hB,
        setIntegral_congr_fun (g := fun _ => μ.real B) (hm _ (hAm μ))
          (fun z hz => by simp only; rw [hAeq μ hprob z hz]),
        setIntegral_const, smul_eq_mul]
    have henn : ν (A μ ∩ B) = ν (A μ) * μ B := by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
      exact hreal
    rw [Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul, Set.inter_comm, henn,
      ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), one_mul]

end

end GelfondSarnak.MorphicInputs
