import GelfondSarnak.Morphic.FlatSpectrum
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Extraction of joint empirical limits

Empirical measures of the sample points are probability measures carried by a
fixed compact set; by Prokhorov's theorem (Mathlib) a subsequence converges
weakly, which is exactly a joint empirical limit along the subsequence.
Also: compactness of the orbit closure and of the weight ball, and the pairing
formula `⟪B∘π₂, F∘π₁⟫ = ∫ conj(B(y)) F(x) dξ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction NNReal
  ENNReal

variable {P : MorphicPresentation}

/-! ### Compactness -/

theorem MorphicPresentation.isCompact_orbitClosure (P : MorphicPresentation) :
    IsCompact P.orbitClosure := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => (P.outputAlphabet : Set ℂ)) :=
    isCompact_univ_pi fun _ => P.outputAlphabet.finite_toSet.isCompact
  refine hK.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hK.isClosed
  rintro _ ⟨m, rfl⟩
  intro n _
  show (MorphicPresentation.seqShift^[m] P.word) n ∈ (P.outputAlphabet : Set ℂ)
  rw [MorphicPresentation.seqShift_iterate]
  exact P.word_mem_outputAlphabet _

instance (P : MorphicPresentation) : CompactSpace P.OrbitClosure :=
  isCompact_iff_compactSpace.mp P.isCompact_orbitClosure

theorem weightBall_eq_pi (C : ℝ) :
    weightBall C = Set.univ.pi fun _ : ℤ => Metric.closedBall (0 : ℂ) C := by
  ext y; simp [weightBall, Set.mem_pi]

theorem isCompact_weightBall (C : ℝ) : IsCompact (weightBall C) := by
  rw [weightBall_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_closedBall 0 C

/-! ### Empirical measures -/

namespace EmpiricalData

variable (d : EmpiricalData P)

/-- Reindexing the data along a subsequence. -/
def reindex (φ : ℕ → ℕ) : EmpiricalData P where
  N j := d.N (φ j)
  lo j := d.lo (φ j)
  hi j := d.hi (φ j)
  point j := d.point (φ j)
  weight j := d.weight (φ j)

/-- The empirical measure `|I_j|⁻¹ ∑_{n ∈ I_j} δ_{z_{j,n}}`. -/
def empirical (j : ℕ) : Measure P.JointPoint :=
  ((d.window j).card : ℝ≥0∞)⁻¹ • ∑ n ∈ d.window j, Measure.dirac (d.sample j n)

theorem empirical_univ (j : ℕ) (hj : (d.window j).Nonempty) : d.empirical j Set.univ = 1 := by
  simp only [empirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hj.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem integral_empirical (j : ℕ) (f : P.JointPoint →ᵇ ℂ) :
    ∫ z, f z ∂(d.empirical j) = d.average f j := by
  rw [empirical, integral_smul_measure, integral_finsetSum_measure
    (fun n _ => (f.integrable _)), average_eq]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem empirical_compl (j : ℕ) {K : Set P.JointPoint} (hK : MeasurableSet K)
    (hmem : ∀ n ∈ d.window j, d.sample j n ∈ K) : d.empirical j Kᶜ = 0 := by
  simp only [empirical, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun n hn => ?_, mul_zero]
  rw [Measure.dirac_apply' _ hK.compl]
  exact Set.indicator_of_notMem (fun h : d.sample j n ∈ Kᶜ => h (hmem n hn)) _

@[simp] theorem reindex_N (φ : ℕ → ℕ) (j : ℕ) : (d.reindex φ).N j = d.N (φ j) := rfl
@[simp] theorem reindex_lo (φ : ℕ → ℕ) (j : ℕ) : (d.reindex φ).lo j = d.lo (φ j) := rfl
@[simp] theorem reindex_hi (φ : ℕ → ℕ) (j : ℕ) : (d.reindex φ).hi j = d.hi (φ j) := rfl
@[simp] theorem reindex_point (φ : ℕ → ℕ) (j n : ℕ) :
    (d.reindex φ).point j n = d.point (φ j) n := rfl
@[simp] theorem reindex_weight (φ : ℕ → ℕ) (j n : ℕ) :
    (d.reindex φ).weight j n = d.weight (φ j) n := rfl
theorem reindex_window (φ : ℕ → ℕ) (j : ℕ) : (d.reindex φ).window j = d.window (φ j) := rfl
theorem reindex_average (φ : ℕ → ℕ) (f : P.JointPoint → ℂ) (j : ℕ) :
    (d.reindex φ).average f j = d.average f (φ j) := rfl

end EmpiricalData

/-- Paper, `d:joint-limit`: existence of joint empirical limits. If every window
is nonempty and all sample points lie in a fixed compact set, a subsequence of the
data has a joint empirical limit. -/
theorem exists_jointLimit (d : EmpiricalData P) {K : Set P.JointPoint} (hK : IsCompact K)
    (hmem : ∀ j n, n ∈ d.window j → d.sample j n ∈ K) (hne : ∀ j, (d.window j).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : Measure P.JointPoint, IsJointLimit (d.reindex φ) ξ := by
  have : ∀ j, IsProbabilityMeasure (d.empirical j) := fun j => ⟨d.empirical_univ j (hne j)⟩
  let μs : ℕ → ProbabilityMeasure P.JointPoint := fun j => ⟨d.empirical j, inferInstance⟩
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure P.JointPoint) : Measure P.JointPoint) | μ ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simp only [μs, ProbabilityMeasure.coe_mk]
    rw [d.empirical_compl j hK.measurableSet (hmem j)]
    exact bot_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq (fun j => subset_closure (Set.mem_range_self j))
  refine ⟨φ, hφ, ν, inferInstance, fun f => ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim f
  refine h.congr fun j => ?_
  show ∫ z, f z ∂(d.empirical (φ j)) = _
  rw [d.integral_empirical]
  rfl

/-- Joint limits exist along a subsequence as soon as the weights are bounded, the
tags lie in a compact set and the windows are nonempty. -/
theorem exists_jointLimit_of_bounded (d : EmpiricalData P) {C : ℝ}
    (hC : ∀ j n, ‖d.weight j n‖ ≤ C) {T : Set ℂ} (hT : IsCompact T)
    (htag : ∀ j n, (d.point j n).2 ∈ T) (hne : ∀ j, (d.window j).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : Measure P.JointPoint, IsJointLimit (d.reindex φ) ξ := by
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine exists_jointLimit d (K := ((Set.univ : Set P.OrbitClosure) ×ˢ T) ×ˢ weightBall (max C 0))
    ((isCompact_univ.prod hT).prod (isCompact_weightBall _)) (fun j n _ => ?_) hne
  exact ⟨⟨Set.mem_univ _, htag j n⟩,
    weightPoint_mem_weightBall hC0 (fun m => (hC j m).trans (le_max_left _ _)) n⟩

/-- `‖∑_{n ∈ s} f n‖ ≤ |s| B` for `‖f‖ ≤ B` on `s`. -/
theorem norm_sum_le_card_mul {s : Finset ℕ} {f : ℕ → ℂ} {B : ℝ} (h : ∀ n ∈ s, ‖f n‖ ≤ B) :
    ‖∑ n ∈ s, f n‖ ≤ s.card * B :=
  calc ‖∑ n ∈ s, f n‖ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s, B := Finset.sum_le_sum h
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The pairing as an integral -/

/-- `⟪G∘π₂, F∘π₁⟫ = ∫ conj(G(y)) F(x) dξ`. -/
theorem inner_pullSnd_pullFst {ξ : Measure P.JointPoint} {G : Seq2 → ℂ} {F : P.SysPoint → ℂ}
    (hG : MemLp G 2 (ξ.map Prod.snd)) (hF : MemLp F 2 (ξ.map Prod.fst)) :
    ⟪pullSnd ξ (hG.toLp G), pullFst ξ (hF.toLp F)⟫_ℂ = ∫ z, conj (G z.2) * F z.1 ∂ξ := by
  rw [MeasureTheory.L2.inner_def]
  have h1 := Lp.coeFn_compMeasurePreserving (hG.toLp G) (measurePreserving_snd_map ξ)
  have h2 := Lp.coeFn_compMeasurePreserving (hF.toLp F) (measurePreserving_fst_map ξ)
  have h3 : (hG.toLp G) ∘ Prod.snd =ᵐ[ξ] G ∘ Prod.snd :=
    (MemLp.coeFn_toLp hG).comp_tendsto (measurePreserving_snd_map ξ).quasiMeasurePreserving.tendsto_ae
  have h4 : (hF.toLp F) ∘ Prod.fst =ᵐ[ξ] F ∘ Prod.fst :=
    (MemLp.coeFn_toLp hF).comp_tendsto (measurePreserving_fst_map ξ).quasiMeasurePreserving.tendsto_ae
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  change ⟪(pullSnd ξ (hG.toLp G) : P.JointPoint → ℂ) z,
    (pullFst ξ (hF.toLp F) : P.JointPoint → ℂ) z⟫_ℂ = _
  rw [show (pullSnd ξ (hG.toLp G) : P.JointPoint → ℂ) z = _ from hz1,
    show (pullFst ξ (hF.toLp F) : P.JointPoint → ℂ) z = _ from hz2, RCLike.inner_apply]
  simp only [Function.comp_apply] at hz3 hz4 ⊢
  rw [hz3, hz4, mul_comm]

end

end GelfondSarnak.Morphic
