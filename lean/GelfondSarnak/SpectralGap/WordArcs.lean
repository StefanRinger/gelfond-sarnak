import GelfondSarnak.Spectral.FourierParseval
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The common carrier as a limsup of unions of arcs

Paper: e:carrier. For each dyadic `H` the circle is divided into `16 H` arcs, and the bad set is
the union of the arcs contained in `-E_H`. The limsup of the bad sets has Hausdorff dimension at
most `1 - δ` and Haar measure zero.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal

local instance woFactOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The representative of a circle point in `[0, 1)`. -/
def woRep (x : FrequencyCircle) : ℝ :=
  (AddCircle.measurableEquivIco (1 : ℝ) 0 x : ℝ)

theorem woRep_coe (x : FrequencyCircle) : ((woRep x : ℝ) : FrequencyCircle) = x :=
  AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)

theorem woRep_mem (x : FrequencyCircle) : 0 ≤ woRep x ∧ woRep x < 1 := by
  have h := (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
  exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩

theorem woRep_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : woRep (r : FrequencyCircle) = r :=
  congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
    (show r ∈ Ico (0 : ℝ) (0 + 1) from ⟨h0, by simpa using h1⟩))

theorem measurable_woRep : Measurable woRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

theorem wo_circleHaar_eq_volume : circleHaar = (volume : Measure FrequencyCircle) := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [ENNReal.ofReal_one, one_smul] at h
  exact h.symm

/-- The arc `[i/N, (i+1)/N)`. -/
def woArc (N i : ℕ) : Set FrequencyCircle :=
  {x | (i : ℝ) ≤ N * woRep x ∧ N * woRep x < i + 1}

theorem measurableSet_woArc (N i : ℕ) : MeasurableSet (woArc N i) :=
  (measurableSet_le measurable_const (measurable_woRep.const_mul _)).inter
    (measurableSet_lt (measurable_woRep.const_mul _) measurable_const)

theorem woArc_cover {N : ℕ} (hN : 0 < N) (x : FrequencyCircle) :
    ∃ i ∈ Finset.range N, x ∈ woArc N i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := woRep_mem x
  have h0 : 0 ≤ (N : ℝ) * woRep x := mul_nonneg hN'.le h.1
  refine ⟨⌊(N : ℝ) * woRep x⌋₊, ?_, Nat.floor_le h0, Nat.lt_floor_add_one _⟩
  rw [Finset.mem_range, Nat.floor_lt h0]
  nlinarith [h.2]

theorem woArc_disjoint (N : ℕ) {i j : ℕ} (h : i ≠ j) : Disjoint (woArc N i) (woArc N j) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  have h5 : (i : ℝ) < j + 1 := h1.trans_lt h4
  have h6 : (j : ℝ) < i + 1 := h3.trans_lt h2
  have h7 : i < j + 1 := by exact_mod_cast h5
  have h8 : j < i + 1 := by exact_mod_cast h6
  omega

theorem woArc_rep_sub {N i : ℕ} (hN : 0 < N) {x y : FrequencyCircle} (hx : x ∈ woArc N i)
    (hy : y ∈ woArc N i) : |woRep x - woRep y| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : (N : ℝ) * |woRep x - woRep y| ≤ 1 := by
    have h1 : (N : ℝ) * |woRep x - woRep y| = |N * woRep x - N * woRep y| := by
      rw [← mul_sub, abs_mul, abs_of_pos hN']
    rw [h1, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [le_div_iff₀ hN']
  linarith

theorem ediam_woArc_le {N i : ℕ} (hN : 0 < N) :
    Metric.ediam (woArc N i) ≤ ENNReal.ofReal (1 / N) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, ← woRep_coe x, ← woRep_coe y, ← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))).trans
    (woArc_rep_sub hN hx hy)

theorem le_measure_woArc {N i : ℕ} (hi : i < N) :
    ENNReal.ofReal (1 / N) ≤ circleHaar (woArc N i) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  rw [wo_circleHaar_eq_volume, AddCircle.add_projection_respects_measure 1 0 (measurableSet_woArc N i)]
  have hsub : Ioo ((i : ℝ) / N) ((i + 1) / N) ⊆
      QuotientAddGroup.mk ⁻¹' woArc N i ∩ Ioc (0 : ℝ) (0 + 1) := by
    rintro r ⟨h1, h2⟩
    rw [div_lt_iff₀ hN] at h1
    rw [lt_div_iff₀ hN] at h2
    have h3 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hr0 : 0 < r := by
      by_contra h; push Not at h; nlinarith
    have hr1 : r < 1 := by
      by_contra h; push Not at h; nlinarith
    refine ⟨?_, hr0, by linarith⟩
    show (i : ℝ) ≤ N * woRep (r : FrequencyCircle) ∧ N * woRep (r : FrequencyCircle) < i + 1
    rw [woRep_of_mem hr0.le hr1]
    constructor <;> linarith
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_Ioo]
  congr 1
  ring

/-- The kernel is large on the arc of `-t`. -/
theorem wo_kernel_lower {H i : ℕ} (hH : 0 < H) {x s : FrequencyCircle}
    (hx : x ∈ woArc (16 * H) i) (hs : s ∈ woArc (16 * H) i) :
    (H : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range H, (fourier 1 (-x + s) : ℂ) ^ j‖ := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hr := woArc_rep_sub (by omega) hs hx
  push_cast at hr
  have hterm : ∀ j ∈ Finset.range H, ‖(fourier 1 (-x + s) : ℂ) ^ j - 1‖ ≤ 1 / 2 := by
    intro j hj
    have hjH : (j : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [← fourier_natCast_eq_pow]
    have he : -x + s = ((woRep s - woRep x : ℝ) : FrequencyCircle) := by
      rw [AddCircle.coe_sub, woRep_coe, woRep_coe]; abel
    rw [he, fourier_coe_apply]
    have h1 : (2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * ((woRep s - woRep x : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ)) = Complex.I * ((2 * Real.pi * j * (woRep s - woRep x) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * Real.pi * j * |woRep s - woRep x| ≤ 2 * 4 * H * (1 / (16 * H)) := by
          gcongr
          exact Real.pi_le_four
      _ = 1 / 2 := by field_simp; norm_num
  have h2 : ‖∑ j ∈ Finset.range H, ((fourier 1 (-x + s) : ℂ) ^ j - 1)‖ ≤ H / 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    simp [div_eq_mul_inv]
  rw [Finset.sum_sub_distrib] at h2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 := norm_sub_norm_le (H : ℂ) (∑ j ∈ Finset.range H, (fourier 1 (-x + s) : ℂ) ^ j)
  rw [norm_sub_rev] at h3
  have h4 : ‖(H : ℂ)‖ = H := by simp
  linarith

/-- The indices of the arcs contained in `-E`. -/
def woBadIdx (N : ℕ) (E : Set FrequencyCircle) : Finset ℕ := by
  classical exact (Finset.range N).filter fun i => ∀ x ∈ woArc N i, -x ∈ E

/-- The union of the arcs contained in `-E`. -/
def woBad (N : ℕ) (E : Set FrequencyCircle) : Set FrequencyCircle :=
  ⋃ i ∈ woBadIdx N E, woArc N i

theorem mem_woBadIdx {N : ℕ} {E : Set FrequencyCircle} {i : ℕ} :
    i ∈ woBadIdx N E ↔ i < N ∧ ∀ x ∈ woArc N i, -x ∈ E := by
  classical
  simp [woBadIdx]

theorem measurableSet_woBad (N : ℕ) (E : Set FrequencyCircle) : MeasurableSet (woBad N E) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_woArc _ _

theorem measure_woBad_le {N : ℕ} {E : Set FrequencyCircle} (hE : MeasurableSet E) :
    circleHaar (woBad N E) ≤ circleHaar E := by
  calc circleHaar (woBad N E) ≤ circleHaar (Neg.neg ⁻¹' E) := by
        refine measure_mono fun x hx => ?_
        simp only [woBad, mem_iUnion] at hx
        obtain ⟨i, hi, hx⟩ := hx
        exact (mem_woBadIdx.mp hi).2 x hx
    _ = circleHaar E := by
        rw [wo_circleHaar_eq_volume]
        exact (Measure.measurePreserving_neg (volume : Measure FrequencyCircle)).measure_preimage
          hE.nullMeasurableSet

theorem card_woBadIdx_le {N : ℕ} {E : Set FrequencyCircle} (hE : MeasurableSet E) :
    ((woBadIdx N E).card : ℝ≥0∞) * ENNReal.ofReal (1 / N) ≤ circleHaar E := by
  calc ((woBadIdx N E).card : ℝ≥0∞) * ENNReal.ofReal (1 / N)
      = ∑ _i ∈ woBadIdx N E, ENNReal.ofReal (1 / N) := by simp
    _ ≤ ∑ i ∈ woBadIdx N E, circleHaar (woArc N i) :=
        Finset.sum_le_sum fun i hi => le_measure_woArc (mem_woBadIdx.mp hi).1
    _ = circleHaar (woBad N E) := by
        rw [woBad, measure_biUnion_finset (fun i _ j _ hij => woArc_disjoint N hij)
          fun i _ => measurableSet_woArc _ _]
    _ ≤ _ := measure_woBad_le hE

/-- Paper: e:carrier. The common carrier. -/
def woCarrier (E : ℕ → Set FrequencyCircle) : Set FrequencyCircle :=
  limsup (fun j : ℕ => woBad (16 * 2 ^ (j + 1)) (E (2 ^ (j + 1)))) atTop

theorem measurableSet_woCarrier (E : ℕ → Set FrequencyCircle) : MeasurableSet (woCarrier E) :=
  MeasurableSet.measurableSet_limsup fun _ => measurableSet_woBad _ _

theorem wo_geometric_ne_top {A x : ℝ} (hA : 0 ≤ A) (hx0 : 0 ≤ x) (hx : x < 1) :
    ∑' j : ℕ, ENNReal.ofReal (A * x ^ (j + 1)) ≠ ∞ := by
  have hs : Summable fun j : ℕ => A * x ^ (j + 1) :=
    (((summable_geometric_of_lt_one hx0 hx).mul_right x).mul_left A).congr fun j => by
      rw [pow_succ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem wo_two_rpow (y : ℝ) (j : ℕ) : (((2 ^ j : ℕ) : ℝ)) ^ y = ((2 : ℝ) ^ y) ^ j := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two, mul_comm]

section Bounds

variable {E : ℕ → Set FrequencyCircle} {Ce δ : ℝ}

/-- The carrier is a Haar null set. -/
theorem circleHaar_woCarrier (hE : ∀ H, MeasurableSet (E H)) (hCe : 0 ≤ Ce) (hδ : 0 < δ)
    (hb : ∀ H : ℕ, 1 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ))) :
    circleHaar (woCarrier E) = 0 := by
  refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top
    (wo_geometric_ne_top (x := (2 : ℝ) ^ (-δ)) hCe (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) ?_)
  refine ENNReal.tsum_le_tsum fun j => (measure_woBad_le (hE _)).trans ?_
  rw [← wo_two_rpow]
  exact hb _ Nat.one_le_two_pow

/-- Paper: e:carrier. Dimension of the common carrier. -/
theorem dimH_woCarrier (hE : ∀ H, MeasurableSet (E H)) (hCe : 0 ≤ Ce) (hδ1 : δ < 1)
    (hb : ∀ H : ℕ, 1 ≤ H → circleHaar (E H) ≤ ENNReal.ofReal (Ce * (H : ℝ) ^ (-δ))) :
    dimH (woCarrier E) ≤ ENNReal.ofReal (1 - δ) := by
  refine dimH_le fun s hs => ?_
  by_contra hlt
  rw [not_le, ENNReal.ofReal_lt_coe_iff (by linarith)] at hlt
  refine absurd hs (ne_of_lt (lt_of_le_of_lt ?_ ENNReal.zero_lt_top))
  have hs0 : (0 : ℝ) < s := by linarith
  set N : ℕ → ℕ := fun j => 16 * 2 ^ (j + 1) with hN
  have hN0 : ∀ j, 0 < N j := fun j => by simp only [hN]; positivity
  set Z : ℕ → Finset ℕ := fun j => woBadIdx (N j) (E (2 ^ (j + 1))) with hZ
  set f : ℕ → ℝ≥0∞ := fun j => ∑' i : ℕ, Metric.ediam (if i ∈ Z j then woArc (N j) i else ∅) ^ (s : ℝ)
    with hf
  have hfb : ∀ j, f j ≤ ENNReal.ofReal (Ce * 16 ^ (1 - (s : ℝ)) * ((2 : ℝ) ^ (1 - s - δ)) ^ (j + 1)) := by
    intro j
    have hNr : (0 : ℝ) < N j := by exact_mod_cast hN0 j
    have h1 : f j ≤ ((Z j).card : ℝ≥0∞) * ENNReal.ofReal (1 / N j) ^ (s : ℝ) := by
      simp only [hf]
      rw [tsum_eq_sum (s := Z j) (fun i hi => by
        rw [if_neg hi, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs0])]
      calc _ ≤ ∑ _i ∈ Z j, ENNReal.ofReal (1 / N j) ^ (s : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [if_pos hi]
            exact ENNReal.rpow_le_rpow (ediam_woArc_le (hN0 j)) hs0.le
        _ = _ := by simp
    have h2 := (card_woBadIdx_le (N := N j) (hE (2 ^ (j + 1)))).trans
      (hb (2 ^ (j + 1)) Nat.one_le_two_pow)
    have h3 : ((Z j).card : ℝ) * (1 / N j) ≤ Ce * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-δ) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    refine h1.trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ((Z j).card : ℝ) * (1 / N j) ^ (s : ℝ) =
        ((Z j).card : ℝ) * (1 / N j) * (N j : ℝ) ^ (1 - (s : ℝ)) := by
      rw [Real.rpow_sub hNr, Real.rpow_one, one_div, Real.inv_rpow hNr.le]
      field_simp
    rw [h4]
    calc _ ≤ Ce * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-δ) * (N j : ℝ) ^ (1 - (s : ℝ)) := by gcongr
      _ = Ce * 16 ^ (1 - (s : ℝ)) *
          (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 - (s : ℝ)) * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-δ)) := by
          have : (N j : ℝ) = 16 * ((2 ^ (j + 1) : ℕ) : ℝ) := by simp [hN]
          rw [this, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
          ring
      _ = _ := by
          rw [← Real.rpow_add (by positivity), wo_two_rpow]
          congr 3
  have hfs : ∑' j, f j ≠ ∞ := ne_top_of_le_ne_top (wo_geometric_ne_top (by positivity)
    (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
    (ENNReal.tsum_le_tsum hfb)
  have htail := ENNReal.tendsto_sum_nat_add f hfs
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [ENNReal.ofReal_zero] at this
  have hcov := Measure.hausdorffMeasure_le_liminf_tsum (X := FrequencyCircle) (β := ℕ)
    (ι := fun _ => ℕ × ℕ) (s : ℝ) (woCarrier E) (l := atTop)
    (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) hr
    (fun n p => if p.2 ∈ Z (p.1 + n) then woArc (N (p.1 + n)) p.2 else ∅)
    (Eventually.of_forall fun n p => by
      split_ifs with h
      · refine (ediam_woArc_le (hN0 _)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : p.1 + n + 1 < 2 ^ (p.1 + n + 1) := Nat.lt_two_pow_self
        have h2 : n + 1 ≤ N (p.1 + n) := by simp only [hN]; omega
        exact_mod_cast h2
      · rw [Metric.ediam_empty]; exact bot_le)
    (Eventually.of_forall fun n x hx => by
      rw [woCarrier, limsup_eq_iInf_iSup_of_nat'] at hx
      simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx n
      simp only [woBad, mem_iUnion] at hk
      obtain ⟨i, hi, hxi⟩ := hk
      refine mem_iUnion.mpr ⟨(k, i), ?_⟩
      rw [if_pos hi]
      exact hxi)
  refine hcov.trans ?_
  refine le_of_eq ((liminf_congr (Eventually.of_forall fun n => ?_)).trans htail.liminf_eq)
  exact ENNReal.tsum_prod (f := fun k i =>
    Metric.ediam (if i ∈ Z (k + n) then woArc (N (k + n)) i else ∅) ^ (s : ℝ))

end Bounds

end GelfondSarnak.Spectral
