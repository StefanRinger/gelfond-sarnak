import GelfondSarnak.LocalLaws.MixedLargeQLocC
import GelfondSarnak.PisotNumeration.CLocFinal
import GelfondSarnak.PisotNumeration.CLocTreeOff
import GelfondSarnak.Fourier.ArcFourier
import GelfondSarnak.Drawing.GeometricSamples

/-!
# Mixed character bounds, case Q: the lower data produced by the upper tree

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, paragraph "Offsets and lower
averages": "In case Q retain the ordinary height `h_*` in group `g` at its sole position and every
copy. The reference is the zero copy at `j_*`, with `j_* = 0` in case Q. Its offsets are
`ξ(P_{gj}(z_σ) − P_{gj_*}(z_0)) mod 1`. For every `σ ≠ 0`, Lemma `c:upper-tree` supplies character
means `O(Q^{-20})` through `Q^6` under the original last-draw marginal. … Fejér approximation gives
mass `O(|I| + Q^{-3})` on any arc `I`. … There are no such positions in case Q. These are upper
bounds for the original measure, so restricting to good slopes preserves them without
conditioning any draw."

* `mixedQ_arc_mass`: a finite weighted family of circle points with small weighted characters
  through `L` has residue masses `≤ (1/Q + 2/√L + Lδ) · mass` (Fejér,
  `measure_closedBall_fourier_sqrt`);
* `mixedQ_vertex_char`: the conditional draw characters `c:upper-draw-character` bound the
  characters of the offsets `ξ(P_g(z_σ) − P_g(X'))` at the vertices `σ ≠ 0` (one-dimensional copy
  of `PisotNumeration.cloc_vertex_char`);
* `mixedQΩ`, `mixedQΩmass`: the data measure on (datum, base, pair sequence) (as `PisotNumeration.clocΩ`);
* `mixedQ_tree_lower`: for the data selected at `A` directions, the integrated lower means of the
  histories are bounded by the lower contraction `mixedQ_lower_contraction`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst MeasureTheory Polynomial

/-! ## 1. Residue masses from weighted characters -/

/-- The weighted empirical measure `∑ m(ω) δ_{c(ω)}` on the circle. -/
def mixedQEmp {Ω : Type} [Fintype Ω] (m : Ω → ℝ) (c : Ω → ℝ) : Measure UnitAddCircle :=
  ∑ ω, (Real.toNNReal (m ω)) • Measure.dirac ((c ω : ℝ) : UnitAddCircle)

theorem mixedQEmp_real_apply {Ω : Type} [Fintype Ω] {m : Ω → ℝ} (hm : ∀ ω, 0 ≤ m ω)
    (c : Ω → ℝ) {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    (mixedQEmp m c).real S = ∑ ω, m ω * S.indicator 1 ((c ω : ℝ) : UnitAddCircle) := by
  unfold mixedQEmp
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    by_cases h : ((c ω : ℝ) : UnitAddCircle) ∈ S
    · simp [h, Real.toNNReal_of_nonneg (hm ω)]
    · simp [h]
  · intro ω _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    by_cases h : ((c ω : ℝ) : UnitAddCircle) ∈ S <;> simp [h]

theorem mixedQEmp_moment {Ω : Type} [Fintype Ω] {m : Ω → ℝ} (hm : ∀ ω, 0 ≤ m ω)
    (c : Ω → ℝ) (n : ℤ) :
    Fourier.circleFourierMoment (mixedQEmp m c) n = ∑ ω, (m ω : ℂ) * e ((n : ℝ) * c ω) := by
  unfold Fourier.circleFourierMoment mixedQEmp
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac, Drawing.fourier_real_eq_e,
      NNReal.smul_def, Real.coe_toNNReal _ (hm ω), Complex.real_smul]
  · intro ω _
    exact (integrable_dirac (by simp)).smul_measure_nnreal

/-- A window readout `⌊Q{c}⌋ = d` puts `c` into the closed arc of radius `1/(2Q)` around
`(d + 1/2)/Q`. -/
theorem mixedQ_readout_mem_ball {Q : ℕ} (hQ : 0 < Q) (c : ℝ) (d : ℕ)
    (h : windowReadout Q c = d) :
    ((c : ℝ) : UnitAddCircle) ∈ Metric.closedBall ((((d : ℝ) + 1 / 2) / Q : ℝ) : UnitAddCircle)
      (1 / (2 * Q)) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  unfold windowReadout at h
  have h0 : 0 ≤ (Q : ℝ) * Int.fract c := mul_nonneg hQr.le (Int.fract_nonneg c)
  have hfl0 : 0 ≤ ⌊(Q : ℝ) * Int.fract c⌋ := Int.floor_nonneg.2 h0
  have hd : ⌊(Q : ℝ) * Int.fract c⌋ = (d : ℤ) := by omega
  have h1 : (d : ℝ) ≤ (Q : ℝ) * Int.fract c := by
    have := Int.floor_le ((Q : ℝ) * Int.fract c); rw [hd] at this; exact_mod_cast this
  have h2 : (Q : ℝ) * Int.fract c < d + 1 := by
    have := Int.lt_floor_add_one ((Q : ℝ) * Int.fract c); rw [hd] at this; exact_mod_cast this
  rw [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_fract c, ← AddCircle.coe_sub]
  have hnorm : ‖((Int.fract c - ((d : ℝ) + 1 / 2) / Q : ℝ) : UnitAddCircle)‖ ≤
      |Int.fract c - ((d : ℝ) + 1 / 2) / Q| := by
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (m := Int.fract c - ((d : ℝ) + 1 / 2) / Q)
        (S := AddSubgroup.zmultiples (1 : ℝ)))
  refine hnorm.trans ?_
  have key : Int.fract c - ((d : ℝ) + 1 / 2) / Q = ((Q : ℝ) * Int.fract c - d - 1 / 2) / Q := by
    field_simp
    ring
  rw [key, show (1 : ℝ) / (2 * Q) = (1 / 2) / Q by field_simp, abs_div, abs_of_pos hQr]
  refine div_le_div_of_nonneg_right ?_ hQr.le
  rw [abs_le]
  constructor <;> linarith

/-- Paper: `cllt:jointtree`, "Fejér approximation gives mass `O(|I| + Q^{-3})` on any arc":
if the weighted characters of the points `c(ω)` through `L` are at most `δ` times the mass, every
residue `⌊Q{c}⌋ = d` has mass at most `(1/Q + 2/√L + Lδ)` times the mass. -/
theorem mixedQ_arc_mass {Ω : Type} [Fintype Ω] (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) (c : Ω → ℝ)
    {Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hchar : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) →
      ‖∑ ω, (m ω : ℂ) * e ((n : ℝ) * c ω)‖ ≤ δ * ∑ ω, m ω) (d : ℕ) :
    ∑ ω, (if windowReadout Q (c ω) = d then m ω else 0) ≤
      (∑ ω, m ω) * (1 / Q + 2 / Real.sqrt L + L * δ) := by
  classical
  set S := ∑ ω, m ω with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ω _ => hm ω
  rcases hS0.lt_or_eq with hSpos | hSz
  swap
  · have hz : ∀ ω, m ω = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hm ω)).1 hSz.symm
      exact fun ω => this ω (Finset.mem_univ _)
    simp [hz, ← hSz]
  have hm' : ∀ ω, 0 ≤ m ω / S := fun ω => div_nonneg (hm ω) hSpos.le
  set ν := mixedQEmp (fun ω => m ω / S) c with hν
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h1 := mixedQEmp_real_apply hm' c MeasurableSet.univ
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at h1
    rw [← Finset.sum_div, ← hS, div_self hSpos.ne'] at h1
    have hfin : ν Set.univ ≠ ⊤ := by
      rw [hν]; unfold mixedQEmp
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_ne_top.2 fun ω _ => by simp
    rw [measureReal_def] at h1
    exact (ENNReal.toReal_eq_one_iff _).1 h1
  have hmode : ∀ n : ℤ, n ≠ 0 → |n| < (L : ℤ) → ‖Fourier.circleFourierMoment ν n‖ ≤ δ := by
    intro n hn hnL
    rw [hν, mixedQEmp_moment hm']
    have e1 : ∑ ω, ((m ω / S : ℝ) : ℂ) * e ((n : ℝ) * c ω) =
        (S : ℂ)⁻¹ * ∑ ω, (m ω : ℂ) * e ((n : ℝ) * c ω) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; push_cast; ring
    rw [e1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS0, inv_mul_le_iff₀ hSpos]
    calc _ ≤ δ * S := hchar n hn hnL
      _ = S * δ := mul_comm _ _
  have hball := Fourier.measure_closedBall_fourier_sqrt ν hL
    ((((d : ℝ) + 1 / 2) / Q : ℝ) : UnitAddCircle) (r := 1 / (2 * Q)) (by positivity) hδ hmode
  rw [hν, mixedQEmp_real_apply hm' c Metric.isClosed_closedBall.measurableSet] at hball
  have hle : ∑ ω, (if windowReadout Q (c ω) = d then m ω else 0) ≤
      S * ∑ ω, m ω / S * (Metric.closedBall ((((d : ℝ) + 1 / 2) / Q : ℝ) : UnitAddCircle)
        (1 / (2 * Q))).indicator 1 ((c ω : ℝ) : UnitAddCircle) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : windowReadout Q (c ω) = d
    · rw [if_pos h, Set.indicator_of_mem (mixedQ_readout_mem_ball hQ (c ω) d h)]
      simp only [Pi.one_apply, mul_one]
      rw [mul_div_cancel₀ _ hSpos.ne']
    · rw [if_neg h]
      have : 0 ≤ (Metric.closedBall ((((d : ℝ) + 1 / 2) / Q : ℝ) : UnitAddCircle)
          (1 / (2 * Q))).indicator (1 : UnitAddCircle → ℝ) ((c ω : ℝ) : UnitAddCircle) :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      exact mul_nonneg hSpos.le (mul_nonneg (hm' ω) this)
  refine hle.trans (mul_le_mul_of_nonneg_left (hball.trans (le_of_eq ?_)) hS0)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  field_simp

/-! ## 2. The history at the vertices -/

/-- Paper: `cllt:jointtree`, "For every `σ ≠ 0`, Lemma `c:upper-tree` supplies character means
`O(Q^{-20})` through `Q^6` under the original last-draw marginal": the conditional draw characters
`c:upper-draw-character` bound the characters of the offset `ξ(P_g(z_σ) − P'(X'))`, `ξ = 1/T_*`,
at a vertex `σ ≠ 0` (one-dimensional copy of `PisotNumeration.cloc_vertex_char`). -/
theorem mixedQ_vertex_char {A B s : ℕ} (hs : 1 ≤ s) (hist : CUpHistory A B) (Q CU Ts lead : ℝ)
    (h6 : ∀ b, hist.base.weight b ≠ 0 → ∀ k : Fin A, ∀ pre : List (Fin B × Fin B),
      pre.length = k.val → ∀ a' : Fin 1 → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ s →
        H.coeff s = cupRow a' (fun m => lead * (fun _ : Fin 1 => 1 / Ts) m) *
          (hist.D b k : ℝ) ^ s →
        ‖(hist.law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ CU * Q ^ (-20 : ℝ))
    (P P' : Polynomial ℝ) (hdeg : P.natDegree = s) (hlead : P.leadingCoeff = lead)
    (b : hist.Base) (hb : hist.base.weight b ≠ 0) (σ : Fin A → Bool) (hσ : ∃ k, σ k = true)
    (n : ℤ) (hn : n ≠ 0) (hnQ : |(n : ℝ)| ≤ Q ^ 6) :
    ‖∑ sq, (clocSeqW A (hist.law b) sq : ℂ) * e ((n : ℝ) *
        ((P.eval (hist.point b (List.ofFn sq) σ : ℝ) - P'.eval (hist.X b : ℝ)) / Ts))‖ ≤
      CU * Q ^ (-20 : ℝ) := by
  classical
  set S := (Finset.univ : Finset (Fin A)).filter fun k => σ k = true with hS
  have hSne : S.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hσ; exact ⟨k₀, by simp [hS, hk₀]⟩
  set Kf := S.max' hSne with hKf
  have hKmem := Finset.mem_filter.1 (S.max'_mem hSne)
  have hσK : σ ⟨Kf.val, Kf.2⟩ = true := hKmem.2
  have hle : ∀ k', σ k' = true → k'.val ≤ Kf.val := fun k' hk' =>
    S.le_max' k' (by simp [hS, hk'])
  refine clocSeq_norm_sum_le Kf.val A Kf.2 (hist.law b) (fun l => e ((n : ℝ) *
    ((P.eval (hist.point b l σ : ℝ) - P'.eval (hist.X b : ℝ)) / Ts))) _ ?_ ?_
  · intro l
    rw [← hist.cloc_point_take b l σ Kf.val hle]
  · intro pre hpre p'
    set D := hist.D b ⟨Kf.val, Kf.2⟩
    set Z := hist.point b pre σ
    let H : Polynomial ℝ := C ((n : ℝ) / Ts) * (P.comp (C (D : ℝ) * X + C ((Z : ℝ) - D * p'.val)) -
      C (P'.eval (hist.X b : ℝ)))
    obtain ⟨hH1, hH2⟩ := cloc_comp_linear P hs hdeg (D : ℝ) ((Z : ℝ) - D * p'.val)
    have hHdeg : H.natDegree ≤ s := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
      rw [natDegree_C]; exact max_le hH1 (Nat.zero_le _)
    have hHc : H.coeff s = cupRow (fun _ : Fin 1 => n)
        (fun m => lead * (fun _ : Fin 1 => 1 / Ts) m) * (D : ℝ) ^ s := by
      simp only [H, coeff_C_mul, coeff_sub, coeff_C, if_neg (by omega : s ≠ 0), sub_zero, hH2,
        hlead, cupRow, Fin.sum_univ_one]
      ring
    have hn' : (fun _ : Fin 1 => n) ≠ 0 := fun h => hn (congrFun h 0)
    have key := h6 b hb ⟨Kf.val, Kf.2⟩ pre hpre (fun _ => n) hn' (fun _ => hnQ) H hHdeg hHc
    refine le_trans (le_of_eq ?_) key
    unfold FiniteLaw.complex
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [hist.cloc_point_append b pre Kf.val Kf.2 hpre σ hle hσK p p']
    congr 1
    simp only [H, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X]
    push_cast
    simp only [D, Z]
    ring_nf

/-- The vertices keep the congruence class of `x`: `z_σ ≡ x (mod R_0)`. -/
theorem mixedQ_point_modEq {A B : ℕ} (h : CUpHistory A B) (b : h.Base)
    (l : List (Fin B × Fin B)) (σ : Fin A → Bool) (R₀ : ℕ)
    (hX : h.X b ≡ h.x b [ZMOD (R₀ : ℤ)]) (hD : ∀ k, (R₀ : ℤ) ∣ h.D b k) :
    h.point b l σ ≡ h.x b [ZMOD (R₀ : ℤ)] := by
  refine Int.ModEq.trans ?_ hX
  rw [Int.modEq_iff_dvd]
  unfold CUpHistory.point
  have : (R₀ : ℤ) ∣ ∑ k : Fin A, if σ k then h.D b k * CUpHistory.pairDiff l k else 0 :=
    Finset.dvd_sum fun k _ => by
      split_ifs
      · exact Dvd.dvd.mul_right (hD k) _
      · exact dvd_zero _
  have e : h.X b - (h.X b + ∑ k : Fin A, if σ k then h.D b k * CUpHistory.pairDiff l k else 0) =
      -(∑ k : Fin A, if σ k then h.D b k * CUpHistory.pairDiff l k else 0) := by ring
  rw [e]
  exact (dvd_neg).2 this

/-- At a base of positive weight the original variable lies in `[1, ⌊N²⌋]`. -/
theorem mixedQ_x_range {A B : ℕ} (h : CUpHistory A B) (N : ℝ)
    (h1 : ∀ φ : ℤ → ℝ, h.base.real (fun b => φ (h.x b)) = cupRealMean ⌊N ^ 2⌋₊ φ)
    (b : h.Base) (hb : h.base.weight b ≠ 0) : 1 ≤ h.x b ∧ h.x b ≤ (⌊N ^ 2⌋₊ : ℤ) := by
  classical
  let φ : ℤ → ℝ := fun y => if 1 ≤ y ∧ y ≤ (⌊N ^ 2⌋₊ : ℤ) then 0 else 1
  have hφ := h1 φ
  have hr : cupRealMean ⌊N ^ 2⌋₊ φ = 0 := by
    unfold cupRealMean
    rw [Finset.sum_eq_zero, mul_zero]
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    simp only [φ]
    rw [if_pos ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩]
  rw [hr] at hφ
  unfold FiniteLaw.real at hφ
  have hnn : ∀ b', 0 ≤ h.base.weight b' * φ (h.x b') := fun b' =>
    mul_nonneg (h.base.nonneg _) (by simp only [φ]; split_ifs <;> norm_num)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hnn b')).1 hφ b (Finset.mem_univ _)
  by_contra hc
  simp only [φ] at hz
  rw [if_neg hc, mul_one] at hz
  exact hb hz

end GelfondSarnak.LocalLaws
