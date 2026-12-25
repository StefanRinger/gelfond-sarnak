import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Complex.Order
import GelfondSarnak.SpectralGap.GapL2

/-!
# Positive kernels, positive operators and Gram factors

Paper: e:gram. A kernel that is positive semidefinite on all finite principal blocks and has
square-root summable diagonal defines a positive bounded operator on `ℓ²`. Its square root in
the C⋆-algebra of bounded operators supplies the Gram factors: no Cholesky process and no
measurable choice is needed, since the factor is only used at one point.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

section PSD

variable {ι : Type*}

/-- Positive semidefiniteness of a kernel on all finite principal blocks. -/
def GapPSD (κ : ι → ι → ℂ) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℂ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, conj (c i) * κ i j * c j

variable {κ : ι → ι → ℂ}

theorem GapPSD.diag_nonneg (h : GapPSD κ) (i : ι) : 0 ≤ κ i i := by
  classical
  simpa using h {i} (fun _ => 1)

theorem GapPSD.diag_im (h : GapPSD κ) (i : ι) : (κ i i).im = 0 :=
  ((Complex.nonneg_iff.1 (h.diag_nonneg i)).2).symm

theorem GapPSD.diag_re_nonneg (h : GapPSD κ) (i : ι) : 0 ≤ (κ i i).re :=
  (Complex.nonneg_iff.1 (h.diag_nonneg i)).1

private theorem gapPSD_pair (h : GapPSD κ) {i j : ι} (hij : i ≠ j) (x y : ℂ) :
    0 ≤ conj x * κ i i * x + conj x * κ i j * y + (conj y * κ j i * x + conj y * κ j j * y) := by
  classical
  have := h {i, j} (fun k => if k = i then x else if k = j then y else 0)
  rw [Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij] at this
  simpa [hij, hij.symm] using this

theorem GapPSD.herm (h : GapPSD κ) (i j : ι) : κ j i = conj (κ i j) := by
  by_cases hij : i = j
  · subst hij
    apply Complex.ext <;> simp [h.diag_im i]
  have h1 := Complex.nonneg_iff.1 (gapPSD_pair h hij 1 1)
  have h2 := Complex.nonneg_iff.1 (gapPSD_pair h hij 1 Complex.I)
  have hi := h.diag_im i
  have hj := h.diag_im j
  simp only [map_one, one_mul, mul_one, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.conj_I, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, hi, hj] at h1 h2
  apply Complex.ext <;> simp <;> linarith [h1.2, h2.2]

theorem GapPSD.norm_sq_le (h : GapPSD κ) (i j : ι) :
    ‖κ i j‖ ^ 2 ≤ (κ i i).re * (κ j j).re := by
  by_cases hij : i = j
  · subst hij
    have hi := h.diag_im i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hi]; simp
  set b := κ i j
  have hb : κ j i = conj b := h.herm i j
  have ha := h.diag_re_nonneg i
  have hd := h.diag_re_nonneg j
  have key : ∀ t : ℝ, 0 ≤ (κ i i).re - 2 * t * ‖b‖ ^ 2 + t ^ 2 * ‖b‖ ^ 2 * (κ j j).re := by
    intro t
    have := (Complex.nonneg_iff.1 (gapPSD_pair h hij 1 (-(t : ℂ) * conj b))).1
    have hi := h.diag_im i
    have hj := h.diag_im j
    rw [hb] at this
    have hn : ‖b‖ ^ 2 = b.re * b.re + b.im * b.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hn]
    simp only [map_one, one_mul, mul_one, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_conj, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, hj] at this
    nlinarith [this]
  by_contra hlt
  push Not at hlt
  have hb0 : 0 < ‖b‖ ^ 2 := lt_of_le_of_lt (mul_nonneg ha hd) hlt
  have hbne : ‖b‖ ≠ 0 := by
    intro h0; rw [h0] at hb0; simp at hb0
  rcases hd.eq_or_lt with hd0 | hdpos
  · have hk := key (((κ i i).re + 1) / (2 * ‖b‖ ^ 2))
    rw [← hd0, mul_zero, add_zero] at hk
    have e : 2 * (((κ i i).re + 1) / (2 * ‖b‖ ^ 2)) * ‖b‖ ^ 2 = (κ i i).re + 1 := by
      field_simp
    linarith
  · have hk := key (1 / (κ j j).re)
    have e1 : 2 * (1 / (κ j j).re) * ‖b‖ ^ 2 = 2 * (‖b‖ ^ 2 / (κ j j).re) := by ring
    have e2 : (1 / (κ j j).re) ^ 2 * ‖b‖ ^ 2 * (κ j j).re = ‖b‖ ^ 2 / (κ j j).re := by
      field_simp
    rw [e1, e2] at hk
    have : ‖b‖ ^ 2 / (κ j j).re ≤ (κ i i).re := by linarith
    rw [div_le_iff₀ hdpos] at this
    linarith

theorem GapPSD.norm_le_sqrt (h : GapPSD κ) (i j : ι) :
    ‖κ i j‖ ≤ Real.sqrt (κ i i).re * Real.sqrt (κ j j).re := by
  rw [← Real.sqrt_mul (h.diag_re_nonneg i)]
  exact Real.le_sqrt_of_sq_le (h.norm_sq_le i j)

theorem GapPSD.add {κ' : ι → ι → ℂ} (h : GapPSD κ) (h' : GapPSD κ') :
    GapPSD (κ + κ') := fun s c => by
  have := add_nonneg (h s c) (h' s c)
  simpa [mul_add, add_mul, Finset.sum_add_distrib] using this

theorem GapPSD.smul (h : GapPSD κ) {a : ℝ} (ha : 0 ≤ a) : GapPSD ((a : ℂ) • κ) := fun s c => by
  have := mul_nonneg (show (0 : ℂ) ≤ a from by exact_mod_cast ha) (h s c)
  simpa [Finset.mul_sum, mul_assoc, mul_left_comm] using this

end PSD

section Op

variable {ι : Type*} {κ : ι → ι → ℂ}

/-- The square-root sum of the diagonal. -/
def gapDiagSqrt (κ : ι → ι → ℂ) : ℝ := ∑' i, Real.sqrt (κ i i).re

theorem GapPSD.schur (h : GapPSD κ) (hs : Summable fun i => Real.sqrt (κ i i).re) :
    GapSchur κ (gapDiagSqrt κ ^ 2) := by
  have hle : ∀ i, Real.sqrt (κ i i).re ≤ gapDiagSqrt κ := fun i =>
    hs.le_tsum i (fun j _ => Real.sqrt_nonneg _)
  have hS : 0 ≤ gapDiagSqrt κ := tsum_nonneg fun _ => Real.sqrt_nonneg _
  have hrow : ∀ i, Summable fun j => ‖κ i j‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h.norm_le_sqrt i j)
      (hs.mul_left _)
  have hrowle : ∀ i, ∑' j, ‖κ i j‖ ≤ gapDiagSqrt κ ^ 2 := fun i => by
    calc ∑' j, ‖κ i j‖ ≤ ∑' j, Real.sqrt (κ i i).re * Real.sqrt (κ j j).re :=
          (hrow i).tsum_le_tsum (fun j => h.norm_le_sqrt i j) (hs.mul_left _)
      _ = Real.sqrt (κ i i).re * gapDiagSqrt κ := tsum_mul_left
      _ ≤ gapDiagSqrt κ * gapDiagSqrt κ := mul_le_mul_of_nonneg_right (hle i) hS
      _ = _ := by ring
  have hsym : ∀ i j, ‖κ i j‖ = ‖κ j i‖ := fun i j => by rw [h.herm i j, Complex.norm_conj]
  refine ⟨by positivity, hrow, hrowle, fun j => ?_, fun j => ?_⟩
  · simpa [hsym _ j] using hrow j
  · simpa [hsym _ j] using hrowle j

theorem gap_tendsto_finset_square :
    Filter.Tendsto (fun s : Finset ι => s ×ˢ s) Filter.atTop Filter.atTop := by
  classical
  apply Filter.tendsto_atTop_atTop.2
  intro t
  refine ⟨t.image Prod.fst ∪ t.image Prod.snd, fun s hs p hp => ?_⟩
  rw [Finset.mem_product]
  exact ⟨hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩

theorem GapPSD.inner_nonneg (h : GapPSD κ) (hs : Summable fun i => Real.sqrt (κ i i).re)
    (g : GapL2 ι) : 0 ≤ ⟪g, (h.schur hs).op g⟫_ℂ := by
  set F : ι × ι → ℂ := fun p => conj (g p.1) * κ p.1 p.2 * g p.2
  have hu : Summable fun i => ‖g i‖ * Real.sqrt (κ i i).re :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun i => mul_le_mul_of_nonneg_right (gapL2_norm_apply_le g i) (Real.sqrt_nonneg _))
      (hs.mul_left ‖g‖)
  have hF : Summable fun p => ‖F p‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (Summable.mul_of_nonneg hu hu (fun _ => by positivity) (fun _ => by positivity))
    simp only [F, norm_mul, Complex.norm_conj]
    have := h.norm_le_sqrt p.1 p.2
    have h1 := norm_nonneg (g p.1)
    have h2 := norm_nonneg (g p.2)
    calc ‖g p.1‖ * ‖κ p.1 p.2‖ * ‖g p.2‖
        ≤ ‖g p.1‖ * (Real.sqrt (κ p.1 p.1).re * Real.sqrt (κ p.2 p.2).re) * ‖g p.2‖ := by
          gcongr
      _ = _ := by ring
  have hval : ⟪g, (h.schur hs).op g⟫_ℂ = ∑' p, F p := by
    rw [lp.inner_eq_tsum, hF.of_norm.tsum_prod]
    congr 1; ext i
    rw [GapSchur.op_apply, RCLike.inner_apply, ← tsum_mul_right]
    congr 1; ext j; simp only [F]; ring
  rw [hval]
  have ht := (hF.of_norm.hasSum.comp gap_tendsto_finset_square)
  refine ge_of_tendsto ht (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp, F]
  rw [Finset.sum_product]
  exact h s g

theorem GapPSD.isPositive (h : GapPSD κ) (hs : Summable fun i => Real.sqrt (κ i i).re) :
    (h.schur hs).op.IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, LinearMap.isPositive_iff_complex]
  intro x
  have h0 := Complex.nonneg_iff.1 (h.inner_nonneg hs x)
  have hc : ⟪(h.schur hs).op x, x⟫_ℂ = conj ⟪x, (h.schur hs).op x⟫_ℂ :=
    (inner_conj_symm _ _).symm
  have key : ⟪(h.schur hs).op x, x⟫_ℂ = ((⟪x, (h.schur hs).op x⟫_ℂ).re : ℂ) := by
    refine hc.trans ?_
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.ofReal_re]
    · simp only [Complex.conj_im, Complex.ofReal_im]; linarith [h0.2]
  simp only [ContinuousLinearMap.coe_coe, key]
  exact ⟨by simp, by simpa using h0.1⟩

end Op

section Sqrt

/-- A self-adjoint square root of a positive bounded operator. -/
theorem gap_exists_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hK : K.IsPositive) :
    ∃ Q : E →L[ℂ] E, (∀ x y, ⟪Q x, Q y⟫_ℂ = ⟪x, K y⟫_ℂ) ∧ ∀ x y, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := by
  have h0 : 0 ≤ K := ContinuousLinearMap.nonneg_iff_isPositive.2 hK
  have hs : IsSelfAdjoint (CFC.sqrt K) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg K)
  have hm := CFC.sqrt_mul_sqrt_self K h0
  refine ⟨CFC.sqrt K, fun x y => ?_, fun x y => ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_right, hs.adjoint_eq,
      ← ContinuousLinearMap.mul_apply, hm]
  · rw [← ContinuousLinearMap.adjoint_inner_right, hs.adjoint_eq]

end Sqrt

section Basis

variable {ι : Type*} [DecidableEq ι]

/-- The standard basis vector of `ℓ²`. -/
def gapE (j : ι) : GapL2 ι := lp.single (E := fun _ : ι => ℂ) 2 j (1 : ℂ)

theorem gap_inner_gapE_left (j : ι) (f : GapL2 ι) : ⟪gapE j, f⟫_ℂ = f j := by
  simp [gapE, lp.inner_single_left]

theorem gap_inner_gapE_right (j : ι) (f : GapL2 ι) : ⟪f, gapE j⟫_ℂ = conj (f j) := by
  simp [gapE, lp.inner_single_right]

/-- Parseval for the standard basis. -/
theorem gap_hasSum_inner_gapE (x y : GapL2 ι) :
    HasSum (fun j => ⟪x, gapE j⟫_ℂ * ⟪gapE j, y⟫_ℂ) ⟪x, y⟫_ℂ := by
  have := lp.hasSum_inner (𝕜 := ℂ) x y
  refine this.congr_fun fun j => ?_
  rw [gap_inner_gapE_left, gap_inner_gapE_right, RCLike.inner_apply, mul_comm]

omit [DecidableEq ι] in
theorem gapSchur_op_inner_gapE [DecidableEq ι] {ι' : Type*} {m : ι → ι' → ℂ} {A : ℝ} (h : GapSchur m A)
    [DecidableEq ι'] (i : ι) (j : ι') : h.op (gapE j) i = m i j := by
  rw [GapSchur.op_apply, tsum_eq_single j]
  · simp [gapE]
  · intro k hk; simp [gapE, lp.single_apply, hk]

end Basis

end GelfondSarnak.Spectral
