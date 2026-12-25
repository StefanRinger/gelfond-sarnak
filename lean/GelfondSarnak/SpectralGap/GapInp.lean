import GelfondSarnak.SpectralGap.GapTr

/-!
# The input vectors of the operator lemma

Paper: e:operator. The input vectors `φ_ι` are the transposes of the absolutely summable
family `(e, j) ↦ ∑_k J⁻¹_{jk} A_{e k}` of vectors of `ℓ²(ι_H)`. They are square summable,
the tensors with a fixed monomial vector are square summable in `ι`, and their generating
series at points of the closed unit polydisc are computed coordinatewise.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

section Inp

variable {U : Type} {d : ℕ} {ιH : Type*}

/-- The mixed family `(e, j) ↦ ∑_k J⁻¹_{jk} A_{e k}`. -/
def gapInpA (AH : (U → ℕ) → Fin d → GapL2 ιH) (Jinv : Matrix (Fin d) (Fin d) ℂ)
    (p : (U → ℕ) × Fin d) : GapL2 ιH :=
  ∑ k, Jinv p.2 k • AH p.1 k

theorem gapInpA_apply (AH : (U → ℕ) → Fin d → GapL2 ιH) (Jinv : Matrix (Fin d) (Fin d) ℂ)
    (p : (U → ℕ) × Fin d) (ι : ιH) :
    gapInpA AH Jinv p ι = ∑ k, Jinv p.2 k * AH p.1 k ι := by
  simp only [gapInpA]
  rw [lp.coeFn_sum, Finset.sum_apply]
  rfl

theorem gapInpA_summable_norm (AH : (U → ℕ) → Fin d → GapL2 ιH)
    (hAH : Summable fun e => ∑ k, ‖AH e k‖) (Jinv : Matrix (Fin d) (Fin d) ℂ) :
    Summable fun p => ‖gapInpA AH Jinv p‖ := by
  set M : ℝ := ∑ j, ∑ k, ‖Jinv j k‖
  have hM : ∀ j k, ‖Jinv j k‖ ≤ M := fun j k =>
    (Finset.single_le_sum (f := fun k => ‖Jinv j k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, ‖Jinv j k‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  have hg : Summable fun p : (U → ℕ) × Fin d => (M * ∑ k, ‖AH p.1 k‖) * 1 :=
    (hAH.mul_left M).mul_of_nonneg (summable_of_hasFiniteSupport (Set.toFinite _))
      (fun e => mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (fun _ => zero_le_one)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hg
  calc ‖gapInpA AH Jinv p‖ ≤ ∑ k, ‖Jinv p.2 k • AH p.1 k‖ := norm_sum_le _ _
    _ ≤ ∑ k, M * ‖AH p.1 k‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM _ _) (norm_nonneg _)
    _ = (M * ∑ k, ‖AH p.1 k‖) * 1 := by rw [Finset.mul_sum, mul_one]

theorem gapInpA_summable_sq (AH : (U → ℕ) → Fin d → GapL2 ιH)
    (hAH : Summable fun e => ∑ k, ‖AH e k‖) (Jinv : Matrix (Fin d) (Fin d) ℂ) :
    Summable fun p => ‖gapInpA AH Jinv p‖ ^ 2 := by
  have hs := gapInpA_summable_norm AH hAH Jinv
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    (hs.mul_left (∑' q, ‖gapInpA AH Jinv q‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum p fun _ _ => norm_nonneg _) (norm_nonneg _)

/-- The joint square-summable kernel `(ι, p) ↦ |A'_p(ι)|²`. -/
theorem gapInp_summable_joint (AH : (U → ℕ) → Fin d → GapL2 ιH)
    (hAH : Summable fun e => ∑ k, ‖AH e k‖) (Jinv : Matrix (Fin d) (Fin d) ℂ) :
    Summable fun q : ιH × ((U → ℕ) × Fin d) => ‖gapInpA AH Jinv q.2 q.1‖ ^ 2 := by
  have hnn : 0 ≤ fun q : ((U → ℕ) × Fin d) × ιH => ‖gapInpA AH Jinv q.1 q.2‖ ^ 2 :=
    Pi.le_def.2 fun q => sq_nonneg _
  have h0 : Summable fun q : ((U → ℕ) × Fin d) × ιH => ‖gapInpA AH Jinv q.1 q.2‖ ^ 2 := by
    refine (summable_prod_of_nonneg hnn).2 ⟨fun p => ?_, ?_⟩
    · exact gapL2_summable_sq (gapInpA AH Jinv p)
    · exact (gapInpA_summable_sq AH hAH Jinv).congr fun p => gapL2_norm_sq (gapInpA AH Jinv p)
  exact (Equiv.prodComm _ _).summable_iff.2 h0

end Inp

/-- The input vectors `φ_ι` of the operator lemma (Paper: e:operator). -/
theorem gap_input {U : Type} [Fintype U] [DecidableEq U] {d : ℕ} {ιH : Type*}
    {S : Type} [Fintype S] (AH : (U → ℕ) → Fin d → GapL2 ιH)
    (hAH : Summable fun e => ∑ k, ‖AH e k‖) (Jinv : Matrix (Fin d) (Fin d) ℂ)
    (t0 : S → ℂ) :
    ∃ hv : ιH → GapL2 ((U → ℕ) × Fin d),
      (∀ ι e j, hv ι (e, j) = ∑ k, Jinv j k * AH e k ι) ∧
      Summable (fun ι => ‖gapTensor (gapTau t0) (hv ι)‖ ^ 2) ∧
      ∀ (ι : ιH) (X : U → ℂ), (∀ α, ‖X α‖ ≤ 1) → ∀ j,
        HasSum (fun e => gapMono X e * hv ι (e, j))
          (∑ k, Jinv j k * (∑' e, gapMono X e • AH e k) ι) := by
  have hJ := gapInp_summable_joint AH hAH Jinv
  have hnn : 0 ≤ fun q : ιH × ((U → ℕ) × Fin d) => ‖gapInpA AH Jinv q.2 q.1‖ ^ 2 :=
    Pi.le_def.2 fun q => sq_nonneg _
  have hrow : ∀ ι : ιH, Summable fun p => ‖gapInpA AH Jinv p ι‖ ^ 2 :=
    ((summable_prod_of_nonneg hnn).1 hJ).1
  have hcol : Summable fun ι : ιH => ∑' p, ‖gapInpA AH Jinv p ι‖ ^ 2 :=
    ((summable_prod_of_nonneg hnn).1 hJ).2
  refine ⟨fun ι => gapL2mk (fun p => gapInpA AH Jinv p ι) (hrow ι), fun ι e j => ?_, ?_,
    fun ι X hX j => ?_⟩
  · simp [gapInpA_apply]
  · refine (hcol.mul_left (‖gapTau t0‖ ^ 2)).congr fun ι => ?_
    rw [gapTensor_norm, mul_pow, gapL2_norm_sq (gapL2mk _ _)]
    simp
  · have hk : ∀ k, HasSum (fun e => gapMono X e * AH e k ι)
        ((∑' e, gapMono X e • AH e k) ι) := by
      intro k
      have hs : Summable fun e => gapMono X e • AH e k := by
        refine Summable.of_norm_bounded hAH fun e => ?_
        rw [norm_smul]
        calc ‖gapMono X e‖ * ‖AH e k‖ ≤ 1 * ‖AH e k‖ :=
              mul_le_mul_of_nonneg_right (gapTr_norm_mono_le_one X hX e) (norm_nonneg _)
          _ ≤ ∑ k, ‖AH e k‖ := by
              rw [one_mul]
              exact Finset.single_le_sum (f := fun k => ‖AH e k‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ k)
      have := hs.hasSum.mapL (lp.evalCLM ℂ (fun _ : ιH => ℂ) 2 ι)
      exact this
    have := hasSum_sum (s := Finset.univ) fun k _ => (hk k).mul_left (Jinv j k)
    refine this.congr_fun fun e => ?_
    simp only [gapL2mk_apply, gapInpA_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

end GelfondSarnak.Spectral
