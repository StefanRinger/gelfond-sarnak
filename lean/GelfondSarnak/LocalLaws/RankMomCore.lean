import GelfondSarnak.LocalLaws.RankMomSel

/-!
# The moment comparison (cllt:pmom) at one `X`

Paper, `appendices/pisot-laws.tex`, first display block of Section "The common local
inversion": "(cllt:pselected) gives (cllt:pmom) after expanding `Y₁^j` over selections".

`rmom_moment_core` expands `Y₁^j` and `Y₂(U)^j` over the selections
`σ ∈ (𝓘 ∪ {∗})^j` and sums `rmom_select_one`. The error is
`(|𝓘| + 1)^j(B^j(2ε_χ + 2jε) + (M + |μ_+L|)^jη)` with `B = max(⌊β⌋, |μ_+L|, 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: (cllt:pmom) at one `X`, from (cllt:pselected) for every selection. -/
theorem rmom_moment_core (hP : IsPisot β) {s T KF : ℕ} {P : Polynomial ℚ}
    (a : ℕ → ℕ → ℕ) (ha : ∀ v i, a v i ≤ ⌊β⌋₊) (b : ℕ) {c : ℝ} (ps : Bool) (X : ℝ)
    [Fact (2 ≤ X)] {u w h K : ℕ} (μ L : ℝ) (D : ℕ) (zz : ℕ → ℤ) (l : ℕ)
    (Aχ : ℕ → (Fin s × Fin (dimP β - 1) → Fin (KF + 1) × Fin (KF + 1)) → ℂ)
    (hχt : ∀ n, ‖rmomCT β s T KF Aχ n‖ ≤ 1) {εχ εr Mr η : ℝ}
    (hεχ : plawMean ps X (fun n => ‖plltChi D zz l n - rmomCT β s T KF Aχ n‖) ≤ εχ)
    (hεr : 0 ≤ εr) (hMr : 0 ≤ Mr) (hη : 0 ≤ η)
    (coefF : ℕ → (Fin (dimP β) → ℤ) → ℂ)
    (hcoef : ∀ i ∈ Ico w (h - w),
      ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)), ‖coefF i k‖ ≤ Mr ∧
      (∀ q, ‖trigEval β K (coefF i) q‖ ≤ ⌊β⌋₊) ∧
      plawMean ps X (fun n => ‖((a (intEval P n + b).toNat i : ℕ) : ℂ) -
        trigEval β K (coefF i) (torPt β (i + 2 * u) (((intEval P n + b : ℤ) : ℝ) / c))‖) ≤ εr ∧
      IntegrableOn (fun x : ℝ => ‖((digitAt β x i : ℕ) : ℂ) -
        trigEval β K (coefF i) (torPt β (i + 2 * u) x)‖) (Set.Ico 0 (β ^ h)) ∧
      modelMean β h (fun x => ‖((digitAt β x i : ℕ) : ℂ) -
        trigEval β K (coefF i) (torPt β (i + 2 * u) x)‖) ≤ εr)
    {j : ℕ}
    (hmode : ∀ ℓ : Fin j → ℕ, (∀ ν, w + 2 * u ≤ ℓ ν ∧ ℓ ν + w + 1 ≤ h + 2 * u) →
      ∀ κ ∈ Fintype.piFinset (fun _ : Fin j => (torusBox K : Finset (Fin (dimP β) → ℤ))),
      rmomLam ℓ κ ≠ 0 →
      ‖∫ n, rmomCT β s T KF Aχ n * e (-(rmomLam ℓ κ) * (((intEval P n + b : ℤ) : ℝ) / c))
          ∂plawMeasure ps X‖ + ‖∫ x, e (-(rmomLam ℓ κ) * x) ∂modelMeasure β h‖ ≤ η)
    (hwh : 2 * w + 1 ≤ h) :
    ‖plawExpect ps X (fun n => plltChi D zz l n *
        ((((∑ i ∈ Ico w (h - w), (a (intEval P n + b).toNat i : ℝ)) - μ * L : ℝ) : ℂ)) ^ j) -
      plawExpect ps X (plltChi D zz l) *
        (((β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h), (innerModelSum β h w x - μ * L) ^ j : ℝ) : ℂ)‖ ≤
      (((Ico w (h - w)).card : ℝ) + 1) ^ j *
        ((max (max (⌊β⌋₊ : ℝ) |μ * L|) 1) ^ j * (2 * εχ + j * εr + j * εr) +
          (Mr + |μ * L|) ^ j * η) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have : IsProbabilityMeasure (modelMeasure β h) := modelMeasure_isProb hβ0 h
  set I := Ico w (h - w) with hI
  set μL := μ * L with hμL
  set S := Fintype.piFinset (fun _ : Fin j => I.insertNone) with hS
  have hσh : ∀ σ ∈ S, ∀ ν i, σ ν = some i → i < h := by
    intro σ hσ ν i hi
    have h1 := Fintype.mem_piFinset.1 hσ ν
    rw [Finset.mem_insertNone] at h1
    have := Finset.mem_Ico.1 (h1 i (by rw [hi]; rfl))
    omega
  -- expansion on the sample
  have hY : ∀ n, ((((∑ i ∈ I, (a (intEval P n + b).toNat i : ℝ)) - μL : ℝ) : ℂ)) ^ j =
      ∑ σ ∈ S, ∏ ν, rmomGS a P b μL (σ ν) n := by
    intro n
    have h1 : ((((∑ i ∈ I, (a (intEval P n + b).toNat i : ℝ)) - μL : ℝ) : ℂ)) =
        ∑ o ∈ I.insertNone, rmomGS a P b μL o n := by
      rw [Finset.sum_insertNone]
      simp only [rmomGS]
      push_cast
      ring
    rw [h1, ← Fin.prod_const, Finset.prod_univ_sum]
  -- expansion on the model
  have hY2 : ∀ x, (((innerModelSum β h w x - μL : ℝ) : ℂ)) ^ j =
      ∑ σ ∈ S, ∏ ν, rmomGM β μL (σ ν) x := by
    intro x
    have h1 : (((innerModelSum β h w x - μL : ℝ) : ℂ)) =
        ∑ o ∈ I.insertNone, rmomGM β μL o x := by
      rw [Finset.sum_insertNone]
      simp only [rmomGM, innerModelSum]
      push_cast
      ring
    rw [h1, ← Fin.prod_const, Finset.prod_univ_sum]
  have hsample : plawExpect ps X (fun n => plltChi D zz l n *
      ((((∑ i ∈ I, (a (intEval P n + b).toNat i : ℝ)) - μL : ℝ) : ℂ)) ^ j) =
      ∑ σ ∈ S, ∫ n, plltChi D zz l n * ∏ ν, rmomGS a P b μL (σ ν) n ∂plawMeasure ps X := by
    rw [plawExpect_eq_integral]
    simp_rw [hY, Finset.mul_sum]
    exact integral_finsetSum _ fun σ _ => rmom_integrable_plaw ps X _
  have hmodel : ((((β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h),
      (innerModelSum β h w x - μL) ^ j : ℝ) : ℂ)) =
      ∑ σ ∈ S, ∫ x, ∏ ν, rmomGM β μL (σ ν) x ∂modelMeasure β h := by
    have h1 : ((((β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h),
        (innerModelSum β h w x - μL) ^ j : ℝ) : ℂ)) =
        ∫ x, (((innerModelSum β h w x - μL : ℝ) : ℂ)) ^ j ∂modelMeasure β h := by
      rw [integral_modelMeasure hβ0]
      simp_rw [← Complex.ofReal_pow]
      rw [integral_complex_ofReal, Complex.real_smul]
      push_cast
      rfl
    rw [h1]
    simp_rw [hY2]
    exact integral_finsetSum _ fun σ hσ => rmom_model_prod_integrable hP μL σ (hσh σ hσ)
  rw [hsample, hmodel, plawExpect_eq_integral, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (S.card : ℝ) = (((Ico w (h - w)).card : ℝ) + 1) ^ j := by
    rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_insertNone]
    push_cast
    rfl
  calc ∑ σ ∈ S, ‖(∫ n, plltChi D zz l n * ∏ ν, rmomGS a P b μL (σ ν) n ∂plawMeasure ps X) -
        (∫ n, plltChi D zz l n ∂plawMeasure ps X) *
          ∫ x, ∏ ν, rmomGM β μL (σ ν) x ∂modelMeasure β h‖
      ≤ ∑ _σ ∈ S, ((max (max (⌊β⌋₊ : ℝ) |μL|) 1) ^ j * (2 * εχ + j * εr + j * εr) +
          (Mr + |μL|) ^ j * η) :=
        Finset.sum_le_sum fun σ hσ => rmom_select_one hP a ha b ps X μL D zz l Aχ hχt hεχ hεr
          hMr hη coefF hcoef hmode hwh σ hσ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end GelfondSarnak.LocalLaws
