import GelfondSarnak.LocalLaws.RankMomPhase
import GelfondSarnak.LocalLaws.RankPlltModel
import GelfondSarnak.LocalLaws.RankPlltSeg

/-!
# Selections and the moment comparison at one `X`

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner`, (cllt:pselected) and the first
display of "The common local inversion", (cllt:pmom): expand
`Y₁^j = (∑_{i∈𝓘} a_i − μ_+L)^j` over the selections `σ : {1, …, j} → 𝓘 ∪ {∗}` (`∗` the constant
`−μ_+L`), and compare each selected product with its model counterpart by (cllt:pselected).

* `rmomGS`, `rmomGM`, `rmomHgt`, `rmomCf`: the selected factors on the sample and on the model,
  the readout heights `i + 2u` (`w + 2u` for `∗`) and the readout coefficients (the constant
  `−μ_+L` for `∗`);
* `rmom_select_one`: (cllt:pselected) for one selection;
* `rmom_moment_core`: (cllt:pmom) at one `X`, with explicit error
  `(|𝓘| + 1)^j(B^j(2ε_χ + 2jε) + (M + |μ_+|L)^jη)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The selected sample factor: `a_i(v)` for `i`, the constant `−μ_+L` for `∗`. -/
def rmomGS (a : ℕ → ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (μL : ℝ) : Option ℕ → ℕ → ℂ
  | none, _ => -(μL : ℂ)
  | some i, n => ((a (intEval P n + b).toNat i : ℕ) : ℂ)

/-- The selected model factor: `e_i(x)` for `i`, the constant `−μ_+L` for `∗`. -/
def rmomGM (β : ℝ) (μL : ℝ) : Option ℕ → ℝ → ℂ
  | none, _ => -(μL : ℂ)
  | some i, x => ((digitAt β x i : ℕ) : ℂ)

/-- The readout height `i + 2u` (`w + 2u` for `∗`). -/
def rmomHgt (w u : ℕ) : Option ℕ → ℕ
  | none => w + 2 * u
  | some i => i + 2 * u

/-- The readout coefficients (the constant `−μ_+L` for `∗`). -/
def rmomCf (β : ℝ) [Fact (IsIntegral ℤ β)] (coefF : ℕ → (Fin (dimP β) → ℤ) → ℂ) (μL : ℝ) :
    Option ℕ → (Fin (dimP β) → ℤ) → ℂ
  | none => fun k => if k = 0 then -(μL : ℂ) else 0
  | some i => coefF i

theorem rmom_zero_mem_torusBox (K : ℕ) : (0 : Fin (dimP β) → ℤ) ∈ torusBox K := by
  unfold torusBox
  refine Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 ⟨?_, ?_⟩ <;> simp

theorem rmom_trig_const (K : ℕ) (coefF : ℕ → (Fin (dimP β) → ℤ) → ℂ) (μL : ℝ)
    (q : CTorV β) : trigEval β K (rmomCf β coefF μL none) q = -(μL : ℂ) := by
  unfold trigEval
  simp only [rmomCf]
  rw [Finset.sum_eq_single (0 : Fin (dimP β) → ℤ)]
  · rw [if_pos rfl, UnitAddTorus.mFourier_zero]
    simp
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro h
    exact absurd (rmom_zero_mem_torusBox K) h

theorem rmom_mass_const (K : ℕ) (coefF : ℕ → (Fin (dimP β) → ℤ) → ℂ) (μL : ℝ) :
    ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)), ‖rmomCf β coefF μL none k‖ = |μL| := by
  simp only [rmomCf]
  rw [Finset.sum_eq_single (0 : Fin (dimP β) → ℤ)]
  · rw [if_pos rfl, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  · intro k _ hk
    rw [if_neg hk, norm_zero]
  · intro h
    exact absurd (rmom_zero_mem_torusBox K) h

omit [Fact (IsIntegral ℤ β)] in
theorem rmom_lowerDigits_getD (x : ℝ) {i h : ℕ} (hi : i < h) :
    (lowerDigits β x h).getD (h - 1 - i) 0 = digitAt β x i := by
  unfold lowerDigits
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  omega

omit [Fact (IsIntegral ℤ β)] in
/-- The selected model products are integrable (they are functions of the lower `h` digits). -/
theorem rmom_model_prod_integrable (hP : IsPisot β) {j h : ℕ} (μL : ℝ) (σ : Fin j → Option ℕ)
    (hσ : ∀ ν i, σ ν = some i → i < h) :
    Integrable (fun x => ∏ ν, rmomGM β μL (σ ν) x) (modelMeasure β h) := by
  classical
  set G : List ℕ → ℂ := fun l => ∏ ν, (match σ ν with
    | none => -(μL : ℂ)
    | some i => ((l.getD (h - 1 - i) 0 : ℕ) : ℂ)) with hG
  have heq : (fun x => ∏ ν, rmomGM β μL (σ ν) x) = fun x => G (lowerDigits β x h) := by
    funext x
    rw [hG]
    refine Finset.prod_congr rfl fun ν _ => ?_
    cases hν : σ ν with
    | none => rfl
    | some i => simp only [rmomGM]; rw [rmom_lowerDigits_getD x (hσ ν i hν)]
  rw [heq]
  exact integrable_modelMeasure h (model_cylinder hP h G).1

open Classical in
/-- Paper: (cllt:pselected) for one selection `σ`. -/
theorem rmom_select_one (hP : IsPisot β) {s T KF : ℕ} {P : Polynomial ℚ}
    (a : ℕ → ℕ → ℕ) (ha : ∀ v i, a v i ≤ ⌊β⌋₊) (b : ℕ) {c : ℝ} (ps : Bool) (X : ℝ)
    [Fact (2 ≤ X)] {u w h K : ℕ} (μL : ℝ) (D : ℕ) (zz : ℕ → ℤ) (l : ℕ)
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
    (hwh : 2 * w + 1 ≤ h)
    (σ : Fin j → Option ℕ)
    (hσ : σ ∈ Fintype.piFinset (fun _ : Fin j => (Ico w (h - w)).insertNone)) :
    ‖(∫ n, plltChi D zz l n * ∏ ν, rmomGS a P b μL (σ ν) n ∂plawMeasure ps X) -
        (∫ n, plltChi D zz l n ∂plawMeasure ps X) *
          ∫ x, ∏ ν, rmomGM β μL (σ ν) x ∂modelMeasure β h‖ ≤
      (max (max (⌊β⌋₊ : ℝ) |μL|) 1) ^ j * (2 * εχ + j * εr + j * εr) +
        (Mr + |μL|) ^ j * η := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have : IsProbabilityMeasure (modelMeasure β h) := modelMeasure_isProb hβ0 h
  set B : ℝ := max (max (⌊β⌋₊ : ℝ) |μL|) 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBβ : (⌊β⌋₊ : ℝ) ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBμ : |μL| ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hσI : ∀ ν i, σ ν = some i → i ∈ Ico w (h - w) := by
    intro ν i hi
    have h1 := Fintype.mem_piFinset.1 hσ ν
    rw [Finset.mem_insertNone] at h1
    exact h1 i (by rw [hi]; rfl)
  have hσh : ∀ ν i, σ ν = some i → i < h := by
    intro ν i hi
    have := Finset.mem_Ico.1 (hσI ν i hi)
    omega
  have hnormμ : ‖-(μL : ℂ)‖ = |μL| := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hsel := rmom_select_core (β := β) (plawMeasure ps X) (modelMeasure β h)
    (fun n => ((intEval P n + b : ℤ) : ℝ) / c)
    (fun ν => rmomGS a P b μL (σ ν)) (fun ν => rmomGM β μL (σ ν))
    (plltChi D zz l) (rmomCT β s T KF Aχ) (fun ν => rmomHgt w u (σ ν)) K
    (fun ν => rmomCf β coefF μL (σ ν)) (εS := εr) (εM := εr) (εχ := εχ) hB1 hη
    (fun ν n => by
      cases hν : σ ν with
      | none => simp only [rmomGS]; rw [hnormμ]; exact hBμ
      | some i =>
        simp only [rmomGS]
        rw [Complex.norm_natCast]
        exact le_trans (by exact_mod_cast ha _ i) hBβ)
    (fun ν x => by
      cases hν : σ ν with
      | none => simp only [rmomGM]; rw [hnormμ]; exact hBμ
      | some i =>
        simp only [rmomGM]
        rw [Complex.norm_natCast]
        exact le_trans (by exact_mod_cast rmom_digitAt_le hβ x i) hBβ)
    (fun ν q => by
      show ‖trigEval β K (rmomCf β coefF μL (σ ν)) q‖ ≤ B
      cases hν : σ ν with
      | none => rw [rmom_trig_const, hnormμ]; exact hBμ
      | some i => simp only [rmomCf]; exact ((hcoef i (hσI ν i hν)).2.1 q).trans hBβ)
    (fun n => by unfold plltChi; rw [norm_e])
    hχt
    (fun F => rmom_integrable_plaw ps X F) (fun F => rmom_integrable_plaw ps X F)
    (rmom_model_prod_integrable hP μL σ hσh)
    (fun ν => by
      cases hν : σ ν with
      | none =>
        simp only [rmomGM]
        simp_rw [rmom_trig_const, sub_self, norm_zero]
        exact integrable_zero _ _ _
      | some i =>
        simp only [rmomGM, rmomCf, rmomHgt]
        exact integrable_modelMeasure_real h (hcoef i (hσI ν i hν)).2.2.2.1)
    (fun ν => by
      cases hν : σ ν with
      | none =>
        simp only [rmomGS]
        simp_rw [rmom_trig_const, sub_self, norm_zero, integral_zero]
        exact hεr
      | some i =>
        simp only [rmomGS, rmomCf, rmomHgt]
        rw [← plawMean_eq_integral]
        exact (hcoef i (hσI ν i hν)).2.2.1)
    (fun ν => by
      cases hν : σ ν with
      | none =>
        simp only [rmomGM]
        simp_rw [rmom_trig_const, sub_self, norm_zero, integral_zero]
        exact hεr
      | some i =>
        simp only [rmomGM, rmomCf, rmomHgt]
        rw [integral_modelMeasure hβ0, smul_eq_mul]
        exact (hcoef i (hσI ν i hν)).2.2.2.2)
    (by rw [← plawMean_eq_integral]; exact hεχ)
    (hmode _ fun ν => by
      cases hν : σ ν with
      | none => simp only [rmomHgt]; omega
      | some i =>
        have := Finset.mem_Ico.1 (hσI ν i hν)
        simp only [rmomHgt]; omega)
  refine hsel.trans ?_
  have hmass : (∏ ν, ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)),
      ‖rmomCf β coefF μL (σ ν) k‖) ≤ (Mr + |μL|) ^ j := by
    calc (∏ ν, ∑ k ∈ (torusBox K : Finset (Fin (dimP β) → ℤ)), ‖rmomCf β coefF μL (σ ν) k‖)
        ≤ ∏ _ν : Fin j, (Mr + |μL|) := by
          refine Finset.prod_le_prod₀ (fun ν _ => Finset.sum_nonneg fun k _ => norm_nonneg _)
            fun ν _ => ?_
          cases hν : σ ν with
          | none => rw [rmom_mass_const]; linarith
          | some i =>
            simp only [rmomCf]
            exact ((hcoef i (hσI ν i hν)).1).trans (by linarith [abs_nonneg μL])
      _ = (Mr + |μL|) ^ j := by rw [Fin.prod_const]
  have := mul_le_mul_of_nonneg_right hmass hη
  linarith

end GelfondSarnak.LocalLaws
