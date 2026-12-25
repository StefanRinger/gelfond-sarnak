import GelfondSarnak.PisotNumeration.COstKThm1
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marked Ostrowski cube: reduction of the cube to order two

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`. Instead of squaring, the cube
of order `J' + 1` is written with its first direction `x` separated: for fixed `w ∈ [0,1)^{J'}`
the cube product is the cube product of order two
`B'(y) 𝒞 B'(y + x)` with the offsets `c'_{(j,ξ)} = c_j + ∑_l ξ_l w_l` and the frequencies
`θ'_{(j,ξ)} = (−1)^{|ξ|} θ_j`, indexed by `Fin r × (Fin J' → Bool)`.

* `costk_cubeProd_cons`: the product identity;
* `costk_cubeInt_measurable`: measurability of `z ↦ |∫_y P(z, y)|`;
* `costk_cubeA_eq`: `𝒜_J(c) = ∫_w 𝒜₁(θ', c'(w))` as lower integrals.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory ComplexConjugate

variable {a : ℕ → ℕ} {A : ℕ}

/-- The sign `(−1)^{|ξ|}`. -/
def costkSgn {J : ℕ} (ξ : Fin J → Bool) : ℝ := if Even (ccubeWeight ξ) then 1 else -1

/-- The vertex shift `∑_l ξ_l w_l`. -/
def costkVsum {J : ℕ} (ξ : Fin J → Bool) (w : Fin J → ℝ) : ℝ := ∑ l, if ξ l then w l else 0

/-- The frequencies `θ'_{(j,ξ)} = (−1)^{|ξ|} θ_j`. -/
def costkRθ {r J : ℕ} (θ : Fin r → ℝ) : Fin r × (Fin J → Bool) → ℝ := fun p => costkSgn p.2 * θ p.1

/-- The offsets `c'_{(j,ξ)} = c_j + ∑_l ξ_l w_l`. -/
def costkRc {r J : ℕ} (c : Fin r → ℝ) (w : Fin J → ℝ) : Fin r × (Fin J → Bool) → ℝ :=
  fun p => c p.1 + costkVsum p.2 w

/-- The uniform probability measure on `[0,1)`. -/
abbrev costkLam : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)

instance costk_lam_prob : IsProbabilityMeasure costkLam := ⟨by simp [costkLam]⟩

lemma costk_weight_cons {J : ℕ} (b : Bool) (ξ : Fin J → Bool) :
    ccubeWeight (Fin.cons b ξ : Fin (J + 1) → Bool) = (if b then 1 else 0) + ccubeWeight ξ := by
  unfold ccubeWeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma costk_vsum_cons {J : ℕ} (b : Bool) (ξ : Fin J → Bool) (x : ℝ) (w : Fin J → ℝ) :
    costkVsum (Fin.cons b ξ : Fin (J + 1) → Bool) (Fin.cons x w : Fin (J + 1) → ℝ) =
      (if b then x else 0) + costkVsum ξ w := by
  unfold costkVsum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma costk_conj_succ (n : ℕ) (z : ℂ) : ccubeConj (1 + n) z = conj (ccubeConj n z) := by
  unfold ccubeConj
  by_cases h : Even n
  · have : ¬ Even (1 + n) := by rw [Nat.even_add]; simp [h]
    simp [h, this]
  · have : Even (1 + n) := by rw [Nat.even_add]; simp [h]
    simp [h, this]

lemma costk_conj_B {r : ℕ} (h n : ℕ) (θ c : Fin r → ℝ) (t : ℝ) :
    ccubeConj n (costcB a h θ c t) =
      ∏ j, eR ((if Even n then 1 else -1) * θ j * (costcZ a h (t + c j) : ℝ)) := by
  unfold ccubeConj costcB
  split_ifs
  · simp
  · rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [costk_conj_eR]; congr 1; ring

/-- Paper: c:ostrowski-cube. The cube product with its first direction separated. -/
theorem costk_cubeProd_cons {r J : ℕ} (h : ℕ) (θ c : Fin r → ℝ) (x : ℝ) (w : Fin J → ℝ)
    (y : ℝ) :
    costcCubeProd a h θ c (Fin.cons x w : Fin (J + 1) → ℝ) y =
      costkG a h (costkRθ θ) (costkRc c w) x y := by
  have hT : ∀ ξ : Fin J → Bool,
      ccubeConj (ccubeWeight (Fin.cons true ξ : Fin (J + 1) → Bool))
        (costcB a h θ c (y + costkVsum (Fin.cons true ξ : Fin (J + 1) → Bool)
          (Fin.cons x w : Fin (J + 1) → ℝ))) =
      conj (∏ j, eR (costkRθ θ (j, ξ) * (costcZ a h (y + x + costkRc c w (j, ξ)) : ℝ))) := by
    intro ξ
    simp only [costk_weight_cons, costk_vsum_cons, ↓reduceIte]
    rw [costk_conj_succ, costk_conj_B]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show y + (x + costkVsum ξ w) + c j = y + x + (c j + costkVsum ξ w) by ring]
    rfl
  have hF : ∀ ξ : Fin J → Bool,
      ccubeConj (ccubeWeight (Fin.cons false ξ : Fin (J + 1) → Bool))
        (costcB a h θ c (y + costkVsum (Fin.cons false ξ : Fin (J + 1) → Bool)
          (Fin.cons x w : Fin (J + 1) → ℝ))) =
      ∏ j, eR (costkRθ θ (j, ξ) * (costcZ a h (y + costkRc c w (j, ξ)) : ℝ)) := by
    intro ξ
    simp only [costk_weight_cons, costk_vsum_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [costk_conj_B]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show y + costkVsum ξ w + c j = y + (c j + costkVsum ξ w) by ring]
    rfl
  have hB : ∀ t, costkB a h (costkRθ θ) (costkRc c w) t =
      ∏ ξ : Fin J → Bool, ∏ j, eR (costkRθ θ (j, ξ) * (costcZ a h (t + costkRc c w (j, ξ)) : ℝ)) := by
    intro t
    unfold costkB
    rw [Fintype.prod_prod_type, Finset.prod_comm]
  unfold costcCubeProd
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) (fun p : Bool × (Fin J → Bool) =>
    ccubeConj (ccubeWeight (Fin.cons p.1 p.2 : Fin (J + 1) → Bool))
      (costcB a h θ c (y + costkVsum (Fin.cons p.1 p.2 : Fin (J + 1) → Bool)
        (Fin.cons x w : Fin (J + 1) → ℝ)))) _ (fun p => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [hT, hF]
  unfold costkG
  rw [hB, hB, map_prod, mul_comm]

/-! ### Measurability -/

lemma costk_ccubeConj_measurable (n : ℕ) : Measurable (ccubeConj n) := by
  unfold ccubeConj
  by_cases h : Even n
  · simp only [h, ite_true]; exact measurable_id
  · simp only [h, ite_false]; exact Complex.continuous_conj.measurable

lemma costk_cubeProd_measurable (hb : Bounded a A) {r J : ℕ} (h : ℕ) (θ c : Fin r → ℝ) :
    Measurable fun p : (Fin J → ℝ) × ℝ => costcCubeProd a h θ c p.1 p.2 := by
  unfold costcCubeProd
  refine Finset.measurable_prod _ fun ξ _ => (costk_ccubeConj_measurable _).comp ?_
  unfold costcB
  refine Finset.measurable_prod _ fun j _ => ?_
  refine costk_eR_measurable.comp (measurable_const.mul ((costk_Z_measurable hb h).comp ?_))
  refine (measurable_snd.add (Finset.measurable_sum _ fun l _ => ?_)).add_const _
  by_cases hl : ξ l
  · simp only [hl, ite_true]; exact (measurable_pi_apply l).comp measurable_fst
  · simp only [hl, Bool.false_eq_true, ite_false]; exact measurable_const

lemma costk_cubeInt_measurable (hb : Bounded a A) {r J : ℕ} (h : ℕ) (θ c : Fin r → ℝ) :
    Measurable fun z : Fin J → ℝ => ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ := by
  have h1 := (costk_cubeProd_measurable hb (J := J) h θ c).stronglyMeasurable
  exact (h1.integral_prod_right' (ν := costkLam)).measurable.norm

lemma costk_cubeProd_norm {r J : ℕ} (h : ℕ) (θ c : Fin r → ℝ) (z : Fin J → ℝ) (y : ℝ) :
    ‖costcCubeProd a h θ c z y‖ = 1 := by
  unfold costcCubeProd
  rw [norm_prod]
  refine Finset.prod_eq_one fun ξ _ => ?_
  unfold ccubeConj costcB
  split_ifs
  · rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => costk_norm_eR _
  · rw [Complex.norm_conj, norm_prod]
    exact Finset.prod_eq_one fun j _ => costk_norm_eR _

lemma costk_cubeInt_le {r J : ℕ} (h : ℕ) (θ c : Fin r → ℝ) (z : Fin J → ℝ) :
    ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ ≤ 1 := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
    (f := costcCubeProd a h θ c z) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (fun y _ => (costk_cubeProd_norm h θ c z y).le)
  have hv : (volume : Measure ℝ).real (Set.Ico (0 : ℝ) 1) = 1 := by simp [Measure.real]
  rw [hv, one_mul] at this
  exact this

/-! ### Separating the first direction -/

/-- Paper: c:ostrowski-cube. `𝒜_{J'+1}(c) = ∫_w 𝒜₁(θ', c'(w))`. -/
theorem costk_cubeA_eq (hb : Bounded a A) {r J : ℕ} (h : ℕ) (θ c : Fin r → ℝ) :
    ENNReal.ofReal (costcCubeA a h θ c (J + 1)) =
      ∫⁻ w, ENNReal.ofReal (costkA1 a h (costkRθ θ) (costkRc c w))
        ∂(Measure.pi fun _ : Fin J => costkLam) := by
  set F : (Fin (J + 1) → ℝ) → ℝ :=
    fun z => ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ with hF
  have hFm : Measurable F := costk_cubeInt_measurable hb h θ c
  have hF0 : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hF1 : ∀ z, F z ≤ 1 := fun z => costk_cubeInt_le h θ c z
  have hres : (volume : Measure (Fin (J + 1) → ℝ)).restrict
      (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) = Measure.pi fun _ => costkLam := by
    rw [volume_pi, Measure.restrict_pi_pi]
  unfold costcCubeA
  rw [hres]
  have hint : Integrable F (Measure.pi fun _ : Fin (J + 1) => costkLam) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hF0 z)]; exact hF1 z)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hF0)]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (J + 1) => costkLam) 0
  rw [← (MeasurePreserving.symm _ hmp).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun z => ENNReal.ofReal (F z))]
  rw [lintegral_prod_symm]
  swap
  · exact (ENNReal.measurable_ofReal.comp (hFm.comp (MeasurableEquiv.measurable _))).aemeasurable
  refine lintegral_congr fun w => ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  change ∫⁻ x, ENNReal.ofReal (F (Fin.cons x w : Fin (J + 1) → ℝ)) ∂costkLam = _
  have hcm : Measurable fun x : ℝ => (Fin.cons x w : Fin (J + 1) → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact measurable_id
    · simp only [Fin.cons_succ]; exact measurable_const
  have hgint : Integrable (fun x : ℝ => F (Fin.cons x w : Fin (J + 1) → ℝ)) costkLam :=
    Integrable.of_bound (hFm.comp hcm).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hF0 _)]; exact hF1 _)
  rw [← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ fun _ => hF0 _)]
  congr 1
  unfold costkA1
  simp only [hF, costk_cubeProd_cons]

end GelfondSarnak.PisotNumeration.COst
