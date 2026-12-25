import GelfondSarnak.PisotNumeration.COstKRedA
import Mathlib.MeasureTheory.Function.Floor

/-!
# Marked Ostrowski cube: the final theorem

Paper, Appendix `pisot.tex`, Lemma `c:ostrowski-cube`. The cube of order `J' + 1` is reduced to
the cube of order two (`costk_cubeA_eq`) with the offset law
`ν = μ ⊗ Haar([0,1)^{J'})` of `c'_{(j,ξ)} = c_j + ∑_l ξ_l w_l`. The reference offset
`c'_{(0,0)} = c_0` vanishes a.s.; the offsets `c'_{(j,0)} = c_j` (`j ≠ 0`) inherit the arc bounds
of `μ`, and the offsets with `ξ ≠ 0` are uniformly distributed in one direction `w_l`, so their
arc bounds are `M |I|`.

* `costk_fract_vol`, `costk_box_arc`: the arc bounds of the Haar directions;
* `costk_cube`: Paper: c:ostrowski-cube, `COstCubeStmt`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

lemma costk_fract_vol (t ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    costkLam {x | Int.fract (x + t) < ℓ} ≤ ENNReal.ofReal ℓ := by
  rw [Measure.restrict_apply' measurableSet_Ico]
  by_cases hℓ1 : ℓ ≤ 1
  · have hsub : {x : ℝ | Int.fract (x + t) < ℓ} ∩ Set.Ico 0 1 ⊆
        {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, x - (-t) - n ∈ Set.Ico 0 ℓ} := by
      rintro x ⟨hx1, hx2⟩
      refine ⟨hx2, ?_⟩
      have h1 : Int.fract (x + t - 0) < ℓ - 0 := by simpa using hx1
      obtain ⟨n, hn⟩ := (costk_fract_iff (t := x + t) (L := 0) (R := ℓ) (by linarith)).mpr h1
      exact ⟨n, by rw [show x - -t - n = x + t - n by ring]; exact hn⟩
    refine (measure_mono hsub).trans ?_
    rw [cost_periodic_Ico_volume (-t) 0 ℓ hℓ (by linarith), sub_zero]
  · refine (measure_mono Set.inter_subset_right).trans ?_
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma costk_vsum_measurable {J : ℕ} (ξ : Fin J → Bool) :
    Measurable fun w : Fin J → ℝ => costkVsum ξ w := by
  unfold costkVsum
  refine Finset.measurable_sum _ fun l _ => ?_
  by_cases hl : ξ l
  · simp only [hl, ite_true]; exact measurable_pi_apply l
  · simp only [hl, Bool.false_eq_true, ite_false]; exact measurable_const

lemma costk_vsum_insertNth {J : ℕ} (ξ : Fin (J + 1) → Bool) (l : Fin (J + 1)) (hl : ξ l = true)
    (x : ℝ) (v : Fin J → ℝ) :
    costkVsum ξ (Fin.insertNth l x v : Fin (J + 1) → ℝ) =
      x + ∑ k : Fin J, if ξ (l.succAbove k) then v k else 0 := by
  unfold costkVsum
  rw [Fin.sum_univ_succAbove _ l]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hl, ↓reduceIte]

/-- A Haar direction with `ξ_l = 1` makes `t + ∑_l ξ_l w_l` uniformly distributed. -/
lemma costk_box_arc {J : ℕ} (ξ : Fin J → Bool) (l : Fin J) (hl : ξ l = true) (t ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) :
    (Measure.pi fun _ : Fin J => costkLam) {w | Int.fract (t + costkVsum ξ w) < ℓ} ≤
      ENNReal.ofReal ℓ := by
  cases J with
  | zero => exact l.elim0
  | succ J =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (J + 1) => costkLam) l
    have hSm : MeasurableSet {w : Fin (J + 1) → ℝ | Int.fract (t + costkVsum ξ w) < ℓ} :=
      (measurable_fract.comp (measurable_const.add (costk_vsum_measurable ξ))) measurableSet_Iio
    rw [← (MeasurePreserving.symm _ hmp).measure_preimage_equiv]
    rw [Measure.prod_apply_symm (hSm.preimage (MeasurableEquiv.measurable _))]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal ℓ) fun v => ?_).trans ?_
    · have hset : (fun x : ℝ => (x, v)) ⁻¹'
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (J + 1) => ℝ) l).symm ⁻¹'
            {w : Fin (J + 1) → ℝ | Int.fract (t + costkVsum ξ w) < ℓ}) =
          {x | Int.fract (x + (t + ∑ k : Fin J, if ξ (l.succAbove k) then v k else 0)) < ℓ} := by
        ext x
        change Int.fract (t + costkVsum ξ (Fin.insertNth l x v)) < ℓ ↔ _
        rw [costk_vsum_insertNth ξ l hl x v, add_left_comm t x]
        exact Iff.rfl
      rw [hset]
      exact costk_fract_vol _ ℓ hℓ
    · rw [lintegral_const, measure_univ, mul_one]

/-- The offsets of the reduced cube as a function of `(c, w)`. -/
def costkPhi {r J : ℕ} (ω : (Fin r → ℝ) × (Fin J → ℝ)) : Fin r × (Fin J → Bool) → ℝ :=
  costkRc ω.1 ω.2

lemma costk_phi_measurable {r J : ℕ} :
    Measurable (costkPhi : (Fin r → ℝ) × (Fin J → ℝ) → Fin r × (Fin J → Bool) → ℝ) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i.1).comp measurable_fst).add ((costk_vsum_measurable i.2).comp
      measurable_snd)

lemma costk_phi_arc {r J : ℕ} (hr : 1 ≤ r) {μ : Measure (Fin r → ℝ)} [IsFiniteMeasure μ]
    {Q M C₁ Carc : ℝ} (hQ : 0 ≤ Q) (hMC : M ≤ Carc) (hCC : C₁ ≤ Carc) (hC0 : 0 ≤ Carc)
    (hμM : μ Set.univ ≤ ENNReal.ofReal M)
    (hμarc : ∀ j : Fin r, j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      μ {c | Int.fract (c j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + Q ^ (-3 : ℝ))))
    (i : Fin r × (Fin J → Bool)) (hi : i ≠ (⟨0, hr⟩, fun _ => false)) :
    CostkArc (μ.prod (Measure.pi fun _ : Fin J => costkLam)) (fun ω => costkPhi ω i) Carc Q := by
  obtain ⟨j, ξ⟩ := i
  intro b ℓ hℓ0 hℓ1
  have hQ3 : 0 ≤ Q ^ (-3 : ℝ) := Real.rpow_nonneg hQ _
  by_cases hξ : ∃ l, ξ l = true
  · obtain ⟨l, hl⟩ := hξ
    have hSm : MeasurableSet {ω : (Fin r → ℝ) × (Fin J → ℝ) |
        Int.fract (costkPhi ω (j, ξ) - b) < ℓ} :=
      (measurable_fract.comp (((measurable_pi_apply (j, ξ)).comp costk_phi_measurable).sub_const
        b)) measurableSet_Iio
    rw [Measure.prod_apply hSm]
    have hin : ∀ c : Fin r → ℝ, (Measure.pi fun _ : Fin J => costkLam)
        (Prod.mk c ⁻¹' {ω | Int.fract (costkPhi ω (j, ξ) - b) < ℓ}) ≤ ENNReal.ofReal ℓ := by
      intro c
      have hset : Prod.mk c ⁻¹' {ω : (Fin r → ℝ) × (Fin J → ℝ) |
          Int.fract (costkPhi ω (j, ξ) - b) < ℓ} =
          {w | Int.fract ((c j - b) + costkVsum ξ w) < ℓ} := by
        ext w
        change Int.fract (c j + costkVsum ξ w - b) < ℓ ↔ _
        rw [show c j + costkVsum ξ w - b = (c j - b) + costkVsum ξ w by ring]
        exact Iff.rfl
      rw [hset]
      exact costk_box_arc ξ l hl _ ℓ hℓ0
    calc ∫⁻ c, (Measure.pi fun _ : Fin J => costkLam)
          (Prod.mk c ⁻¹' {ω | Int.fract (costkPhi ω (j, ξ) - b) < ℓ}) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ℓ ∂μ := lintegral_mono hin
      _ = ENNReal.ofReal ℓ * μ Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal ℓ * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (ℓ * M) := (ENNReal.ofReal_mul hℓ0).symm
      _ ≤ ENNReal.ofReal (Carc * (ℓ + Q ^ (-3 : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ℓ * M ≤ ℓ * Carc := mul_le_mul_of_nonneg_left hMC hℓ0
            _ = Carc * ℓ := mul_comm _ _
            _ ≤ Carc * (ℓ + Q ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hC0
  · push Not at hξ
    have hξ0 : ξ = fun _ => false := funext fun l => by simpa using hξ l
    subst hξ0
    have hj : j.val ≠ 0 := fun h0 => hi (by rw [Prod.mk.injEq]; exact ⟨Fin.ext h0, rfl⟩)
    have hset : {ω : (Fin r → ℝ) × (Fin J → ℝ) |
        Int.fract (costkPhi ω (j, fun _ => false) - b) < ℓ} =
        {c : Fin r → ℝ | Int.fract (c j - b) < ℓ} ×ˢ Set.univ := by
      ext ω
      simp [costkPhi, costkRc, costkVsum]
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
    exact (hμarc j hj b ℓ hℓ0 hℓ1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCC (by linarith)))

open Classical in
/-- Paper: c:ostrowski-cube (marked Ostrowski cube). -/
theorem costk_cube : COstCubeStmt := by
  intro a A hb hd J r hr hJ
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  obtain ⟨κ, hκ, hrest⟩ := costk_one hb hd (r * 2 ^ J')
  refine ⟨κ, hκ, fun M C₁ => ?_⟩
  obtain ⟨C, hC⟩ := hrest M (max (max C₁ M) 0)
  refine ⟨max C 0, fun Q hQ θ μ hlaw => ?_⟩
  obtain ⟨hfin, hμM, hμ0, hμarc⟩ := hlaw
  have hcard : Fintype.card (Fin r × (Fin J' → Bool)) ≤ r * 2 ^ J' + 1 := by
    simp [Fintype.card_prod]
  obtain ⟨G, bnd, hGm, hbnd0, hGb, hexc⟩ :=
    hC Q hQ hcard ((⟨0, hr⟩, fun _ => false) : Fin r × (Fin J' → Bool)) (costkRθ θ)
  have hθ0 : costkRθ θ ((⟨0, hr⟩, fun _ => false) : Fin r × (Fin J' → Bool)) = θ ⟨0, hr⟩ := by
    simp [costkRθ, costkSgn, ccubeWeight]
  rw [hθ0] at hexc
  have hQ0 : 0 ≤ Q := by linarith
  -- the offset law of the reduced cube
  have hνM : (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ ≤ ENNReal.ofReal M := by
    have h1 : (Measure.pi fun _ : Fin J' => costkLam) Set.univ = 1 := measure_univ
    rw [← Set.univ_prod_univ, Measure.prod_prod, h1, mul_one]
    exact hμM
  have hΦ0 : ∀ᵐ ω ∂(μ.prod (Measure.pi fun _ : Fin J' => costkLam)),
      costkPhi ω ((⟨0, hr⟩, fun _ => false) : Fin r × (Fin J' → Bool)) = 0 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := Measure.pi fun _ : Fin J' => costkLam)).ae hμ0
    filter_upwards [this] with ω hω
    simp [costkPhi, costkRc, costkVsum, hω ⟨0, hr⟩ rfl]
  have key := hexc (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) hνM costkPhi hΦ0
    (fun i hi => costk_phi_arc hr hQ0 ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) hμM hμarc i hi)
  -- the cube integral
  have hA0 : ∀ c, 0 ≤ costcCubeA a (costcFirst a Q) θ c (J' + 1) := fun c =>
    integral_nonneg fun _ => norm_nonneg _
  have hRHS : 0 ≤ max C 0 * Q ^ (-(κ * distZ ((dAlpha a A : ℝ) * θ ⟨0, hr⟩) ^ 2)) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQ0 _)
  by_cases hint : Integrable (fun c => costcCubeA a (costcFirst a Q) θ c (J' + 1)) μ
  swap
  · rw [integral_undef hint]; exact hRHS
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hA0) hint.aestronglyMeasurable]
  have hSm : MeasurableSet (costkPhi ⁻¹' Gᶜ : Set ((Fin r → ℝ) × (Fin J' → ℝ))) :=
    costk_phi_measurable hGm.compl
  have hpt : ∀ (c : Fin r → ℝ) (w : Fin J' → ℝ),
      ENNReal.ofReal (costkA1 a (costcFirst a Q) (costkRθ θ) (costkRc c w)) ≤
        ENNReal.ofReal bnd + (costkPhi ⁻¹' Gᶜ).indicator 1 (c, w) := by
    intro c w
    by_cases hG : costkRc c w ∈ G
    · exact (ENNReal.ofReal_le_ofReal (hGb _ hG)).trans le_self_add
    · have hmem : (c, w) ∈ (costkPhi ⁻¹' Gᶜ : Set ((Fin r → ℝ) × (Fin J' → ℝ))) := hG
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      refine (ENNReal.ofReal_le_ofReal (costk_A1_le_one _ _ _)).trans ?_
      rw [ENNReal.ofReal_one]
      exact le_add_self
  have hlin : ∫⁻ c, ENNReal.ofReal (costcCubeA a (costcFirst a Q) θ c (J' + 1)) ∂μ ≤
      ENNReal.ofReal bnd * (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ +
        (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) (costkPhi ⁻¹' Gᶜ) := by
    have hm : Measurable fun ω : (Fin r → ℝ) × (Fin J' → ℝ) =>
        ENNReal.ofReal bnd + (costkPhi ⁻¹' Gᶜ).indicator 1 ω :=
      Measurable.add (f := fun _ => ENNReal.ofReal bnd) measurable_const
        (measurable_one.indicator hSm)
    calc ∫⁻ c, ENNReal.ofReal (costcCubeA a (costcFirst a Q) θ c (J' + 1)) ∂μ
        = ∫⁻ c, ∫⁻ w, ENNReal.ofReal (costkA1 a (costcFirst a Q) (costkRθ θ) (costkRc c w))
            ∂(Measure.pi fun _ : Fin J' => costkLam) ∂μ :=
          lintegral_congr fun c => costk_cubeA_eq hb _ θ c
      _ ≤ ∫⁻ c, ∫⁻ w, (ENNReal.ofReal bnd + (costkPhi ⁻¹' Gᶜ).indicator 1 (c, w))
            ∂(Measure.pi fun _ : Fin J' => costkLam) ∂μ :=
          lintegral_mono fun c => lintegral_mono fun w => hpt c w
      _ = ∫⁻ ω, (ENNReal.ofReal bnd + (costkPhi ⁻¹' Gᶜ).indicator 1 ω)
            ∂(μ.prod (Measure.pi fun _ : Fin J' => costkLam)) :=
          (lintegral_prod _ hm.aemeasurable).symm
      _ = ENNReal.ofReal bnd * (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ +
            (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) (costkPhi ⁻¹' Gᶜ) := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_one hSm]
  have hf1 : (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  have hf2 : (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) (costkPhi ⁻¹' Gᶜ) ≠ ⊤ :=
    measure_ne_top _ _
  have hf3 : ENNReal.ofReal bnd * (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf1
  calc (∫⁻ c, ENNReal.ofReal (costcCubeA a (costcFirst a Q) θ c (J' + 1)) ∂μ).toReal
      ≤ (ENNReal.ofReal bnd * (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ +
          (μ.prod (Measure.pi fun _ : Fin J' => costkLam)) (costkPhi ⁻¹' Gᶜ)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf3, hf2⟩) hlin
    _ = bnd * ((μ.prod (Measure.pi fun _ : Fin J' => costkLam)) Set.univ).toReal +
          ((μ.prod (Measure.pi fun _ : Fin J' => costkLam)) (costkPhi ⁻¹' Gᶜ)).toReal := by
        rw [ENNReal.toReal_add hf3 hf2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hbnd0]
    _ ≤ C * Q ^ (-(κ * distZ ((dAlpha a A : ℝ) * θ ⟨0, hr⟩) ^ 2)) := key
    _ ≤ max C 0 * Q ^ (-(κ * distZ ((dAlpha a A : ℝ) * θ ⟨0, hr⟩) ^ 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0 _)

end GelfondSarnak.PisotNumeration.COst
