import GelfondSarnak.PisotNumeration.CCubeLExt

/-!
# Joint separated trials for the base point and the directions (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Conditional on the offsets, the base
point and the directions are tried jointly on `V^{J+1}`: the law of `(A^{T−R_*}x, A^{T−R_*}y_i)` is
Haar times the direction laws at `R_*`, whose nonzero Fourier coefficients are small"
(c:separated-trials on `V^m`, `ctorTor_trials_positive_gen` with the block matrix `ctorAm`).

* `ccubeLPk`: `(y, x) ↦ (x, y_1, …, y_J) ∈ V^{J+1}`.
* `ccubeL_endo_pk`: the block-diagonal endomorphism acts blockwise by `A`.
* `ccubeL_joint_fourier`: the joint law is Fourier small.
* `ccubeL_joint_trials`: separated joint trials hit `box(ξ) × box(υ)^J` a positive proportion
  of times, except with probability `O(Q^{−c})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {J : ℕ}

/-- `(y, x) ↦ (x, y_1, …, y_J)`. -/
def ccubeLPk (p : (Fin J → CTorV β) × CTorV β) : CTorVm β (J + 1) :=
  fun q => (Fin.cons p.2 p.1 : Fin (J + 1) → CTorV β) q.1 q.2

theorem ccubeL_pk_continuous : Continuous (ccubeLPk (β := β) (J := J)) := by
  refine continuous_pi fun q => ?_
  obtain ⟨a, k⟩ := q
  induction a using Fin.cases with
  | zero =>
    simp only [ccubeLPk, Fin.cons_zero]
    exact (continuous_apply k).comp continuous_snd
  | succ i =>
    simp only [ccubeLPk, Fin.cons_succ]
    exact (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)

theorem ccubeL_endo_one (z : CTorVm β (J + 1)) (a : Fin (J + 1)) (i : Fin (dimP β)) :
    ctorEndo (ctorAm β (J + 1)) z (a, i) = ctorA β (fun k => z (a, k)) i := by
  classical
  simp only [ctorEndo, ctorAm, ctorA, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right_iff.2 fun h => absurd h.symm hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem ccubeL_endo_iter (e : ℕ) (z : CTorVm β (J + 1)) (a : Fin (J + 1)) (i : Fin (dimP β)) :
    (ctorEndo (ctorAm β (J + 1)))^[e] z (a, i) = (ctorA β)^[e] (fun k => z (a, k)) i := by
  induction e generalizing z i with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ccubeL_endo_one]
    congr 1
    funext k
    exact ih z k

theorem ccubeL_endo_pk (e : ℕ) (p : (Fin J → CTorV β) × CTorV β) :
    (ctorEndo (ctorAm β (J + 1)))^[e] (ccubeLPk p) =
      ccubeLPk (fun i => (ctorA β)^[e] (p.1 i), (ctorA β)^[e] p.2) := by
  funext q
  obtain ⟨a, k⟩ := q
  rw [ccubeL_endo_iter]
  induction a using Fin.cases with
  | zero => simp [ccubeLPk]
  | succ i => simp [ccubeLPk]

variable (β) in
/-- The centre of the joint box: `ξ` for the base point, `υ` for every direction. -/
def ccubeLBx (ξ υ : Fin (dimP β) → ℝ) : Fin (J + 1) × Fin (dimP β) → ℝ :=
  fun q => (Fin.cons ξ (fun _ => υ) : Fin (J + 1) → Fin (dimP β) → ℝ) q.1 q.2

theorem ccubeL_pk_box {ξ υ : Fin (dimP β) → ℝ} {r : ℝ} {p : (Fin J → CTorV β) × CTorV β}
    (h : ccubeLPk p ∈ ctorProj '' ctorBox (ccubeLBx β (J := J) ξ υ) r) :
    p.2 ∈ ctorProj '' ctorBox ξ r ∧ ∀ i, p.1 i ∈ ctorProj '' ctorBox υ r := by
  obtain ⟨Y, hY, hYe⟩ := h
  refine ⟨⟨fun k => Y (0, k), fun k => ?_, ?_⟩, fun i => ⟨fun k => Y (i.succ, k), fun k => ?_, ?_⟩⟩
  · have := hY (0, k); simpa [ccubeLBx] using this
  · funext k
    have := congrFun hYe (0, k)
    simpa [ccubeLPk, ctorProj] using this
  · have := hY (i.succ, k); simpa [ccubeLBx] using this
  · funext k
    have := congrFun hYe (i.succ, k)
    simpa [ccubeLPk, ctorProj] using this

theorem ccubeL_fourier_pk (k : Fin (J + 1) × Fin (dimP β) → ℤ)
    (p : (Fin J → CTorV β) × CTorV β) :
    mFourier k (ccubeLPk p) =
      (∏ i : Fin J, mFourier (fun j => k (i.succ, j)) (p.1 i)) *
        mFourier (fun j => k (0, j)) p.2 := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_prod_type, Fin.prod_univ_succ,
    ccubeLPk, Fin.cons_zero, Fin.cons_succ]
  ring

theorem ccubeL_norm_integral_le_one (ν : Measure (CTorV β)) [IsProbabilityMeasure ν]
    (k : Fin (dimP β) → ℤ) : ‖∫ x, mFourier k x ∂ν‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [ctorTor_norm_mFourier]

/-- The joint law of `(A^m x, A^m y_i)` is Fourier small. -/
theorem ccubeL_joint_fourier (hP : IsPisot β) (ν' : Fin J → Measure (CTorV β))
    [∀ i, IsProbabilityMeasure (ν' i)] (m : ℕ) {Q η : ℝ} (hQ : 0 ≤ Q)
    (hν : ∀ i, CTorFourierSmall ((ν' i).map ((ctorA β)^[m])) Q η) :
    CTorFourierSmall (((Measure.pi ν').prod volume).map
      (fun p : (Fin J → CTorV β) × CTorV β =>
        ccubeLPk (fun i => (ctorA β)^[m] (p.1 i), (ctorA β)^[m] p.2))) Q η := by
  classical
  intro k hk hkQ
  have hAm := (ccubeL_mp hP m)
  have hAc : Continuous ((ctorA β)^[m]) := by
    unfold ctorA; exact (ctorEndo_continuous _).iterate m
  have hF : Measurable (fun p : (Fin J → CTorV β) × CTorV β =>
      ccubeLPk (fun i => (ctorA β)^[m] (p.1 i), (ctorA β)^[m] p.2)) := by
    refine measurable_pi_iff.2 fun q => ?_
    obtain ⟨a, k⟩ := q
    induction a using Fin.cases with
    | zero =>
      simp only [ccubeLPk, Fin.cons_zero]
      exact (measurable_pi_apply k).comp (hAc.measurable.comp measurable_snd)
    | succ i =>
      simp only [ccubeLPk, Fin.cons_succ]
      exact (measurable_pi_apply k).comp (hAc.measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))
  rw [integral_map hF.aemeasurable (mFourier k).continuous.aestronglyMeasurable]
  simp only [ccubeL_fourier_pk]
  rw [integral_prod_mul (fun y : Fin J → CTorV β =>
      ∏ i : Fin J, mFourier (fun j => k (i.succ, j)) ((ctorA β)^[m] (y i)))
    (fun x => mFourier (fun j => k (0, j)) ((ctorA β)^[m] x))]
  have h0' : ∫ y, mFourier (fun j => k (0, j)) ((ctorA β)^[m] y) =
      ∫ y, mFourier (fun j => k (0, j)) y := by
    rw [← integral_map hAc.measurable.aemeasurable (mFourier _).continuous.aestronglyMeasurable,
      hAm.map_eq]
  rw [h0']
  have hpi := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := ν')
    (fun (i : Fin J) (y : CTorV β) => mFourier (fun j => k (i.succ, j)) ((ctorA β)^[m] y))
  rw [hpi]
  have hmap : ∀ i : Fin J, ∫ y, mFourier (fun j => k (i.succ, j)) ((ctorA β)^[m] y) ∂(ν' i) =
      ∫ z, mFourier (fun j => k (i.succ, j)) z ∂((ν' i).map ((ctorA β)^[m])) := fun i =>
    (integral_map hAc.measurable.aemeasurable (mFourier _).continuous.aestronglyMeasurable).symm
  rw [Finset.prod_congr rfl fun i _ => hmap i, ctorTor_integral_mFourier]
  by_cases h0 : (fun j => k (0, j)) = 0
  · rw [ite_eq_left_iff.2 (fun h => absurd h0 h), mul_one, norm_prod]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin J, (fun j => k (i₀.succ, j)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hk
      funext q
      obtain ⟨a, j⟩ := q
      induction a using Fin.cases with
      | zero => exact congrFun h0 j
      | succ i => exact congrFun (hall i) j
    have hle : ∀ i, ‖∫ z, mFourier (fun j => k (i.succ, j)) z ∂((ν' i).map ((ctorA β)^[m]))‖ ≤ 1 :=
      fun i => ccubeL_norm_integral_le_one _ _
    have hnorm : ‖(fun j => k (i₀.succ, j))‖ ≤ ‖k‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg k)).2 fun j => norm_le_pi_norm k _
    have hmain := hν i₀ _ hi₀ ((by exact_mod_cast hnorm : (‖(fun j => k (i₀.succ, j))‖ : ℝ) ≤ ‖k‖).trans hkQ)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀,
        ‖∫ z, mFourier (fun j => k (i.succ, j)) z ∂((ν' i).map ((ctorA β)^[m]))‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hle i
    calc _ ≤ ‖∫ z, mFourier (fun j => k (i₀.succ, j)) z ∂((ν' i₀).map ((ctorA β)^[m]))‖ * 1 :=
          mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ ≤ Q ^ (-5 : ℝ) := by rw [mul_one]; exact hmain
  · rw [ite_eq_right_iff.2 (fun h => absurd h h0), mul_zero, norm_zero]
    exact Real.rpow_nonneg hQ _

open Classical in
/-- Paper: c:cube (joint separated trials for the base point and the directions). -/
theorem ccubeL_joint_trials (hP : IsPisot β) (ξ υ : Fin (dimP β) → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {η κ : ℝ} (hκ : 0 < κ) (hκη : κ < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℕ, ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ,
      W₀ ≤ W → ∀ (m : ℕ) (ν' : Fin J → Measure (CTorV β)) [∀ i, IsProbabilityMeasure (ν' i)],
        (∀ i, CTorFourierSmall ((ν' i).map ((ctorA β)^[m])) ((β : ℝ) ^ W) η) →
        ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
          (∀ j, (e j : ℝ) ≤ κ * W) → lam * W ≤ L →
          ((Measure.pi ν').prod volume)
            {p : (Fin J → CTorV β) × CTorV β | ((Finset.univ.filter fun j : Fin L =>
              (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
              ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) < δ * L} ≤
            ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set U : Set (CTorVm β (J + 1)) := ctorProj '' ctorBox (ccubeLBx β (J := J) ξ υ) r₀ with hU
  obtain ⟨δ, hδ, G, hG⟩ := ctorTor_trials_positive_gen hβ (ctorAm β (J + 1))
    (ctorTor_domHyp_Vm hP (J + 1)) (ctorTor_growthHyp_Vm hP (J + 1)) U
    (ctorTor_box_isOpen _ r₀) (ctorTor_box_measure_pos _ hr₀) hκ hκη
  refine ⟨δ, hδ, G, fun lam hlam => ?_⟩
  obtain ⟨c, C, hc, W₀, hW₀⟩ := hG lam hlam
  refine ⟨c, C, hc, W₀, fun W hW m ν' _ hν L e hgap heκ hL => ?_⟩
  have hAc : Continuous ((ctorA β)^[m]) := by
    unfold ctorA; exact (ctorEndo_continuous _).iterate m
  set F : (Fin J → CTorV β) × CTorV β → CTorVm β (J + 1) := fun p =>
    ccubeLPk (fun i => (ctorA β)^[m] (p.1 i), (ctorA β)^[m] p.2) with hFd
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun q => ?_
    obtain ⟨a, k⟩ := q
    induction a using Fin.cases with
    | zero =>
      simp only [hFd, ccubeLPk, Fin.cons_zero]
      exact (measurable_pi_apply k).comp (hAc.measurable.comp measurable_snd)
    | succ i =>
      simp only [hFd, ccubeLPk, Fin.cons_succ]
      exact (measurable_pi_apply k).comp (hAc.measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))
  set law := ((Measure.pi ν').prod volume).map F with hlaw
  have hfs : CTorFourierSmall law ((β : ℝ) ^ W) η :=
    ccubeL_joint_fourier hP ν' m (pow_pos hβ0 W).le hν
  have hbound := hW₀ W hW law inferInstance hfs L e hgap heκ hL (fun _ => 0)
  set S : Set (CTorVm β (J + 1)) :=
    {z | (ctorHits (ctorEndo (ctorAm β (J + 1))) e (fun _ => 0) U z : ℝ) < δ * L} with hS
  have hsub : {p : (Fin J → CTorV β) × CTorV β | ((Finset.univ.filter fun j : Fin L =>
      (ctorA β)^[m + e j] p.2 ∈ ctorProj '' ctorBox ξ r₀ ∧
      ∀ i, (ctorA β)^[m + e j] (p.1 i) ∈ ctorProj '' ctorBox υ r₀).card : ℝ) < δ * L} ⊆
      F ⁻¹' S := by
    intro p hp
    simp only [Set.mem_preimage, hS, Set.mem_ofPred_eq] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    unfold ctorHits
    norm_cast
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hj2 := hj.2
    rw [add_zero, hFd, ccubeL_endo_pk] at hj2
    have := ccubeL_pk_box hj2
    simp only [← Function.iterate_add_apply] at this
    rw [Nat.add_comm (e j) m] at this
    exact ⟨this.1, this.2⟩
  calc _ ≤ ((Measure.pi ν').prod volume) (F ⁻¹' S) := measure_mono hsub
    _ ≤ law S := Measure.le_map_apply hF.aemeasurable S
    _ = ENNReal.ofReal (law.real S) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

end GelfondSarnak.PisotNumeration
