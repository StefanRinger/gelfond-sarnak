import GelfondSarnak.PisotNumeration.CCubeKBound
import GelfondSarnak.PisotNumeration.CTorWindow

/-!
# Regular bases have nearly full measure (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube` ("Try markers …", as in
`c:window-reading`; "Discard the null sets of ambiguous codings").

`ccubeK_vertex_marker`: for Haar-random `z`, some depth `m₀ + e_j` of `L ≥ λW` separated
trials carries a marker with a generic forced remainder, except on a measurable set of measure
`O(Q^{−c})` (separated trials for Haar measure, `ctorTor_trials_positive_gen`; genericity fails
only on the finitely many endpoint strips of width `0`, `ctorTor_badR_volume`).

`ccubeK_reg_set`: hence the non-regular bases of the cube lie in a measurable set of measure
`≤ 2^J r · O(Q^{−c})`, for all offsets and directions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {r J N : ℕ}

/-- Paper: c:cube (markers at a vertex). -/
theorem ccubeK_vertex_marker (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hUpos : 0 < volume (ctorProj '' ctorBox a (ε / 2) : Set (CTorV β))) :
    ∃ G : ℕ, ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
        (∀ j, (e j : ℝ) ≤ 1 / 2 * W) → lam * W ≤ L → ∀ (m₀ : ℕ) (n : Fin L → ℕ),
          ∃ Ev : Set (CTorV β), MeasurableSet Ev ∧
            volume Ev ≤ ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
            ∀ z ∉ Ev, ∃ j : Fin L, ∃ yy ∈ ctorBox a (ε / 2),
              (ctorA β)^[m₀ + e j] z = ctorProj yy ∧
              ∀ i, i ≤ n j → (betaMap β)^[i] (ccubeKRem β J₀ c₀ yy) ≠ 0 := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set U : Set (CTorV β) := ctorProj '' ctorBox a (ε / 2) with hU
  have hUo : IsOpen U := ctorTor_box_isOpen a (ε / 2)
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  obtain ⟨δ₁, hδ₁, G, hG⟩ := ctorTor_trials_positive_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) U hUo hUpos (η := 1) (κ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨G, fun lam hlam => ?_⟩
  obtain ⟨c, C, hc, W₀, hW₀⟩ := hG lam hlam
  refine ⟨c, C, hc, max W₀ 1, fun W hW' L e hgap heκ hlamL m₀ n => ?_⟩
  have hW : W₀ ≤ W := le_trans (le_max_left _ _) hW'
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast le_trans (le_max_right _ _) hW'
  have hQ0 : (0 : ℝ) < (β : ℝ) ^ W := pow_pos hβ0 W
  have hNM := hW₀ W hW volume inferInstance (ctorTor_fourierSmall_volume _ _ hQ0.le) L e hgap
    heκ hlamL (fun _ => 0)
  have hmpm : ∀ k : ℕ, MeasurePreserving ((ctorA β)^[k]) volume volume := fun k => by
    unfold ctorA
    exact ctorTor_endo_iterate_measurePreserving _ (ctorTor_calgA_det_ne_zero hP) _
  have hAc : ∀ k : ℕ, Measurable ((ctorA β)^[k]) := fun k => (hmpm k).measurable
  -- the no-marker set
  set NM : Set (CTorV β) := (ctorA β)^[m₀] ⁻¹' ⋂ j, ((ctorEndo (calgA β))^[e j]) ⁻¹' Uᶜ with hNMd
  -- the strips
  set b : Fin (dimP β) → ℝ := fun i => a i - 1 / 2 with hb
  set S : Fin L → Set (Fin (dimP β) → ℝ) := fun j =>
    {y | (∀ i, |y i - a i| < ε / 2) ∧ phys β y ∈
      {t | -β ^ J₀ * t + -phys β (fun k => (c₀ k : ℝ)) ∈ ctorBadR β (n j) 0}} with hS
  set Bad : Fin L → Set (CTorV β) := fun j => (ctorA β)^[m₀ + e j] ⁻¹' (ctorLift b ⁻¹' S j)
    with hBad
  have hSm : ∀ j, MeasurableSet (S j) := by
    intro j
    have hbadm : MeasurableSet (ctorBadR β (n j) 0) := by
      unfold ctorBadR
      exact Finset.measurableSet_biUnion _ fun u _ =>
        measurableSet_Icc.union measurableSet_Icc
    have hcont : Continuous fun y : Fin (dimP β) → ℝ =>
        -β ^ J₀ * phys β y + -phys β (fun k => (c₀ k : ℝ)) :=
      (continuous_const.mul ccube_phys_continuous).add continuous_const
    have : S j = (⋂ i, {y : Fin (dimP β) → ℝ | |y i - a i| < ε / 2}) ∩
        ((fun y => -β ^ J₀ * phys β y + -phys β (fun k => (c₀ k : ℝ))) ⁻¹'
          ctorBadR β (n j) 0) := by
      ext y; simp [hS]
    rw [this]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) (hcont.measurable hbadm)
    exact (isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const).measurableSet
  refine ⟨NM ∪ ⋃ j, Bad j, ?_, ?_, ?_⟩
  · refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun j => ?_)
    · refine (hAc m₀) (MeasurableSet.iInter fun j => ?_)
      exact (hAc (e j)) hUo.measurableSet.compl
    · exact (hAc _) ((ctorTor_lift_measurable b) (hSm j))
  · have hbadj : ∀ j, volume (Bad j) = 0 := by
      intro j
      refine le_antisymm ?_ (zero_le)
      calc volume (Bad j) ≤ volume (ctorLift b ⁻¹' S j) := ctorTor_mp_preimage_le (hmpm _) _
        _ ≤ volume (S j) := ctorTor_volume_lift_preimage b _
        _ ≤ volume {t : ℝ | -β ^ J₀ * t + -phys β (fun k => (c₀ k : ℝ)) ∈
              ctorBadR β (n j) 0} := ctorTor_volume_phys_le a (by linarith) _
        _ ≤ volume (ctorBadR β (n j) 0) := by
            refine ctorTor_volume_affine_le ?_ _ _
            rw [abs_neg, abs_of_pos (pow_pos hβ0 _)]
            exact one_le_pow₀ hβ.le
        _ ≤ ENNReal.ofReal (4 * 0 / cmin) := ctorTor_badR_volume hβ hcmin0 hcmin _ le_rfl
        _ = 0 := by simp
    have hNMv : volume NM ≤ ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) := by
      have h1 : volume NM = volume (⋂ j, ((ctorEndo (calgA β))^[e j]) ⁻¹' Uᶜ) :=
        (hmpm m₀).measure_preimage (MeasurableSet.iInter fun j =>
          (hAc (e j)) hUo.measurableSet.compl).nullMeasurableSet
      rw [h1]
      refine le_trans (measure_mono ?_) (le_trans
        (ofReal_measureReal (measure_ne_top _ _)).ge (ENNReal.ofReal_le_ofReal hNM))
      intro x hx
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff] at hx
      show (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U x : ℝ) < δ₁ * L
      have : ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U x = 0 := by
        unfold ctorHits
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; rw [add_zero]; exact hx j
      rw [this, Nat.cast_zero]
      have hL : (0 : ℝ) < L := lt_of_lt_of_le (mul_pos hlam (by linarith)) hlamL
      exact mul_pos hδ₁ hL
    calc volume (NM ∪ ⋃ j, Bad j) ≤ volume NM + volume (⋃ j, Bad j) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) + 0 := by
          gcongr
          exact (measure_iUnion_null hbadj).le
      _ = _ := add_zero _
  · intro z hz
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hz
    obtain ⟨hz1, hz2⟩ := hz
    simp only [hNMd, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, not_forall,
      not_not] at hz1
    obtain ⟨j, hj⟩ := hz1
    have hj' : (ctorA β)^[m₀ + e j] z ∈ U := by
      rw [Nat.add_comm, Function.iterate_add_apply]; exact hj
    obtain ⟨yy, hyy, hyyz⟩ := hj'
    refine ⟨j, yy, hyy, hyyz.symm, ?_⟩
    have hyb : yy ∈ ctorBox a ε := fun i => by have := hyy i; linarith
    obtain ⟨hr0, hr1⟩ := ccubeK_rem_lt_one hmark hyb
    have hlift : ctorLift b ((ctorA β)^[m₀ + e j] z) = yy := by
      rw [← hyyz]
      refine ctorTor_lift_proj b fun i => ?_
      have := abs_lt.1 (hyy i)
      simp only [hb, Set.mem_Ioc]; constructor <;> linarith
    have hnot : ccubeKRem β J₀ c₀ yy ∉ ctorBadR β (n j) 0 := by
      intro hbad
      apply hz2 j
      show ctorLift b ((ctorA β)^[m₀ + e j] z) ∈ S j
      rw [hlift]
      refine ⟨hyy, ?_⟩
      show -β ^ J₀ * phys β yy + -phys β (fun k => (c₀ k : ℝ)) ∈ ctorBadR β (n j) 0
      rw [← ctorTor_forced_rem]; exact hbad
    obtain ⟨-, -, -, hT⟩ := ctorTor_stable hβ (n j) hr0.le hr1 hnot (r' := ccubeKRem β J₀ c₀ yy)
      (by simp)
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact hr0.ne'
    · exact hT i h hi

/-- Paper: c:cube (all vertices are read below a marker).  Given, for each vertex, a set
`Ev` of bases avoiding which the vertex has a generic marker at one of the depths `m₀ + e j`,
and given that all these depths lie below the bands with margin, the non-regular bases of the cube
lie in a measurable set of measure at most `2^J · r · sup vol(Ev)`. -/
theorem ccubeK_reg_set {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP β) → ℤ} {W : ℕ}
    (D : CCubeKData J N) (c : Fin r → CTorV β) (y : Fin J → CTorV β) {L : ℕ} (e : Fin L → ℕ)
    (m₀ : ℕ) (Ev : Set (CTorV β)) (B : ENNReal) (hEv : MeasurableSet Ev) (hB : volume Ev ≤ B)
    (hread : ∀ z ∉ Ev, ∃ j : Fin L, ∃ yy ∈ ctorBox a (ε / 2),
      (ctorA β)^[m₀ + e j] z = ctorProj yy ∧
      ∀ i, i ≤ 2 * W - (m₀ + e j + J₀) → (betaMap β)^[i] (ccubeKRem β J₀ c₀ yy) ≠ 0)
    (hdepth : ∀ j, m₀ + e j + J₀ ≤ 2 * W ∧ (∀ v, m₀ + e j + J₀ ≤ D.lo v) ∧
      ∀ k, β ^ (m₀ + e j) * (∑ v, D.s v) * |eta β k| < ε / 2) :
    ∃ E : Set (CTorV β), MeasurableSet E ∧
      volume E ≤ (2 ^ J * r : ℕ) * B ∧ ∀ x ∉ E, CCubeKReg β J₀ a ε c₀ W D c y x := by
  classical
  set tv : (Fin J → Bool) → Fin r → CTorV β := fun ω j => ccubeKVtx c y 0 ω j with htv
  have hvtx : ∀ x ω j, ccubeKVtx c y x ω j = x + tv ω j := by
    intro x ω j
    have := ccubeK_vtx_add c y 0 x ω j
    rw [zero_add] at this; rw [this, htv]; abel
  refine ⟨⋃ ω, ⋃ j, (· + tv ω j) ⁻¹' Ev, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun ω => MeasurableSet.iUnion fun j =>
      (measurable_add_const _) hEv
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ω _ => measure_iUnion_fintype_le _ _).trans ?_
    have h1 : ∀ ω (j : Fin r), volume ((· + tv ω j) ⁻¹' Ev) ≤ B := fun ω j => by
      rw [measure_preimage_add_right]; exact hB
    refine (Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun j _ => h1 ω j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
  · intro x hx ω j
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hx
    obtain ⟨i, yy, hyy, hA, hgen⟩ := hread _ (hx ω j)
    obtain ⟨h1, h2, h3⟩ := hdepth i
    refine ⟨m₀ + e i, yy, h1, h2, hyy, by rw [hvtx]; exact hA, hgen _ le_rfl, h3⟩

end GelfondSarnak.PisotNumeration
