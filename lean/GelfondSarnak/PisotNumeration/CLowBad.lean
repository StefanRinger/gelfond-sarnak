import GelfondSarnak.PisotNumeration.CLowRead

/-!
# The measure of the points without a good marker trial

Paper, c:pisot-lower-elimination (proof): "Lemma c:separated-trials and the individual Fourier
estimates give a missing-marker probability `O(Q^{-c_2})`. … Strips of width `Q^{-1.13}`
contain every possible change and have total measure `O(Q^{-.03})`."

`clow_bad_volume`: with the trials `e_j = jG`, `j < ⌊u/(2G)⌋`, the Haar measure of the points
without a good trial (`clowGood`, box `ε/2`, strips of width `τ`) is at most
`C (β^u)^{-c} + C_s u τ`, uniformly in the depth `D`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The trials `e_j = jG`, `j < ⌊u/(2G)⌋`. -/
def clowTrials (G u : ℕ) : Fin (u / (2 * G)) → ℕ := fun j => (j : ℕ) * G

theorem clow_trials_le (G u : ℕ) (j : Fin (u / (2 * G))) : 2 * clowTrials G u j ≤ u := by
  have h1 : (j : ℕ) < u / (2 * G) := j.2
  simp only [clowTrials]
  calc 2 * ((j : ℕ) * G) = (j : ℕ) * (2 * G) := by ring
    _ ≤ (u / (2 * G)) * (2 * G) := Nat.mul_le_mul_right _ h1.le
    _ ≤ u := Nat.div_mul_le_self _ _

/-- Paper, c:pisot-lower-elimination (proof): the points without a good trial. -/
theorem clow_bad_volume (hP : IsPisot β) (mk : CLowMarker β) :
    ∃ G : ℕ, 1 ≤ G ∧ ∃ c C Cs : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ Cs ∧ ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∀ (D : ℕ) (τ : ℝ), 0 ≤ τ →
        volume {q : CTorV β | ¬ clowGood mk D (clowTrials G u) (mk.ε / 2) τ q} ≤
          ENNReal.ofReal (C * ((β : ℝ) ^ u) ^ (-c) + Cs * u * τ) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  set U : Set (CTorV β) := ctorProj '' ctorBox mk.a (mk.ε / 2) with hU
  obtain ⟨δ₁, hδ₁, G, hG⟩ := ctorTor_trials_positive_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) U mk.isOpen_U mk.volume_U (η := 1) (κ := 1 / 2) (by norm_num)
    (by norm_num)
  set G' := G + 1 with hG'
  have hG'0 : (0 : ℝ) < G' := by positivity
  obtain ⟨c₁, C₁, hc₁, W₁, hW₁⟩ := hG (1 / (4 * G')) (by positivity)
  refine ⟨G', by omega, c₁, max C₁ 0, 4 / cmin, hc₁, le_max_right _ _, by positivity,
    max W₁ (4 * G'), fun u hu D τ hτ0 => ?_⟩
  have hu₁ : W₁ ≤ u := le_trans (le_max_left _ _) hu
  have hu₂ : 4 * G' ≤ u := le_trans (le_max_right _ _) hu
  set Q : ℝ := β ^ u with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  set L : ℕ := u / (2 * G') with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.le_div_iff_mul_le (by omega)]; omega
  set e : Fin L → ℕ := clowTrials G' u with he
  have hgap : ∀ i j : Fin L, i < j → e i + G ≤ e j := by
    intro i j hij
    have : (i : ℕ) + 1 ≤ j := hij
    have := Nat.mul_le_mul_right G' this
    simp only [he, clowTrials]
    rw [add_mul, one_mul] at this
    omega
  have heκ : ∀ j : Fin L, (e j : ℝ) ≤ 1 / 2 * u := by
    intro j
    have : ((2 * e j : ℕ) : ℝ) ≤ u := by exact_mod_cast clow_trials_le G' u j
    push_cast at this
    linarith
  have hlam : 1 / (4 * (G' : ℝ)) * u ≤ L := by
    have hdm := Nat.div_add_mod u (2 * G')
    have hmod := Nat.mod_lt u (show 2 * G' > 0 by omega)
    have h2 : u ≤ 4 * G' * L := by rw [hL]; nlinarith
    have h3 : (u : ℝ) ≤ 4 * G' * L := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hNM := hW₁ u hu₁ volume inferInstance (ctorTor_fourierSmall_volume _ _ hQ0.le) L e hgap
    heκ hlam (fun _ => 0)
  set b : Fin (dimP β) → ℝ := fun i => mk.a i - 1 / 2 with hb
  set S : Fin L → Set (Fin (dimP β) → ℝ) := fun j =>
    {y | (∀ i, |y i - mk.a i| < mk.ε / 2) ∧ phys β y ∈
      {t | -β ^ mk.J₀ * t + -phys β (fun k => (mk.c₀ k : ℝ)) ∈ ctorBadR β (D - e j - mk.J₀) τ}}
    with hS
  set Bad : Fin L → Set (CTorV β) := fun j => (ctorA β)^[e j] ⁻¹' (ctorLift b ⁻¹' S j)
    with hBad
  set NM : Set (CTorV β) :=
    {x | (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U x : ℝ) < δ₁ * L} with hNMdef
  have hsub : {q : CTorV β | ¬ clowGood mk D e (mk.ε / 2) τ q} ⊆ NM ∪ ⋃ j, Bad j := by
    intro q hq
    by_contra hq'
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hq'
    obtain ⟨hq1, hq2⟩ := hq'
    apply hq
    have hhits : (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U q) ≠ 0 := by
      intro h0
      apply hq1
      show (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U q : ℝ) < δ₁ * L
      rw [h0, Nat.cast_zero]
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      positivity
    unfold ctorHits at hhits
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hhits)
    rw [Finset.mem_filter, add_zero] at hj
    obtain ⟨y, hy, hyq⟩ := hj.2
    have hqy : (ctorA β)^[e j] q = ctorProj y := by
      rw [hyq]; rfl
    refine ⟨j, y, hy, hqy, fun hmem => hq2 j ?_⟩
    show ctorLift b ((ctorA β)^[e j] q) ∈ S j
    have hyI : ∀ i, y i ∈ Set.Ioc (b i) (b i + 1) := by
      intro i
      have := abs_lt.1 (hy i)
      have h14 := mk.ε_le
      simp only [hb, Set.mem_Ioc]
      constructor <;> linarith
    rw [hqy, ctorTor_lift_proj b hyI]
    refine ⟨hy, ?_⟩
    show -β ^ mk.J₀ * phys β y + -phys β (fun k => (mk.c₀ k : ℝ)) ∈ ctorBadR β _ τ
    rw [← ctorTor_forced_rem]
    exact hmem
  have hbadj : ∀ j, volume (Bad j) ≤ ENNReal.ofReal (4 * τ / cmin) := by
    intro j
    have hmp : MeasurePreserving ((ctorA β)^[e j]) volume volume := by
      unfold ctorA
      exact ctorTor_endo_iterate_measurePreserving _ (ctorTor_calgA_det_ne_zero hP) _
    calc volume (Bad j) ≤ volume (ctorLift b ⁻¹' S j) := ctorTor_mp_preimage_le hmp _
      _ ≤ volume (S j) := ctorTor_volume_lift_preimage b _
      _ ≤ volume {t : ℝ | -β ^ mk.J₀ * t + -phys β (fun k => (mk.c₀ k : ℝ)) ∈
            ctorBadR β (D - e j - mk.J₀) τ} :=
          ctorTor_volume_phys_le mk.a (by linarith [mk.ε_le]) _
      _ ≤ volume (ctorBadR β (D - e j - mk.J₀) τ) := by
          refine ctorTor_volume_affine_le ?_ _ _
          rw [abs_neg, abs_of_pos (pow_pos hβ0 _)]
          exact one_le_pow₀ hβ.le
      _ ≤ ENNReal.ofReal (4 * τ / cmin) := ctorTor_badR_volume hβ hcmin0 hcmin _ hτ0
  have hNMv : volume NM ≤ ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (hNM.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
  have hsum : volume (⋃ j, Bad j) ≤ ENNReal.ofReal (L * (4 * τ / cmin)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hbadj j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hLu : (L : ℝ) ≤ u := by exact_mod_cast Nat.div_le_self _ _
  calc volume {q : CTorV β | ¬ clowGood mk D e (mk.ε / 2) τ q}
      ≤ volume (NM ∪ ⋃ j, Bad j) := measure_mono hsub
    _ ≤ volume NM + volume (⋃ j, Bad j) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁)) + ENNReal.ofReal (L * (4 * τ / cmin)) :=
        add_le_add hNMv hsum
    _ = ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁) + L * (4 * τ / cmin)) :=
        (ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQ0.le _))
          (by positivity)).symm
    _ ≤ ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁) + 4 / cmin * u * τ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (L : ℝ) * (4 * τ / cmin) ≤ 4 / cmin * u * τ := by
          rw [show (L : ℝ) * (4 * τ / cmin) = 4 / cmin * L * τ by ring]
          gcongr
        linarith

end GelfondSarnak.PisotNumeration
