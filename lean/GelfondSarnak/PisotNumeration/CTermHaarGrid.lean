import GelfondSarnak.PisotNumeration.CTermGridCount

/-!
# Haar averages of piecewise constant functions and grid averages

Paper, Lemma `c:table-modes` (proof): "a cell of side `1/G` not meeting any of the
hyperplanes lies in one cell of the arrangement; the remaining cells have total measure
`O(H^C/G)`".

For `f` bounded by one and constant on the cells of `F` (on the cube `[0,1)^m`),
`|∫_{[0,1)^m} f − G^{−m}∑_c f(c/G)| ≤ 2|F|(2m + 1)/G`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cterm_measurableSet_sign (a : ι → ℝ) (b : ℝ) (v : SignType) :
    MeasurableSet {t : ι → ℝ | SignType.sign (∑ i, a i * t i + b) = v} := by
  have hm : Measurable fun t : ι → ℝ => ∑ i, a i * t i + b := by
    have : Continuous fun t : ι → ℝ => ∑ i, a i * t i + b := by fun_prop
    exact this.measurable
  rcases v with _ | _ | _
  · have : {t : ι → ℝ | SignType.sign (∑ i, a i * t i + b) = SignType.zero} =
        {t | ∑ i, a i * t i + b = 0} := by
      ext t; simp only [Set.mem_ofPred_eq]; exact sign_eq_zero_iff
    rw [this]; exact measurableSet_eq_fun hm measurable_const
  · have : {t : ι → ℝ | SignType.sign (∑ i, a i * t i + b) = SignType.neg} =
        {t | ∑ i, a i * t i + b < 0} := by
      ext t; simp only [Set.mem_ofPred_eq]; exact sign_eq_neg_one_iff
    rw [this]; exact measurableSet_lt hm measurable_const
  · have : {t : ι → ℝ | SignType.sign (∑ i, a i * t i + b) = SignType.pos} =
        {t | 0 < ∑ i, a i * t i + b} := by
      ext t; simp only [Set.mem_ofPred_eq]; exact sign_eq_one_iff
    rw [this]; exact measurableSet_lt measurable_const hm

omit [DecidableEq ι] in
theorem cterm_measurableSet_cube : MeasurableSet (cTermCube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

omit [DecidableEq ι] in
open Classical in
/-- A function constant on the cells of a finite arrangement agrees on the cube with a
measurable function bounded by the same constant. -/
theorem cterm_piecewise_measurable {f : (ι → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1)
    (F : Finset ((ι → ℝ) × ℝ))
    (hf : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι,
      (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → f t = f t') :
    ∃ g : (ι → ℝ) → ℂ, Measurable g ∧ (∀ t, ‖g t‖ ≤ 1) ∧ ∀ t ∈ cTermCube ι, g t = f t := by
  set pat : (ι → ℝ) → (F → SignType) := fun t p => SignType.sign (∑ k, p.1.1 k * t k + p.1.2)
    with hpat
  set A : (F → SignType) → Set (ι → ℝ) := fun σ => cTermCube ι ∩ {t | pat t = σ} with hA
  set rep : (F → SignType) → ℂ := fun σ =>
    if h : ∃ t ∈ cTermCube ι, pat t = σ then f h.choose else 0 with hrep
  set g : (ι → ℝ) → ℂ := fun t => ∑ σ : F → SignType, (A σ).indicator (fun _ => rep σ) t with hg
  have hAm : ∀ σ, MeasurableSet (A σ) := by
    intro σ
    refine cterm_measurableSet_cube.inter ?_
    have : {t : ι → ℝ | pat t = σ} = ⋂ p : F,
        {t : ι → ℝ | SignType.sign (∑ i, p.1.1 i * t i + p.1.2) = σ p} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hpat]
      exact funext_iff
    rw [this]
    exact MeasurableSet.iInter fun p => cterm_measurableSet_sign _ _ _
  have hgf : ∀ t ∈ cTermCube ι, g t = f t := by
    intro t ht
    rw [hg]
    simp only
    rw [Finset.sum_eq_single (pat t)]
    · have hmem : t ∈ A (pat t) := ⟨ht, rfl⟩
      rw [Set.indicator_of_mem hmem]
      have hex : ∃ t' ∈ cTermCube ι, pat t' = pat t := ⟨t, ht, rfl⟩
      rw [hrep]
      simp only [hex, dite_true]
      obtain ⟨h1, h2⟩ := hex.choose_spec
      refine hf _ h1 _ ht fun p hp => ?_
      have := congrFun h2 ⟨p, hp⟩
      simpa [hpat] using this
    · intro σ _ hσ
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hσ hmem.2.symm
    · simp
  have hgz : ∀ t ∉ cTermCube ι, g t = 0 := by
    intro t ht
    rw [hg]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Set.indicator_of_notMem]
    intro hmem; exact ht hmem.1
  refine ⟨g, ?_, ?_, hgf⟩
  · exact Finset.measurable_sum _ fun σ _ => measurable_const.indicator (hAm σ)
  · intro t
    by_cases ht : t ∈ cTermCube ι
    · rw [hgf t ht]; exact hf1 t
    · rw [hgz t ht, norm_zero]; exact zero_le_one

/-- The grid cell `∏[c_i/G, (c_i+1)/G)`. -/
def cTermBox (G : ℕ) (c : ι → Fin G) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Set.Ico (((c i : ℕ) : ℝ) / G) ((((c i : ℕ) : ℝ) + 1) / G)

omit [DecidableEq ι] in
theorem cterm_box_volume {G : ℕ} (hG : 0 < G) (c : ι → Fin G) :
    volume.real (cTermBox G c) = ((G : ℝ) ^ Fintype.card ι)⁻¹ := by
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  rw [measureReal_def, cTermBox, Real.volume_pi_Ico]
  have e : ∀ i, ((((c i : ℕ) : ℝ) + 1) / G - ((c i : ℕ) : ℝ) / G) = 1 / G := by
    intro i; field_simp; ring
  simp only [e, prod_const, card_univ]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), one_div, inv_pow]

omit [DecidableEq ι] in
theorem cterm_box_volume_lt {G : ℕ} (_hG : 0 < G) (c : ι → Fin G) :
    volume (cTermBox G c) < ⊤ := by
  rw [cTermBox, Real.volume_pi_Ico]
  exact ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top

omit [Fintype ι] [DecidableEq ι] in
theorem cterm_mem_box {G : ℕ} (_hG : 0 < G) {c : ι → Fin G} {t : ι → ℝ} (ht : t ∈ cTermBox G c)
    (i : ι) : ((c i : ℕ) : ℝ) / G ≤ t i ∧ t i < (((c i : ℕ) : ℝ) + 1) / G := by
  simp only [cTermBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at ht
  exact ht i

omit [Fintype ι] [DecidableEq ι] in
theorem cterm_box_floor {G : ℕ} (hG : 0 < G) {c : ι → Fin G} {t : ι → ℝ} (ht : t ∈ cTermBox G c)
    (i : ι) : ⌊(G : ℝ) * t i⌋₊ = (c i : ℕ) := by
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  obtain ⟨h1, h2⟩ := cterm_mem_box hG ht i
  rw [div_le_iff₀ hGR] at h1
  rw [lt_div_iff₀ hGR] at h2
  rw [Nat.floor_eq_iff (by nlinarith [(Nat.cast_nonneg (c i : ℕ) : (0 : ℝ) ≤ _)])]
  constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem cterm_cube_eq_iUnion {G : ℕ} (hG : 0 < G) :
    cTermCube ι = ⋃ c : ι → Fin G, cTermBox G c := by
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · intro ht
    simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at ht
    have hlt : ∀ i, ⌊(G : ℝ) * t i⌋₊ < G := by
      intro i
      have := (ht i).2
      exact (Nat.floor_lt (by nlinarith [(ht i).1])).2 (by nlinarith)
    refine ⟨fun i => ⟨⌊(G : ℝ) * t i⌋₊, hlt i⟩, ?_⟩
    simp only [cTermBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    intro i
    have h0 : 0 ≤ (G : ℝ) * t i := by nlinarith [(ht i).1]
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((G : ℝ) * t i)
    constructor
    · rw [div_le_iff₀ hGR]; linarith
    · rw [lt_div_iff₀ hGR]; linarith
  · rintro ⟨c, hc⟩
    simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    intro i
    obtain ⟨h1, h2⟩ := cterm_mem_box hG hc i
    have hci : (((c i : ℕ) : ℝ) + 1) / G ≤ 1 := by
      rw [div_le_one hGR]
      have : (c i : ℕ) + 1 ≤ G := (c i).2
      exact_mod_cast this
    exact ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 hci⟩

omit [Fintype ι] [DecidableEq ι] in
theorem cterm_box_disjoint {G : ℕ} (hG : 0 < G) :
    Pairwise (Function.onFun Disjoint (cTermBox (ι := ι) G)) := by
  intro c c' hcc'
  rw [Function.onFun, Set.disjoint_left]
  intro t ht ht'
  apply hcc'
  funext i
  exact Fin.ext ((cterm_box_floor hG ht i).symm.trans (cterm_box_floor hG ht' i))

/-- Paper: c:table-modes (proof). The Haar average of a function constant on the cells of `F`
is its grid average up to `2|F|(2m + 1)/G`. -/
theorem cterm_haar_grid {f : (ι → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1)
    (F : Finset ((ι → ℝ) × ℝ)) (hF0 : ∀ p ∈ F, p.1 ≠ 0)
    (hf : ∀ t ∈ cTermCube ι, ∀ t' ∈ cTermCube ι,
      (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → f t = f t')
    (G : ℕ) (hG : 0 < G) :
    ‖cTermHaar f - ((G : ℂ) ^ Fintype.card ι)⁻¹ * ∑ c : ι → Fin G, f (gridPt G c)‖ ≤
      2 * (F.card * (2 * Fintype.card ι + 1)) / G := by
  classical
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  obtain ⟨g, hgm, hg1, hgf⟩ := cterm_piecewise_measurable hf1 F hf
  have hH : cTermHaar f = ∑ c : ι → Fin G, ∫ t in cTermBox G c, g t := by
    rw [cTermHaar, setIntegral_congr_fun cterm_measurableSet_cube fun t ht => (hgf t ht).symm,
      cterm_cube_eq_iUnion hG]
    refine integral_iUnion_fintype (fun c => ?_) (cterm_box_disjoint hG) fun c => ?_
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
    · exact Measure.integrableOn_of_bounded (cterm_box_volume_lt hG c).ne
        hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hg1 t)
  set bad := F.biUnion fun p => cTermSlab G p.1 p.2 (1 / G) with hbad
  have hvol := cterm_box_volume (ι := ι) hG
  have hterm : ∀ c : ι → Fin G, ‖(∫ t in cTermBox G c, g t) -
      ((G : ℂ) ^ Fintype.card ι)⁻¹ * f (gridPt G c)‖ ≤
        if c ∈ bad then 2 * ((G : ℝ) ^ Fintype.card ι)⁻¹ else 0 := by
    intro c
    split_ifs with hc
    · refine (norm_sub_le _ _).trans ?_
      have h1 : ‖∫ t in cTermBox G c, g t‖ ≤ 1 * volume.real (cTermBox G c) :=
        norm_setIntegral_le_of_norm_le_const (cterm_box_volume_lt hG c) fun t _ => hg1 t
      rw [hvol, one_mul] at h1
      have h2 : ‖((G : ℂ) ^ Fintype.card ι)⁻¹ * f (gridPt G c)‖ ≤ ((G : ℝ) ^ Fintype.card ι)⁻¹ := by
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        calc ((G : ℝ) ^ Fintype.card ι)⁻¹ * ‖f (gridPt G c)‖ ≤ ((G : ℝ) ^ Fintype.card ι)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hf1 _) (by positivity)
          _ = _ := mul_one _
      linarith
    · -- a good cell: `f` is constant on it
      have hconst : ∀ t ∈ cTermBox G c, g t = f (gridPt G c) := by
        intro t ht
        have htc : t ∈ cTermCube ι := by
          rw [cterm_cube_eq_iUnion hG]; exact Set.mem_iUnion.2 ⟨c, ht⟩
        rw [hgf t htc]
        refine hf t htc _ (cterm_gridPt_mem hG c) fun p hp => ?_
        have hnot : c ∉ cTermSlab G p.1 p.2 (1 / G) := fun h =>
          hc (mem_biUnion.2 ⟨p, hp, h⟩)
        simp only [cTermSlab, mem_filter, mem_univ, true_and, not_le] at hnot
        apply cterm_sign_eq_of_close
        refine lt_of_le_of_lt (cterm_aff_sub_le p.1 t (gridPt G c) p.2 (1 / G) fun i => ?_) ?_
        · obtain ⟨h1, h2⟩ := cterm_mem_box hG ht i
          simp only [gridPt]
          rw [abs_le]
          constructor
          · have : ((c i : ℕ) : ℝ) / G - 1 / G ≤ ((c i : ℕ) : ℝ) / G := by
              have : 0 ≤ 1 / (G : ℝ) := by positivity
              linarith
            linarith
          · have : (((c i : ℕ) : ℝ) + 1) / G = ((c i : ℕ) : ℝ) / G + 1 / G := by ring
            linarith
        · exact hnot
      have hbm : MeasurableSet (cTermBox G c) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
      rw [setIntegral_congr_fun hbm hconst,
        setIntegral_const, hvol, sub_eq_zero.2, norm_zero]
      rw [Complex.real_smul]
      push_cast
      rfl
  rw [hH, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ c : ι → Fin G, (if c ∈ bad then 2 * ((G : ℝ) ^ Fintype.card ι)⁻¹ else 0) :=
        sum_le_sum fun c _ => hterm c
    _ = (bad.card : ℝ) * (2 * ((G : ℝ) ^ Fintype.card ι)⁻¹) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 2
        congr 1
        ext c; simp
    _ ≤ F.card * ((2 * Fintype.card ι + 1) * (G : ℝ) ^ (Fintype.card ι - 1)) *
          (2 * ((G : ℝ) ^ Fintype.card ι)⁻¹) :=
        mul_le_mul_of_nonneg_right (cterm_bad_box_card G hG F hF0) (by positivity)
    _ ≤ _ := by
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
        · have hFe : F = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            apply hF0 p hp
            funext i
            have : Nonempty ι := ⟨i⟩; exact absurd h0 Fintype.card_ne_zero
          rw [hFe]; simp
        · have hpow : (G : ℝ) ^ Fintype.card ι = (G : ℝ) ^ (Fintype.card ι - 1) * G := by
            rw [← pow_succ]; congr 1; omega
          rw [hpow]
          have : (0 : ℝ) < (G : ℝ) ^ (Fintype.card ι - 1) := by positivity
          apply le_of_eq
          field_simp

end GelfondSarnak.PisotNumeration
