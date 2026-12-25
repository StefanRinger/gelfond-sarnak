import GelfondSarnak.LocalLaws.BlockRetLAssem

/-!
# Retained first-window functions: small retained functions for large `Θ`

The conclusion of `COstRetLocalStatement` is `O(Q^{-cΘ})` for every `Θ ≥ 0`, while the lower
elimination (`brl_lowerElim`) saturates at a fixed power of `Q` (the additive `σ ≥ Q^{-1/10}` of
c:ostrowski-lower-bound, the upper-tree error and the slope-failure mass). For large `Θ` the
cube hypothesis itself makes the retained function small: the one-stream cube of dimension one
with offset zero satisfies

`‖R(w_{[0,h)}(y))‖⁴ ≤ 64 q_h³ 𝒜₁` (`brl_ret_pointwise`),

since `R ∘ w_{[0,h)}` is constant on the level-`h` cell of `y`, which has Haar mass at least
`1/(2 q_h)`, and `∫ R(w(x)) conj R(w(x+z)) dx` moves by at most `4 q_h z` (the `O(q_h)` cell
endpoints). With `𝒜₁ ≤ K Q^{-κΘ}` and `q_h ≤ (A+1) Q` this gives `‖R‖ ≪ Q^{-κΘ/8}` for
`κΘ ≥ 6` (`brl_ret_small`), and the original mean is bounded by the sup of the retained factor
(`brl_originalMean_le`).

This is not a step of the paper (there `Θ = ‖θ‖²` is bounded); it is needed because the formal
statement quantifies over all `Θ ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst
  ComplexConjugate

variable {a : ℕ → ℕ} {A : ℕ}

/-- For one unconjugated stream with offset zero and `J = 1`, the cube product is
`R(w(x)) conj R(w(x + z))`. -/
lemma brl_one_prod (a : ℕ → ℕ) (h : ℕ) (R : List ℕ → ℂ) (z : Fin 1 → ℝ) (x : ℝ) :
    brlCubeProd a h (fun (j : Fin 1) w =>
        ccubeConj (if (fun _ : Fin 1 => false) j then 1 else 0) (R w)) (fun _ => 0) z x =
      R (costlWord a 0 h x) * conj (R (costlWord a 0 h (x + z 0))) := by
  unfold brlCubeProd brlB
  rw [Fintype.prod_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b => ccubeConj (if b then 1 else 0)
    (R (costlWord a 0 h (x + if b then z 0 else 0)))) ?_]
  · rw [Fintype.prod_bool]
    simp [ccubeConj, mul_comm]
  · intro ξ
    obtain ⟨b, rfl⟩ : ∃ b, ξ = fun _ => b := ⟨ξ 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    cases b <;> simp [ccubeWeight, ccubeConj]

/-- The mean of functions bounded by `η`. -/
lemma brl_cupMean_norm_le (M : ℕ) (f : ℤ → ℂ) {η : ℝ} (hη : 0 ≤ η) (hf : ∀ n, ‖f n‖ ≤ η) :
    ‖cupMean M f‖ ≤ η := by
  unfold cupMean
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp [hη]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ n ∈ Finset.Icc 1 M, f (n : ℤ)‖ ≤ M * η := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 M, ‖f (n : ℤ)‖ ≤ ∑ _n ∈ Finset.Icc 1 M, η :=
          Finset.sum_le_sum fun n _ => hf _
      _ = M * η := by simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [inv_mul_le_iff₀ hM']
  exact h

/-- The original mean is bounded by the sup of one lower factor. -/
lemma brl_originalMean_le {ι : Type} [Fintype ι] {ng nS d : ℕ} (N2 T dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grp : ι → Fin ng)
    (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ) (hf : ∀ b j y, ‖f b j y‖ ≤ 1)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1) (i₀ : Fin ng) (j₀ : Fin nS)
    {η : ℝ} (hη : ∀ y, ‖Fl i₀ j₀ y‖ ≤ η) :
    ‖cupOriginalMean N2 T dst tw P grp v f Fl‖ ≤ η := by
  classical
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) (hη 0)
  unfold cupOriginalMean
  refine brl_cupMean_norm_le _ _ hη0 fun x => brl_cupMean_norm_le _ _ hη0 fun t => ?_
  rw [norm_mul, norm_mul, norm_e, one_mul]
  have h1 : ∀ (X : Type) [Fintype X] (g : X → ℂ), (∀ x, ‖g x‖ ≤ 1) → ‖∏ x, g x‖ ≤ 1 :=
    fun X _ g hg => by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x _ => hg x
  have hlow : ‖∏ i, ∏ j, Fl i j ((P i j).eval ((x : ℝ) + dst * t))‖ ≤ η := by
    rw [← Fintype.prod_prod_type' (f := fun i j => Fl i j ((P i j).eval ((x : ℝ) + dst * t))),
      norm_prod]
    calc ∏ p : Fin ng × Fin nS, ‖Fl p.1 p.2 ((P p.1 p.2).eval ((x : ℝ) + dst * t))‖ ≤
        ∏ p : Fin ng × Fin nS, (if p = (i₀, j₀) then η else 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
          split_ifs with hp
          · rw [hp]; exact hη _
          · exact hFl _ _ _
      _ = η := by rw [Finset.prod_ite_eq' univ (i₀, j₀)]; simp
  calc ‖∏ i, ∏ j, Fl i j ((P i j).eval ((x : ℝ) + dst * t))‖ *
      ‖∏ b, ∏ j, f b j (fun m => (P (grp b) j).eval ((x : ℝ) + dst * t) * v b m)‖ ≤ η * 1 :=
        mul_le_mul hlow (h1 _ _ fun b => h1 _ _ fun j => hf _ _ _) (norm_nonneg _) hη0
    _ = η := mul_one η

/-- Paper, Section `cllt:block-transfer` (large `Θ`): the retained function is bounded
pointwise by the one-stream cube of dimension one with offset zero. -/
lemma brl_ret_pointwise (hb : Bounded a A) (h : ℕ) {R : List ℕ → ℂ} (hR : ∀ w, ‖R w‖ ≤ 1)
    (y : ℝ) :
    ‖R (costlWord a 0 h y)‖ ^ 4 ≤
      64 * (q a h : ℝ) ^ 3 * costrCubeM a h R (fun _ : Fin 1 => false) (fun _ => 0) 1 := by
  classical
  set η := ‖R (costlWord a 0 h y)‖ with hηdef
  have hη0 : 0 ≤ η := norm_nonneg _
  have hη1 : η ≤ 1 := hR _
  set qh : ℝ := (q a h : ℝ) with hqh
  have hq1 : 1 ≤ qh := by rw [hqh]; exact_mod_cast cost_q_pos hb h
  have hq0 : 0 < qh := by linarith
  set G : Fin 1 → List ℕ → ℂ := fun j w =>
    ccubeConj (if (fun _ : Fin 1 => false) j then 1 else 0) (R w) with hG
  have hG1 : ∀ j w, ‖G j w‖ ≤ 1 := fun j w => by
    simp only [hG, brl_ccubeConj_norm]; exact hR w
  rw [← brl_cubeA_eq_costrCubeM]
  set fw : ℝ → ℂ := fun x => R (costlWord a 0 h x) with hfw
  have hfwm : Measurable fw := brl_word_measurable hb 0 h R
  have hfw1 : ∀ x, ‖fw x‖ ≤ 1 := fun x => hR _
  -- the cell of `y`
  set u := cellIndex a h y with hu
  have hu_lt : u < q a h := (cost_cellIndex_spec hb h y).1
  set S := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a h x = u} with hS
  have hSm : MeasurableSet S :=
    measurableSet_Ico.inter ((costk_cellIndex_measurable hb h) (measurableSet_singleton u))
  have hSvol : ENNReal.ofReal (1 / (2 * qh)) ≤ volume S := by
    have := costk_vol_cells_ge hb h ({u} : Finset ℕ)
    have eS : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a h x ∈ ({u} : Finset ℕ)} = S := by
      ext x; simp [hS]
    rw [eS] at this
    have hf : ({u} : Finset ℕ).filter (· < q a h) = {u} := by
      ext x; simp only [mem_filter, mem_singleton]; constructor
      · exact fun h => h.1
      · intro hx; exact ⟨hx, hx ▸ hu_lt⟩
    rw [hf, card_singleton, Nat.cast_one, mul_one] at this
    simpa [hqh] using this
  have hSsub : S ⊆ Set.Ico (0 : ℝ) 1 := fun x hx => hx.1
  have hfS : ∀ x ∈ S, fw x = fw y := by
    intro x hx
    have hc : cellIndex a h x = cellIndex a h y := hx.2
    simp only [hfw]
    rw [costl_word_of_cell (lo := 0) (hi := h) hb le_rfl hc]
  -- integrability on the unit interval
  have hint : ∀ g : ℝ → ℂ, Measurable g → (∀ x, ‖g x‖ ≤ 2) →
      Integrable g (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun g hg hg1 =>
    Measure.integrableOn_of_bounded (M := 2) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      hg.aestronglyMeasurable (ae_of_all _ fun x => hg1 x)
  -- the main term
  have hmain : η ^ 2 / (2 * qh) ≤
      ∫ x in Set.Ico (0 : ℝ) 1, Complex.normSq (fw x) := by
    have hnsm : Measurable fun x => Complex.normSq (fw x) := Complex.continuous_normSq.measurable.comp hfwm
    have hns0 : ∀ x, 0 ≤ Complex.normSq (fw x) := fun x => Complex.normSq_nonneg _
    have hns1 : ∀ x, Complex.normSq (fw x) ≤ 1 := fun x => by
      rw [Complex.normSq_eq_norm_sq]
      have := hfw1 x
      nlinarith [norm_nonneg (fw x)]
    have hintR : IntegrableOn (fun x => Complex.normSq (fw x)) (Set.Ico (0 : ℝ) 1) :=
      Measure.integrableOn_of_bounded (M := 1)
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) hnsm.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hns0 x)]; exact hns1 x)
    have h1 : ∫ x in S, Complex.normSq (fw x) ≤ ∫ x in Set.Ico (0 : ℝ) 1, Complex.normSq (fw x) :=
      setIntegral_mono_set hintR (ae_of_all _ fun x => hns0 x) hSsub.eventuallyLE
    have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono hSsub)
    have h2 : η ^ 2 * volume.real S ≤ ∫ x in S, Complex.normSq (fw x) := by
      refine setIntegral_ge_of_const_le_real hSm hSfin (fun x hx => ?_) (hintR.mono_set hSsub)
      rw [hfS x hx, Complex.normSq_eq_norm_sq]
    have h3 : 1 / (2 * qh) ≤ volume.real S := by
      rw [Measure.real]
      have := ENNReal.toReal_mono hSfin hSvol
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    calc η ^ 2 / (2 * qh) = η ^ 2 * (1 / (2 * qh)) := by ring
      _ ≤ η ^ 2 * volume.real S := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := h2.trans h1
  -- the bound for small increments
  set ρ : ℝ := η ^ 2 / (16 * qh ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have : η ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsmall : ∀ z : Fin 1 → ℝ, z ∈ Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) ρ) →
      η ^ 2 / (4 * qh) ≤ ‖∫ x in Set.Ico (0 : ℝ) 1, brlCubeProd a h G (fun _ => 0) z x‖ := by
    intro z hz
    have hz0 : z 0 ∈ Set.Ico (0 : ℝ) ρ := hz 0 (Set.mem_univ _)
    simp_rw [hG, brl_one_prod]
    have hsplit : ∀ x, fw x * conj (fw (x + z 0)) =
        ((Complex.normSq (fw x) : ℝ) : ℂ) + fw x * (conj (fw (x + z 0)) - conj (fw x)) := by
      intro x
      rw [← Complex.mul_conj]; ring
    have hm1 : Measurable fun x => ((Complex.normSq (fw x) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (Complex.continuous_normSq.measurable.comp hfwm)
    have hfwz : Measurable fun x => fw (x + z 0) := hfwm.comp (measurable_add_const _)
    have hm2 : Measurable fun x => fw x * (conj (fw (x + z 0)) - conj (fw x)) :=
      hfwm.mul ((Complex.continuous_conj.measurable.comp hfwz).sub
        (Complex.continuous_conj.measurable.comp hfwm))
    have hb1 : ∀ x, ‖((Complex.normSq (fw x) : ℝ) : ℂ)‖ ≤ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _),
        Complex.normSq_eq_norm_sq]
      have := hfw1 x
      nlinarith [norm_nonneg (fw x)]
    have hb2 : ∀ x, ‖fw x * (conj (fw (x + z 0)) - conj (fw x))‖ ≤ 2 := fun x => by
      rw [norm_mul]
      have h1 := hfw1 x
      have h2 : ‖conj (fw (x + z 0)) - conj (fw x)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_conj, Complex.norm_conj]
        linarith [hfw1 (x + z 0), hfw1 x]
      nlinarith [norm_nonneg (fw x), norm_nonneg (conj (fw (x + z 0)) - conj (fw x))]
    have heq : ∫ x in Set.Ico (0 : ℝ) 1, fw x * conj (fw (x + z 0)) =
        ((∫ x in Set.Ico (0 : ℝ) 1, Complex.normSq (fw x) : ℝ) : ℂ) +
          ∫ x in Set.Ico (0 : ℝ) 1, fw x * (conj (fw (x + z 0)) - conj (fw x)) := by
      simp_rw [hsplit]
      rw [integral_add (hint _ hm1 hb1) (hint _ hm2 hb2), integral_complex_ofReal]
    -- the error term
    set Bad := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ cellIndex a h (x + z 0) ≠ cellIndex a h (x + 0)}
      with hBad
    have herr : ‖∫ x in Set.Ico (0 : ℝ) 1, fw x * (conj (fw (x + z 0)) - conj (fw x))‖ ≤
        2 * (2 * qh * z 0) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Bad) measurableSet_Ico
        (fun x hx => hx.1) (fun x hx => by
          have hc : cellIndex a h (x + z 0) = cellIndex a h (x + 0) := by
            by_contra hne; exact hx.2 ⟨hx.1, hne⟩
          rw [add_zero] at hc
          have : fw (x + z 0) = fw x := by
            simp only [hfw]; rw [costl_word_of_cell (lo := 0) (hi := h) hb le_rfl hc]
          rw [this, sub_self, mul_zero])]
      have hBfin : volume Bad < ⊤ := lt_of_le_of_lt (measure_mono (fun x hx => hx.1))
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      have hvol : volume.real Bad ≤ 2 * qh * z 0 := by
        have hv := costl_vol_cell_ne hb h (s := 0) (s' := z 0) hz0.1 (by linarith [hz0.2])
        rw [Measure.real]
        refine ENNReal.toReal_le_of_le_ofReal (by nlinarith [hz0.1]) (hv.trans (le_of_eq ?_))
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), sub_zero]
        push_cast
        rfl
      have h2 := norm_setIntegral_le_of_norm_le_const hBfin (C := 2) fun x _ => hb2 x
      linarith
    rw [heq]
    have hnorm : ‖((∫ x in Set.Ico (0 : ℝ) 1, Complex.normSq (fw x) : ℝ) : ℂ)‖ ≥
        η ^ 2 / (2 * qh) := by
      rw [Complex.norm_real]
      exact le_trans hmain (le_abs_self _)
    have hzρ : 2 * (2 * qh * z 0) ≤ η ^ 2 / (4 * qh) := by
      have : z 0 ≤ ρ := hz0.2.le
      have e : 2 * (2 * qh * ρ) = η ^ 2 / (4 * qh) := by
        rw [hρ]; field_simp; ring
      nlinarith
    have hrev := norm_sub_le (((∫ x in Set.Ico (0 : ℝ) 1, Complex.normSq (fw x) : ℝ) : ℂ) +
      ∫ x in Set.Ico (0 : ℝ) 1, fw x * (conj (fw (x + z 0)) - conj (fw x)))
      (∫ x in Set.Ico (0 : ℝ) 1, fw x * (conj (fw (x + z 0)) - conj (fw x)))
    rw [add_sub_cancel_right] at hrev
    have e4 : η ^ 2 / (4 * qh) = η ^ 2 / (2 * qh) - η ^ 2 / (4 * qh) := by
      field_simp; ring
    linarith
  -- integrating over the increments
  set Ψ : (Fin 1 → ℝ) → ℝ := fun z => ‖∫ x in Set.Ico (0 : ℝ) 1, brlCubeProd a h G (fun _ => 0) z x‖
    with hΨ
  have hΨm : Measurable Ψ := brl_cubeInt_measurable hb h G _
  have hΨ0 : ∀ z, 0 ≤ Ψ z := fun z => norm_nonneg _
  have hΨ1 : ∀ z, Ψ z ≤ 1 := fun z => brl_cubeInt_le h hG1 _ z
  have hpi1 : volume (Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) 1)) ≠ ⊤ := by
    rw [Real.volume_pi_Ico]; simp
  have hintΨ : IntegrableOn Ψ (Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) 1)) :=
    Measure.integrableOn_of_bounded (M := 1) hpi1 hΨm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hΨ0 z)]; exact hΨ1 z)
  have hsubρ : Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) ρ) ⊆
      Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) 1) := by
    intro z hz i _
    exact ⟨(hz i (Set.mem_univ _)).1, lt_of_lt_of_le (hz i (Set.mem_univ _)).2 hρ1⟩
  have hvolρ : volume.real (Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) ρ)) = ρ := by
    rw [Measure.real, Real.volume_pi_Ico]; simp [hρ0]
  have hρfin : volume (Set.pi Set.univ (fun _ : Fin 1 => Set.Ico (0 : ℝ) ρ)) ≠ ⊤ := by
    rw [Real.volume_pi_Ico]; simp
  have hA1 : η ^ 2 / (4 * qh) * ρ ≤ brlCubeA a h G (fun _ => 0) 1 := by
    unfold brlCubeA
    have h1 := setIntegral_ge_of_const_le_real
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico) hρfin hsmall (hintΨ.mono_set hsubρ)
    rw [hvolρ] at h1
    exact h1.trans (setIntegral_mono_set hintΨ (ae_of_all _ fun z => hΨ0 z) hsubρ.eventuallyLE)
  have e : η ^ 2 / (4 * qh) * ρ = η ^ 4 / (64 * qh ^ 3) := by
    rw [hρ]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hA1
  linarith

/-- Paper, Section `cllt:block-transfer` (large `Θ`): if the one-stream cube of dimension one
is `≤ K Q^{-κΘ}` with `κΘ ≥ 6`, the retained function is `≤ (64 (A+1)³ K)^{1/4} Q^{-κΘ/8}`. -/
lemma brl_ret_small (hb : Bounded a A) {h : ℕ} {R : List ℕ → ℂ} (hR : ∀ w, ‖R w‖ ≤ 1)
    {K Q κΘ : ℝ} (hQ1 : 1 ≤ Q) (hq : (q a h : ℝ) ≤ (A + 1) * Q)
    (hcube : costrCubeM a h R (fun _ : Fin 1 => false) (fun _ => 0) 1 ≤ K * Q ^ (-κΘ))
    (hlarge : 6 ≤ κΘ) (y : ℝ) :
    ‖R (costlWord a 0 h y)‖ ≤ (64 * (A + 1) ^ 3 * max K 0) ^ (1 / 4 : ℝ) * Q ^ (-(κΘ / 8)) := by
  have hQ0 : 0 < Q := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  set η := ‖R (costlWord a 0 h y)‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  have hpt := brl_ret_pointwise hb h hR y
  have hq0 : (0 : ℝ) ≤ q a h := Nat.cast_nonneg _
  have hcube0 : 0 ≤ costrCubeM a h R (fun _ : Fin 1 => false) (fun _ => 0) 1 := by
    rw [← brl_cubeA_eq_costrCubeM]; exact brl_cubeA_nonneg _ _ _ _
  have hK : costrCubeM a h R (fun _ : Fin 1 => false) (fun _ => 0) 1 ≤ max K 0 * Q ^ (-κΘ) :=
    hcube.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _))
  have hq3 : (q a h : ℝ) ^ 3 ≤ ((A + 1) * Q) ^ 3 := pow_le_pow_left₀ hq0 hq 3
  have hQ3 : ((A + 1) * Q) ^ 3 * Q ^ (-κΘ) ≤ (A + 1) ^ 3 * Q ^ (-(κΘ / 2)) := by
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_add hQ0]
    refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
    push_cast; linarith
  have h4 : η ^ 4 ≤ 64 * (A + 1) ^ 3 * max K 0 * Q ^ (-(κΘ / 2)) := by
    calc η ^ 4 ≤ 64 * (q a h : ℝ) ^ 3 * costrCubeM a h R (fun _ : Fin 1 => false)
          (fun _ => 0) 1 := hpt
      _ ≤ 64 * ((A + 1) * Q) ^ 3 * (max K 0 * Q ^ (-κΘ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hq3 (by norm_num)) hK hcube0
            (by positivity)
      _ = 64 * max K 0 * (((A + 1) * Q) ^ 3 * Q ^ (-κΘ)) := by ring
      _ ≤ 64 * max K 0 * ((A + 1) ^ 3 * Q ^ (-(κΘ / 2))) :=
          mul_le_mul_of_nonneg_left hQ3 (by positivity)
      _ = _ := by ring
  have hroot : η = (η ^ 4) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0]; norm_num
  rw [hroot]
  calc (η ^ 4) ^ (1 / 4 : ℝ) ≤ (64 * (A + 1) ^ 3 * max K 0 * Q ^ (-(κΘ / 2))) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    _ = (64 * (A + 1) ^ 3 * max K 0) ^ (1 / 4 : ℝ) * (Q ^ (-(κΘ / 2))) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ0.le _)
    _ = (64 * (A + 1) ^ 3 * max K 0) ^ (1 / 4 : ℝ) * Q ^ (-(κΘ / 8)) := by
        rw [← Real.rpow_mul hQ0.le]; congr 2; ring

end GelfondSarnak.LocalLaws
