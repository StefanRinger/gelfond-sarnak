import GelfondSarnak.PisotNumeration.CTorTrials

/-!
# Separated trials: counts by exponential Markov (Paper, `c:separated-trials`, last part)

"For a positive open event choose `0 ≤ g ≤ 1` supported in it, positive somewhere. A
trigonometric majorant of `e^{−g}` can be chosen nonnegative with integral at most `1 − δ`.
Exponential Markov then bounds the probability of fewer than `δL/2` hits by
`O(e^{−δL/2} + Q^{−3})`. For a closed event of Haar mass at most `a`, first enlarge it slightly
and majorize `e^{1_bad}` by a nonnegative trigonometric polynomial of integral at most
`1 + 2a + ε`. The probability of `δL` bad trials is at most `O(e^{−(δ−2a−ε)L} + Q^{−3})`."

Generic forms `ctorTor_trials_positive_gen`, `ctorTor_trials_bad_gen` for `(𝕋^ι, M)` under the
hypotheses of `CTorTrials.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A continuous bump `0 ≤ g ≤ 1` vanishing outside an open set of positive measure, with
positive integral. -/
theorem ctorTor_bump (U : Set (UnitAddTorus ι)) (hU : IsOpen U) (hpos : 0 < volume U) :
    ∃ g : UnitAddTorus ι → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, x ∉ U → g x = 0) ∧ 0 < ∫ x, g x := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set g : UnitAddTorus ι → ℝ := fun x => max 0 (1 - dist x x₀ / r) with hg
  have hgc : Continuous g :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => ⟨le_max_left _ _, max_le (by norm_num) (by
    have : 0 ≤ dist x x₀ / r := by positivity
    linarith)⟩
  refine ⟨g, hgc, hg01, fun x hx => ?_, ?_⟩
  · have : r ≤ dist x x₀ := by
      by_contra h
      push Not at h
      exact hx (hball (Metric.mem_ball.2 h))
    have : 1 ≤ dist x x₀ / r := by rw [le_div_iff₀ hr]; linarith
    exact max_eq_left (by linarith)
  · rw [integral_pos_iff_support_of_nonneg (fun x => (hg01 x).1)
      (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hr) (measure_mono fun x hx => ?_)
    have h1 : dist x x₀ / r < 1 := by rw [div_lt_one hr]; exact Metric.mem_ball.1 hx
    show g x ≠ 0
    exact (lt_max_of_lt_right (by linarith : (0 : ℝ) < 1 - dist x x₀ / r)).ne'

/-- The number of trials with gaps `≥ G ≥ 1` at depths `≤ κW` is at most `κW/G + 1`. -/
theorem ctorTor_card_le {G L : ℕ} (hG : 1 ≤ G) (e : Fin L → ℕ)
    (hgap : ∀ i j : Fin L, i < j → e i + G ≤ e j) {D : ℝ} (hD : 0 ≤ D) (hdepth : ∀ j, (e j : ℝ) ≤ D) :
    (L : ℝ) ≤ D / G + 1 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · rw [hL0]
    push_cast
    positivity
  · have hlin := ctorTor_gap_linear e hgap (L - 1) (by omega)
    have hd := hdepth ⟨L - 1, by omega⟩
    have : (G : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ D := by
      have : ((G * (L - 1) : ℕ) : ℝ) ≤ (e ⟨L - 1, by omega⟩ : ℝ) := by exact_mod_cast hlin
      push_cast at this ⊢
      linarith
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    have : (L : ℝ) - 1 ≤ D / G := by rw [le_div_iff₀ hGpos]; linarith
    linarith

omit [Fintype ι] [DecidableEq ι] in
theorem ctorTor_exp_neg_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - (1 - Real.exp (-1)) * t := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1)) (show 0 ≤ 1 - t by linarith) h0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at this
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem ctorTor_hits_eq {X : Type*} [Add X] (T : X → X) {L : ℕ} (e : Fin L → ℕ)
    (τ : Fin L → X) (S : Set X) (x : X) :
    (ctorHits T e τ S x : ℝ) = ∑ j, S.indicator (fun _ => (1 : ℝ)) (T^[e j] x + τ j) := by
  classical
  unfold ctorHits
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Set.indicator]

/-- `Q^{-y} = exp(−y W log β)` for `Q = β^W`. -/
theorem ctorTor_rpow_neg_eq {β : ℝ} (hβ0 : 0 < β) (W : ℕ) (y : ℝ) :
    ((β : ℝ) ^ W) ^ (-y) = Real.exp (-(y * W * Real.log β)) := by
  rw [Real.rpow_def_of_pos (pow_pos hβ0 _), Real.log_pow]
  congr 1; ring

theorem ctorTor_rpow_anti {β : ℝ} (hβ : 1 < β) (W : ℕ) {y z : ℝ} (h : y ≤ z) :
    ((β : ℝ) ^ W) ^ (-z) ≤ ((β : ℝ) ^ W) ^ (-y) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hβ.le) (by linarith)

/-- Paper: c:separated-trials, positive open events, generic form. -/
theorem ctorTor_trials_positive_gen {β : ℝ} (hβ : 1 < β) (M : Matrix ι ι ℤ)
    (hdom : CTorDomHyp M) (hgr : CTorGrowthHyp β M) (U : Set (UnitAddTorus ι)) (hU : IsOpen U)
    (hpos : 0 < volume U) {η κ : ℝ} (hκ : 0 < κ) (hκη : κ < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℕ, ∀ lam : ℝ, 0 < lam →
      ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
        ∀ ν : Measure (UnitAddTorus ι), IsProbabilityMeasure ν → CTorFourierSmall ν (β ^ W) η →
        ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
          (∀ j, (e j : ℝ) ≤ κ * W) → lam * W ≤ L → ∀ τ : Fin L → UnitAddTorus ι,
            ν.real {x | (ctorHits (ctorEndo M) e τ U x : ℝ) < δ * L} ≤
              C * ((β : ℝ) ^ W) ^ (-c) := by
  have hβ0 : 0 < β := by linarith
  have hlogβ := Real.log_pos hβ
  obtain ⟨g, hgc, hg01, hgU, hgI⟩ := ctorTor_bump U hU hpos
  set I := ∫ x, g x with hI
  set θ := (1 - Real.exp (-1)) * I with hθdef
  have he1 : Real.exp (-1) < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]; exact Real.exp_lt_exp.2 (by norm_num)
  have hθ : 0 < θ := mul_pos (by linarith) hgI
  obtain ⟨P, hPtrig, hPx⟩ := ctorTor_trig_majorant (fun x => Real.exp (-g x))
    (hgc.neg.rexp) (half_pos hθ)
  have hPre0 : ∀ y, 0 ≤ (P y).re := fun y => (Real.exp_pos _).le.trans (hPx y).2.1
  have hgint : Integrable g := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPint : Integrable (fun y => (P y).re) :=
    (Complex.continuous_re.comp P.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ y, (P y).re ≤ 1 - θ / 2 := by
    have h1 : ∫ y, (P y).re ≤ ∫ y, (1 - (1 - Real.exp (-1)) * g y + θ / 2) :=
      integral_mono hPint ((integrable_const _).sub (hgint.const_mul _) |>.add
        (integrable_const _)) fun y =>
        (hPx y).2.2.trans (by linarith [ctorTor_exp_neg_le (hg01 y).1 (hg01 y).2])
    have h2 : ∫ y, (1 - (1 - Real.exp (-1)) * g y + θ / 2) =
        1 - (1 - Real.exp (-1)) * I + θ / 2 := by
      rw [integral_add (f := fun y => 1 - (1 - Real.exp (-1)) * g y)
        ((integrable_const _).sub (hgint.const_mul _)) (integrable_const _),
        integral_sub (f := fun _ => (1 : ℝ)) (integrable_const _) (hgint.const_mul _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl
    rw [h2] at h1
    linarith
  have hint_nonneg : 0 ≤ ∫ y, (P y).re := integral_nonneg hPre0
  have hPc : ∫ y, P y = ((∫ y, (P y).re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hPx y).1)
  obtain ⟨GP, WP, happ⟩ := ctorTor_trials_approx_gen hβ M hdom hgr (fun _ : Fin 1 => P)
    (fun _ => hPtrig) hκ hκη
  set δ := θ / 4 with hδ
  set G₂ : ℕ := ⌈δ * κ / Real.log β⌉₊ + 1 with hG₂
  refine ⟨δ, by positivity, max GP G₂, fun lam hlam => ?_⟩
  set c := min (θ * lam / (4 * Real.log β)) 3 with hc
  refine ⟨c, 1 + Real.exp δ, lt_min (by positivity) (by norm_num), WP,
    fun W hW ν hν hsmall L e hgap hdepth hL τ => ?_⟩
  set Q : ℝ := β ^ W with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  set T : Fin L → UnitAddTorus ι → UnitAddTorus ι := fun j x => (ctorEndo M)^[e j] x + τ j
    with hT
  have hgapP : ∀ i j : Fin L, i < j → e i + GP ≤ e j := fun i j hij => by
    have := hgap i j hij; have : GP ≤ max GP G₂ := le_max_left _ _; omega
  have happ' := happ W hW ν hν hsmall L (fun _ => 0) e hgapP hdepth τ
  set f : UnitAddTorus ι → ℝ := fun x => ∏ j, (P (T j x)).re with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.prod_nonneg fun j _ => hPre0 _
  have hfc : Continuous f := continuous_finsetProd _ fun j _ =>
    Complex.continuous_re.comp (P.continuous.comp
      (((ctorEndo_continuous M).iterate (e j)).add continuous_const))
  have hfint : Integrable f ν := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hcx : ∫ x, ∏ j, P ((ctorEndo M)^[e j] x + τ j) ∂ν = ((∫ x, f x ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => (hPx _).1
  rw [hcx] at happ'
  simp_rw [hPc] at happ'
  rw [← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at happ'
  have hfle : ∫ x, f x ∂ν ≤ (∫ y, (P y).re) ^ L + Q ^ (-4 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at happ'
    linarith [(abs_le.1 happ').2]
  -- Markov
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν) (Filter.Eventually.of_forall hf0)
    hfint (Real.exp (-(δ * L)))
  have hsub : {x | (ctorHits (ctorEndo M) e τ U x : ℝ) < δ * L} ⊆
      {x | Real.exp (-(δ * L)) ≤ f x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [ctorTor_hits_eq] at hx
    have h1 : Real.exp (-∑ j, g (T j x)) ≤ f x := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => (hPx _).2.1
    have h2 : ∑ j, g (T j x) ≤ ∑ j, U.indicator (fun _ => (1 : ℝ)) (T j x) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hy : T j x ∈ U
      · rw [Set.indicator_of_mem hy]; exact (hg01 _).2
      · rw [Set.indicator_of_notMem hy, hgU _ hy]
    refine le_trans (Real.exp_le_exp.2 ?_) h1
    simp only [hT] at h2
    linarith
  have hmeas : ν.real {x | (ctorHits (ctorEndo M) e τ U x : ℝ) < δ * L} ≤
      ν.real {x | Real.exp (-(δ * L)) ≤ f x} := measureReal_mono hsub
  have hnu : ν.real {x | (ctorHits (ctorEndo M) e τ U x : ℝ) < δ * L} ≤
      Real.exp (δ * L) * ((1 - θ / 2) ^ L + Q ^ (-4 : ℝ)) := by
    have h1 : Real.exp (-(δ * L)) * ν.real {x | Real.exp (-(δ * L)) ≤ f x} ≤
        (1 - θ / 2) ^ L + Q ^ (-4 : ℝ) := by
      refine hmarkov.trans (hfle.trans ?_)
      gcongr
    have h2 : ν.real {x | Real.exp (-(δ * L)) ≤ f x} ≤
        Real.exp (δ * L) * ((1 - θ / 2) ^ L + Q ^ (-4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ * L)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    exact hmeas.trans h2
  -- the two terms
  have hG1 : 1 ≤ max GP G₂ := le_max_of_le_right (by omega)
  have hLb := ctorTor_card_le hG1 e hgap (by positivity) hdepth
  have hδL : δ * L ≤ δ + W * Real.log β := by
    have hGpos : (0 : ℝ) < (max GP G₂ : ℕ) := by exact_mod_cast hG1
    have h1 : δ * κ / Real.log β ≤ (max GP G₂ : ℕ) := by
      have := Nat.le_ceil (δ * κ / Real.log β)
      have h2 : (G₂ : ℝ) ≤ (max GP G₂ : ℕ) := by exact_mod_cast le_max_right GP G₂
      have h3 : (G₂ : ℝ) = ⌈δ * κ / Real.log β⌉₊ + 1 := by rw [hG₂]; push_cast; ring
      linarith
    rw [div_le_iff₀ hlogβ] at h1
    have h4 : δ * (κ * W / (max GP G₂ : ℕ)) ≤ W * Real.log β := by
      rw [show δ * (κ * W / (max GP G₂ : ℕ)) = W * (δ * κ) / (max GP G₂ : ℕ) by ring,
        div_le_iff₀ hGpos]
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ W by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left hLb (show 0 ≤ δ by positivity)
    linarith
  have hterm1 : Real.exp (δ * L) * (1 - θ / 2) ^ L ≤ Q ^ (-c) := by
    have h1 : (1 - θ / 2) ^ L ≤ Real.exp (-(θ / 2)) ^ L := by
      apply pow_le_pow_left₀
      · -- `1 − θ/2 ≥ 0` since `∫ Re P ≥ 0`
        linarith
      · have := Real.add_one_le_exp (-(θ / 2)); linarith
    rw [← Real.exp_nat_mul] at h1
    have h2 : Real.exp (δ * L) * (1 - θ / 2) ^ L ≤ Real.exp (-(θ / 4 * L)) := by
      calc Real.exp (δ * L) * (1 - θ / 2) ^ L ≤ Real.exp (δ * L) * Real.exp (L * -(θ / 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-(θ / 4 * L)) := by rw [← Real.exp_add, hδ]; congr 1; ring
    refine h2.trans ?_
    rw [hQ, ctorTor_rpow_neg_eq hβ0]
    apply Real.exp_le_exp.2
    have hcle : c ≤ θ * lam / (4 * Real.log β) := min_le_left _ _
    have h3 : c * W * Real.log β ≤ θ * lam / 4 * W := by
      have := mul_le_mul_of_nonneg_right hcle (show (0 : ℝ) ≤ W * Real.log β by positivity)
      have e : θ * lam / (4 * Real.log β) * (W * Real.log β) = θ * lam / 4 * W := by
        field_simp
      nlinarith
    have h4 : θ * lam / 4 * W ≤ θ / 4 * L := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ θ / 4 by positivity)
      linarith
    linarith
  have hterm2 : Real.exp (δ * L) * Q ^ (-4 : ℝ) ≤ Real.exp δ * Q ^ (-c) := by
    have h1 : Real.exp (δ * L) ≤ Real.exp δ * Q := by
      rw [hQ, ← Real.exp_log (pow_pos hβ0 W), Real.log_pow, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (δ * L) * Q ^ (-4 : ℝ) ≤ Real.exp δ * Q * Q ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp δ * Q ^ (-3 : ℝ) := by
          rw [mul_assoc]; congr 1
          rw [show (-3 : ℝ) = 1 + -4 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
      _ ≤ Real.exp δ * Q ^ (-c) :=
          mul_le_mul_of_nonneg_left (ctorTor_rpow_anti hβ W (min_le_right _ _)) (Real.exp_pos _).le
  calc ν.real {x | (ctorHits (ctorEndo M) e τ U x : ℝ) < δ * L}
      ≤ Real.exp (δ * L) * ((1 - θ / 2) ^ L + Q ^ (-4 : ℝ)) := hnu
    _ = Real.exp (δ * L) * (1 - θ / 2) ^ L + Real.exp (δ * L) * Q ^ (-4 : ℝ) := by ring
    _ ≤ Q ^ (-c) + Real.exp δ * Q ^ (-c) := add_le_add hterm1 hterm2
    _ = (1 + Real.exp δ) * Q ^ (-c) := by ring

/-- Paper: c:separated-trials, small closed bad events, generic form. -/
theorem ctorTor_trials_bad_gen {β : ℝ} (hβ : 1 < β) (M : Matrix ι ι ℤ)
    (hdom : CTorDomHyp M) (hgr : CTorGrowthHyp β M) {η κ : ℝ} (hκ : 0 < κ) (hκη : κ < η)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : Set (UnitAddTorus ι), IsClosed K → volume K ≤ ENNReal.ofReal a →
      ∃ G : ℕ, ∀ lam : ℝ, 0 < lam →
        ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
          ∀ ν : Measure (UnitAddTorus ι), IsProbabilityMeasure ν →
          CTorFourierSmall ν (β ^ W) η →
          ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
            (∀ j, (e j : ℝ) ≤ κ * W) → lam * W ≤ L → ∀ τ : Fin L → UnitAddTorus ι,
              ν.real {x | δ * L ≤ (ctorHits (ctorEndo M) e τ K x : ℝ)} ≤
                C * ((β : ℝ) ^ W) ^ (-c) := by
  have hβ0 : 0 < β := by linarith
  have hlogβ := Real.log_pos hβ
  set a : ℝ := δ / 8 with ha
  refine ⟨a, by positivity, fun K hK hKa => ?_⟩
  have hlt : volume K < ENNReal.ofReal (2 * a) :=
    hKa.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  obtain ⟨U, hKU, hUo, hUa⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) K _ hlt
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hK
    (Set.disjoint_compl_left_iff_subset.2 hKU)
  have hψint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hψle : ∫ x, ψ x ≤ 2 * a := by
    have h1 : ∫ x, ψ x ≤ ∫ x, U.indicator (1 : UnitAddTorus ι → ℝ) x := by
      refine integral_mono hψint ((integrable_const (1 : ℝ)).indicator hUo.measurableSet)
        fun x => ?_
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]; exact (hψI x).2
      · rw [Set.indicator_of_notMem hx, hψ0 hx]; rfl
    rw [integral_indicator_one hUo.measurableSet] at h1
    refine h1.trans ?_
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hUa.le
  obtain ⟨P, hPtrig, hPx⟩ := ctorTor_trig_majorant (fun x => 1 + 2 * ψ x)
    (continuous_const.add (continuous_const.mul ψ.continuous)) (show 0 < a by positivity)
  have hPre0 : ∀ y, 0 ≤ (P y).re := fun y => by
    have := (hPx y).2.1; have := (hψI y).1; linarith
  have hPint : Integrable (fun y => (P y).re) :=
    (Complex.continuous_re.comp P.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ y, (P y).re ≤ 1 + 5 * a := by
    have h1 : ∫ y, (P y).re ≤ ∫ y, (1 + 2 * ψ y + a) :=
      integral_mono hPint (((integrable_const _).add (hψint.const_mul _)).add
        (integrable_const _)) fun y => (hPx y).2.2
    have h2 : ∫ y, (1 + 2 * ψ y + a) = 1 + 2 * (∫ y, ψ y) + a := by
      rw [integral_add (f := fun y => 1 + 2 * ψ y)
        ((integrable_const _).add (hψint.const_mul _)) (integrable_const _),
        integral_add (f := fun _ => (1 : ℝ)) (integrable_const _) (hψint.const_mul _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [h2] at h1
    linarith
  have hint_nonneg : 0 ≤ ∫ y, (P y).re := integral_nonneg hPre0
  have hPc : ∫ y, P y = ((∫ y, (P y).re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hPx y).1)
  obtain ⟨GP, WP, happ⟩ := ctorTor_trials_approx_gen hβ M hdom hgr (fun _ : Fin 1 => P)
    (fun _ => hPtrig) hκ hκη
  refine ⟨GP, fun lam hlam => ?_⟩
  set c := min (3 * δ * lam / (8 * Real.log β)) 4 with hc
  refine ⟨c, 2, lt_min (by positivity) (by norm_num), WP,
    fun W hW ν hν hsmall L e hgap hdepth hL τ => ?_⟩
  set Q : ℝ := β ^ W with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  set T : Fin L → UnitAddTorus ι → UnitAddTorus ι := fun j x => (ctorEndo M)^[e j] x + τ j
    with hT
  have happ' := happ W hW ν hν hsmall L (fun _ => 0) e hgap hdepth τ
  set f : UnitAddTorus ι → ℝ := fun x => ∏ j, (P (T j x)).re with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.prod_nonneg fun j _ => hPre0 _
  have hfc : Continuous f := continuous_finsetProd _ fun j _ =>
    Complex.continuous_re.comp (P.continuous.comp
      (((ctorEndo_continuous M).iterate (e j)).add continuous_const))
  have hfint : Integrable f ν := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hcx : ∫ x, ∏ j, P ((ctorEndo M)^[e j] x + τ j) ∂ν = ((∫ x, f x ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => (hPx _).1
  rw [hcx] at happ'
  simp_rw [hPc] at happ'
  rw [← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at happ'
  have hfle : ∫ x, f x ∂ν ≤ (1 + 5 * a) ^ L + Q ^ (-4 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at happ'
    have := (abs_le.1 happ').2
    have h2 : (∫ y, (P y).re) ^ L ≤ (1 + 5 * a) ^ L := pow_le_pow_left₀ hint_nonneg hint_le L
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν) (Filter.Eventually.of_forall hf0)
    hfint (Real.exp (δ * L))
  have hsub : {x | δ * L ≤ (ctorHits (ctorEndo M) e τ K x : ℝ)} ⊆
      {x | Real.exp (δ * L) ≤ f x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [ctorTor_hits_eq] at hx
    have h1 : Real.exp (∑ j, K.indicator (fun _ => (1 : ℝ)) (T j x)) ≤ f x := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
      refine le_trans ?_ (hPx _).2.1
      by_cases hy : T j x ∈ K
      · rw [Set.indicator_of_mem hy, hψ1 hy]
        have := Real.exp_one_lt_d9
        simp only [Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem hy, Real.exp_zero]
        have := (hψI (T j x)).1
        linarith
    exact le_trans (Real.exp_le_exp.2 hx) h1
  have hnu : ν.real {x | δ * L ≤ (ctorHits (ctorEndo M) e τ K x : ℝ)} ≤
      Real.exp (-(δ * L)) * ((1 + 5 * a) ^ L + Q ^ (-4 : ℝ)) := by
    have h1 : Real.exp (δ * L) * ν.real {x | Real.exp (δ * L) ≤ f x} ≤
        (1 + 5 * a) ^ L + Q ^ (-4 : ℝ) := hmarkov.trans hfle
    have h2 : ν.real {x | Real.exp (δ * L) ≤ f x} ≤
        Real.exp (-(δ * L)) * ((1 + 5 * a) ^ L + Q ^ (-4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(δ * L))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    exact (measureReal_mono hsub (measure_ne_top ν _)).trans h2
  have hterm1 : Real.exp (-(δ * L)) * (1 + 5 * a) ^ L ≤ Q ^ (-c) := by
    have h1 : (1 + 5 * a) ^ L ≤ Real.exp (5 * a) ^ L :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (5 * a)]) L
    rw [← Real.exp_nat_mul] at h1
    have h2 : Real.exp (-(δ * L)) * (1 + 5 * a) ^ L ≤ Real.exp (-(3 * δ / 8 * L)) := by
      calc Real.exp (-(δ * L)) * (1 + 5 * a) ^ L ≤ Real.exp (-(δ * L)) * Real.exp (L * (5 * a)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-(3 * δ / 8 * L)) := by rw [← Real.exp_add, ha]; congr 1; ring
    refine h2.trans ?_
    rw [hQ, ctorTor_rpow_neg_eq hβ0]
    apply Real.exp_le_exp.2
    have hcle : c ≤ 3 * δ * lam / (8 * Real.log β) := min_le_left _ _
    have h3 : c * W * Real.log β ≤ 3 * δ * lam / 8 * W := by
      have := mul_le_mul_of_nonneg_right hcle (show (0 : ℝ) ≤ W * Real.log β by positivity)
      have e : 3 * δ * lam / (8 * Real.log β) * (W * Real.log β) = 3 * δ * lam / 8 * W := by
        field_simp
      nlinarith
    have h4 : 3 * δ * lam / 8 * W ≤ 3 * δ / 8 * L := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3 * δ / 8 by positivity)
      linarith
    linarith
  have hterm2 : Real.exp (-(δ * L)) * Q ^ (-4 : ℝ) ≤ Q ^ (-c) := by
    have h1 : Real.exp (-(δ * L)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0 : ℝ) ≤ δ * L := by positivity
      linarith
    calc Real.exp (-(δ * L)) * Q ^ (-4 : ℝ) ≤ 1 * Q ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ Q ^ (-c) := by rw [one_mul]; exact ctorTor_rpow_anti hβ W (min_le_right _ _)
  calc ν.real {x | δ * L ≤ (ctorHits (ctorEndo M) e τ K x : ℝ)}
      ≤ Real.exp (-(δ * L)) * ((1 + 5 * a) ^ L + Q ^ (-4 : ℝ)) := hnu
    _ = Real.exp (-(δ * L)) * (1 + 5 * a) ^ L + Real.exp (-(δ * L)) * Q ^ (-4 : ℝ) := by ring
    _ ≤ Q ^ (-c) + Q ^ (-c) := add_le_add hterm1 hterm2
    _ = 2 * Q ^ (-c) := by ring

end GelfondSarnak.PisotNumeration
