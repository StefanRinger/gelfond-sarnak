import GelfondSarnak.LocalLaws.OstLocalLaw

/-!
# Replacing `M_L, V_L` (Paragraph "Period constants", addition)

Paper, `cllt:ostrowski-laws`, Paragraph "Period constants": "Either linear expression may
replace its coefficient in (cllt:o-gauss). […] The change in (cllt:o-small) is `O(|t|)`."

For replacements `M', V'` within a fixed distance `C₁` of `M_L, V_L`:
* (cllt:o-small) changes by `|e(M_Lt) − e(M't)| + |e^{−2π²V_Lt²} − e^{−2π²V't²}| ≤
  (2πC₁ + π²C₁)|t|` (`ost_perturb_pt`);
* (cllt:o-gauss) with `M', V'`: the proof of `ostLocalLaw_holds` again, with `m = M'`,
  `Σ = V'` in `a:lattice-inversion` (the central hypothesis is the perturbed small arc;
  `V' ≍ L` for large `L`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

theorem ost_exp_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hmono : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h1 := Real.add_one_le_exp (-(y - x))
  have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hex0 : 0 < Real.exp (-x) := Real.exp_pos _
  have h0 : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have := Real.exp_le_one_iff.mpr (show -(y - x) ≤ 0 by linarith)
    linarith
  have h2 : Real.exp (-x) * (1 - Real.exp (-(y - x))) = Real.exp (-x) - Real.exp (-y) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -x + -(y - x) = -y by ring]
  have h3 : Real.exp (-x) * (1 - Real.exp (-(y - x))) ≤ 1 * (y - x) :=
    mul_le_mul hex (by linarith) h0 zero_le_one
  linarith

/-- The pointwise change of the small-arc main term. -/
theorem ost_perturb_pt {φ ρ : ℂ} {M V M' V' C₁ t E : ℝ} (hρ : ‖ρ‖ ≤ 1) (hM : |M' - M| ≤ C₁)
    (hV : |V' - V| ≤ C₁) (hV0 : 0 ≤ V) (hV0' : 0 ≤ V') (ht : |t| ≤ 1 / 2)
    (h : ‖φ - ρ * eR (M * t) * (Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) : ℂ)‖ ≤ E) :
    ‖φ - ρ * eR (M' * t) * (Real.exp (-(2 * Real.pi ^ 2 * V' * t ^ 2)) : ℂ)‖ ≤
      E + (2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * |t| := by
  set g := Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) with hg
  set g' := Real.exp (-(2 * Real.pi ^ 2 * V' * t ^ 2)) with hg'
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hg1 : ‖(g : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ 2 * Real.pi ^ 2 * V * t ^ 2 := by positivity
    linarith
  have hd1 : ‖eR (M * t) - eR (M' * t)‖ ≤ 2 * Real.pi * C₁ * |t| := by
    have he : eR (M * t) - eR (M' * t) = eR (M' * t) * (eR ((M - M') * t) - 1) := by
      rw [mul_sub, ← ost_eR_add, mul_one]
      congr 2
      ring
    rw [he, norm_mul, ost_eR_norm, one_mul]
    refine (ost_norm_eR_sub_one _).trans ?_
    rw [abs_mul, abs_sub_comm]
    have := mul_le_mul_of_nonneg_right hM ht0
    nlinarith [Real.pi_pos]
  have hd2 : ‖((g - g' : ℝ) : ℂ)‖ ≤ Real.pi ^ 2 * C₁ * |t| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (ost_exp_lip (by positivity) (by positivity)).trans ?_
    rw [show 2 * Real.pi ^ 2 * V * t ^ 2 - 2 * Real.pi ^ 2 * V' * t ^ 2 =
      (2 * Real.pi ^ 2 * t ^ 2) * (V - V') by ring, abs_mul, abs_of_nonneg (by positivity),
      abs_sub_comm]
    have ht2 : t ^ 2 ≤ |t| / 2 := by
      rw [← sq_abs]
      nlinarith
    have hC0 : 0 ≤ C₁ := (abs_nonneg _).trans hV
    calc 2 * Real.pi ^ 2 * t ^ 2 * |V' - V| ≤ 2 * Real.pi ^ 2 * (|t| / 2) * C₁ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hV (abs_nonneg _)
          positivity
      _ = Real.pi ^ 2 * C₁ * |t| := by ring
  have key : φ - ρ * eR (M' * t) * (g' : ℂ) = (φ - ρ * eR (M * t) * (g : ℂ)) +
      ρ * ((eR (M * t) - eR (M' * t)) * (g : ℂ) + eR (M' * t) * ((g - g' : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  have hb : ‖ρ * ((eR (M * t) - eR (M' * t)) * (g : ℂ) + eR (M' * t) * ((g - g' : ℝ) : ℂ))‖ ≤
      (2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * |t| := by
    rw [norm_mul]
    have h1 : ‖(eR (M * t) - eR (M' * t)) * (g : ℂ) + eR (M' * t) * ((g - g' : ℝ) : ℂ)‖ ≤
        2 * Real.pi * C₁ * |t| + Real.pi ^ 2 * C₁ * |t| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        calc ‖eR (M * t) - eR (M' * t)‖ * ‖(g : ℂ)‖ ≤ (2 * Real.pi * C₁ * |t|) * 1 :=
              mul_le_mul hd1 hg1 (norm_nonneg _) ((norm_nonneg _).trans hd1)
          _ = 2 * Real.pi * C₁ * |t| := mul_one _
      · rw [norm_mul, ost_eR_norm, one_mul]
        exact hd2
    calc ‖ρ‖ * ‖(eR (M * t) - eR (M' * t)) * (g : ℂ) + eR (M' * t) * ((g - g' : ℝ) : ℂ)‖
        ≤ 1 * (2 * Real.pi * C₁ * |t| + Real.pi ^ 2 * C₁ * |t|) :=
          mul_le_mul hρ h1 (norm_nonneg _) zero_le_one
      _ = (2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * |t| := by ring
  linarith

/-- The perturbed small arc: (cllt:o-small) with `M', V'` within `C₁` of `M_L, V_L`. -/
theorem ost_perturb_small (a : ℕ → ℕ) (A : ℕ) (hb : Bounded a A) (hdens : DensityCondition a A)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (C₀ : ℝ) (hC₀ : 0 < C₀) (j₀ : ℕ) (rS sS : ℤ)
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ c' C X₀ : ℝ, 0 < c' ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
      ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ M' V' : ℝ,
        |M' - ostWordMean a (ostCut a P.natDegree X)| ≤ C₁ →
        |V' - ostWordVar a (ostCut a P.natDegree X)| ≤ C₁ →
        ∀ j : ℕ, j < dAlpha a A → ∀ t : ℝ, |t| ≤ 1 / (2 * (dAlpha a A : ℝ)) →
          ‖ostPhi a P b prime X ((j : ℝ) / dAlpha a A + t) -
              ostRhoHat a A P b j₀ rS sS prime X j * eR (M' * t) *
                (Real.exp (-(2 * Real.pi ^ 2 * V' * t ^ 2)) : ℂ)‖ ≤
            C * (|t| * Real.log (ostCut a P.natDegree X) ^ 8 +
              if j = 0 then 0 else Real.exp (-(c' * Real.log (ostCut a P.natDegree X) ^ 2))) := by
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  have hd0 : (0 : ℝ) < dAlpha a A := by exact_mod_cast hd1
  obtain ⟨c', Cs, Xs, hc', hsm⟩ :=
    ostSmallArc_holds a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  obtain ⟨cV, CV, hcV, LV, hMV⟩ := ostMeanVarOrder_holds a A hb
  obtain ⟨L₁, hL₁⟩ := ost_local_eventually (le_refl (1 : ℝ)) hc' (div_pos hcV (by linarith :
    (0 : ℝ) < C₁ + 1)) hd1 LV
  obtain ⟨X₂, hX₂3, hX₂⟩ := ost_cut_large hb hP1 L₁
  refine ⟨c', |Cs| + 2 * Real.pi * C₁ + Real.pi ^ 2 * C₁, max Xs X₂, hc',
    fun prime X hX b hbX M' V' hM' hV' j hj t ht => ?_⟩
  have hXs : Xs ≤ X := le_trans (le_max_left _ _) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have h := hsm prime X hXs b hbX j hj t ht
  have hLL := hX₂ X hXX₂
  clear hsm hX₂
  generalize hLdef : ostCut a P.natDegree X = L at hLL h hM' hV' ⊢
  obtain ⟨-, hLV, hy1, -, -, hcVL⟩ := hL₁ L hLL
  obtain ⟨-, -, hVL, -⟩ := hMV L hLV
  have hVC : C₁ ≤ ostWordVar a L := by
    have h1 : cV / (C₁ + 1) * L ≤ cV * L := by
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have : cV / (C₁ + 1) ≤ cV := div_le_self hcV.le (by linarith)
      exact mul_le_mul_of_nonneg_right this hL0
    have h2 : C₁ + 1 ≤ cV * L := by
      have := hcVL
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at this
      linarith
    linarith
  have hV0 : 0 ≤ ostWordVar a L := le_trans hC₁ hVC
  have hV0' : 0 ≤ V' := by
    have := (abs_le.mp hV').1
    linarith
  have ht2 : |t| ≤ 1 / 2 := ht.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ dAlpha a A := by exact_mod_cast hd1
    linarith)
  have hρ := ost_rhoHat_norm_le hb P b j₀ rS sS prime X j
  refine (ost_perturb_pt hρ hM' hV' hV0 hV0' ht2 h).trans ?_
  have hy8 : 1 ≤ Real.log L ^ 8 := one_le_pow₀ hy1
  have hite0 : 0 ≤ (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2))) := by
    split_ifs <;> positivity
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hX0 : 0 ≤ |t| * Real.log L ^ 8 +
      (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2))) := by positivity
  have h1 : Cs * (|t| * Real.log L ^ 8 +
      (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2)))) ≤
      |Cs| * (|t| * Real.log L ^ 8 +
      (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hX0
  have hB0 : 0 ≤ 2 * Real.pi * C₁ + Real.pi ^ 2 * C₁ := by positivity
  have h2 : (2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * |t| ≤
      (2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * (|t| * Real.log L ^ 8 +
      (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2)))) := by
    apply mul_le_mul_of_nonneg_left _ hB0
    have : |t| ≤ |t| * Real.log L ^ 8 := le_mul_of_one_le_right ht0 hy8
    linarith
  have h3 : (|Cs| + 2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * (|t| * Real.log L ^ 8 +
      (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2)))) =
      |Cs| * (|t| * Real.log L ^ 8 +
        (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2)))) +
      (2 * Real.pi * C₁ + Real.pi ^ 2 * C₁) * (|t| * Real.log L ^ 8 +
        (if j = 0 then (0 : ℝ) else Real.exp (-(c' * Real.log L ^ 2)))) := by ring
  rw [h3]
  linarith

/-- The perturbed local law: (cllt:o-gauss) with `M', V'` within `C₁` of `M_L, V_L`. -/
theorem ost_perturb_local (a : ℕ → ℕ) (A : ℕ) (hb : Bounded a A) (hdens : DensityCondition a A)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (C₀ : ℝ) (hC₀ : 0 < C₀) (j₀ : ℕ) (rS sS : ℤ)
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C X₀ : ℝ, ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
      ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree → ∀ M' V' : ℝ,
        |M' - ostWordMean a (ostCut a P.natDegree X)| ≤ C₁ →
        |V' - ostWordVar a (ostCut a P.natDegree X)| ≤ C₁ → ∀ k : ℤ,
          |ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) = k) -
              (dAlpha a A : ℝ) * ostRho a A P b j₀ rS sS prime X k * ostGauss M' V' k| ≤
            C * Real.log (ostCut a P.natDegree X) ^ 9 / (ostCut a P.natDegree X : ℝ) := by
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  have hd0 : (0 : ℝ) < dAlpha a A := by exact_mod_cast hd1
  obtain ⟨cφ, Cφ, Xφ, hcφ, hφ⟩ := ostPhiBound_holds a A hb hdens P hPint hP1 hlead
  obtain ⟨c₁, C₁c, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb P.natDegree hP1
  obtain ⟨cV, CV, hcV, LV, hMV⟩ := ostMeanVarOrder_holds a A hb
  obtain ⟨c', Cs, Xs, hc', hsm⟩ :=
    ost_perturb_small a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC C₁ hC₁
  obtain ⟨C₁', hC₁'⟩ : ∃ x : ℝ, x = max C₁c 1 := ⟨_, rfl⟩
  have hC₁'1 : 1 ≤ C₁' := hC₁' ▸ le_max_right _ _
  have hC₁C₁' : C₁c ≤ C₁' := hC₁' ▸ le_max_left _ _
  have hC₁'0 : 0 < C₁' := by linarith
  obtain ⟨Alat, hAlat⟩ : ∃ x : ℝ, x = |Cφ| + 2 * |Cs| + 1 := ⟨_, rfl⟩
  have hAlat0 : 0 < Alat := by rw [hAlat]; positivity
  have hAφ : |Cφ| ≤ Alat := by rw [hAlat]; have := abs_nonneg Cs; linarith
  have hAcen : 2 * |Cs| ≤ Alat := by rw [hAlat]; have := abs_nonneg Cφ; linarith
  have hCV1 : 0 < max CV 1 + C₁ := by
    have : (1 : ℝ) ≤ max CV 1 := le_max_right _ _
    linarith
  obtain ⟨K₀, hK₀⟩ := latticeInversion_holds 1 le_rfl (ostDm1 (dAlpha a A)) (fun _ => hd1)
    (cV / 2) (max CV 1 + C₁) Alat 7 (cφ / C₁') 1 (by positivity) hCV1 hAlat0 (by norm_num)
    (by positivity) one_pos
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = max K₀ 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ le_max_right _ _
  obtain ⟨Cerr, hCerr⟩ := hK₀ K (hK ▸ le_max_left _ _)
  obtain ⟨L₁, hL₁⟩ := ost_local_eventually hK1 hc' (div_pos hcV (by linarith :
    (0 : ℝ) < 2 * (C₁ + 1))) hd1 LV
  obtain ⟨X₂, hX₂3, hX₂⟩ := ost_cut_large hb hP1 L₁
  refine ⟨|Cerr| * (K ^ 2 + K + 1) + (dAlpha a A : ℝ) * |Cs|,
    max (max Xφ X₁) (max Xs X₂), fun prime X hX b hbX M' V' hM' hV' k => ?_⟩
  have hXφ : Xφ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXXs : Xs ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := le_trans hX₂3 hXX₂
  have hLL := hX₂ X hXX₂
  obtain ⟨-, -, -, hL2⟩ := hcut X hXX₁
  have hsmX : ∀ j : ℕ, j < dAlpha a A → ∀ t : ℝ, |t| ≤ 1 / (2 * (dAlpha a A : ℝ)) → _ :=
    fun j hj t ht => hsm prime X hXXs b hbX M' V' hM' hV' j hj t ht
  have hφX : ∀ t : ℝ, _ := fun t => hφ prime X hXφ b t
  clear hsm hφ hcut hX₂
  generalize hLdef : ostCut a P.natDegree X = L at hLL hL2 hsmX hφX hM' hV' ⊢
  obtain ⟨hL3, hLV, hy1, hTd, hcy, hcVL⟩ := hL₁ L hLL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hNpos : 0 < (ostSample prime X).card := ostSample_card_pos prime (by linarith)
  have := ost_smp_prob hNpos
  have hνuniv : (ostSmp (ostSample prime X)) Set.univ ≤ 1 := by rw [measure_univ]
  obtain ⟨-, -, hVL, hVU⟩ := hMV L hLV
  have hcVL2 : C₁ + 1 ≤ cV / 2 * L := by
    have := hcVL
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at this
    linarith
  have hV'lo : cV / 2 * L ≤ V' := by
    have := (abs_le.mp hV').1
    linarith
  have hV'hi : V' ≤ (max CV 1 + C₁) * L := by
    have := (abs_le.mp hV').2
    have h1 : CV * L ≤ max CV 1 * L := mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le
    have h2 : C₁ ≤ C₁ * L := le_mul_of_one_le_right hC₁ hL1
    linarith
  have hV'1 : 1 ≤ V' := by linarith
  have hV'pos : 0 < V' := by linarith
  have hLX : (L : ℝ) ≤ C₁' * Real.log X :=
    hL2.trans (mul_le_mul_of_nonneg_right hC₁C₁' (Real.log_nonneg (by linarith)))
  have hoff := latticeTorusOffCentre_holds 1 le_rfl (ostDm1 (dAlpha a A)) (fun _ => hd1) ℕ
    (ostSmp (ostSample prime X)) (ostSvec a P b) (measurable_of_countable _) Alat 7 (cφ / C₁')
    (L : ℝ) (by positivity) hL0
    (fun t i => ost_offCentre_full a A P b prime L (by linarith) hcφ hC₁'0 hLX hAφ hφX t i)
  have hsigbd : ∀ x : Fin 1 → ℝ, cV / 2 * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (ostSig V' *ᵥ x) ∧
      x ⬝ᵥ (ostSig V' *ᵥ x) ≤ (max CV 1 + C₁) * L * (∑ i, x i ^ 2) := by
    intro x
    rw [ost_sig_quad, Fin.sum_univ_one]
    have hx := sq_nonneg (x 0)
    exact ⟨mul_le_mul_of_nonneg_right hV'lo hx, mul_le_mul_of_nonneg_right hV'hi hx⟩
  have hδ0 : 0 ≤ Real.exp (-(c' * Real.log L ^ 2)) := (Real.exp_pos _).le
  have hinv := hCerr (L : ℝ) hL3r ℕ (ostSmp (ostSample prime X)) hνuniv (ostSvec a P b)
    (measurable_of_countable _) (ostCentre M') (ostSig V')
    (ost_sig_symm _) hsigbd (Real.log L ^ 8) (Real.exp (-(c' * Real.log L ^ 2)))
    (by positivity) hδ0 (fun r t ht => hoff r t ht)
    (fun r t ht => ost_central_hyp hb P b j₀ rS sS prime X L hV'pos.le hTd hAcen hsmX r t ht)
    (fun _ => k)
  rw [ost_pointMass_eq, ost_latMass_eq, ost_latGaussMain_eq hV'pos] at hinv
  have hRM := ost_resmass_of hb P b j₀ rS sS prime X
    (E := |Cs| * Real.exp (-(c' * Real.log L ^ 2)))
    (fun j hj => by
      have h := hsmX j hj 0 (by rw [abs_zero]; positivity)
      rw [add_zero] at h
      exact ost_small_at_zero h hδ0) k
  have hyL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hδL : Real.exp (-(c' * Real.log L ^ 2)) ≤ 1 / L := by
    rw [show (1 : ℝ) / L = Real.exp (-Real.log L) by
      rw [Real.exp_neg, Real.exp_log hL0, one_div]]
    apply Real.exp_le_exp.mpr
    have : Real.log L ≤ c' * Real.log L ^ 2 := by
      have hy0 : 0 ≤ Real.log L := by linarith
      calc Real.log L = 1 * Real.log L := (one_mul _).symm
        _ ≤ (c' * Real.log L) * Real.log L := mul_le_mul_of_nonneg_right hcy hy0
        _ = c' * Real.log L ^ 2 := by ring
    linarith
  exact ost_local_arith hL0 hy1 hyL (by linarith) hδ0 hδL hd0.le
    (ost_gauss_nonneg _ _ _) (ost_gauss_le_one hV'1 _) hinv rfl hRM

/-- Paper: `cllt:ostrowski-laws`, Paragraph "Period constants": `M_L, V_L` may be replaced by
any `M', V'` within a fixed distance `C₁` (in particular by the linear expressions of
`OstPeriodConstantsStatement`) in (cllt:o-gauss) and (cllt:o-small). -/
theorem ostPerturb_holds : OstPerturbStatement := by
  intro a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC C₁ hC₁
  obtain ⟨c', Cs, Xs, hc', hsm⟩ :=
    ost_perturb_small a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC C₁ hC₁
  obtain ⟨Cl, Xl, hloc⟩ :=
    ost_perturb_local a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC C₁ hC₁
  refine ⟨c', max Cl Cs, max Xs Xl, hc', fun prime X hX b hbX M' V' hM' hV' => ⟨fun k => ?_,
    fun j hj t ht => ?_⟩⟩
  · refine (hloc prime X (le_trans (le_max_right _ _) hX) b hbX M' V' hM' hV' k).trans ?_
    have h0 : 0 ≤ Real.log (ostCut a P.natDegree X) ^ 9 / (ostCut a P.natDegree X : ℝ) := by
      have : 0 ≤ Real.log (ostCut a P.natDegree X) := by
        rcases Nat.eq_zero_or_pos (ostCut a P.natDegree X) with h | h
        · rw [h]; simp
        · exact Real.log_nonneg (by exact_mod_cast h)
      positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  · refine (hsm prime X (le_trans (le_max_left _ _) hX) b hbX M' V' hM' hV' j hj t ht).trans ?_
    have h0 : 0 ≤ |t| * Real.log (ostCut a P.natDegree X) ^ 8 + if j = 0 then (0 : ℝ) else
        Real.exp (-(c' * Real.log (ostCut a P.natDegree X) ^ 2)) := by
      have : 0 ≤ (if j = 0 then (0 : ℝ) else
          Real.exp (-(c' * Real.log (ostCut a P.natDegree X) ^ 2))) := by
        split_ifs <;> positivity
      have : 0 ≤ Real.log (ostCut a P.natDegree X) ^ 8 := by positivity
      positivity
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) h0

end GelfondSarnak.LocalLaws
