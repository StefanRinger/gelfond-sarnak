import GelfondSarnak.LocalLaws.RankMomMain

/-!
# The implication `PlltDigitReadoutStatement → PlltMomentInputStatement`

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner` ((cllt:pselected), "The rank
displacement", "Nonzero modes", "Grids and products") and the first display block of Section
"The common local inversion" ((cllt:pmom)).

`pllt_moment_input_of` assembles, for all large `X`:
* the smoothed resonance readout of `χ_l` (`rmom_chi_readout`, from the resonance laws of
  `PisotResidues`);
* the smoothed digit readouts (the hypothesis `PlltDigitReadoutStatement`);
* the phase bounds (`plltInnerPhase_holds`);
* (cllt:pmom) at one `X` (`rmom_moment_at`) and the absorption (`rmom_ev_final`).

Deviation from the paper: the cap constants `μ_+, σ_+²` are not used; the comparison holds for
every real `μ`. Negative inputs `v = P(n) + b` (finitely many `n`) count as failures of the
resonance readout (weight `O(1/X)`), in line with the statement's convention `v.toNat`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Filter GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotResidues
  GelfondSarnak.Targets

variable {β : ℝ} {s : ℕ}

/-- `J = 2t² + 2 ≤ H` for large `X`. -/
theorem rmom_ev_J_le_H (hβ : 1 < β) (hs : 1 ≤ s) :
    ∀ᶠ X : ℝ in atTop, 2 * innerT β s X ^ 2 + 2 ≤ innerH β s X := by
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  filter_upwards [rgrid_param_facts hβ hs, (rgrid_tendsto_innerT hβ hs).eventually
    (rmom_ev_pow 2 (Real.log β) hlβ (show 2 < 5 by norm_num))] with X hf hp
  obtain ⟨-, -, -, -, -, hu, -, -, -, -, -, hH⟩ := hf
  have h1 : Real.log β * innerT β s X ^ 5 ≤ (innerU β s X : ℝ) * Real.log β := by
    have := mul_le_mul_of_nonneg_left hu hlβ.le
    linarith
  have h2 : (innerU β s X : ℝ) * Real.log β ≤ innerH β s X := by
    rw [hH]
    have := Real.add_one_le_exp ((innerU β s X : ℝ) * Real.log β)
    linarith
  linarith

/-- `K₀ ≤ H` for large `X`. -/
theorem rmom_ev_H_ge (hβ : 1 < β) (hs : 1 ≤ s) (K₀ : ℝ) :
    ∀ᶠ X : ℝ in atTop, K₀ ≤ innerH β s X := by
  filter_upwards [rmom_ev_J_le_H hβ hs,
    (rgrid_tendsto_innerT hβ hs).eventually (eventually_ge_atTop |K₀|)] with X h1 h2
  have h3 : innerT β s X ≤ 2 * innerT β s X ^ 2 + 2 := by
    nlinarith [sq_nonneg (innerT β s X - 1 / 4)]
  linarith [le_abs_self K₀]

/-- `2w + 1 ≤ h` for large `X`. -/
theorem rmom_ev_wh (hβ : 1 < β) (hs : 1 ≤ s) :
    ∀ᶠ X : ℝ in atTop, 2 * innerW β s X + 1 ≤ innerLen β s X := by
  filter_upwards [rgrid_param_facts hβ hs, (rgrid_tendsto_innerT hβ hs).eventually
    (rmom_ev_exp 3 1 one_pos 9)] with X hf hp
  obtain ⟨-, ht0, hL, -, -, -, -, -, hw', hLh, -, -⟩ := hf
  have h9 : 0 ≤ innerT β s X ^ 9 := pow_nonneg ht0 9
  have : (2 * innerW β s X + 1 : ℕ) ≤ (innerLen β s X : ℝ) := by
    push_cast
    have : 3 * (innerT β s X ^ 9 + 1) ≤ plawL β s X := by rw [hL]; linarith
    linarith
  exact_mod_cast this

variable [Fact (IsIntegral ℤ β)]

/-- Paper: Section `cllt:pisot-inner` and (cllt:pmom): the moment comparison from the
smoothed digit readouts. -/
theorem pllt_moment_input_of (hR : PlltDigitReadoutStatement) : PlltMomentInputStatement := by
  intro β _ hP hβZ μ σsq _hcap z a c hsd P hPint hP1 hlead C₀
  have hβ : 1 < β := hP.2.1
  obtain ⟨Rd, hRL, -, hRDz, hRD₀, hc0, ha, hds⟩ := rmom_setup hP hβZ hsd
  have hDpos := calg_resonanceD_pos hP
  obtain ⟨Cβc, C, Cχ, cχ, -, hC1, hcχ, hF2⟩ := rmom_chi_readout hP hβZ Rd z hRL
    (by rw [hRDz]; exact hDpos) (by rw [hRD₀]; exact hDpos) hPint hP1 hlead
  obtain ⟨Ar, cr, Cr, Xr, hcr, hRo⟩ := hR β hP hβZ a c hds P hPint hP1 hlead C₀
  obtain ⟨⟨Ci, hCi1, hI⟩, hII⟩ := plltInnerPhase_holds β hP hβZ
  set Ar' : ℕ := ⌈|Ar|⌉₊ with hAr'
  set N' : ℕ := C + (20 * C + P.natDegree * (dimP β - 1) + 1) + (Ar' + 1) + 3 +
    (1 + (Ar' + 1)) * (dimP β - 1) with hN'
  obtain ⟨c₂, C₂, X₂, hc₂, hII'⟩ := hII P.natDegree hP1 (N' : ℝ) (Nat.cast_nonneg _)
  set C' : ℝ := max |Cχ| |Cr| with hC'
  set c' : ℝ := min cχ cr with hc'
  have hc'0 : 0 < c' := lt_min hcχ hcr
  have hC'0 : 0 ≤ C' := le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨cm, Cm, hcm, hfin⟩ := rmom_ev_final hβ hP1 μ (C := C') (c := c') (C₂ := |C₂|)
    (c₂ := c₂) (Ci := Ci) hC'0 hc'0 (abs_nonneg _) hc₂ (by linarith) Ar'
    (C + 2 * (20 * C + P.natDegree * (dimP β - 1) + 1) * (P.natDegree * (dimP β - 1)))
    (2 + (1 + (Ar' + 1)) * (dimP β - 1))
  have hlc : 0 < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hev : ∀ᶠ X : ℝ in atTop, ∀ (ps : Bool) (b : ℕ), (b : ℝ) ≤ C₀ * X ^ P.natDegree →
      PlltMomentHyp β P.natDegree (resonanceD β) μ cm Cm ps X (fun n => z (intEval P n + b))
        (fun n => plltInnerSum β P.natDegree X a (intEval P n + b) -
          μ * plawL β P.natDegree X) := by
    filter_upwards [hF2, eventually_ge_atTop (max (max Xr X₂) 2), hfin,
      rmom_ev_H_two hβ hP1, rmom_ev_J_le_H hβ hP1,
      rmom_ev_H_ge hβ hP1 (max (Ci * (P.leadingCoeff : ℝ) / c)
        (c * Ci / ((P.leadingCoeff : ℝ) * β))),
      rmom_ev_wh hβ hP1, rgrid_param_facts hβ hP1] with X hF2X hXge hfinX hH2 hJH hHK hwh hpf
    intro ps b hb l j _hl hj
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hXge
    have hXr : Xr ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXge
    have hX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXge
    have : Fact (2 ≤ X) := ⟨hX2⟩
    obtain ⟨-, -, hL, -⟩ := hpf
    have hL0 : 0 ≤ plawL β P.natDegree X := by rw [hL]; exact (Real.exp_pos _).le
    have hH1 : 1 ≤ innerH β P.natDegree X := by linarith
    have hH0 : 0 < innerH β P.natDegree X := by linarith
    -- `C H^{−c} ≤ C'H^{−c'}`
    have hbd : ∀ {C₁ c₁ : ℝ}, |C₁| ≤ C' → c' ≤ c₁ →
        C₁ * innerH β P.natDegree X ^ (-c₁) ≤ C' * innerH β P.natDegree X ^ (-c') := by
      intro C₁ c₁ hC₁ hc₁
      exact mul_le_mul ((le_abs_self _).trans hC₁)
        (Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg hc₁))
        (Real.rpow_nonneg hH0.le _) hC'0
    obtain ⟨hT1, hTH, hA⟩ := hF2X
    obtain ⟨Aχ, hA1, hχt, hεχ⟩ := hA ps b l
    rw [hRDz] at hεχ
    have hεχ' := hεχ.trans (hbd (le_max_left _ _) (min_le_left _ _))
    -- the readout coefficients
    have hcoefE : ∀ i, ∃ coef : (Fin (dimP β) → ℤ) → ℂ,
        innerW β P.natDegree X ≤ i → i + innerW β P.natDegree X < innerLen β P.natDegree X →
        ∑ k ∈ torusBox ⌈innerH β P.natDegree X ^ Ar⌉₊, ‖coef k‖ ≤
            innerH β P.natDegree X ^ Ar ∧
        (∀ q, ‖trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ coef q‖ ≤ ⌊β⌋₊) ∧
        plawMean ps X (fun n => ‖((a (intEval P n + b).toNat i : ℕ) : ℂ) -
          trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ coef
            (torPt β (i + 2 * innerU β P.natDegree X) (((intEval P n + b : ℤ) : ℝ) / c))‖) ≤
          C' * innerH β P.natDegree X ^ (-c') ∧
        IntegrableOn (fun x : ℝ => ‖((digitAt β x i : ℕ) : ℂ) -
          trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ coef
            (torPt β (i + 2 * innerU β P.natDegree X) x)‖)
          (Set.Ico 0 (β ^ innerLen β P.natDegree X)) ∧
        modelMean β (innerLen β P.natDegree X) (fun x => ‖((digitAt β x i : ℕ) : ℂ) -
          trigEval β ⌈innerH β P.natDegree X ^ Ar⌉₊ coef
            (torPt β (i + 2 * innerU β P.natDegree X) x)‖) ≤
          C' * innerH β P.natDegree X ^ (-c') := by
      intro i
      by_cases hi : innerW β P.natDegree X ≤ i ∧
          i + innerW β P.natDegree X < innerLen β P.natDegree X
      · obtain ⟨coef, h1, h2, h3, h4, h5⟩ := hRo X hXr i hi.1 hi.2
        exact ⟨coef, fun _ _ => ⟨h1, h2,
          (h3 ps b hb).trans (hbd (le_max_right _ _) (min_le_right _ _)), h4,
          h5.trans (hbd (le_max_right _ _) (min_le_right _ _))⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
    choose coefF hcoefF using hcoefE
    have hcoef : ∀ i ∈ Ico (innerW β P.natDegree X)
        (innerLen β P.natDegree X - innerW β P.natDegree X), _ := fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      exact hcoefF i h1 (by omega)
    -- the phase bound at `X`
    have hp : innerH β P.natDegree X ^ (N' : ℝ) = innerH β P.natDegree X ^ N' :=
      Real.rpow_natCast _ _
    have hIIX : ∀ (T₁ : ℕ) (q : ℤ) (k : Fin (dimP β - 1) → ℤ) (lam : ℝ) (Q : Polynomial ℝ),
        1 ≤ T₁ → (T₁ : ℝ) ≤ innerH β P.natDegree X ^ N' →
        (∀ p, (|k p| : ℝ) ≤ innerH β P.natDegree X ^ N') →
        (β ^ innerLen β P.natDegree X)⁻¹ * β ^ innerW β P.natDegree X *
            (innerH β P.natDegree X ^ N')⁻¹ ≤ |lam| →
        |lam| ≤ (β ^ innerW β P.natDegree X)⁻¹ * innerH β P.natDegree X ^ N' →
        Q.natDegree ≤ P.natDegree →
        Q.coeff P.natDegree = lam + ((∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1)) + q) / T₁ →
        ‖plawExpect ps X (fun n => e (Q.eval (n : ℝ)))‖ ≤
          |C₂| * Real.exp (-c₂ * innerW β P.natDegree X) := by
      intro T₁ q k lam Q h1 h2 h3 h4 h5 h6 h7
      have := hII' X hX₂ T₁ q k lam Q h1 (by rw [hp]; exact h2) (fun p => by rw [hp]; exact h3 p)
        (by rw [hp]; exact h4) (by rw [hp]; exact h5) h6 h7 ps
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    -- `j ≤ J`
    have hjJ : (j : ℝ) ≤ 2 * innerT β P.natDegree X ^ 2 + 2 := by
      have h1 : (⌈innerT β P.natDegree X ^ 2⌉₊ : ℝ) < innerT β P.natDegree X ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (j : ℝ) ≤ 2 * (⌈innerT β P.natDegree X ^ 2⌉₊ : ℝ) := by exact_mod_cast hj
      linarith
    have hAr : Ar ≤ (Ar' : ℝ) := (le_abs_self Ar).trans (Nat.le_ceil _)
    exact (rmom_moment_at hP hPint hP1 ha hc0 hlc X hL0 hH2 hwh μ ps b l j
      (fun n => z (intEval P n + b)) hT1 hTH hC1 Aχ hA1 hχt hC'0 hεχ' hAr coefF hcoef hCi1 hI
      (N' := N') (abs_nonneg _) hIIX le_rfl (hjJ.trans hJH)
      (le_trans (le_max_left _ _) hHK) (le_trans (le_max_right _ _) hHK)).trans (hfinX j hjJ)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hev
  exact ⟨cm, Cm, X₀, hcm, fun X hX ps b hb => hX₀ X hX ps b hb⟩

end GelfondSarnak.LocalLaws
