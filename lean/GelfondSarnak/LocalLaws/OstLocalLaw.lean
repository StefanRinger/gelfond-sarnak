import GelfondSarnak.LocalLaws.OstLocalLawA

/-!
# (cllt:o-gauss)

Paper, `cllt:o-llt`, (cllt:o-gauss): uniformly for integers `k` and shifts `0 ≤ b ≤ C₀X^s`,
`Pr(z(V) = k) = dρ_X(k) exp(−(k − M_L)²/(2V_L))/√(2πV_L) + O((log L)^9/L)`.

Proof as in the paper (Paragraph "Completion of the local law"): Lemma `a:lattice-inversion`
(`latticeInversion_holds`) in dimension one with `D = d`, `w = (log L)^8`,
`δ = exp(−c'(log L)²)` and `M = 1`; the off-centre hypothesis comes from (cllt:o-phibound)
through the full-torus observation (`latticeTorusOffCentre_holds`), the central one from
(cllt:o-small) (`ost_central_hyp`); the residue mass `ν(z ≡ k)` is replaced by `ρ_X(k)` with
`ost_resmass_of`. The errors are `wT² = K²(log L)^9/L`, `δT ≤ K/L`, `L^{−1}` and `dδ ≤ d/L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

theorem ost_local_eventually {K c' cV : ℝ} (hK : 1 ≤ K) (hc' : 0 < c') (hcV : 0 < cV) {d : ℕ}
    (hd : 1 ≤ d) (LV : ℕ) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → 3 ≤ L ∧ LV ≤ L ∧ 1 ≤ Real.log L ∧
      K * Real.sqrt (Real.log L / L) ≤ 1 / (2 * (d : ℝ)) ∧ 1 ≤ c' * Real.log L ∧
      1 ≤ cV * L := by
  obtain ⟨L₁, hL₁⟩ := ost_small_eventually (CF := 0) hK one_pos le_rfl hd
    (max (max LV 3) (max ⌈Real.exp (1 / c')⌉₊ ⌈1 / cV⌉₊))
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨hL₂, -, hy1, hTd, -, -⟩ := hL₁ L hL
  have h3 : 3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₂
  have hLV : LV ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₂
  have he : ⌈Real.exp (1 / c')⌉₊ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL₂
  have hv : ⌈1 / cV⌉₊ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL₂
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨h3, hLV, hy1, hTd, ?_, ?_⟩
  · have h1 : Real.exp (1 / c') ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast he)
    have h2 : 1 / c' ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact h1
    rw [div_le_iff₀ hc'] at h2
    linarith
  · have h1 : 1 / cV ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hv)
    rw [div_le_iff₀ hcV] at h1
    linarith

/-- The final arithmetic of (cllt:o-gauss). -/
theorem ost_local_arith {Pt Gm Pm ρ G y L K Cerr δ Cs d : ℝ} (hL : 0 < L) (hy1 : 1 ≤ y)
    (hyL : y ≤ L) (hK : 0 ≤ K) (hδ0 : 0 ≤ δ) (hδL : δ ≤ 1 / L) (hd : 0 ≤ d) (hG0 : 0 ≤ G)
    (hG1 : G ≤ 1)
    (hinv : |Pt - Gm| ≤ Cerr * (y ^ 8 * (K * Real.sqrt (y / L)) ^ (1 + 1) +
      δ * (K * Real.sqrt (y / L)) ^ 1 + L ^ (-(1 : ℝ))))
    (hGm : Gm = d * Pm * G) (hPm : |Pm - ρ| ≤ |Cs| * δ) :
    |Pt - d * ρ * G| ≤ (|Cerr| * (K ^ 2 + K + 1) + d * |Cs|) * y ^ 9 / L := by
  have hy0 : 0 ≤ y := by linarith
  have hyL' : 0 ≤ y / L := div_nonneg hy0 hL.le
  have hs1 : Real.sqrt (y / L) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hyL)
  have hs0 : 0 ≤ Real.sqrt (y / L) := Real.sqrt_nonneg _
  have hT2 : (K * Real.sqrt (y / L)) ^ (1 + 1) = K ^ 2 * (y / L) := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, mul_pow, Real.sq_sqrt hyL']
  have hT1 : (K * Real.sqrt (y / L)) ^ 1 ≤ K := by
    rw [pow_one]
    calc K * Real.sqrt (y / L) ≤ K * 1 := mul_le_mul_of_nonneg_left hs1 hK
      _ = K := mul_one K
  have hT0 : 0 ≤ (K * Real.sqrt (y / L)) ^ 1 := by positivity
  have hLm : L ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one, one_div]
  have hy9 : 1 ≤ y ^ 9 := one_le_pow₀ hy1
  set u := y ^ 9 / L with hu
  have hu1 : 1 / L ≤ u := by rw [hu]; exact div_le_div_of_nonneg_right hy9 hL.le
  have hu0 : 0 ≤ 1 / L := by positivity
  have hB0 : 0 ≤ y ^ 8 * (K * Real.sqrt (y / L)) ^ (1 + 1) + δ * (K * Real.sqrt (y / L)) ^ 1 +
      L ^ (-(1 : ℝ)) := by
    rw [hLm]; positivity
  have hB : y ^ 8 * (K * Real.sqrt (y / L)) ^ (1 + 1) + δ * (K * Real.sqrt (y / L)) ^ 1 +
      L ^ (-(1 : ℝ)) ≤ (K ^ 2 + K + 1) * u := by
    rw [hT2, hLm]
    have h1 : y ^ 8 * (K ^ 2 * (y / L)) = K ^ 2 * u := by rw [hu]; ring
    have h2 : δ * (K * Real.sqrt (y / L)) ^ 1 ≤ K * u := by
      calc δ * (K * Real.sqrt (y / L)) ^ 1 ≤ (1 / L) * K := mul_le_mul hδL hT1 hT0 hu0
        _ ≤ u * K := mul_le_mul_of_nonneg_right hu1 hK
        _ = K * u := mul_comm _ _
    rw [h1]
    nlinarith
  have hE1 : |Pt - Gm| ≤ |Cerr| * ((K ^ 2 + K + 1) * u) := by
    refine hinv.trans ?_
    calc Cerr * _ ≤ |Cerr| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
      _ ≤ |Cerr| * ((K ^ 2 + K + 1) * u) := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  have hE2 : |Gm - d * ρ * G| ≤ d * |Cs| * u := by
    rw [hGm, show d * Pm * G - d * ρ * G = d * G * (Pm - ρ) by ring, abs_mul, abs_mul,
      abs_of_nonneg hd, abs_of_nonneg hG0]
    have h1 : |Cs| * δ ≤ |Cs| * u := mul_le_mul_of_nonneg_left (hδL.trans hu1) (abs_nonneg _)
    calc d * G * |Pm - ρ| ≤ d * 1 * (|Cs| * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG1 hd) (hPm.trans h1) (abs_nonneg _)
            (by positivity)
      _ = d * |Cs| * u := by ring
  have h := abs_sub_le Pt Gm (d * ρ * G)
  have hfin : (|Cerr| * (K ^ 2 + K + 1) + d * |Cs|) * y ^ 9 / L =
      |Cerr| * ((K ^ 2 + K + 1) * u) + d * |Cs| * u := by rw [hu]; ring
  rw [hfin]
  linarith

/-- Paper: `cllt:o-llt`, (cllt:o-gauss): uniformly for integers `k` and shifts
`0 ≤ b ≤ C₀X^s`, on either sample,
`Pr(z(V) = k) = dρ_X(k) exp(−(k − M_L)²/(2V_L))/√(2πV_L) + O((log L)^9/L)`. -/
theorem ostLocalLaw_holds : OstLocalLawStatement := by
  intro a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  have hd0 : (0 : ℝ) < dAlpha a A := by exact_mod_cast hd1
  obtain ⟨cφ, Cφ, Xφ, hcφ, hφ⟩ := ostPhiBound_holds a A hb hdens P hPint hP1 hlead
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb P.natDegree hP1
  obtain ⟨cV, CV, hcV, LV, hMV⟩ := ostMeanVarOrder_holds a A hb
  obtain ⟨c', Cs, Xs, hc', hsm⟩ :=
    ostSmallArc_holds a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  obtain ⟨C₁', hC₁'⟩ : ∃ x : ℝ, x = max C₁ 1 := ⟨_, rfl⟩
  have hC₁'1 : 1 ≤ C₁' := hC₁' ▸ le_max_right _ _
  have hC₁C₁' : C₁ ≤ C₁' := hC₁' ▸ le_max_left _ _
  have hC₁'0 : 0 < C₁' := by linarith
  obtain ⟨Alat, hAlat⟩ : ∃ x : ℝ, x = |Cφ| + 2 * |Cs| + 1 := ⟨_, rfl⟩
  have hAlat0 : 0 < Alat := by rw [hAlat]; positivity
  have hAφ : |Cφ| ≤ Alat := by rw [hAlat]; have := abs_nonneg Cs; linarith
  have hAcen : 2 * |Cs| ≤ Alat := by rw [hAlat]; have := abs_nonneg Cφ; linarith
  have hCV1 : 0 < max CV 1 := lt_max_of_lt_right one_pos
  obtain ⟨K₀, hK₀⟩ := latticeInversion_holds 1 le_rfl (ostDm1 (dAlpha a A)) (fun _ => hd1)
    cV (max CV 1) Alat 7 (cφ / C₁') 1 hcV hCV1 hAlat0 (by norm_num) (by positivity) one_pos
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = max K₀ 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ le_max_right _ _
  obtain ⟨Cerr, hCerr⟩ := hK₀ K (hK ▸ le_max_left _ _)
  obtain ⟨L₁, hL₁⟩ := ost_local_eventually hK1 hc' hcV hd1 LV
  obtain ⟨X₂, hX₂3, hX₂⟩ := ost_cut_large hb hP1 L₁
  refine ⟨|Cerr| * (K ^ 2 + K + 1) + (dAlpha a A : ℝ) * |Cs|,
    max (max Xφ X₁) (max Xs X₂), fun prime X hX b hbX k => ?_⟩
  have hXφ : Xφ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXXs : Xs ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := le_trans hX₂3 hXX₂
  have hLL := hX₂ X hXX₂
  obtain ⟨-, -, -, hL2⟩ := hcut X hXX₁
  have hsmX : ∀ j : ℕ, j < dAlpha a A → ∀ t : ℝ, |t| ≤ 1 / (2 * (dAlpha a A : ℝ)) → _ :=
    fun j hj t ht => hsm prime X hXXs b hbX j hj t ht
  have hφX : ∀ t : ℝ, _ := fun t => hφ prime X hXφ b t
  clear hsm hφ hcut hX₂
  generalize hLdef : ostCut a P.natDegree X = L at hLL hL2 hsmX hφX ⊢
  obtain ⟨hL3, hLV, hy1, hTd, hcy, hcVL⟩ := hL₁ L hLL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hNpos : 0 < (ostSample prime X).card := ostSample_card_pos prime (by linarith)
  have := ost_smp_prob hNpos
  have hνuniv : (ostSmp (ostSample prime X)) Set.univ ≤ 1 := by rw [measure_univ]
  obtain ⟨-, -, hVL, hVU⟩ := hMV L hLV
  have hV1 : 1 ≤ ostWordVar a L := le_trans hcVL hVL
  have hVpos : 0 < ostWordVar a L := by linarith
  have hLX : (L : ℝ) ≤ C₁' * Real.log X :=
    hL2.trans (mul_le_mul_of_nonneg_right hC₁C₁' (Real.log_nonneg (by linarith)))
  -- the off-centre hypothesis
  have hoff := latticeTorusOffCentre_holds 1 le_rfl (ostDm1 (dAlpha a A)) (fun _ => hd1) ℕ
    (ostSmp (ostSample prime X)) (ostSvec a P b) (measurable_of_countable _) Alat 7 (cφ / C₁')
    (L : ℝ) (by positivity) hL0
    (fun t i => ost_offCentre_full a A P b prime L (by linarith) hcφ hC₁'0 hLX hAφ hφX t i)
  -- the covariance
  have hsigbd : ∀ x : Fin 1 → ℝ, cV * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (ostSig (ostWordVar a L) *ᵥ x) ∧
      x ⬝ᵥ (ostSig (ostWordVar a L) *ᵥ x) ≤ max CV 1 * L * (∑ i, x i ^ 2) := by
    intro x
    rw [ost_sig_quad, Fin.sum_univ_one]
    have hx := sq_nonneg (x 0)
    have hVU' : ostWordVar a L ≤ max CV 1 * L :=
      hVU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
    exact ⟨mul_le_mul_of_nonneg_right hVL hx, mul_le_mul_of_nonneg_right hVU' hx⟩
  have hδ0 : 0 ≤ Real.exp (-(c' * Real.log L ^ 2)) := (Real.exp_pos _).le
  have hinv := hCerr (L : ℝ) hL3r ℕ (ostSmp (ostSample prime X)) hνuniv (ostSvec a P b)
    (measurable_of_countable _) (ostCentre (ostWordMean a L)) (ostSig (ostWordVar a L))
    (ost_sig_symm _) hsigbd (Real.log L ^ 8) (Real.exp (-(c' * Real.log L ^ 2)))
    (by positivity) hδ0 (fun r t ht => hoff r t ht)
    (fun r t ht => ost_central_hyp hb P b j₀ rS sS prime X L (ost_word_var_nonneg a L) hTd hAcen hsmX r t ht)
    (fun _ => k)
  rw [ost_pointMass_eq, ost_latMass_eq, ost_latGaussMain_eq hVpos] at hinv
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
    (ost_gauss_nonneg _ _ _) (ost_gauss_le_one hV1 _) hinv rfl hRM

end GelfondSarnak.LocalLaws
