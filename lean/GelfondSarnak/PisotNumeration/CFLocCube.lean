import GelfondSarnak.PisotNumeration.CFLocHaar
import GelfondSarnak.PisotNumeration.CLowFCube
import GelfondSarnak.PisotNumeration.CLowFParam

/-!
# The interface with c:matrix-cube

Paper, c:pisot-lower-elimination (proof), last paragraph: "All hypotheses of Theorem c:cube,
respectively Theorem c:matrix-cube, now hold … Those lemmas bound the integrated cube. … If a
different retained-cube estimate is available, the preceding argument ends with that estimate
without change."

* `cfloc_cube_bound`: the data sum of the expected cube integrals is bounded by any retained-cube
  estimate that holds under the laws of `c:cube` (the proof of `clowF_cube_bound`, with the
  data encoded by a dummy offset);
* `cfloc_snoc_none`: for `c:matrix-cube` the dummy offset carries the factor `1`;
* `cfloc_uniform_cube`: `c:matrix-cube` (canonical form) with constants uniform over at most
  `J_max` directions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory
  Finset UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 2000000 in
/-- Paper, c:pisot-lower-elimination (proof), interface with the retained-cube estimate: the
integrated cube integrals of all data are bounded by any estimate for the cube integrand `Gs` of
`r + 1` offsets (with a dummy last offset, `hsnoc`) which holds under the offset and direction
laws of `c:cube` (for `c:matrix-cube` the dummy offset carries the factor `1`). The proof is that
of `clowF_cube_bound`. -/
theorem cfloc_cube_bound (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) {ε N : ℝ}
    (hRM : csampR β ε N ≤ csampM0 β ε N) {r J M : ℕ} (hr : 0 < r)
    {Cdom C₁ CF MB Bd : ℝ} (hBd : 0 ≤ Bd)
    (Φ : (Fin r → CTorV β) → (Fin J → CTorV β) → CTorV β → ℂ)
    (Φs : (Fin (r + 1) → CTorV β) → (Fin J → CTorV β) → CTorV β → ℂ)
    (hsnoc : ∀ (c : Fin r → CTorV β) (u : CTorV β) (y : Fin J → CTorV β) (x : CTorV β),
      Φs (clowFSnoc c u) y x = Φ c y x)
    (hcube : ∀ (μ : Measure (Fin (r + 1) → CTorV β))
        (ν : Fin J → Kernel (Fin (r + 1) → CTorV β) (CTorV β)),
        CCubeOffsetLaw β (r + 1) (csampW β ε N) (csampEtaStar β) (max (max Cdom MB) 0) C₁
          (max CF 1) MB μ →
        CCubeDirectionLaw β (r + 1) J (csampW β ε N) (csampEtaStar β) (max CF 1) ν →
        ∫ c, ∫ y, ‖∫ x, Φs c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤ Bd)
    {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (hm : ∀ ω, 0 ≤ mass ω) (hMB : ∑ ω, mass ω ≤ MB)
    (x₀ : Ω → Fin r → ℝ) (h0 : ∀ ω, x₀ ω ⟨0, hr⟩ = 0)
    (hoff : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → ∃ ν : Measure (UnitAddTorus (Fin (dimP β))),
      CLocFourierGood CF ε N ν ∧ ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
        ∑ ω, mass ω * S.indicator 1 (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N) (x₀ ω j))) ≤
          Cdom * (ν S).toReal + C₁ * (csampQ β ε N) ^ (-1 : ℝ))
    (P : Ω → Fin J → FiniteLaw (Fin M)) (vel : Ω → Fin (dimP β - 1) → ℝ)
    (htgt : ∀ ω, 0 < mass ω → ∀ (j : Fin J) (ℓ : Fin (dimP β) → ℤ), ℓ ≠ 0 →
      (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
      ‖(P ω j).complex (fun s => ePhase ((drawStep s : ℝ) *
        csampRowW β c (csampM0 β ε N) (csampRstar β ε N) ℓ (vel ω)))‖ ≤
        csampQ β ε N ^ (-3 : ℝ)) :
    ∑ ω, mass ω * (FiniteLaw.independent (fun j => (P ω j).prod (P ω j))).real
      (fun v => ‖∫ x, Φ (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (x₀ ω j)))
        (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
          csampWv β c (csampM0 β ε N) (csampR β ε N) (vel ω))) x‖) ≤ Bd := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hQ0 : 0 < csampQ β ε N := clowF_Q_pos hβ _
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hRHS : 0 ≤ Bd := hBd
  have hX0 : ∀ ω, 0 ≤ (FiniteLaw.independent (fun j => (P ω j).prod (P ω j))).real
      (fun v => ‖∫ x, Φ (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (x₀ ω j)))
        (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
          csampWv β c (csampM0 β ε N) (csampR β ε N) (vel ω))) x‖) := fun ω =>
    FiniteLaw.real_nonneg _ fun _ => norm_nonneg _
  by_cases hS : ∑ ω, mass ω = 0
  · have hz : ∀ ω, mass ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hm ω).1 hS ω (Finset.mem_univ _)
    simp only [hz, zero_mul, Finset.sum_const_zero]
    exact hRHS
  have hS0 : 0 < ∑ ω, mass ω := lt_of_le_of_ne (Finset.sum_nonneg fun ω _ => hm ω) (Ne.symm hS)
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hS (Finset.sum_of_isEmpty _)
  set ω₀ : Ω := Classical.arbitrary Ω
  set i₀ : Fin (dimP β) := ⟨0, by omega⟩
  obtain ⟨hnR, hRn⟩ := clowF_starDepth (β := β) ε N
  set cof : Ω → Fin r → CTorV β := fun ω j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (x₀ ω j))
    with hcof
  set μ := clowFOffMeas i₀ mass cof with hμ
  set g : Ω → Fin M × Fin M → CTorV β := fun ω x =>
    ctorProj (((drawDifference x : ℤ) : ℝ) • csampWv β c (csampM0 β ε N) (csampR β ε N) (vel ω))
    with hg
  set G : Fin J → Ω → Measure (CTorV β) := fun j ω =>
    if 0 < mass ω then clowFMeas ((P ω j).prod (P ω j)) (g ω) else volume with hG
  have hGprob : ∀ j ω, IsProbabilityMeasure (G j ω) := fun j ω => by
    simp only [hG]; split_ifs <;> infer_instance
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hdec : Measurable (fun c : Fin (r + 1) → CTorV β => clowFDec i₀ mass ω₀ (c (Fin.last r))) :=
    (clowFDec_measurable i₀ hm hS0 ω₀).comp (measurable_pi_apply _)
  set κj : Fin J → Kernel Ω (CTorV β) := fun j => Kernel.ofFunOfCountable (G j) with hκj
  have hκM : ∀ j, IsMarkovKernel (κj j) := fun j => ⟨fun ω => hGprob j ω⟩
  set ν : Fin J → Kernel (Fin (r + 1) → CTorV β) (CTorV β) := fun j =>
    Kernel.comap (κj j) _ hdec with hν
  have hνM : ∀ j, IsMarkovKernel (ν j) := fun j => by
    have := hκM j
    exact Kernel.IsMarkovKernel.comap _ hdec
  have hνapp : ∀ j c, ν j c = G j (clowFDec i₀ mass ω₀ (c (Fin.last r))) := fun j c => rfl
  have hmp := ctorTor_endo_iterate_measurePreserving (calgA β) (ctorTor_calgA_det_ne_zero hP)
    (ccubeStarDepth (csampW β ε N))
  have hAn : (ctorA β)^[ccubeStarDepth (csampW β ε N)] = (ctorEndo (calgA β))^[ccubeStarDepth (csampW β ε N)] := rfl
  -- the offset law
  have hoffLaw : CCubeOffsetLaw β (r + 1) (csampW β ε N) (csampEtaStar β) (max (max Cdom MB) 0)
      C₁ (max CF 1) MB μ := by
    have hfin : IsFiniteMeasure μ :=
      ⟨by rw [hμ, clowFOffMeas_univ i₀ hm hS0]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨hfin, ?_, ?_, ?_⟩
    · rw [hμ, clowFOffMeas_univ i₀ hm hS0]; exact ENNReal.ofReal_le_ofReal hMB
    · exact clowF_off_first i₀ mass hr cof fun ω => by
        simp only [hcof, h0, clowF_csampPt_zero]
    · intro j hj
      induction j using Fin.lastCases with
      | last =>
        refine ⟨volume, inferInstance, clowF_fourierSmall_volume (by positivity)
          (clowF_Q_pos hβ _).le, fun S hSm => ?_⟩
        have h1 := clowF_off_dummy i₀ hm hS0 cof (B := (ctorA β)^[ccubeStarDepth (csampW β ε N)] ⁻¹' S)
          (hSm.preimage (hAn ▸ hmp.measurable))
        have h2 : volume ((ctorA β)^[ccubeStarDepth (csampW β ε N)] ⁻¹' S) = volume S := by
          rw [hAn]; exact hmp.measure_preimage hSm.nullMeasurableSet
        rw [h2] at h1
        refine (h1.trans ?_).trans le_self_add
        gcongr
        exact hMB.trans ((le_max_right _ _).trans (le_max_left _ _))
      | cast j' =>
        have hj' : j' ≠ ⟨0, hr⟩ := fun h => hj (by rw [h]; rfl)
        obtain ⟨ν', hν'good, hdom⟩ := hoff j' hj'
        have := hν'good.1
        refine ⟨ν', hν'good.1, clowF_fourierSmall_of_good hβ hν'good, fun S hSm => ?_⟩
        have h1 := clowF_off_copy i₀ hm hS0 cof j'
          ((ctorA β)^[ccubeStarDepth (csampW β ε N)] ⁻¹' S)
        have h3 : ∀ ω, ((ctorA β)^[ccubeStarDepth (csampW β ε N)] ⁻¹' S).indicator
            (1 : CTorV β → ℝ) (cof ω j') =
            S.indicator 1 (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N) (x₀ ω j'))) := by
          intro ω
          have hA : (ctorA β)^[ccubeStarDepth (csampW β ε N)] (cof ω j') =
              ctorProj (csampPt β (c : ℝ) (csampRstar β ε N) (x₀ ω j')) := by
            rw [← hRn]; exact clowF_iter_csampPt hβ0 hnR _ _
          simp only [Set.indicator, Set.mem_preimage, hA, Pi.one_apply]
        simp only [h3] at h1
        calc μ {c | (ctorA β)^[ccubeStarDepth (csampW β ε N)] (c j'.castSucc) ∈ S}
            = ENNReal.ofReal (∑ ω, mass ω *
                S.indicator 1 (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N) (x₀ ω j')))) := h1
          _ ≤ ENNReal.ofReal (Cdom * (ν' S).toReal + C₁ * csampQ β ε N ^ (-1 : ℝ)) :=
              ENNReal.ofReal_le_ofReal (hdom S hSm)
          _ ≤ _ := clowF_ennreal_dom ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
              (measure_ne_top _ _)
  -- the direction law
  have hdirLaw : CCubeDirectionLaw β (r + 1) J (csampW β ε N) (csampEtaStar β) (max CF 1) ν := by
    refine ⟨hνM, fun j c' k hk hkn => ?_⟩
    rw [hνapp]
    set ω := clowFDec i₀ mass ω₀ (c' (Fin.last r))
    by_cases hω : 0 < mass ω
    · simp only [hG, if_pos hω]
      rw [hg, clowF_dir_fourier c hnR hRM (vel ω) (P ω j) k, hRn]
      have h1 := htgt ω hω j k hk hkn
      have h2 : (csampQ β ε N ^ (-3 : ℝ)) ^ 2 ≤ max CF 1 * ((β : ℝ) ^ csampW β ε N) ^ (-5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
        have h3 : csampQ β ε N ^ ((-3 : ℝ) * ((2 : ℕ) : ℝ)) ≤ csampQ β ε N ^ (-5 : ℝ) :=
          clowF_rpow_mono hQ1 (by norm_num)
        have h4 : csampQ β ε N ^ (-5 : ℝ) ≤ max CF 1 * csampQ β ε N ^ (-5 : ℝ) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hQ0.le _) (le_max_right _ _)
        exact h3.trans h4
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    · simp only [hG, if_neg hω]
      rw [hAn, hmp.map_eq]
      exact clowF_fourierSmall_volume (by positivity) (clowF_Q_pos hβ _).le k hk hkn
  have hmain := hcube μ ν hoffLaw hdirLaw
  refine le_of_eq_of_le ?_ hmain
  symm
  refine clowF_off_integral i₀ hm hS0 cof _ _ fun ω u hu => ?_
  have hdu : clowFDec i₀ mass ω₀ (clowFSnoc (cof ω) u (Fin.last r)) = ω := by
    rw [clowFSnoc_last]; exact clowFDec_eq hm hS0 ω₀ hu
  have hmω : 0 < mass ω := clowF_mass_pos_of_mem hS0 hu
  have hpi : (Measure.pi fun i => ν i (clowFSnoc (cof ω) u)) =
      clowFMeas (FiniteLaw.independent (fun j => (P ω j).prod (P ω j)))
        (fun v j => g ω (v j)) := by
    rw [← clowF_pi_meas]
    congr 1
    funext i
    rw [hνapp, hdu]
    simp only [hG, if_pos hmω]
  rw [hpi, clowFMeas_integral]
  unfold FiniteLaw.real
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul]
  simp only [hsnoc]
  rfl


/-- The dummy offset with the factor `1` does not change the matrix cube product. -/
theorem cfloc_snoc_none {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
    (Fr : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q)) (W : ℕ)
    (c : Fin r → CTorV β) (u : CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    cmatProd Fr (clowFSnoc E none) (cmatCan W) (clowFSnoc c u) y x =
      cmatProd Fr E (cmatCan W) c y x := by
  unfold cmatProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 1
  unfold cmatF
  rw [Fin.prod_univ_castSucc]
  simp only [clowFSnoc_castSucc, clowFSnoc_last, cmatFactor, Complex.ofReal_one, mul_one]

/-- c:matrix-cube (canonical form) with constants uniform over at most `J_max` directions. -/
theorem cfloc_uniform_cube (hP : IsPisot β) (hcan : CMatCubeStatementCan β) (Q : Type)
    [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β)
    (r Jmax : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (Cdom C₁ CF M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ J : ℕ, 1 ≤ J → J ≤ Jmax →
      ∀ (W : ℕ) (E : Fin (r + 1) → Option (CMatEntry Q)) (E₀ : CMatEntry Q)
        (μ : Measure (Fin (r + 1) → CTorV β))
        (ν : Fin J → Kernel (Fin (r + 1) → CTorV β) (CTorV β)),
        E ⟨0, by omega⟩ = some E₀ → E₀.centred = true → (∀ j, CMatOptOK (β := β) Nm (E j)) →
        CCubeOffsetLaw β (r + 1) W η Cdom C₁ CF M μ → CCubeDirectionLaw β (r + 1) J W η CF ν →
        ∫ c, ∫ y, ‖∫ x, cmatProd Fr E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-c) := by
  have hβ : 1 < β := hP.2.1
  have h : ∀ J : Fin (Jmax + 1), ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ (1 ≤ J.val →
      ∀ (W : ℕ) (E : Fin (r + 1) → Option (CMatEntry Q)) (E₀ : CMatEntry Q)
        (μ : Measure (Fin (r + 1) → CTorV β))
        (ν : Fin J.val → Kernel (Fin (r + 1) → CTorV β) (CTorV β)),
        E ⟨0, by omega⟩ = some E₀ → E₀.centred = true → (∀ j, CMatOptOK (β := β) Nm (E j)) →
        CCubeOffsetLaw β (r + 1) W η Cdom C₁ CF M μ →
        CCubeDirectionLaw β (r + 1) J.val W η CF ν →
        ∫ c, ∫ y, ‖∫ x, cmatProd Fr E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-c)) := by
    intro J
    by_cases hJ : 1 ≤ J.val
    · obtain ⟨c, C, hc, H⟩ := hcan Q Nm Fr (r + 1) J.val (by omega) hJ η hη hη1 Cdom C₁ CF M
      refine ⟨c, max C 0, hc, le_max_right _ _, fun _ W E E₀ μ ν hE hE₀ hok h1 h2 => ?_⟩
      exact (H W E E₀ μ ν hE hE₀ hok h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (clowF_Q_pos hβ W).le _))
    · exact ⟨1, 0, one_pos, le_rfl, fun h => absurd h hJ⟩
  choose cf Cf hcf hCf hbd using h
  have hne : (Finset.univ : Finset (Fin (Jmax + 1))).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne cf, ∑ J, Cf J, (Finset.lt_inf'_iff hne).2 fun J _ => hcf J,
    Finset.sum_nonneg fun J _ => hCf J, fun J hJ1 hJm W E E₀ μ ν hE hE₀ hok h1 h2 => ?_⟩
  have hb := hbd ⟨J, by omega⟩ hJ1 W E E₀ μ ν hE hE₀ hok h1 h2
  refine hb.trans ?_
  have hQ1 : 1 ≤ (β : ℝ) ^ W := clowF_Q_ge_one hβ W
  have hc : Finset.univ.inf' hne cf ≤ cf ⟨J, by omega⟩ := Finset.inf'_le _ (Finset.mem_univ _)
  have hC : Cf ⟨J, by omega⟩ ≤ ∑ J, Cf J :=
    Finset.single_le_sum (fun J _ => hCf J) (Finset.mem_univ _)
  have hpow : ((β : ℝ) ^ W) ^ (-cf ⟨J, by omega⟩) ≤
      ((β : ℝ) ^ W) ^ (-Finset.univ.inf' hne cf) :=
    clowF_rpow_mono hQ1 (neg_le_neg hc)
  exact mul_le_mul hC hpow (Real.rpow_nonneg (by linarith) _) (le_trans (hCf _) hC)

end GelfondSarnak.PisotNumeration
