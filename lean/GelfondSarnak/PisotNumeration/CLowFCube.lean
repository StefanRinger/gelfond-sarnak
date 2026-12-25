import GelfondSarnak.PisotNumeration.CLowFOff
import GelfondSarnak.PisotNumeration.CCubeReduce
import GelfondSarnak.PisotNumeration.CLowRem
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The interface with c:cube

Paper, c:pisot-lower-elimination (proof): "Apply c:cube to the retained cube, with the offsets
of the copies of the distinguished group and the directions `δ_i w_R v_{g₀}`." The data mass and
the data-dependent direction laws are encoded by the offset law `clowFOffMeas` of `CLowFOff`
with a dummy copy of frequency `0` (`clowF_ccubeProd_snoc`) whose Haar offset determines the
datum, and by the direction kernels `ν_j(c) = law of π(δ w_R v_ω)`, `ω` the datum of the dummy
offset (Haar measure off the data). `clowF_cube_bound`: if c:cube holds for `r + 1` copies and
`J` directions with the constants of the data, then
`∑_ω mass(ω) 𝔼_δ ‖∫ ∏_ω' 𝒞^{|ω'|} F(x + ω'·y(δ)) dx‖ ≤ C Q^{-c ‖Dθ_{κ₀}‖²}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory ProbabilityTheory Finset UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The dummy copy (frequency `0`) does not change the cube product. -/
theorem clowF_ccubeProd_snoc {r J : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (u : CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    ccubeProd Z (clowFSnoc θ 0) (clowFSnoc c u) y x = ccubeProd Z θ c y x := by
  unfold ccubeProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 1
  unfold ccubeF
  rw [Fin.prod_univ_castSucc]
  simp only [clowFSnoc_castSucc, clowFSnoc_last, zero_mul]
  simp [eR]

theorem clowF_Amul_csampPt (hβ0 : β ≠ 0) {b n : ℕ} (h : n ≤ b) (c x : ℝ) :
    Amul^[n] (csampPt β c b x) = csampPt β c (b - n) x := by
  unfold csampPt
  rw [clow_Amul_iter_physPoint]
  congr 1
  have hb : (β : ℝ) ^ b = β ^ n * β ^ (b - n) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hb]
  have h1 : (β : ℝ) ^ n ≠ 0 := pow_ne_zero _ hβ0
  have h2 : (β : ℝ) ^ (b - n) ≠ 0 := pow_ne_zero _ hβ0
  field_simp

theorem clowF_iter_csampPt (hβ0 : β ≠ 0) {b n : ℕ} (h : n ≤ b) (c x : ℝ) :
    (ctorA β)^[n] (ctorProj (csampPt β c b x)) = ctorProj (csampPt β c (b - n) x) := by
  rw [ctorA_iterate_proj, clowF_Amul_csampPt hβ0 h]

theorem clowF_starDepth (ε N : ℝ) :
    ccubeStarDepth (csampW β ε N) ≤ csampR β ε N ∧
      csampR β ε N - ccubeStarDepth (csampW β ε N) = csampRstar β ε N := by
  unfold ccubeStarDepth csampR csampRstar
  omega

theorem clowF_csampPt_zero (c : ℝ) (b : ℕ) : ctorProj (csampPt β c b 0) = 0 := by
  unfold csampPt physPoint ctorProj
  funext i
  simp

theorem clowF_fourierSmall_volume {Q η CF : ℝ} (hCF : 0 ≤ CF) (hQ : 0 ≤ Q) :
    CCubeFourierSmall β volume Q η CF := fun k hk _ => by
  rw [ctorTor_integral_mFourier, if_neg hk, norm_zero]
  exact mul_nonneg hCF (Real.rpow_nonneg hQ _)

theorem clowF_fourierSmall_of_good {CF ε N : ℝ} {ν : Measure (UnitAddTorus (Fin (dimP β)))}
    (hβ : 1 < β) (h : CLocFourierGood CF ε N ν) :
    CCubeFourierSmall β ν ((β : ℝ) ^ csampW β ε N) (csampEtaStar β) (max CF 1) :=
  fun k hk hkn => (h.2 k hk hkn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (clowF_Q_pos hβ _).le _))

theorem clowF_ennreal_dom {Cdom D a : ℝ} {x : ENNReal} (hD : Cdom ≤ D) (hD0 : 0 ≤ D)
    (hx : x ≠ ⊤) :
    ENNReal.ofReal (Cdom * x.toReal + a) ≤ ENNReal.ofReal D * x + ENNReal.ofReal a := by
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  calc ENNReal.ofReal (Cdom * x.toReal) ≤ ENNReal.ofReal (D * x.toReal) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD ENNReal.toReal_nonneg)
    _ = ENNReal.ofReal D * x := by rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_toReal hx]

set_option maxHeartbeats 2000000 in
/-- Paper, c:pisot-lower-elimination (proof), interface with c:cube: the integrated cube
integrals of all data are bounded by c:cube, applied to the offset law with a dummy copy and the
datum-dependent direction kernels. -/
theorem clowF_cube_bound (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) {ε N : ℝ}
    (hRM : csampR β ε N ≤ csampM0 β ε N) {r J M : ℕ} (hr : 0 < r)
    {Cdom C₁ CF MB cc Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcube : ∀ (θ : Fin (r + 1) → ℝ) (μ : Measure (Fin (r + 1) → CTorV β))
        (ν : Fin J → Kernel (Fin (r + 1) → CTorV β) (CTorV β)),
        CCubeOffsetLaw β (r + 1) (csampW β ε N) (csampEtaStar β) (max (max Cdom MB) 0) C₁
          (max CF 1) MB μ →
        CCubeDirectionLaw β (r + 1) J (csampW β ε N) (csampEtaStar β) (max CF 1) ν →
        ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs (csampW β ε N)) θ c y x‖ ∂(Measure.pi fun i => ν i c)
          ∂μ ≤ Cc * ((β : ℝ) ^ csampW β ε N) ^
            (-(cc * distZ ((resonanceD β : ℝ) * θ ⟨0, by omega⟩) ^ 2)))
    {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (hm : ∀ ω, 0 ≤ mass ω) (hMB : ∑ ω, mass ω ≤ MB)
    (θ : Fin r → ℝ) (x₀ : Ω → Fin r → ℝ) (h0 : ∀ ω, x₀ ω ⟨0, hr⟩ = 0)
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
      (fun v => ‖∫ x, ccubeProd (ccubeZs (csampW β ε N)) θ
        (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (x₀ ω j)))
        (fun i => ctorProj (((drawDifference (v i) : ℤ) : ℝ) •
          csampWv β c (csampM0 β ε N) (csampR β ε N) (vel ω))) x‖) ≤
      Cc * csampQ β ε N ^ (-(cc * distZ ((resonanceD β : ℝ) * θ ⟨0, hr⟩) ^ 2)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hQ0 : 0 < csampQ β ε N := clowF_Q_pos hβ _
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hRHS : 0 ≤ Cc * csampQ β ε N ^ (-(cc * distZ ((resonanceD β : ℝ) * θ ⟨0, hr⟩) ^ 2)) :=
    mul_nonneg hCc (Real.rpow_nonneg hQ0.le _)
  have hX0 : ∀ ω, 0 ≤ (FiniteLaw.independent (fun j => (P ω j).prod (P ω j))).real
      (fun v => ‖∫ x, ccubeProd (ccubeZs (csampW β ε N)) θ
        (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (x₀ ω j)))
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
  have hmain := hcube (clowFSnoc θ 0) μ ν hoffLaw hdirLaw
  have hθ0 : clowFSnoc θ 0 ⟨0, by omega⟩ = θ ⟨0, hr⟩ :=
    (congrArg (clowFSnoc θ 0) (Fin.ext rfl : (⟨0, by omega⟩ : Fin (r + 1)) =
      (⟨0, hr⟩ : Fin r).castSucc)).trans (clowFSnoc_castSucc θ 0 _)
  rw [hθ0] at hmain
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
  simp only [clowF_ccubeProd_snoc]
  rfl

end GelfondSarnak.PisotNumeration
