import GelfondSarnak.Morphic.RationalPairingLimits
import GelfondSarnak.Morphic.CrossType

/-!
# Proposition d:rational-pairing from Theorem d:logphase and Lemma d:height-projection

Paper, subsection d:completion, proof of Proposition d:rational-pairing. With the extension
`ξ'` of Lemma d:height-projection (case `τ = 0`), in which the pullback of `𝓡B` lies in the closed
span `Z𝓗` of the generators `Z φ(x) r_q^a`:

* if `|t_j| → ∞`, every generator is orthogonal to the system variable (Theorem d:logphase,
  `gen_sys_integral_eq_zero`), hence so is `𝓡B`, and the pairing with `G` vanishes;
* otherwise, along a subsequence with bounded twists, every generator is orthogonal to `B`
  (`gen_weight_integral_eq_zero`). The generators are rational eigenvectors of the step, so they
  are fixed by the rational projection of the extension, which commutes with the pullback;
  hence `𝓡B` is orthogonal to `Z𝓗` and lies in it, so `𝓡B = 0`: "its rational projection is
  also orthogonal to `𝓗` and lies in it, hence is zero".
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped BigOperators ComplexConjugate NNReal InnerProductSpace

variable {P : MorphicPresentation}

/-! ### Hilbert space lemmas -/

/-- A vector in the closed span of `S` is orthogonal to every `u` orthogonal to `S`. -/
theorem inner_eq_zero_of_mem_closure_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {S : Set E} {u V : E}
    (hV : V ∈ (Submodule.span ℂ S).topologicalClosure) (h : ∀ s ∈ S, ⟪s, u⟫_ℂ = 0) :
    ⟪V, u⟫_ℂ = 0 := by
  have hle : (Submodule.span ℂ S).topologicalClosure ≤ (ℂ ∙ u)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h s hs)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hV)

/-- Composition of pullbacks along measure-preserving maps. -/
theorem compMeasurePreservingₗᵢ_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μa : Measure α} {μb : Measure β} {μc : Measure γ} {f : α → β}
    {g : β → γ} {h : α → γ} (hf : MeasurePreserving f μa μb) (hg : MeasurePreserving g μb μc)
    (hh : MeasurePreserving h μa μc) (hfg : ∀ x, g (f x) = h x) (v : Lp ℂ 2 μc) :
    Lp.compMeasurePreservingₗᵢ ℂ f hf (Lp.compMeasurePreservingₗᵢ ℂ g hg v) =
      Lp.compMeasurePreservingₗᵢ ℂ h hh v := by
  refine Lp.ext ?_
  have a1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ g hg v) hf
  have a2 := (Lp.coeFn_compMeasurePreserving v hg).comp_tendsto
    hf.quasiMeasurePreserving.tendsto_ae
  have a3 := Lp.coeFn_compMeasurePreserving v hh
  refine (a1.trans a2).trans (EventuallyEq.trans ?_ a3.symm)
  exact Eventually.of_forall fun x => by simp only [Function.comp_apply, hfg]

/-- The pairing of the joint limit computed in an extension. -/
theorem inner_pull_transfer {ξ : Measure P.JointPoint} {ξ' : Measure (P.JointPoint × HRZ)}
    (hmap : ξ'.map Prod.fst = ξ)
    (hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd))
    (hX : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.1) ξ' (ξ.map Prod.fst))
    (X : Lp ℂ 2 (ξ.map Prod.snd)) (G : Lp ℂ 2 (ξ.map Prod.fst)) :
    ⟪pullSnd ξ X, pullFst ξ G⟫_ℂ =
      ⟪Lp.compMeasurePreservingₗᵢ ℂ _ hπ X, Lp.compMeasurePreservingₗᵢ ℂ _ hX G⟫_ℂ := by
  have p1 : MeasurePreserving Prod.fst ξ' ξ := ⟨measurable_fst, hmap⟩
  have e1 : Lp.compMeasurePreservingₗᵢ ℂ Prod.fst p1 (pullSnd ξ X) =
      Lp.compMeasurePreservingₗᵢ ℂ _ hπ X :=
    compMeasurePreservingₗᵢ_comp p1 (measurePreserving_snd_map ξ) hπ (fun _ => rfl) X
  have e2 : Lp.compMeasurePreservingₗᵢ ℂ Prod.fst p1 (pullFst ξ G) =
      Lp.compMeasurePreservingₗᵢ ℂ _ hX G :=
    compMeasurePreservingₗᵢ_comp p1 (measurePreserving_fst_map ξ) hX (fun _ => rfl) G
  rw [← LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst p1), e1, e2]

/-! ### The generators are rational eigenvectors -/

theorem hrzGen_hrzStep (D : ℕ) (φ : ℝ → ℂ) (q a : ℕ) (z : P.JointPoint × HRZ) :
    hrzGen φ q a (hrzStep P D z) = rootQ (q + 1) ^ a * hrzGen φ q a z := by
  unfold hrzGen hrzStep
  dsimp only
  rw [discPart_mul_unit _ (norm_rootQ _), mul_pow]
  ring

theorem koopman_hrzGen {D : ℕ} {ξ' : Measure (P.JointPoint × HRZ)}
    (hT : MeasurePreserving (hrzStep P D) ξ' ξ') {φ : ℝ → ℂ} {q a : ℕ}
    (hm : MemLp (hrzGen φ q a) 2 ξ') :
    koopman hT (hm.toLp _) = (rootQ (q + 1) ^ a) • hm.toLp _ := by
  refine Lp.ext ?_
  have a1 := Lp.coeFn_compMeasurePreserving (hm.toLp (hrzGen φ q a)) hT
  have a2 := (MemLp.coeFn_toLp hm).comp_tendsto hT.quasiMeasurePreserving.tendsto_ae
  have a3 := Lp.coeFn_smul (rootQ (q + 1) ^ a) (hm.toLp (hrzGen φ q a))
  refine (a1.trans a2).trans (EventuallyEq.trans ?_ a3.symm)
  filter_upwards [MemLp.coeFn_toLp hm] with z hz
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [hz, hrzGen_hrzStep]

theorem hrzGen_mem_rationalEigenspan {D : ℕ} {ξ' : Measure (P.JointPoint × HRZ)}
    (hT : MeasurePreserving (hrzStep P D) ξ' ξ') {φ : ℝ → ℂ} {q a : ℕ}
    (hm : MemLp (hrzGen φ q a) 2 ξ') :
    hm.toLp _ ∈ rationalEigenspan (koopman hT) := by
  obtain ⟨α, hα, he⟩ := exists_rationalPoint_rootQ_pow (q + 1) a
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, hα, ?_⟩)
  rw [koopman_hrzGen, he]

/-! ### Assembly -/

/-- Paper, Proposition d:rational-pairing (`d:completion`), from Theorem d:logphase and Lemma
d:height-projection: `∫ F(x) conj(𝓡B(y)) dξ = 0` for every `F ∈ L²(ξ_X)`. -/
theorem rationalPairing_of (hLP : LogPhase) (hHP : HeightProjectionJoint) : RationalPairing := by
  intro P D hD g hmult hap d base hst hpt hwt ξ hξ hS hB G
  obtain ⟨Cw, hCw⟩ := hst.weight_bounded
  have hg : ∀ n, ‖g n‖ ≤ Cw := fun n => by
    have h := hCw 0 n
    rwa [hwt, Complex.norm_conj] at h
  rcases hHP P D hD g ⟨Cw, hg⟩ hmult d base hst hpt hwt ξ hξ hS hB with h0 |
    ⟨σ, t, ξ', hσ, htN, hlim, hstep, hπ, hmem⟩
  · rw [h0, map_zero, inner_zero_left]
  haveI := hlim.1
  haveI := hξ.1
  have hmap : ξ'.map Prod.fst = ξ := hlim.map_fst hσ hξ
  have p1 : MeasurePreserving Prod.fst ξ' ξ := ⟨measurable_fst, hmap⟩
  have hX : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.1) ξ' (ξ.map Prod.fst) :=
    (measurePreserving_fst_map ξ).comp p1
  rw [inner_pull_transfer hmap hπ hX]
  by_cases ht : Tendsto (fun j => |t j|) atTop atTop
  · -- `|t_j| → ∞`: the generators are orthogonal to the system variable
    refine inner_eq_zero_of_mem_closure_span hmem ?_
    rintro s ⟨φ, q, a, hφ, hm, rfl⟩
    haveI : IsFiniteMeasure (ξ.map Prod.fst) := Measure.isFiniteMeasure_map _ _
    have hcont : Continuous fun G' : Lp ℂ 2 (ξ.map Prod.fst) =>
        ⟪hm.toLp (hrzGen φ q a), Lp.compMeasurePreservingₗᵢ ℂ _ hX G'⟫_ℂ :=
      continuous_const.inner (Lp.compMeasurePreservingₗᵢ ℂ _ hX).continuous
    have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℂ) (μ := ξ.map Prod.fst)
      (𝕜 := ℂ) (p := 2) (by norm_num)
    have H : ∀ F : P.SysPoint →ᵇ ℂ, ⟪hm.toLp (hrzGen φ q a), Lp.compMeasurePreservingₗᵢ ℂ _ hX
        (BoundedContinuousFunction.toLp (E := ℂ) 2 (ξ.map Prod.fst) ℂ F)⟫_ℂ = 0 := by
      intro F
      rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans
        (gen_sys_integral_eq_zero hLP hD hst hpt hσ ht htN hlim hφ q a F)
      have a1 := Lp.coeFn_compMeasurePreserving
        (BoundedContinuousFunction.toLp (E := ℂ) 2 (ξ.map Prod.fst) ℂ F) hX
      have a2 := (BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 (ξ.map Prod.fst) ℂ F).comp_tendsto
        hX.quasiMeasurePreserving.tendsto_ae
      filter_upwards [a1, a2, MemLp.coeFn_toLp hm] with z h1 h2 h3
      change ⟪(hm.toLp (hrzGen φ q a) : P.JointPoint × HRZ → ℂ) z,
        (Lp.compMeasurePreserving _ hX
          (BoundedContinuousFunction.toLp (E := ℂ) 2 (ξ.map Prod.fst) ℂ F) :
            P.JointPoint × HRZ → ℂ) z⟫_ℂ = _
      rw [h1, h3, RCLike.inner_apply]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2, mul_comm]
    have heq := hdense.equalizer hcont continuous_const (funext fun F => H F)
    exact congrFun heq G
  · -- bounded twists along a subsequence: the generators are orthogonal to `B`
    rw [Filter.tendsto_atTop] at ht
    push Not at ht
    obtain ⟨T, hTf⟩ := ht
    obtain ⟨τ, hτ, hτT⟩ := Filter.extraction_of_frequently_atTop hTf
    have hlim' := hlim.comp hτ
    have hσ' : StrictMono (σ ∘ τ) := hσ.comp hτ
    have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0 0)
    have hne : ∀ᶠ j in atTop, (d.window j).Nonempty := by
      obtain ⟨c, hc, hwin⟩ := hst.window_large
      filter_upwards [hwin, hst.tendsto_N.eventually (eventually_ge_atTop 1)] with j hj hN
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (d.window j).card :=
        lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hN)) hj
      exact_mod_cast this
    have hball := hξ.ae_weightBall_of hCw0 hCw hne
    have hball' : ∀ᵐ z ∂ξ', z.1.2 ∈ weightBall Cw :=
      hπ.quasiMeasurePreserving.tendsto_ae.eventually hball
    have hgenB : ∀ s ∈ hrzGenSet ξ',
        ⟪s, Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)⟫_ℂ = 0 := by
      rintro s ⟨φ, q, a, hφ, hm, rfl⟩
      rw [MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ?_).trans (gen_weight_integral_eq_zero hap hst hwt hσ'
        (t := t ∘ τ) (T := T) (fun j => (hτT j).le) hlim' hφ q a hg)
      have a1 := Lp.coeFn_compMeasurePreserving (hB.toLp coord0) hπ
      have a2 := (MemLp.coeFn_toLp hB).comp_tendsto hπ.quasiMeasurePreserving.tendsto_ae
      filter_upwards [a1, a2, MemLp.coeFn_toLp hm, hball'] with z h1 h2 h3 h4
      change ⟪(hm.toLp (hrzGen φ q a) : P.JointPoint × HRZ → ℂ) z,
        (Lp.compMeasurePreserving _ hπ (hB.toLp coord0) : P.JointPoint × HRZ → ℂ) z⟫_ℂ = _
      rw [h1, h3, RCLike.inner_apply]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2, clampC_of_norm_le (h4 0), mul_comm]
      rfl
    have hJ : ∀ v, (Lp.compMeasurePreservingₗᵢ ℂ _ hπ).toContinuousLinearMap
        ((⇑(koopman hS))^[1] v) =
          koopman hstep ((Lp.compMeasurePreservingₗᵢ ℂ _ hπ).toContinuousLinearMap v) := by
      intro v
      rw [Function.iterate_one]
      exact compMeasurePreserving_koopman hπ hS hstep (fun z => rfl) v
    have hint := rationalProjection_intertwine (koopman hS) (koopman hstep)
      (Lp.compMeasurePreservingₗᵢ ℂ _ hπ).toContinuousLinearMap le_rfl hJ (hB.toLp coord0)
    have hVs : ∀ s ∈ hrzGenSet ξ', ⟪s, Lp.compMeasurePreservingₗᵢ ℂ _ hπ
        (rationalProjection (koopman hS) (hB.toLp coord0))⟫_ℂ = 0 := by
      intro s hs
      have hint' : Lp.compMeasurePreservingₗᵢ ℂ _ hπ
          (rationalProjection (koopman hS) (hB.toLp coord0)) =
            rationalProjection (koopman hstep)
              (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) := hint
      rw [hint']
      obtain ⟨φ, q, a, hφ, hm, rfl⟩ := hs
      unfold rationalProjection
      rw [← Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).mpr (hrzGen_mem_rationalEigenspan hstep hm)]
      exact hgenB _ ⟨φ, q, a, hφ, hm, rfl⟩
    have hV0 : Lp.compMeasurePreservingₗᵢ ℂ _ hπ
        (rationalProjection (koopman hS) (hB.toLp coord0)) = 0 :=
      inner_self_eq_zero.mp (inner_eq_zero_of_mem_closure_span hmem hVs)
    rw [hV0, inner_zero_left]

end

end GelfondSarnak.Morphic
