import GelfondSarnak.Morphic.GeometricLift
import GelfondSarnak.Morphic.CentreBound
import GelfondSarnak.MorphicInputs.Birkhoff

/-!
# The case `ρ ≥ 1`: from a violating pair to the pointwise bound

Paper, subsection d:returns, proof of (d:geometric-pair-bound): "Under `τ`, the
ergodic theorem makes `a_n = F(T^{Dpn}x) conj G(T^{Dqn}y)` have a limiting mean `Z(x,y)`. If a
positive-measure set violates the bound in (d:geometric-pair-bound) pointwise for `|Z|`, choose
`γ` so small that `2γ(Dp+Dq)/c₋` is smaller than its measure. Equation (d:centre-bound) then
supplies one violating pair belonging to `E_{m,γ}²` at infinitely many levels."

* `GeometricPairCore` (proved in `PairArgument.lean` from `PairConfigurations`): the rest of
  the proof, for one pair whose means converge to `Z` and which lies in `E_{m,γ}²` at
  infinitely many levels (at the common time `k_m = ∑_{a active} L_m(a)`, i.e. positions
  `Dp k_m` in `x` and `Dq k_m` in `y`) satisfies `|Z| ≤ C ‖F_s‖₂ ‖G‖₂`;
* `geometricMeanBoundDecorated_of`: Birkhoff's theorem for `τ` under `T^{Dp} × T^{Dq}`
  (`BirkhoffPointwise`), (d:centre-bound) (`centre_bound`), the marginal domination
  `≤ Kν`, and the reverse Fatou inequality for the events `V ∩ E_{m,γ}²`.
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate Topology
open scoped ENNReal

namespace GelfondSarnak.Morphic

noncomputable section

/-- Statement, proved (`geometricPairCore_of` in `PairArgument.lean`, from the configurations
`PairConfigurations`). Paper, subsection d:returns, proof of (d:geometric-pair-bound), from "For
this pair every interval `I_m ⊂ [0, Λ^m)` …" to "This contradicts the choice of the pair": for an
ergodic `ν` on the decorated system with dominant growing letter `a₀`, Perron value `Λ` and a root
`z ≠ Λ`, `|z| ≥ 1`, of the return-length recurrence, and `1 ≤ p < q`, there is a constant `C` (in
the paper `(δℓ₋)⁻¹`) such that for all cylinders `F, G`, the Lebesgue decomposition `F = F_ac + F_s`
and every `γ > 0`: a pair `(x, y)` whose means `N⁻¹ ∑_{n<N} F(T^{Dpn}x) conj G(T^{Dqn}y)` converge
to `Z` and which at infinitely many levels `m` lies in `E_{m,γ}²` at the common time
`k_m = ∑_{a active} L_m(a)` (the position `Dp k_m` of `x` and the position `Dq k_m` of `y` lie in
occurrences of active `m`-tiles with at least `⌊γΛ^m⌋` slots on either side) satisfies
`|Z| ≤ C ‖F_s‖₂ ‖G‖₂`. In the paper: long-interval means by subtraction of prefix sums, fixed parent
types and origins, Proposition d:translation-configurations on `J = (0, γ/(2Dq))`, identical child
words, the windows `F_m`, `G_m`, (d:reindexed-pair), (d:positive-eq), spectral splitting and the
Riemann–Lebesgue lemma. -/
def GeometricPairCore : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν),
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∃ C : ℝ, ∀ F G : D.OrbitClosure → ℂ, D.IsCylFun F → D.IsCylFun G →
      ∀ (hF : MemLp F 2 ν) (hG : MemLp G 2 ν) (a s : Lp ℂ 2 ν), hF.toLp F = a + s →
        HasACSpectrum (koopman hν.toMeasurePreserving) a →
        HasSingularSpectrum (koopman hν.toMeasurePreserving) s →
      ∀ γ : ℝ, 0 < γ → ∀ (x y : D.OrbitClosure) (Z : ℂ),
        Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          F (D.orbitShift^[Dm * p * n] x) * conj (G (D.orbitShift^[Dm * q * n] y)))
          atTop (𝓝 Z) →
        (∃ᶠ m in atTop,
          D.orbitShift^[Dm * p * D.tileMax a₀ m - D.tileMax a₀ m] x ∈
            D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m) ∧
          D.orbitShift^[Dm * q * D.tileMax a₀ m - D.tileMax a₀ m] y ∈
            D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m)) →
        ‖Z‖ ≤ C * ‖s‖ * ‖hG.toLp G‖

/-- `GeometricMeanBoundDecorated`, proved from Birkhoff's theorem, (d:centre-bound) and
the pair statement `GeometricPairCore`. -/
theorem geometricMeanBoundDecorated_of (hB : MorphicInputs.BirkhoffPointwise)
    (hcore : GeometricPairCore) : GeometricMeanBoundDecorated := by
  intro D hD ν _ hν a₀ hgr hmass hpred hroot Dm hDm p q hp hpq
  obtain ⟨Λ, hΛ, ρz, hρz, hρne, hρge⟩ := hroot
  obtain ⟨C, hC⟩ := hcore D hD ν hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ
    ⟨ρz, hρz, hρne, hρge⟩
  obtain ⟨cm, hcm, -, hcentre⟩ := centre_bound D hD ν hν a₀ hmass hpred Λ hΛ
  refine ⟨C, fun τ _ hτ K hK h1 h2 F G hFc hGc hF hG a s hdec ha hs => ?_⟩
  set B := C * ‖s‖ * ‖hG.toLp G‖ with hBdef
  have hTc : Continuous D.orbitShift := D.continuous_orbitShift
  set S := Prod.map (D.orbitShift^[Dm * p]) (D.orbitShift^[Dm * q]) with hSdef
  set f : D.OrbitClosure × D.OrbitClosure → ℂ := fun z => F z.1 * conj (G z.2) with hfdef
  have hfc : Continuous f :=
    (hFc.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (hGc.continuous.comp continuous_snd))
  have hfb : ∃ M : ℝ, ∀ z, ‖f z‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
    exact ⟨M, fun z => hM z (Set.mem_univ z)⟩
  obtain ⟨Z, hZm, hZ⟩ := hB _ τ S hτ f hfc.measurable hfb
  have hiter : ∀ (n : ℕ) (z : D.OrbitClosure × D.OrbitClosure),
      S^[n] z = (D.orbitShift^[Dm * p * n] z.1, D.orbitShift^[Dm * q * n] z.2) := by
    intro n z
    rw [hSdef, Prod.map_iterate, ← Function.iterate_mul, ← Function.iterate_mul]
    rfl
  have hZ' : ∀ᵐ z ∂τ, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      F (D.orbitShift^[Dm * p * n] z.1) * conj (G (D.orbitShift^[Dm * q * n] z.2)))
      atTop (𝓝 (Z z)) := by
    filter_upwards [hZ] with z hz
    simpa only [hfdef, hiter] using hz
  -- the violating set is null
  set V : Set (D.OrbitClosure × D.OrbitClosure) := {z | B < ‖Z z‖} with hVdef
  have hVm : MeasurableSet V := measurableSet_lt measurable_const hZm.norm
  have hV0 : τ V = 0 := by
    by_contra hV
    set c := (τ V).toReal with hcdef
    have hcpos : 0 < c := ENNReal.toReal_pos hV (measure_ne_top _ _)
    set Kr := K.toReal with hKr
    have hKr0 : 0 ≤ Kr := ENNReal.toReal_nonneg
    set γ := c * cm / (16 * (Kr + 1)) with hγdef
    have hγ : 0 < γ := by positivity
    set ε' := c / (16 * (Kr + 1)) with hε'def
    have hε' : 0 < ε' := by positivity
    have hsmall : 2 * Kr * (2 * γ / cm + ε') < c / 2 := by
      have e1 : 2 * γ / cm = c / (8 * (Kr + 1)) := by
        rw [hγdef]
        field_simp
        ring
      rw [e1, hε'def]
      have hK1 : 0 < Kr + 1 := by linarith
      rw [show 2 * Kr * (c / (8 * (Kr + 1)) + c / (16 * (Kr + 1))) =
        (3 / 8) * c * (Kr / (Kr + 1)) by field_simp; ring]
      have : Kr / (Kr + 1) < 1 := (div_lt_one hK1).mpr (by linarith)
      nlinarith
    set N : ℕ → ℕ := fun m => D.tileMax a₀ m with hNdef
    set E : ℕ → Set D.OrbitClosure := fun m => D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (N m) with hEdef
    set Pm : ℕ → Set (D.OrbitClosure × D.OrbitClosure) := fun m =>
      {z | D.orbitShift^[Dm * p * N m - N m] z.1 ∈ E m ∧
        D.orbitShift^[Dm * q * N m - N m] z.2 ∈ E m} with hPdef
    have hEm : ∀ m, MeasurableSet (E m) := fun m => D.measurableSet_windowEvent _ _
    have hPm : ∀ m, MeasurableSet (Pm m) := fun m =>
      ((hTc.iterate _).measurable.comp measurable_fst (hEm m)).inter
        ((hTc.iterate _).measurable.comp measurable_snd (hEm m))
    -- the complement of the pair event is small
    have hPc : ∀ m, τ (Pm m)ᶜ ≤ 2 * K * ν (E m)ᶜ := by
      intro m
      have hsub : (Pm m)ᶜ ⊆ Prod.fst ⁻¹' (D.orbitShift^[Dm * p * N m - N m] ⁻¹' (E m)ᶜ) ∪
          Prod.snd ⁻¹' (D.orbitShift^[Dm * q * N m - N m] ⁻¹' (E m)ᶜ) := by
        intro z hz
        simp only [hPdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hz
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff]
        exact hz
      have hA : ∀ (j : ℕ), MeasurableSet (D.orbitShift^[j] ⁻¹' (E m)ᶜ) := fun j =>
        (hTc.iterate j).measurable (hEm m).compl
      have hinv : ∀ j : ℕ, ν (D.orbitShift^[j] ⁻¹' (E m)ᶜ) = ν (E m)ᶜ := fun j =>
        (hν.toMeasurePreserving.iterate j).measure_preimage (hEm m).compl.nullMeasurableSet
      calc τ (Pm m)ᶜ ≤ τ (Prod.fst ⁻¹' (D.orbitShift^[Dm * p * N m - N m] ⁻¹' (E m)ᶜ)) +
            τ (Prod.snd ⁻¹' (D.orbitShift^[Dm * q * N m - N m] ⁻¹' (E m)ᶜ)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = τ.map Prod.fst (D.orbitShift^[Dm * p * N m - N m] ⁻¹' (E m)ᶜ) +
            τ.map Prod.snd (D.orbitShift^[Dm * q * N m - N m] ⁻¹' (E m)ᶜ) := by
            rw [Measure.map_apply measurable_fst (hA _), Measure.map_apply measurable_snd (hA _)]
        _ ≤ (K • ν) (D.orbitShift^[Dm * p * N m - N m] ⁻¹' (E m)ᶜ) +
            (K • ν) (D.orbitShift^[Dm * q * N m - N m] ⁻¹' (E m)ᶜ) := add_le_add (h1 _) (h2 _)
        _ = 2 * K * ν (E m)ᶜ := by
            simp only [Measure.smul_apply, smul_eq_mul, hinv]
            ring
    -- eventually the violating pairs in `E_{m,γ}²` keep half the measure
    have hlarge : ∀ᶠ m in atTop, ENNReal.ofReal (c / 2) ≤ τ (V ∩ Pm m) := by
      filter_upwards [hcentre γ hγ ε' hε'] with m hm
      have hνc : ν (E m)ᶜ ≠ ∞ := measure_ne_top _ _
      have hPr : τ.real (Pm m)ᶜ ≤ 2 * Kr * ν.real (E m)ᶜ := by
        have := ENNReal.toReal_mono (by finiteness) (hPc m)
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
        rw [measureReal_def, measureReal_def]
        simpa [hKr] using this
      have hsplit : τ.real V = τ.real (V ∩ Pm m) + τ.real (V \ Pm m) :=
        (measureReal_inter_add_sdiff (hPm m)).symm
      have hdiff : τ.real (V \ Pm m) ≤ τ.real (Pm m)ᶜ :=
        measureReal_mono (fun z hz => hz.2)
      have hνr : ν.real (E m)ᶜ ≤ 2 * γ / cm + ε' := hm
      have : c / 2 ≤ τ.real (V ∩ Pm m) := by
        have h3 : 2 * Kr * ν.real (E m)ᶜ ≤ 2 * Kr * (2 * γ / cm + ε') :=
          mul_le_mul_of_nonneg_left hνr (by positivity)
        have : τ.real V = c := rfl
        linarith
      rw [← ofReal_measureReal (measure_ne_top τ _)]
      exact ENNReal.ofReal_le_ofReal this
    -- reverse Fatou
    set Bs : ℕ → Set (D.OrbitClosure × D.OrbitClosure) := fun n => ⋃ m, ⋃ (_ : n ≤ m), V ∩ Pm m
      with hBsdef
    have hBm : ∀ n, MeasurableSet (Bs n) := fun n =>
      MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hVm.inter (hPm m)
    have hBanti : Antitone Bs := by
      intro n n' hnn' z hz
      simp only [hBsdef, Set.mem_iUnion] at hz ⊢
      obtain ⟨m, hm, hz⟩ := hz
      exact ⟨m, le_trans hnn' hm, hz⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlarge
    have hBlow : ∀ n, ENNReal.ofReal (c / 2) ≤ τ (Bs n) := by
      intro n
      refine (hn₀ (max n n₀) (le_max_right _ _)).trans (measure_mono ?_)
      intro z hz
      simp only [hBsdef, Set.mem_iUnion]
      exact ⟨max n n₀, le_max_left _ _, hz⟩
    have hlim := tendsto_measure_iInter_atTop (μ := τ) (fun n => (hBm n).nullMeasurableSet)
      hBanti ⟨0, measure_ne_top _ _⟩
    have hIpos : ENNReal.ofReal (c / 2) ≤ τ (⋂ n, Bs n) :=
      ge_of_tendsto hlim (Eventually.of_forall hBlow)
    have hI0 : τ (⋂ n, Bs n) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hZ'] with z hz hzI
      simp only [Set.mem_iInter, hBsdef, Set.mem_iUnion] at hzI
      obtain ⟨m₀, -, hzV, -⟩ := hzI 0
      have hfreq : ∃ᶠ m in atTop, D.orbitShift^[Dm * p * D.tileMax a₀ m - D.tileMax a₀ m] z.1 ∈
            D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m) ∧
          D.orbitShift^[Dm * q * D.tileMax a₀ m - D.tileMax a₀ m] z.2 ∈
            D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m) := by
        refine frequently_atTop.mpr fun n => ?_
        obtain ⟨m, hm, -, hP⟩ := hzI n
        exact ⟨m, hm, hP⟩
      have hb := hC F G hFc hGc hF hG a s hdec ha hs γ hγ z.1 z.2 (Z z) hz hfreq
      exact absurd hb (not_le.mpr hzV)
    rw [hI0] at hIpos
    have : (0 : ℝ≥0∞) < ENNReal.ofReal (c / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    exact absurd hIpos (not_le.mpr this)
  filter_upwards [hZ', measure_eq_zero_iff_ae_notMem.mp hV0] with z hz hzV
  intro ε hε
  have hle : ‖Z z‖ ≤ B := not_lt.mp hzV
  have hn := (continuous_norm.tendsto _).comp hz
  filter_upwards [hn.eventually (gt_mem_nhds (show ‖Z z‖ < ‖Z z‖ + ε by linarith))] with N hN
  simp only [Function.comp_apply] at hN
  linarith

end

end GelfondSarnak.Morphic
