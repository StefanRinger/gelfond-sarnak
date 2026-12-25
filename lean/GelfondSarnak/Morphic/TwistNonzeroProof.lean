import GelfondSarnak.Morphic.TwistNonzeroModel

/-!
# Lemma `d:height-projection`, case `τ ≠ 0`: `𝓡B = 0`

Paper, Lemma d:height-projection: "For the original bounded coordinate `B`, including the
prime-power reduction, `𝓡B = 0 (τ ≠ 0)`". Proof of the paper: "The twist restoration above
shows that `ZA°` and, if `τ ≠ 0`, also `Z𝓡A` are absolutely continuous. [...] The periodic
multipliers in the bounded reduction commute with `𝓡` [...] Finally the strong-limit description
of `𝓡` commutes [...] with restriction to an invariant subset of positive measure. Moving
endpoints cause no additional issue because height has a continuous marginal."

We prove the stronger statement that `B` has absolutely continuous spectrum, in three steps:

* one-bounded reduced weights on initial intervals (`hasACSpectrum_oneBounded_twist`,
  `TwistNonzeroModel.lean`);
* the bounded reduction ("For a general bound" in the proof of d:weight-spectrum): the original
  coordinate is the `L²` limit of the reduced coordinate times bounded periodic multipliers, whose
  finite Fourier series rotate absolutely continuous spectra into absolutely continuous spectra
  (`measure_le_truncation_ac`, `hasACSpectrum_bounded_twist`);
* windows of positive relative length: the window limit is dominated by `c⁻¹` times an
  initial-interval limit along a further subsequence, and absolutely continuous spectrum passes to
  dominated invariant measures (`hasACSpectrum_of_le_smul`).

An absolutely continuous vector has zero rational projection
(`rationalProjection_eq_zero_of_hasACSpectrum`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
  NNReal

/-! ### The bounded reduction -/

/-- One truncation level `R` of the bounded reduction, absolutely continuous version: if the
reduced weights carry a twist with ratio `τ ≠ 0` and equation (d:unique-twist), the coordinate
spectral measure has mass at most `2 · 4C · C(C−1)/R` on every Lebesgue-null set. -/
theorem measure_le_truncation_ac (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hPF : ProjectedFlatnessModel)
    {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} (hN : Tendsto N atTop atTop) (hN1 : ∀ j, 1 ≤ N j)
    {C : ℝ} (hC : 1 ≤ C) (hb : ∀ j n, ‖u j n‖ ≤ C) (hu : ∀ j, CoprimeMultiplicative (u j))
    (hone : ∀ j, u j 1 = 1) {t : ℕ → ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    (ht : Tendsto (fun j => t j / N j) atTop (𝓝 τ))
    (hU : UniqueTwist N (fun j => aArr (reducedWeight (u j)) (t j)))
    {η : Measure Seq2} (hη : IsWeightLimit (fun _ => 1) N u η)
    (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η) {σ : Measure Circle1}
    (hσ : IsSpectralMeasure (koopman hS) (hB.toLp coord0) σ) {R : ℕ} (hR : 1 ≤ R)
    {E : Set Circle1} (h0 : (volume : Measure Circle1) E = 0) :
    σ E ≤ ENNReal.ofReal (2 * (4 * C * (C * (C - 1)) / R)) := by
  classical
  set Q := R.factorial with hQdef
  have hQ : 1 ≤ Q := Nat.factorial_pos R
  have hQR : ∀ p, p.Prime → p ≤ R → p ∣ Q := fun p hp hpR => Nat.dvd_factorial hp.pos hpR
  set ζ := rootQ Q with hζdef
  set u' : ℕ → ℕ → ℂ := fun j => reducedWeight (u j) with hu'def
  have hu'b : ∀ j n, ‖u' j n‖ ≤ 1 := fun j n => norm_reducedWeight_le_one (hu j) (hb j) n
  -- the multipliers on residues and a convergent subsequence
  set Gs : ℕ → (Fin Q → ℂ) := fun j r => (capMultiplier (u j) R r : ℂ) with hGsdef
  have hGs : ∀ j, Gs j ∈ Metric.closedBall (0 : Fin Q → ℂ) C := by
    intro j
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro r
    simp only [hGsdef, Complex.norm_real, Real.norm_of_nonneg (capMultiplier_pos _ _ _).le]
    exact (capMultiplier_le (hu j) (hb j) R r).trans (le_of_eq (max_eq_left hC))
  obtain ⟨G, hGmem, φ₁, hφ₁, hGlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hGs
  have hGC : ∀ r, ‖G r‖ ≤ C := by
    rw [Metric.isClosed_closedBall.closure_eq, mem_closedBall_zero_iff] at hGmem
    exact fun r => (norm_le_pi_norm G r).trans hGmem
  -- the common model
  obtain ⟨φ₂, hφ₂, ξ, hξ⟩ := exists_joint3Limit (fun j => N (φ₁ j)) (fun j => u (φ₁ j))
    (fun j => u' (φ₁ j)) ζ (by linarith : (0 : ℝ) ≤ C) (fun j n => hb _ n)
    (fun j n => hu'b _ n) (norm_rootQ Q) (fun j => hN1 _)
  have hψ : StrictMono (fun j => φ₁ (φ₂ j)) := hφ₁.comp hφ₂
  have hNψ : Tendsto (fun j => N (φ₁ (φ₂ j))) atTop atTop := hN.comp hψ.tendsto_atTop
  have hT : MeasurePreserving (step3 ζ) ξ ξ := hξ.measurePreserving hNψ
  haveI : IsProbabilityMeasure ξ := hξ.1
  have hfst : η = ξ.map Prod.fst := (hη.comp_subseq hψ).unique hξ.weightLimit_fst
  set η' := ξ.map fun x : Joint3 => x.2.1 with hη'def
  have hη' : IsWeightLimit (fun _ => 1) (fun j => N (φ₁ (φ₂ j))) (fun j => u' (φ₁ (φ₂ j)))
      η' := hξ.weightLimit_snd
  have hS' : MeasurePreserving shift2 η' η' := hη'.measurePreserving_shift2 hNψ
  have hne : ∀ᶠ j in atTop, (Finset.Icc 1 (N (φ₁ (φ₂ j)))).Nonempty :=
    Eventually.of_forall fun j => Finset.nonempty_Icc.mpr (hN1 _)
  have hB' : MemLp coord0 2 η' := hη'.memLp_coord0 hne (fun j n => hu'b _ n)
  -- the one-bounded case for the reduced weights
  have hred1 : ∀ j, reducedWeight (u j) 1 = 1 := fun j => by
    rw [reducedWeight, if_neg one_ne_zero, Nat.primeFactors_one, Finset.prod_empty, hone j]
    simp
  obtain ⟨σ', hσ', hac'⟩ := hasACSpectrum_oneBounded_twist hH hD hPF
    (N := fun j => N (φ₁ (φ₂ j))) (u := fun j => u' (φ₁ (φ₂ j))) (t := fun j => t (φ₁ (φ₂ j)))
    hτ hNψ (fun j => hN1 _) (fun j n => hu'b _ n)
    (fun j => coprimeMultiplicative_reducedWeight (hu _)) (fun j => hred1 _)
    (ht.comp hψ.tendsto_atTop) (hU.comp hψ) hη' hS' hB'
  -- support of the model
  have hcl : IsClosed {x : Joint3 | ‖x.2.2‖ = 1} :=
    isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const
  have hball : ξ (ball3 C) = 1 := hξ.measure_closed_eq_one (fun j => hN1 _)
    (isCompact_ball3 C).isClosed fun j n =>
      point3_mem_ball3 (by linarith) (fun n => hb _ n) (fun n => hu'b _ n) (norm_rootQ Q) n
  have hsphere : ξ {x : Joint3 | ‖x.2.2‖ = 1} = 1 :=
    hξ.measure_closed_eq_one (fun j => hN1 _) hcl fun j n => by
      show ‖ζ ^ n‖ = 1
      rw [norm_pow, norm_rootQ, one_pow]
  have hae : ∀ᵐ x ∂ξ, x ∈ ball3 C ∧ ‖x.2.2‖ = 1 := by
    have a1 : ∀ᵐ x ∂ξ, x ∈ ball3 C :=
      (mem_ae_iff_prob_eq_one (isCompact_ball3 C).isClosed.measurableSet).mpr hball
    have a2 : ∀ᵐ x ∂ξ, ‖x.2.2‖ = 1 := (mem_ae_iff_prob_eq_one hcl.measurableSet).mpr hsphere
    filter_upwards [a1, a2] with x hx1 hx2 using ⟨hx1, hx2⟩
  -- the two coordinates
  set F₁ : Joint3 → ℂ := fun x => x.1 0 with hF₁def
  set F₂ : Joint3 → ℂ := fun x => x.2.1 0 with hF₂def
  have cF₁ : Continuous F₁ := (continuous_apply 0).comp continuous_fst
  have cF₂ : Continuous F₂ := (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  have hF₁ : MemLp F₁ 2 ξ :=
    MemLp.of_bound cF₁.aestronglyMeasurable C (hae.mono fun x hx => hx.1.1 0)
  have hF₂ : MemLp F₂ 2 ξ :=
    MemLp.of_bound cF₂.aestronglyMeasurable 1 (hae.mono fun x hx => hx.1.2.1 0)
  have hπ₁ : MeasurePreserving Prod.fst ξ η := ⟨measurable_fst, hfst.symm⟩
  have hv : Lp.compMeasurePreservingₗᵢ ℂ Prod.fst hπ₁ (hB.toLp coord0) = hF₁.toLp F₁ := by
    refine Lp.ext ?_
    have a1 := Lp.coeFn_compMeasurePreserving (hB.toLp coord0) hπ₁
    have a2 := (MemLp.coeFn_toLp hB).comp_tendsto hπ₁.quasiMeasurePreserving.tendsto_ae
    exact a1.trans (a2.trans (MemLp.coeFn_toLp hF₁).symm)
  have hσ₁ : IsSpectralMeasure (koopman hT) (hF₁.toLp F₁) σ := by
    rw [← hv]
    exact hσ.of_intertwine _ fun w => compMeasurePreserving_koopman hπ₁ hS hT (fun x => rfl) w
  have hπ₂ : MeasurePreserving (fun x : Joint3 => x.2.1) ξ η' :=
    ⟨measurable_fst.comp measurable_snd, rfl⟩
  have hw : Lp.compMeasurePreservingₗᵢ ℂ (fun x : Joint3 => x.2.1) hπ₂ (hB'.toLp coord0) =
      hF₂.toLp F₂ := by
    refine Lp.ext ?_
    have a1 := Lp.coeFn_compMeasurePreserving (hB'.toLp coord0) hπ₂
    have a2 := (MemLp.coeFn_toLp hB').comp_tendsto hπ₂.quasiMeasurePreserving.tendsto_ae
    exact a1.trans (a2.trans (MemLp.coeFn_toLp hF₂).symm)
  have hσ₂ : IsSpectralMeasure (koopman hT) (hF₂.toLp F₂) σ' := by
    rw [← hw]
    exact hσ'.of_intertwine _ fun w => compMeasurePreserving_koopman hπ₂ hS' hT (fun x => rfl) w
  -- the reduced coordinate times powers of the phase: rotated spectra
  set Fk : ℕ → Joint3 → ℂ := fun k x => x.2.1 0 * x.2.2 ^ k with hFkdef
  have cFk : ∀ k, Continuous (Fk k) := fun k =>
    cF₂.mul ((continuous_snd.comp continuous_snd).pow k)
  have hFk : ∀ k, MemLp (Fk k) 2 ξ := fun k =>
    MemLp.of_bound (cFk k).aestronglyMeasurable 1 (hae.mono fun x hx => by
      show ‖x.2.1 0 * x.2.2 ^ k‖ ≤ 1
      rw [norm_mul, norm_pow, hx.2, one_pow, mul_one]
      exact hx.1.2.1 0)
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hrot : ∀ k : ℕ, IsSpectralMeasure (koopman hT) ((hFk k).toLp (Fk k))
      (σ'.map (· + (((k : ℝ) / Q : ℝ) : Circle1))) := by
    intro k
    refine hσ₂.rotate _ fun n => ?_
    rw [inner_toLp_koopman_iterate hT (hFk k) n, inner_toLp_koopman_iterate hT hF₂ n,
      ← integral_const_mul]
    have hfour : fourier (n : ℤ) (((k : ℝ) / Q : ℝ) : Circle1) = (ζ ^ n) ^ k := by
      rw [fourier_coe_apply, hζdef, rootQ, ← pow_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    show conj (x.2.1 0 * x.2.2 ^ k) * (((step3 ζ)^[n] x).2.1 0 * ((step3 ζ)^[n] x).2.2 ^ k) =
      fourier (n : ℤ) (((k : ℝ) / Q : ℝ) : Circle1) * (conj (x.2.1 0) * ((step3 ζ)^[n] x).2.1 0)
    have hz : conj x.2.2 * x.2.2 = 1 := by
      rw [Complex.conj_mul', hx.2]; simp
    rw [step3_iterate, map_mul, map_pow, hfour]
    calc conj (x.2.1 0) * conj x.2.2 ^ k * ((shift2^[n] x.2.1) 0 * (ζ ^ n * x.2.2) ^ k)
        = (ζ ^ n) ^ k * (conj (x.2.1 0) * (shift2^[n] x.2.1) 0) * (conj x.2.2 * x.2.2) ^ k := by
          ring
      _ = (ζ ^ n) ^ k * (conj (x.2.1 0) * (shift2^[n] x.2.1) 0) := by rw [hz, one_pow, mul_one]
  -- the interpolated multiplier: a finite combination of rotated vectors
  set a : ℕ → ℂ := interpCoeff Q G with hadef
  set Fc : ℕ → Joint3 → ℂ := fun k => a k • Fk k with hFcdef
  have hFc : ∀ k, MemLp (Fc k) 2 ξ := fun k => (hFk k).const_smul (a k)
  have hAc : ∀ k ∈ Finset.range Q, HasACSpectrum (koopman hT) ((hFc k).toLp (Fc k)) := by
    intro k _
    have h0k : HasACSpectrum (koopman hT) ((hFk k).toLp (Fk k)) :=
      ⟨_, hrot k, absolutelyContinuous_map_add hac' _⟩
    have := h0k.smul' (a k)
    rwa [← MemLp.toLp_const_smul (a k) (hFk k)] at this
  have hW : MemLp (∑ k ∈ Finset.range Q, Fc k) 2 ξ := memLp_finsetSum' _ fun k _ => hFc k
  have hsumv : HasACSpectrum (koopman hT) (hW.toLp (∑ k ∈ Finset.range Q, Fc k)) :=
    hasACSpectrum_toLp_finsetSum hH hD hT Fc hFc _ hAc hW
  have hsum_eq : ∀ x, (∑ k ∈ Finset.range Q, Fc k) x = x.2.1 0 * interpPoly Q G x.2.2 := by
    intro x
    simp only [Finset.sum_apply, hFcdef, hFkdef, Pi.smul_apply, smul_eq_mul, interpPoly,
      Finset.mul_sum, hadef]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnorm : ‖hF₁.toLp F₁ - hW.toLp (∑ k ∈ Finset.range Q, Fc k)‖ ^ 2 =
      ∫ x, ‖x.1 0 - x.2.1 0 * interpPoly Q G x.2.2‖ ^ 2 ∂ξ := by
    rw [← MemLp.toLp_sub hF₁ hW, norm_toLp_sq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hsum_eq, hF₁def]
  -- the mean-square error in the model
  set ε := 4 * C * (C * (C - 1)) / R with hεdef
  have herr : ∫ x, ‖x.1 0 - x.2.1 0 * interpPoly Q G x.2.2‖ ^ 2 ∂ξ ≤ ε := by
    set g : Joint3 → ℝ := fun x => ‖x.1 0 - x.2.1 0 * interpPoly Q G x.2.2‖ ^ 2 with hgdef
    have cg : Continuous g :=
      ((cF₁.sub (cF₂.mul ((continuous_interpPoly Q G).comp
        (continuous_snd.comp continuous_snd)))).norm).pow 2
    set M : ℝ := (C + Q * C) ^ 2 with hMdef
    have hM0 : 0 ≤ M := sq_nonneg _
    have hgM : ∀ x ∈ ball3 C, g x ≤ M := by
      intro x hx
      have e1 : ‖x.1 0‖ ≤ C := hx.1 0
      have e2 : ‖x.2.1 0‖ ≤ 1 := hx.2.1 0
      have e3 : ‖x.2.2‖ ≤ 1 := by
        have := hx.2.2
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have e4 := norm_interpPoly_le hQ G hGC e3
      have e5 : ‖x.1 0 - x.2.1 0 * interpPoly Q G x.2.2‖ ≤ C + Q * C := by
        calc _ ≤ ‖x.1 0‖ + ‖x.2.1 0‖ * ‖interpPoly Q G x.2.2‖ := by
              rw [← norm_mul]; exact norm_sub_le _ _
          _ ≤ C + 1 * (Q * C) := by gcongr
          _ = C + Q * C := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) e5 2
    set gT : Joint3 →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => min (g x) M, cg.min continuous_const⟩ M (by
        intro x y
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        have hx0 : 0 ≤ min (g x) M := le_min (sq_nonneg _) hM0
        have hy0 : 0 ≤ min (g y) M := le_min (sq_nonneg _) hM0
        have hx1 : min (g x) M ≤ M := min_le_right _ _
        have hy1 : min (g y) M ≤ M := min_le_right _ _
        rw [abs_sub_le_iff]
        constructor <;> linarith) with hgTdef
    have hint : ∫ x, g x ∂ξ = ∫ x, gT x ∂ξ := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      show g x = min (g x) M
      exact (min_eq_left (hgM x hx.1)).symm
    have hlim := hξ.tendsto_real gT
    set δ : ℕ → ℝ := fun j => ‖Gs (φ₁ (φ₂ j)) - G‖ with hδdef
    have hδ : Tendsto δ atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hGlim.comp hφ₂.tendsto_atTop)
    have hbound : ∀ j, ((Finset.Icc 1 (N (φ₁ (φ₂ j)))).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (N (φ₁ (φ₂ j))),
          gT (point3 (u (φ₁ (φ₂ j))) (u' (φ₁ (φ₂ j))) ζ n) ≤ ε + 2 * δ j ^ 2 := by
      intro j
      have hNj : (1 : ℝ) ≤ N (φ₁ (φ₂ j)) := by exact_mod_cast hN1 _
      have hcard : ((Finset.Icc 1 (N (φ₁ (φ₂ j)))).card : ℝ) = N (φ₁ (φ₂ j)) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [hcard]
      have hle : ∑ n ∈ Finset.Icc 1 (N (φ₁ (φ₂ j))),
          gT (point3 (u (φ₁ (φ₂ j))) (u' (φ₁ (φ₂ j))) ζ n) ≤
          ∑ n ∈ Finset.Icc 1 (N (φ₁ (φ₂ j))), ‖u (φ₁ (φ₂ j)) n -
            reducedWeight (u (φ₁ (φ₂ j))) n * interpPoly Q G (rootQ Q ^ n)‖ ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        show min (g (point3 (u (φ₁ (φ₂ j))) (u' (φ₁ (φ₂ j))) ζ n)) M ≤ _
        refine (min_le_left _ _).trans (le_of_eq ?_)
        have c1 : (weightPoint (u (φ₁ (φ₂ j))) n) 0 = u (φ₁ (φ₂ j)) n :=
          coord0_weightPoint _ hn1
        have c2 : (weightPoint (u' (φ₁ (φ₂ j))) n) 0 = u' (φ₁ (φ₂ j)) n :=
          coord0_weightPoint _ hn1
        show ‖(weightPoint (u (φ₁ (φ₂ j))) n) 0 -
            (weightPoint (u' (φ₁ (φ₂ j))) n) 0 * interpPoly Q G (ζ ^ n)‖ ^ 2 = _
        rw [c1, c2]
      have hδr : ∀ r : Fin Q, ‖(capMultiplier (u (φ₁ (φ₂ j))) R r : ℂ) - G r‖ ≤ δ j :=
        fun r => norm_le_pi_norm (Gs (φ₁ (φ₂ j)) - G) r
      have herr' := sum_sq_interp_error_le (hu (φ₁ (φ₂ j))) hC (hb _) hR hQ hQR G hδr
        (N (φ₁ (φ₂ j)))
      have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
      calc ((N (φ₁ (φ₂ j)) : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (N (φ₁ (φ₂ j))),
            gT (point3 (u (φ₁ (φ₂ j))) (u' (φ₁ (φ₂ j))) ζ n)
          ≤ ((N (φ₁ (φ₂ j)) : ℕ) : ℝ)⁻¹ * (4 * C * (C * (C - 1) * ((N (φ₁ (φ₂ j)) : ℝ) / R)) +
            2 * δ j ^ 2 * N (φ₁ (φ₂ j))) := by
            gcongr
            exact hle.trans herr'
        _ = ε + 2 * δ j ^ 2 := by
            rw [hεdef]
            field_simp
    have hlim2 : Tendsto (fun j => ε + 2 * δ j ^ 2) atTop (𝓝 (ε + 2 * 0 ^ 2)) :=
      ((hδ.pow 2).const_mul 2).const_add ε
    have hfin := le_of_tendsto_of_tendsto' hlim hlim2 hbound
    rw [hint]
    simpa using hfin
  -- conclusion
  have hnear := hσ₁.measure_le_of_near_ac hH hD hsumv h0
  rw [hnorm] at hnear
  refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- Paper, d:height-projection, case `τ ≠ 0`, for bounded weights on initial intervals,
including the prime-power reduction: if the reduced weights `u'_j` carry twists `t_j` with
`t_j/N_j → τ ≠ 0` and equation (d:unique-twist), the weight coordinate of every initial-interval
limit has absolutely continuous spectrum. -/
theorem hasACSpectrum_bounded_twist (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hPF : ProjectedFlatnessModel)
    {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} (hN : Tendsto N atTop atTop)
    (hC : ∃ C : ℝ, ∀ j n, ‖u j n‖ ≤ C) (hu : ∀ j, CoprimeMultiplicative (u j))
    (hone : ∀ j, u j 1 = 1) {t : ℕ → ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    (ht : Tendsto (fun j => t j / N j) atTop (𝓝 τ))
    (hU : UniqueTwist N (fun j => aArr (reducedWeight (u j)) (t j)))
    {η : Measure Seq2} (hη : IsWeightLimit (fun _ => 1) N u η)
    (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η) :
    HasACSpectrum (koopman hS) (hB.toLp coord0) := by
  obtain ⟨C₀, hC₀⟩ := hC
  set C := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hb : ∀ j n, ‖u j n‖ ≤ C := fun j n => (hC₀ j n).trans (le_max_left _ _)
  obtain ⟨σ, hσ⟩ := hH _ (koopman hS) (hB.toLp coord0)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hN 1)
  have hφ0 : StrictMono (fun j => j + j₀) := fun a b h => Nat.add_lt_add_right h j₀
  have hη0 := hη.comp_subseq hφ0
  have hN0 : Tendsto (fun j => N (j + j₀)) atTop atTop := hN.comp hφ0.tendsto_atTop
  have hN1 : ∀ j, 1 ≤ N (j + j₀) := fun j => hj₀ _ (by omega)
  have ht0 : Tendsto (fun j => t (j + j₀) / N (j + j₀)) atTop (𝓝 τ) :=
    ht.comp hφ0.tendsto_atTop
  have hU0 := hU.comp hφ0
  refine ⟨σ, hσ, Measure.AbsolutelyContinuous.mk fun E _ h0 => ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  obtain ⟨R, hR⟩ := exists_nat_gt (8 * C * (C * (C - 1)) / ε)
  have hA : 0 ≤ 8 * C * (C * (C - 1)) / ε := by
    apply div_nonneg _ hε'.le
    have : 0 ≤ C - 1 := by linarith
    positivity
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt hA hR
  have hR0 : 0 < R := by exact_mod_cast hRpos
  have hR1 : 1 ≤ R := hR0
  have hmain := measure_le_truncation_ac (N := fun j => N (j + j₀)) (u := fun j => u (j + j₀))
    (t := fun j => t (j + j₀)) hH hD hPF hN0 hN1 hC1 (fun j n => hb (j + j₀) n)
    (fun j => hu (j + j₀)) (fun j => hone _) hτ ht0 hU0 hη0 hS hB hσ hR1 h0
  have hle : 2 * (4 * C * (C * (C - 1)) / R) ≤ (ε : ℝ) := by
    have h2 := (div_lt_iff₀ hε').mp hR
    rw [show 2 * (4 * C * (C * (C - 1)) / R) = 8 * C * (C * (C - 1)) / R by ring,
      div_le_iff₀ hRpos]
    linarith
  calc σ E ≤ ENNReal.ofReal (2 * (4 * C * (C * (C - 1)) / R)) := hmain
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
    _ = 0 + ((ε : ℝ≥0) : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal, zero_add]

/-! ### Windows -/

/-- Paper: Lemma d:height-projection, case `τ ≠ 0`: "`𝓡B = 0 (τ ≠ 0)`", for the original
bounded coordinate including the prime-power reduction, on windows of positive relative length.
This proves `TwistNonzero` from Herglotz–Bochner, Fejér–Riesz domination and
Proposition d:projected-flatness in the common model (`ProjectedFlatnessModel`). -/
theorem twistNonzero_of (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (hPF : ProjectedFlatnessModel) : TwistNonzero := by
  intro P D _ g hg hgm hg1 d base hst _ hwt ξ hξ hS hB σ t τ hdata hτ
  obtain ⟨hσm, htτ, hUT⟩ := hdata
  obtain ⟨C, hC⟩ := hg
  obtain ⟨c, hc, hcw⟩ := hst.window_large
  set u0 : ℕ → ℂ := fun n => conj (g n) with hu0
  have hu0b : ∀ n, ‖u0 n‖ ≤ C := fun n => by rw [hu0, RCLike.norm_conj]; exact hC n
  have hu0m : CoprimeMultiplicative u0 := by
    have := hst.weight_mult 0
    rwa [show d.weight 0 = u0 from funext fun n => hwt 0 n] at this
  have hu01 : u0 1 = 1 := by rw [hu0]; simp [hg1]
  have hη := hξ.weightLimit
  rw [show d.weight = fun _ => u0 from funext fun j => funext fun n => hwt j n] at hη
  -- an initial-interval limit along a subsequence of `σ`
  have hNσ : Tendsto (fun j => d.N (σ j)) atTop atTop :=
    hst.tendsto_N.comp hσm.tendsto_atTop
  obtain ⟨j0, hj0⟩ := (hNσ.eventually_ge_atTop 1).exists_forall_of_atTop
  obtain ⟨φ, hφ, η', hη'⟩ := exists_weightLimit (fun j => d.N (σ (j + j0))) (fun _ => u0)
    (fun _ n => hu0b n) (fun j => hj0 _ (by omega))
  have hκ : StrictMono fun j => φ j + j0 := fun a b hab => by
    have := hφ hab; show φ a + j0 < φ b + j0; omega
  set χ : ℕ → ℕ := fun j => σ (φ j + j0) with hχ
  have hχm : StrictMono χ := hσm.comp hκ
  have hχt : Tendsto χ atTop atTop := hχm.tendsto_atTop
  have hNχ : Tendsto (fun j => d.N (χ j)) atTop atTop := hst.tendsto_N.comp hχt
  have hηχ : IsWeightLimit (fun j => d.lo (χ j)) (fun j => d.hi (χ j)) (fun _ => u0)
      (ξ.map Prod.snd) :=
    ⟨hη.1, fun f => (hη.2 f).comp hχt⟩
  have := hη'.1
  have hS' : MeasurePreserving shift2 η' η' := hη'.measurePreserving_shift2 hNχ
  have hne' : ∀ᶠ j in atTop, (Finset.Icc 1 (d.N (χ j))).Nonempty :=
    Eventually.of_forall fun j => Finset.nonempty_Icc.mpr (hj0 _ (by omega))
  have hB' : MemLp coord0 2 η' := hη'.memLp_coord0 hne' (fun _ n => hu0b n)
  have hAC' : HasACSpectrum (koopman hS') (hB'.toLp coord0) :=
    hasACSpectrum_bounded_twist hH hD hPF (N := fun j => d.N (χ j)) (u := fun _ => u0)
      (t := fun j => t (φ j + j0)) hNχ ⟨C, fun _ n => hu0b n⟩ (fun _ => hu0m)
      (fun _ => hu01) hτ (htτ.comp hκ.tendsto_atTop) (hUT.comp hκ) hη' hS' hB'
  -- domination by the initial-interval limit
  have hle : ξ.map Prod.snd ≤ ENNReal.ofReal c⁻¹ • η' :=
    weightLimit_le_smul hηχ hη' (fun j => hst.one_le_lo _) (fun j => hst.hi_le_N _) hc
      (hχt.eventually hcw)
  have hAC : HasACSpectrum (koopman hS) (hB.toLp coord0) :=
    hasACSpectrum_of_le_smul hD hH hS hS' ENNReal.ofReal_ne_top hle hB hB' hAC'
  exact rationalProjection_eq_zero_of_hasACSpectrum hAC

end
end GelfondSarnak.Morphic
