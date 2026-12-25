import GelfondSarnak.Morphic.WeightJoint
import GelfondSarnak.Morphic.WeightCaps
import GelfondSarnak.Morphic.SpectralClass
import GelfondSarnak.Morphic.CrossType

/-!
# `d:weight-spectrum` for a general bound, from the one-bounded case

Paper, proof of Theorem `d:weight-spectrum`, paragraph "For a general bound `C ≥ 1`":
"define `c_{j,p} = max(1, sup_{l≥1}|u_j(p^l)|)` and the multiplicative one-bounded `u'_j` by
`u'_j(p^l) = u_j(p^l)/c_{j,p}` for `l ≥ 1`. [...] In `u_j(n) = u'_j(n) ∏_{p∣n} c_{j,p}`,
truncating to `p ≤ R` has mean error at most `C ∑_{p>R}(c_{j,p}−1)/p ≤ C(C−1)/R` [...]. Its
pointwise bound `2C` gives a vanishing mean-square error too. Thus in a common model the
original coordinate is the `L²` limit of the reduced coordinate times `∏_{p≤R, p∣n} c_p`. These
are bounded periodic multipliers; their finite Fourier series translate spectra by rational
points and preserve the closed subspace just described."

The common model is the joint limit of `WeightJoint.lean`; the class "absolutely continuous plus
rational atoms" and its closedness are in `SpectralClass.lean`; the arithmetic is in
`WeightCaps.lean`. The one-bounded case is `WeightSpectrumOneBounded`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
  NNReal

/-- Statement, proved (`weightSpectrumOneBounded_of` in `TwistRestoration.lean`) from the
common model with projected flatness `OneBoundedCommonModel`.
Paper: d:weight-spectrum (main clause, initial intervals) for one-bounded
weights ("Begin with `C = 1` [...] This proves Theorem d:weight-spectrum for one-bounded weights
on initial intervals."). Same statement as `WeightSpectrumInitial` with `C = 1`. -/
def WeightSpectrumOneBounded : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ), Tendsto N atTop atTop →
    (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    ∀ η : Measure Seq2, IsWeightLimit (fun _ => 1) N u η →
    ∀ (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η),
      ∃ σac σr : Measure Circle1,
        IsSpectralMeasure (koopman hS) (hB.toLp coord0) (σac + σr) ∧
        σac ≪ (volume : Measure Circle1) ∧ σr rationalPointsᶜ = 0

/-! ### `L²` lemmas -/

theorem inner_toLp_koopman_iterate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {F : X → ℂ} (hF : MemLp F 2 μ) (n : ℕ) :
    ⟪hF.toLp F, (⇑(koopman hT))^[n] (hF.toLp F)⟫_ℂ = ∫ x, conj (F x) * F (T^[n] x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hF, koopman_iterate_ae hT hF n] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, Function.comp_apply, mul_comm]

/-- Finite sums of `L²` functions whose vectors have spectral measures in the class. -/
theorem hasACRat_toLp_finsetSum (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {ι : Type*} (F : ι → X → ℂ)
    (hF : ∀ i, MemLp (F i) 2 μ) (s : Finset ι) :
    (∀ i ∈ s, HasACRat (koopman hT) ((hF i).toLp (F i))) →
      ∀ h : MemLp (∑ i ∈ s, F i) 2 μ, HasACRat (koopman hT) (h.toLp (∑ i ∈ s, F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    have e : h.toLp (∑ i ∈ (∅ : Finset ι), F i) = (MemLp.zero : MemLp (0 : X → ℂ) 2 μ).toLp 0 :=
      MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)
    rw [e, MemLp.toLp_zero]
    exact hasACRat_zero _
  | insert a s ha ih =>
    intro hA h
    have hs : MemLp (∑ i ∈ s, F i) 2 μ := memLp_finsetSum' s fun i _ => hF i
    have e : h.toLp (∑ i ∈ insert a s, F i) = ((hF a).add hs).toLp (F a + ∑ i ∈ s, F i) :=
      MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [Finset.sum_insert ha])
    rw [e, MemLp.toLp_add (hF a) hs]
    exact (hA a (Finset.mem_insert_self a s)).add hH hD
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) hs)

/-! ### The empirical error -/

theorem norm_sq_add_le_of_le {x y : ℂ} {C δ : ℝ} (hx : ‖x‖ ≤ 2 * C) (hy : ‖y‖ ≤ δ) :
    ‖x + y‖ ^ 2 ≤ 4 * C * ‖x‖ + 2 * δ ^ 2 := by
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have h0 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h1 : ‖x‖ ^ 2 ≤ 2 * C * ‖x‖ := by nlinarith
  have h2 : ‖y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hy0 hy 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Pointwise: `|u(n) − u'(n) Φ_G(ζ^n)|² ≤ 4C |u(n) − u'(n) g_R(n)| + 2δ²`. -/
theorem norm_sq_interp_error_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hC : 1 ≤ C) (hb : ∀ n, ‖u n‖ ≤ C) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hQR : ∀ p, p.Prime → p ≤ R → p ∣ Q) (G : Fin Q → ℂ) {δ : ℝ}
    (hδ : ∀ r : Fin Q, ‖(capMultiplier u R r : ℂ) - G r‖ ≤ δ) (n : ℕ) :
    ‖u n - reducedWeight u n * interpPoly Q G (rootQ Q ^ n)‖ ^ 2 ≤
      4 * C * ‖u n - reducedWeight u n * (capMultiplier u R n : ℂ)‖ + 2 * δ ^ 2 := by
  have hC1 : max C 1 = C := max_eq_left hC
  have hxy : u n - reducedWeight u n * interpPoly Q G (rootQ Q ^ n) =
      (u n - reducedWeight u n * (capMultiplier u R n : ℂ)) +
        reducedWeight u n * ((capMultiplier u R n : ℂ) - interpPoly Q G (rootQ Q ^ n)) := by
    ring
  have h2 : ‖(capMultiplier u R n : ℂ) - interpPoly Q G (rootQ Q ^ n)‖ ≤ δ := by
    rw [interpPoly_rootQ_pow hQ, ← capMultiplier_mod u hQR n]
    exact hδ ⟨n % Q, Nat.mod_lt n (by omega)⟩
  have hw := norm_reducedWeight_le_one hu hb n
  have hy : ‖reducedWeight u n * ((capMultiplier u R n : ℂ) - interpPoly Q G (rootQ Q ^ n))‖
      ≤ δ := by
    rw [norm_mul]
    calc _ ≤ 1 * δ := mul_le_mul hw h2 (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hg : ‖reducedWeight u n * (capMultiplier u R n : ℂ)‖ ≤ C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (capMultiplier_pos u R n).le]
    calc _ ≤ 1 * C := mul_le_mul hw ((capMultiplier_le hu hb R n).trans (le_of_eq hC1))
          (capMultiplier_pos u R n).le zero_le_one
      _ = C := one_mul C
  have hx : ‖u n - reducedWeight u n * (capMultiplier u R n : ℂ)‖ ≤ 2 * C := by
    have := norm_sub_le (u n) (reducedWeight u n * (capMultiplier u R n : ℂ))
    linarith [hb n]
  rw [hxy]
  exact norm_sq_add_le_of_le hx hy

/-- `∑_{n ≤ N} |u(n) − u'(n) Φ_G(ζ^n)|² ≤ 4C · C(C−1)N/R + 2δ²N` when `G` is `δ`-close to the
cap multiplier on residues. -/
theorem sum_sq_interp_error_le {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) {C : ℝ}
    (hC : 1 ≤ C) (hb : ∀ n, ‖u n‖ ≤ C) {R Q : ℕ} (hR : 1 ≤ R) (hQ : 1 ≤ Q)
    (hQR : ∀ p, p.Prime → p ≤ R → p ∣ Q) (G : Fin Q → ℂ) {δ : ℝ}
    (hδ : ∀ r : Fin Q, ‖(capMultiplier u R r : ℂ) - G r‖ ≤ δ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖u n - reducedWeight u n * interpPoly Q G (rootQ Q ^ n)‖ ^ 2 ≤
      4 * C * (C * (C - 1) * ((N : ℝ) / R)) + 2 * δ ^ 2 * N := by
  have hmain := sum_norm_sub_capMultiplier_le hu hb hR N
  rw [max_eq_left hC] at hmain
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.Icc 1 N) =>
    norm_sq_interp_error_le hu hC hb hQ hQR G hδ n
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, Nat.add_sub_cancel] at hsum
  have h4 : (0 : ℝ) ≤ 4 * C := by linarith
  have := mul_le_mul_of_nonneg_left hmain h4
  linarith

/-! ### One truncation level -/

/-- One truncation level `R`: on Lebesgue-null Borel sets avoiding `ℚ/ℤ`, the coordinate
spectral measure has mass at most `2 · 4C · C(C−1)/R`. -/
theorem measure_le_truncation (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h1 : WeightSpectrumOneBounded)
    {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} (hN : Tendsto N atTop atTop) (hN1 : ∀ j, 1 ≤ N j)
    {C : ℝ} (hC : 1 ≤ C) (hb : ∀ j n, ‖u j n‖ ≤ C) (hu : ∀ j, CoprimeMultiplicative (u j))
    {η : Measure Seq2} (hη : IsWeightLimit (fun _ => 1) N u η)
    (hS : MeasurePreserving shift2 η η) (hB : MemLp coord0 2 η) {σ : Measure Circle1}
    (hσ : IsSpectralMeasure (koopman hS) (hB.toLp coord0) σ) {R : ℕ} (hR : 1 ≤ R)
    {E : Set Circle1} (hE : MeasurableSet E) (h0 : (volume : Measure Circle1) E = 0)
    (hd : Disjoint E rationalPoints) :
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
  obtain ⟨σac, σr, hσ', hac, hr⟩ := h1 (fun j => N (φ₁ (φ₂ j))) (fun j => u' (φ₁ (φ₂ j))) hNψ
    (fun j n => hu'b _ n) (fun j => coprimeMultiplicative_reducedWeight (hu _)) η' hη' hS' hB'
  have hACR' : ACRat (σac + σr) := ACRat.of_decomp hac hr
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
  have hσ₂ : IsSpectralMeasure (koopman hT) (hF₂.toLp F₂) (σac + σr) := by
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
      ((σac + σr).map (· + (((k : ℝ) / Q : ℝ) : Circle1))) := by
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
  have hAc : ∀ k ∈ Finset.range Q, HasACRat (koopman hT) ((hFc k).toLp (Fc k)) := by
    intro k _
    have hrat : (((k : ℝ) / Q : ℝ) : Circle1) ∈ rationalPoints :=
      ⟨(k : ℚ) / Q, by simp⟩
    have h0k : HasACRat (koopman hT) ((hFk k).toLp (Fk k)) :=
      ⟨_, hrot k, hACR'.map_add hrat⟩
    have := h0k.smul (a k)
    rwa [← MemLp.toLp_const_smul (a k) (hFk k)] at this
  have hW : MemLp (∑ k ∈ Finset.range Q, Fc k) 2 ξ := memLp_finsetSum' _ fun k _ => hFc k
  have hsumv : HasACRat (koopman hT) (hW.toLp (∑ k ∈ Finset.range Q, Fc k)) :=
    hasACRat_toLp_finsetSum hH hD hT Fc hFc _ hAc hW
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
  have hnear := hσ₁.measure_le_of_near hH hD hsumv hE h0 hd
  rw [hnorm] at hnear
  refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-! ### The general bound -/

/-- Paper: d:weight-spectrum (main clause, initial intervals) for bounded weights, proved from
the one-bounded case (`WeightSpectrumOneBounded`) by the paragraph "For a general bound": prime
caps, reduced weights, periodic multipliers, rotation of spectra by rational points and
closedness of the class (Herglotz and Fejér–Riesz). This proves
`WeightSpectrumInitial` from `WeightSpectrumOneBounded`. -/
theorem weightSpectrumInitial_of (hH : MorphicInputs.HerglotzIsometry)
    (hD : MorphicInputs.SpectralDomination) (h1 : WeightSpectrumOneBounded) :
    WeightSpectrumInitial := by
  intro N u hN hC hu η hη hS hB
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
  have hACR : ACRat σ := by
    intro E hE h0 hd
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
    have hmain := measure_le_truncation (N := fun j => N (j + j₀)) (u := fun j => u (j + j₀))
      hH hD h1 hN0 hN1 hC1 (fun j n => hb (j + j₀) n) (fun j => hu (j + j₀)) hη0 hS hB hσ hR1
      hE h0 hd
    have hle : 2 * (4 * C * (C * (C - 1)) / R) ≤ (ε : ℝ) := by
      have h2 := (div_lt_iff₀ hε').mp hR
      rw [show 2 * (4 * C * (C * (C - 1)) / R) = 8 * C * (C * (C - 1)) / R by ring,
        div_le_iff₀ hRpos]
      linarith
    calc σ E ≤ ENNReal.ofReal (2 * (4 * C * (C * (C - 1)) / R)) := hmain
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
      _ = 0 + ((ε : ℝ≥0) : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal, zero_add]
  obtain ⟨σac, σr, hdec, hac, hr⟩ := hACR.decomp
  refine ⟨σac, σr, ?_, hac, hr⟩
  rw [← hdec]
  exact hσ

end
end GelfondSarnak.Morphic
