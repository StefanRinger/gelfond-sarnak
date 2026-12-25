import GelfondSarnak.Morphic.TransferCore
import GelfondSarnak.Morphic.ACReduction

/-!
# The transfer on the invariant model: assembly (Appendix E, proof of `d:ac-transfer`)

From the limit inequality `transfer_limit_L2` we remove the pair terms with `d:same-component` (they
vanish for distinct primes beyond a threshold), and then let the finite prime set grow, using
`∑ 1/p = ∞` (Mathlib). The ergodic decomposition (`d:tile-frequencies`) splits `G = ∑ 1_{X_i} G`.
This proves `ACTransferInvariant` from `FiniteErgodicDecomposition`, `SameComponentRestricted` and
`MultiplesMarginal`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction ENNReal
  NNReal

/-! ### Elementary facts -/

/-- For every `p₁` and `M` there is a finite set of primes `> p₁` with `∑ 1/p ≥ M`
(divergence of the prime reciprocals, Mathlib). -/
theorem exists_primes_primeV_ge (p₁ : ℕ) (M : ℝ) :
    ∃ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ p₁ < p) ∧ M ≤ primeV Ps := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  set f : ℕ → ℝ := Set.indicator {p | p.Prime ∧ p₁ < p} (fun n => 1 / (n : ℝ)) with hf
  have hf0 : 0 ≤ f := fun n => Set.indicator_nonneg (fun n _ => by positivity) n
  have hsum : Summable f := by
    refine summable_of_sum_le hf0 (c := M) fun u => ?_
    have e : ∑ x ∈ u, f x = primeV (u.filter (fun p => p.Prime ∧ p₁ < p)) := by
      rw [primeV, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n.Prime ∧ p₁ < n <;> simp [hf, Set.indicator, h]
    rw [e]
    exact (hcon _ fun p hp => (Finset.mem_filter.mp hp).2).le
  have hfin : Summable (Set.indicator {p | p.Prime ∧ p ≤ p₁} (fun n => 1 / (n : ℝ))) := by
    refine summable_of_ne_finset_zero (s := Finset.range (p₁ + 1)) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    exact Set.indicator_of_notMem (fun h : n ∈ {p : ℕ | p.Prime ∧ p ≤ p₁} => by
      simp only [Set.mem_ofPred_eq] at h; omega) _
  refine not_summable_one_div_on_primes ((hsum.add hfin).congr fun n => ?_)
  simp only [hf, Set.indicator, Set.mem_ofPred_eq]
  by_cases hp : n.Prime
  · by_cases h1 : p₁ < n
    · simp [hp, h1, show ¬ n ≤ p₁ by omega]
    · simp [hp, h1, show n ≤ p₁ by omega]
  · simp [hp]

/-- `x = 0` if `V x ≤ B √V + B` for arbitrarily large `V`. -/
theorem eq_zero_of_forall_large_le {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (h : ∀ M : ℝ, ∃ V : ℝ, M ≤ V ∧ V * x ≤ B * Real.sqrt V + B) : x = 0 := by
  by_contra hne
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  obtain ⟨V, hMV, hV⟩ := h ((2 * B / x + 1) ^ 2)
  set s := Real.sqrt V with hs
  have hV0 : 0 ≤ V := le_trans (sq_nonneg _) hMV
  have hsV : s ^ 2 = V := Real.sq_sqrt hV0
  have hs1 : 2 * B / x + 1 ≤ s := (le_abs_self _).trans (Real.abs_le_sqrt hMV)
  have hBx : 2 * B / x * x = 2 * B := div_mul_cancel₀ _ hxpos.ne'
  have hq : 0 ≤ 2 * B / x := by positivity
  have hs1' : 1 ≤ s := by linarith
  have hBs : B ≤ B * s := by nlinarith
  have h3 : s * (s * x) ≤ s * (2 * B) := by
    calc s * (s * x) = s ^ 2 * x := by ring
      _ = V * x := by rw [hsV]
      _ ≤ B * s + B := hV
      _ ≤ s * (2 * B) := by linarith
  have h2 : s * x ≤ 2 * B := le_of_mul_le_mul_left h3 (by linarith)
  have h4 : (2 * B / x + 1) * x ≤ s * x := mul_le_mul_of_nonneg_right hs1 hx
  rw [add_mul, hBx, one_mul] at h4
  linarith

theorem primeS2_le_two (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, 0 < p) : primeS2 Ps ≤ 2 := by
  have hsub : Ps ⊆ Finset.Ioo 0 (Ps.sup id + 1) := fun p hp =>
    Finset.mem_Ioo.mpr ⟨hPs p hp, Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  have h1 : primeS2 Ps ≤ ∑ i ∈ Finset.Ioo 0 (Ps.sup id + 1), ((i : ℝ) ^ 2)⁻¹ := by
    rw [primeS2]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
  exact h1.trans ((sum_Ioo_inv_sq_le (α := ℝ) 0 (Ps.sup id + 1)).trans_eq (by norm_num))

/-! ### Measures -/

variable {P : MorphicPresentation}

/-- Paper, `d:empirical-domination` (second inequality): `ρ ≤ D ν` for
`ν = D⁻¹ ∑_{r<D} T^r_* ρ`. -/
theorem le_smul_averagedMeasure {D : ℕ} (hD : 1 ≤ D) (ρ : Measure P.SysPoint) :
    ρ ≤ (D : ℝ≥0∞) • averagedMeasure D ρ := by
  rw [Measure.le_iff']
  intro s
  simp only [averagedMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : D ≠ 0))
    (ENNReal.natCast_ne_top D), one_mul]
  calc ρ s = ρ.map (P.sysStep 0) s := by rw [P.sysStep_zero, Measure.map_id]
    _ ≤ ∑ r ∈ Finset.range D, ρ.map (P.sysStep r) s :=
      Finset.single_le_sum (f := fun r => ρ.map (P.sysStep r) s) (fun _ _ => by simp)
        (Finset.mem_range.mpr (by omega))

/-- A closed set containing all points carries the full limit. -/
theorem IsFullLimit.measure_closed_eq_one {d : EmpiricalData P} {ρ : Measure P.SysPoint}
    (h : IsFullLimit d ρ) (hN : ∀ᶠ j in atTop, 1 ≤ d.N j) {F : Set P.SysPoint}
    (hF : IsClosed F) (hmem : ∀ j n, d.point j n ∈ F) : ρ F = 1 := by
  haveI := h.1
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ρ
  have hone : ∀ m : ℕ, ∫⁻ x, (hF.apprSeq m x : ℝ≥0∞) ∂ρ = 1 := by
    intro m
    set f := hF.apprSeq m
    set g : P.SysPoint →ᵇ ℝ :=
      ⟨⟨fun x => (f x : ℝ), Continuous.comp' NNReal.continuous_coe f.continuous⟩,
        f.map_bounded'⟩ with hg
    have hgi : Integrable (fun x => (f x : ℝ)) ρ := g.integrable ρ
    rw [lintegral_coe_eq_integral _ hgi]
    have hav := h.tendsto_real g
    have hconst : ∀ᶠ j in atTop,
        ((d.N j : ℝ))⁻¹ * ∑ n ∈ Finset.Icc 1 (d.N j), g (d.point j n) = 1 := by
      filter_upwards [hN] with j hj
      have hg1 : ∀ n, g (d.point j n) = 1 := fun n => by
        show ((f (d.point j n) : ℝ≥0) : ℝ) = 1
        rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF m (hmem j n)]
        simp
      simp only [hg1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        Nat.add_sub_cancel]
      exact inv_mul_cancel₀ (by exact_mod_cast (by omega : d.N j ≠ 0))
    have hlim1 := tendsto_nhds_unique hav (tendsto_const_nhds.congr' (hconst.mono fun j hj =>
      hj.symm))
    have : (∫ x, (f x : ℝ) ∂ρ) = 1 := hlim1
    rw [this, ENNReal.ofReal_one]
  have hlim' : Tendsto (fun m : ℕ => ∫⁻ x, (hF.apprSeq m x : ℝ≥0∞) ∂ρ) atTop (𝓝 1) := by
    simp only [hone]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim'

/-- `ν` sees the same tags as `ρ`. -/
theorem averagedMeasure_tags {D : ℕ} (ρ : Measure P.SysPoint) {T : Set ℂ}
    (hTm : MeasurableSet T) (hT : ρ {p | p.2 ∉ T} = 0) :
    averagedMeasure D ρ {p | p.2 ∉ T} = 0 := by
  have hmeas : MeasurableSet {p : P.SysPoint | p.2 ∉ T} :=
    (hTm.preimage measurable_snd).compl
  simp only [averagedMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_zero fun r _ => ?_, mul_zero]
  rw [Measure.map_apply (P.measurable_sysStep r) hmeas]
  exact hT

/-! ### Data along subsequences -/

theorem standing_reindex {d : EmpiricalData P} (hst : d.Standing) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (d.reindex φ).Standing := by
  obtain ⟨c₀, hc₀, hwl⟩ := hst.window_large
  obtain ⟨C, hC⟩ := hst.weight_bounded
  exact ⟨hst.tendsto_N.comp hφ.tendsto_atTop, fun j => hst.one_le_lo _,
    fun j => hst.hi_le_N _, ⟨c₀, hc₀, hφ.tendsto_atTop.eventually hwl⟩,
    ⟨C, fun j n => hC _ n⟩, fun j => hst.weight_mult _⟩

/-! ### Vanishing of the pairing -/

/-- Paper, proof of d:ac-transfer ("The transfer on an invertible model"), for one
observable: if `H ∈ L²(ν)` (with `ρ ≤ K ν`) satisfies `∫ H(x) conj(H(y)) dτ = 0` for every
`T^{Dp} × T^{Dq}`-invariant finite measure `τ` with marginals `≤ ρ` and all distinct primes
`p, q > p₀`, then `∫ conj(B(y)) H(x) dξ = 0`. The pair limits are extracted along a
subsequence for each finite prime set; the prime set then grows (`∑ 1/p = ∞`). -/
theorem pairing_eq_zero_of_pairOrthogonal {D : ℕ} {d : EmpiricalData P} (hst : d.Standing)
    (hres : d.FewResets D) (htags : d.FiniteTags)
    {ξ : Measure P.JointPoint} (hξ : IsJointLimit d ξ) {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) {c : ℝ} (hc : 0 < c)
    (hcl : Tendsto (fun j => ((d.window j).card : ℝ) / d.N j) atTop (𝓝 c)) (E : Finset ℕ)
    (hmult : ∀ h : ℕ, 1 ≤ h → (∀ p : ℕ, p.Prime → p ∣ h → p ∉ E) →
      ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (h : ℂ) / d.N j *
        ∑ m ∈ Finset.Icc 1 (d.N j / h), f (d.point j (h * m))) atTop (𝓝 (∫ x, f x ∂ρ)))
    {ν : Measure P.SysPoint} [IsFiniteMeasure ν] {K : ℝ≥0∞} (hK : K ≠ ∞) (hρν : ρ ≤ K • ν)
    {H : P.SysPoint → ℂ} (hH : MemLp H 2 ν) (p₀ : ℕ)
    (horth : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
      ∀ (τ : Measure (P.SysPoint × P.SysPoint)) [IsFiniteMeasure τ],
        MeasurePreserving (Prod.map (P.sysStep (D * p)) (P.sysStep (D * q))) τ τ →
        τ.map Prod.fst ≤ ρ → τ.map Prod.snd ≤ ρ → ∫ z, H z.1 * conj (H z.2) ∂τ = 0) :
    ∫ z, conj (z.2 0) * H z.1 ∂ξ = 0 := by
  classical
  have := hρ.1
  obtain ⟨C0, hC0⟩ := hst.weight_bounded
  set C := max C0 1 with hCdef
  have hC : 1 ≤ C := le_max_right _ _
  have hbC : ∀ j n, ‖d.weight j n‖ ≤ C := fun j n => (hC0 j n).trans (le_max_left _ _)
  set I := ∫ x, ‖H x‖ ^ 2 ∂ρ with hI
  set A := Real.sqrt I with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set B := 2 * (C + C ^ 2) * A with hB
  have hC0' : 0 ≤ C := zero_le_one.trans hC
  suffices hx : c * ‖∫ z, conj (z.2 0) * H z.1 ∂ξ‖ = 0 by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h hc.ne'
    · exact norm_eq_zero.mp h
  refine eq_zero_of_forall_large_le (B := B) (by positivity) (by positivity) fun M => ?_
  -- a finite set of large primes with `V ≥ M`
  obtain ⟨Ps, hPs, hMV⟩ := exists_primes_primeV_ge (max p₀ (E.sup id)) M
  refine ⟨primeV Ps, hMV, ?_⟩
  have hPrime : ∀ p ∈ Ps, p.Prime := fun p hp => (hPs p hp).1
  have hgt : ∀ p ∈ Ps, p₀ < p := fun p hp =>
    lt_of_le_of_lt (le_max_left _ _) (hPs p hp).2
  have hnotE : ∀ p ∈ Ps, ∀ r : ℕ, r.Prime → r ∣ p → r ∉ E := by
    intro p hp r hr hrp hrE
    have hrp' : r = p := (Nat.prime_dvd_prime_iff_eq hr (hPrime p hp)).mp hrp
    have h1 : r ≤ E.sup id := Finset.le_sup (f := id) hrE
    have h2 : E.sup id < p := lt_of_le_of_lt (le_max_right _ _) (hPs p hp).2
    omega
  -- extraction of the pair limits along a subsequence
  set T0 : Set ℂ := Set.range fun p : ℕ × ℕ => (d.point p.1 p.2).2 with hT0
  have hK1 : IsCompact (Set.univ ×ˢ T0 : Set P.SysPoint) :=
    isCompact_univ.prod htags.isCompact
  have hKK : IsCompact ((Set.univ ×ˢ T0 : Set P.SysPoint) ×ˢ (Set.univ ×ˢ T0)) :=
    hK1.prod hK1
  obtain ⟨φ, hφ, hS⟩ := exists_subseq_tendsto_finiteMeasure_family (Ps ×ˢ Ps) hKK
    (fun i j => d.pairMeasure j i.1 i.2) (fun i j => d.pairMeasure_univ_le j _ _)
    (fun i j => d.pairMeasure_compl j _ _ hKK.isClosed.measurableSet fun m =>
      ⟨⟨Set.mem_univ _, ⟨(j, i.1 * m), rfl⟩⟩, ⟨Set.mem_univ _, ⟨(j, i.2 * m), rfl⟩⟩⟩)
  choose! τ' hτfin hτlim using hS
  set τ : ℕ → ℕ → Measure (P.SysPoint × P.SysPoint) := fun p q => τ' (p, q) with hτdef
  -- the data along the subsequence
  set d' := d.reindex φ with hd'
  have hst' : d'.Standing := standing_reindex hst hφ
  have hres' : d'.FewResets D := hres.comp hφ.tendsto_atTop
  have hξ' : IsJointLimit d' ξ := ⟨hξ.1, fun f => (hξ.2 f).comp hφ.tendsto_atTop⟩
  have hρ' : IsFullLimit d' ρ := ⟨hρ.1, fun f => (hρ.2 f).comp hφ.tendsto_atTop⟩
  have hcl' : Tendsto (fun j => ((d'.window j).card : ℝ) / d'.N j) atTop (𝓝 c) :=
    hcl.comp hφ.tendsto_atTop
  have hwin' : ∀ j, d'.window j ⊆ Finset.Icc 1 (d'.N j) := fun j =>
    Finset.Icc_subset_Icc (hst'.one_le_lo j) (hst'.hi_le_N j)
  have hm1 : ∀ p ∈ Ps, ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (p : ℂ) / d'.N j *
      ∑ m ∈ Finset.Icc 1 (d'.N j / p), f (d'.point j (p * m))) atTop (𝓝 (∫ x, f x ∂ρ)) :=
    fun p hp f => (hmult p (hPrime p hp).one_le (hnotE p hp) f).comp hφ.tendsto_atTop
  have hm2 : ∀ p ∈ Ps, ∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => ((p ^ 2 : ℕ) : ℂ) / d'.N j *
      ∑ m ∈ Finset.Icc 1 (d'.N j / p ^ 2), f (d'.point j (p ^ 2 * m))) atTop
        (𝓝 (∫ x, f x ∂ρ)) := fun p hp f =>
    (hmult (p ^ 2) (Nat.one_le_pow _ _ (hPrime p hp).pos)
      (fun r hr hrp => hnotE p hp r hr (hr.dvd_of_dvd_pow hrp)) f).comp hφ.tendsto_atTop
  have hτ : ∀ p ∈ Ps, ∀ q ∈ Ps, ∀ f : P.SysPoint × P.SysPoint →ᵇ ℂ,
      Tendsto (fun j => ∫ z, f z ∂(d'.pairMeasure j p q)) atTop (𝓝 (∫ z, f z ∂(τ p q))) :=
    fun p hp q hq f => hτlim (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩) f
  have hfin : ∀ p ∈ Ps, ∀ q ∈ Ps, IsFiniteMeasure (τ p q) := fun p hp q hq =>
    hτfin (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
  have hτ1 : ∀ p ∈ Ps, ∀ q ∈ Ps, (τ p q).map Prod.fst ≤ ρ := by
    intro p hp q hq
    haveI := hfin p hp q hq
    exact pairLimit_marginal_le (d := d') (hPrime p hp).one_le Prod.fst continuous_fst
      (fun j m => rfl) (fun j m hm => (Finset.mem_filter.mp hm).2.1) hwin' hρ' (hτ p hp q hq)
  have hτ2 : ∀ p ∈ Ps, ∀ q ∈ Ps, (τ p q).map Prod.snd ≤ ρ := by
    intro p hp q hq
    haveI := hfin p hp q hq
    exact pairLimit_marginal_le (d := d') (hPrime q hq).one_le Prod.snd continuous_snd
      (fun j m => rfl) (fun j m hm => (Finset.mem_filter.mp hm).2.2) hwin' hρ' (hτ p hp q hq)
  have hzero : ∀ p ∈ Ps, ∀ q ∈ Ps.filter (fun q => p < q),
      ‖∫ z, H z.1 * conj (H z.2) ∂(τ p q)‖ = 0 := by
    intro p hp q hq
    obtain ⟨hq, hpq⟩ := Finset.mem_filter.mp hq
    haveI := hfin p hp q hq
    have hinv := pairLimit_invariant (d := d') (hPrime p hp).one_le (hPrime q hq).one_le hres'
      hst'.tendsto_N hwin' (hτ p hp q hq)
    rw [horth p q (hPrime p hp) (hPrime q hq) hpq.ne (hgt p hp) (hgt q hq) (τ p q) hinv
      (hτ1 p hp q hq) (hτ2 p hp q hq), norm_zero]
  have hmain := transfer_limit_L2 hst' hξ' hρ' hc hcl' Ps hPrime hm1 hm2 τ hτ hτ1 hτ2 hK hρν
    hC (fun j n => hbC _ n) hH
  rw [Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero (hzero p hp), mul_zero, add_zero,
    Real.sqrt_mul (primeV_nonneg Ps)] at hmain
  have hS2 := primeS2_le_two Ps fun p hp => (hPrime p hp).pos
  have hpos : 0 ≤ (C + C ^ 2) * A * Real.sqrt (primeV Ps) := by positivity
  calc primeV Ps * (c * ‖∫ z, conj (z.2 0) * H z.1 ∂ξ‖)
      ≤ C * A * Real.sqrt (primeV Ps) + (C + C ^ 2) * primeS2 Ps * A +
          C ^ 2 * (Real.sqrt (primeV Ps) * A) := hmain
    _ ≤ C * A * Real.sqrt (primeV Ps) + (C + C ^ 2) * 2 * A +
          C ^ 2 * (Real.sqrt (primeV Ps) * A) := by gcongr
    _ = B * Real.sqrt (primeV Ps) + B - (C + C ^ 2) * A * Real.sqrt (primeV Ps) := by
          rw [hB]; ring
    _ ≤ B * Real.sqrt (primeV Ps) + B := by linarith

/-! ### The statements `ACTransferInvariant` -/

/-- Paper, proof of d:ac-transfer, paragraph "The transfer on an invertible model". Proves
`ACTransferInvariant` from the ergodic decomposition (`d:tile-frequencies`),
`d:same-component` (restricted form) and `d:multiples-marginal`. -/
theorem acTransferInvariant_of (hE : FiniteErgodicDecomposition)
    (hS : SameComponentRestricted) (hM : MultiplesMarginal) : ACTransferInvariant := by
  classical
  intro P D hD d hst hres htags ξ hξ ρ hρ c hc hcl hν G hG hAC
  haveI := hρ.1
  haveI := hξ.1
  haveI : IsProbabilityMeasure (averagedMeasure D ρ) := isProbabilityMeasure_averagedMeasure hD ρ
  have hρν : ρ ≤ (D : ℝ≥0∞) • averagedMeasure D ρ := le_smul_averagedMeasure hD ρ
  have hDK : (D : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top D
  -- the tags
  set T0 : Set ℂ := Set.range fun p : ℕ × ℕ => (d.point p.1 p.2).2 with hT0
  have hρT : ρ {p | p.2 ∉ T0} = 0 := by
    have hcl0 : IsClosed {p : P.SysPoint | p.2 ∈ T0} := htags.isClosed.preimage continuous_snd
    have h1 := hρ.measure_closed_eq_one (hst.tendsto_N.eventually_ge_atTop 1) hcl0
      (fun j n => ⟨(j, n), rfl⟩)
    exact (prob_compl_eq_zero_iff hcl0.measurableSet).mpr h1
  have hνT := averagedMeasure_tags (D := D) ρ htags.measurableSet hρT
  -- the ergodic decomposition and the thresholds of `d:same-component`
  obtain ⟨k, A, hAm, hAinv, hAdisj, hAcov, hAerg⟩ := hE P (averagedMeasure D ρ) hν
    ⟨T0, htags, hνT⟩
  have hp0 := fun i => hS P D hD (averagedMeasure D ρ) hν ⟨T0, htags, hνT⟩ (A i) (hAm i) (hAinv i)
    (hAerg i).1 (hAerg i).2
  choose p₀ hp₀ using hp0
  obtain ⟨E, hEm⟩ := hM P D hD d hst hres htags ρ hρ
  -- every piece `1_{X_i} G` pairs to zero
  have hpiece : ∀ i, ∫ z, conj (z.2 0) * (A i).indicator G z.1 ∂ξ = 0 := by
    intro i
    refine pairing_eq_zero_of_pairOrthogonal hst hres htags hξ hρ hc hcl E hEm hDK hρν
      (hG.indicator (hAm i)) (Finset.univ.sup p₀) ?_
    intro p q hp hq hpq hp0 hq0 τ _ hinv h1 h2
    have hle : p₀ i ≤ Finset.univ.sup p₀ := Finset.le_sup (f := p₀) (Finset.mem_univ i)
    exact hp₀ i p q hp hq hpq (lt_of_le_of_lt hle hp0) (lt_of_le_of_lt hle hq0) τ hinv D hDK
      (h1.trans hρν) (h2.trans hρν) G hG hAC
  -- `G = ∑ 1_{X_i} G` a.e.
  have hξle : ξ.map Prod.fst ≤ (ENNReal.ofReal c⁻¹ * D) • averagedMeasure D ρ :=
    le_smul_trans (marginal_le_of_full hst hξ hρ hc hcl) hρν
  have hK' : ENNReal.ofReal c⁻¹ * D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDK
  have hξν : ξ.map Prod.fst ≪ averagedMeasure D ρ :=
    Measure.absolutelyContinuous_of_le_smul hξle
  have hsumG : ∀ᵐ x ∂(averagedMeasure D ρ), G x = ∑ i, (A i).indicator G x := by
    have hcov : ∀ᵐ x ∂(averagedMeasure D ρ), x ∈ ⋃ i, A i := ae_iff.mpr hAcov
    filter_upwards [hcov] with x hx
    obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hx
    rw [Finset.sum_eq_single i0 (fun i _ hi => Set.indicator_of_notMem
      (fun hxi => Set.disjoint_left.mp (hAdisj hi) hxi hi0) _)
      (fun h => absurd (Finset.mem_univ i0) h), Set.indicator_of_mem hi0]
  have hsumξ : ∀ᵐ z ∂ξ, G z.1 = ∑ i, (A i).indicator G z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hξν.ae_le hsumG)
  -- integrability of the pieces
  obtain ⟨Cw, -, hCw⟩ := hξ.ae_weightBall hst
  have hbd : ∀ᵐ z ∂ξ, ‖conj (z.2 0)‖ ≤ Cw :=
    (ae_of_ae_map measurable_snd.aemeasurable hCw).mono fun z hz => by
      rw [Complex.norm_conj]; exact hz 0
  have hint : ∀ i, Integrable (fun z => conj (z.2 0) * (A i).indicator G z.1) ξ := by
    intro i
    have hHi : MemLp ((A i).indicator G) 2 (ξ.map Prod.fst) :=
      (hG.indicator (hAm i)).of_measure_le_smul hK' hξle
    have hint1 : Integrable ((A i).indicator G) (ξ.map Prod.fst) :=
      MemLp.integrable one_le_two hHi
    have hint2 : Integrable (fun z : P.JointPoint => (A i).indicator G z.1) ξ :=
      hint1.comp_measurable measurable_fst
    exact hint2.bdd_mul
      (Complex.continuous_conj.comp ((continuous_apply 0).comp continuous_snd)).aestronglyMeasurable
      hbd
  calc ∫ z, conj (z.2 0) * G z.1 ∂ξ
      = ∫ z, ∑ i, conj (z.2 0) * (A i).indicator G z.1 ∂ξ :=
        integral_congr_ae (hsumξ.mono fun z hz => by beta_reduce; rw [hz, Finset.mul_sum])
    _ = ∑ i, ∫ z, conj (z.2 0) * (A i).indicator G z.1 ∂ξ :=
        integral_finsetSum _ fun i _ => hint i
    _ = 0 := Finset.sum_eq_zero fun i _ => hpiece i

end

end GelfondSarnak.Morphic
