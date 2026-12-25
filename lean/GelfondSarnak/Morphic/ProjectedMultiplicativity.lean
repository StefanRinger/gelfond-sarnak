import GelfondSarnak.Morphic.ModelMultiples

/-!
# Projected multiplicativity (d:projected-multiplicativity)

Paper, proof of Theorem `d:weight-spectrum`: "Multiplicativity before the limit, and
commutation with the coprimality indicator, imply
`J_d A° = a(d) A°` on `(n, d) = 1`. (d:projected-multiplicativity)
This is the precise multiplicative identity retained after projection; `A°` itself need not be
multiplicative."

Here `A` is the coordinate of `a_j(n)` in the common model, `A° = A − 𝓡A` with the rational
projection of the respective model, `J_d` is the pullback along `multPt d` from the model along
the windows `M_j` to the model along the windows `⌊M_j/d⌋`, `a(d) = lim_j a_j(d)`, and the
coprimality indicator is the continuous residue test `resFun d (copIndicator d)`, equal to
`1_{(n,d)=1}` at every sample point.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

theorem measurable_modelA : Measurable modelA :=
  measurable_ballPart.comp ((measurable_pi_apply _).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))

theorem memLp_modelA_of (ξ : Measure ModelPt) [IsFiniteMeasure ξ] : MemLp modelA 2 ξ :=
  MemLp.of_bound measurable_modelA.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => norm_ballPart_le _)

theorem memLp_modelA_multPt (ξ : Measure ModelPt) [IsFiniteMeasure ξ] (d : ℕ) :
    MemLp (modelA ∘ multPt d) 2 ξ :=
  MemLp.of_bound (measurable_modelA.comp (measurable_multPt d)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => norm_ballPart_le _)

/-- `a(mn) = a(m) a(n)` for coprime `m, n ≥ 1`, `a(m) = u(m) m^{-it}`. -/
theorem aArr_mul_of_coprime {u : ℕ → ℂ} (hmult : CoprimeMultiplicative u) (t : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n) :
    aArr u t (m * n) = aArr u t m * aArr u t n := by
  unfold aArr
  rw [hmult m n hm hn hmn]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_mul, Real.log_mul hm0 hn0]
  have : (((-(t * (Real.log m + Real.log n))) : ℝ) : ℂ) * Complex.I =
      (((-(t * Real.log m)) : ℝ) : ℂ) * Complex.I + (((-(t * Real.log n)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add]
  ring

/-- The arrays of the model lie in the unit disc. -/
def aGood : Set ModelPt := {ω | ∀ i : AffIdx, ‖ω.2.2.1 i‖ ≤ 1}

theorem isClosed_aGood : IsClosed aGood := by
  have : aGood = ⋂ i : AffIdx, {ω : ModelPt | ‖ω.2.2.1 i‖ ≤ 1} := by
    ext ω; simp [aGood]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le
    (continuous_norm.comp ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))) continuous_const

theorem modelPoint_mem_aGood {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} (t : ℕ → ℝ)
    (hu : ∀ j n, ‖u j n‖ ≤ 1) (j n : ℕ) : modelPoint N u t j n ∈ aGood := fun i =>
  norm_extendByZero_le zero_le_one (norm_aArr_le (hu j) (t j)) _

theorem modelPoint_a00 (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (modelPoint N u t j n).2.2.1 (0, 0) = aArr (u j) (t j) n := by
  have := affArr_zero_nat (aArr (u j) (t j)) hn 0
  show affArr (aArr (u j) (t j)) n (0, 0) = _
  simpa using this

/-- Multiplicativity in the limit: almost surely on `(n, d) = 1`,
`A(multPt d ω) = a(d) A(ω)`. -/
theorem ae_multiplicative {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ' : Measure ModelPt}
    (hξ' : IsPointLimit M (modelPoint N u t) ξ') (hu : ∀ j n, ‖u j n‖ ≤ 1)
    (hmult : ∀ j, CoprimeMultiplicative (u j)) {ad : ℂ}
    (had : Tendsto (fun j => aArr (u j) (t j) d) atTop (𝓝 ad)) :
    ∀ᵐ ω ∂ξ', resFun d (copIndicator d) ω * modelA (multPt d ω) =
      ad * (resFun d (copIndicator d) ω * modelA ω) := by
  haveI := hξ'.1
  have hMev : ∀ᶠ j in atTop, 1 ≤ M j := hM.eventually (eventually_ge_atTop 1)
  have hgood : ∀ᵐ ω ∂ξ', ω ∈ aGood :=
    hξ'.ae_mem_of_eventually hMev isClosed_aGood (fun j n _ => modelPoint_mem_aGood t hu j n)
  set i₀ : AffIdx := multIdx d (0, 0) with hi₀
  set h : ModelPt → ℝ := fun ω => ‖resFun d (copIndicator d) ω *
    (clampC 1 (ω.2.2.1 i₀) - ad * clampC 1 (ω.2.2.1 (0, 0)))‖ with hhdef
  have hcont : Continuous h := by
    have c1 : Continuous fun ω : ModelPt => ω.2.2.1 i₀ :=
      (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have c2 : Continuous fun ω : ModelPt => ω.2.2.1 (0, 0) :=
      (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact continuous_norm.comp ((continuous_resFun d _).mul
      (((continuous_clampC 1).comp c1).sub (continuous_const.mul ((continuous_clampC 1).comp c2))))
  set B : ℝ := 2 * (2 + ‖ad‖ * 2) with hB
  have hbound : ∀ ω, ‖h ω‖ ≤ B := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
    refine mul_le_mul (norm_resFun_le d _ ω) ?_ (norm_nonneg _) (by norm_num)
    calc ‖clampC 1 (ω.2.2.1 i₀) - ad * clampC 1 (ω.2.2.1 (0, 0))‖
        ≤ ‖clampC 1 (ω.2.2.1 i₀)‖ + ‖ad‖ * ‖clampC 1 (ω.2.2.1 (0, 0))‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 2 + ‖ad‖ * 2 := by
          gcongr
          · exact (norm_clampC_le zero_le_one _).trans (by norm_num)
          · exact (norm_clampC_le zero_le_one _).trans (by norm_num)
  set H : ModelPt →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup h hcont B hbound
    with hHdef
  -- values at the samples
  have hsample : ∀ j, ∀ n ∈ Finset.Icc 1 (M j),
      H (modelPoint N u t j n) ≤ ‖aArr (u j) (t j) d - ad‖ := by
    intro j n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    show h (modelPoint N u t j n) ≤ _
    simp only [hhdef]
    have e1 : (modelPoint N u t j n).2.2.1 i₀ = aArr (u j) (t j) (d * n) :=
      calc (modelPoint N u t j n).2.2.1 i₀ = (multPt d (modelPoint N u t j n)).2.2.1 (0, 0) := rfl
        _ = (modelPoint N u t j (d * n)).2.2.1 (0, 0) := by rw [multPt_modelPoint hd]
        _ = _ := modelPoint_a00 N u t j
            (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    rw [e1, modelPoint_a00 N u t j hn1, resFun_cop_modelPoint hd,
      clampC_of_norm_le (norm_aArr_le (hu j) (t j) _),
      clampC_of_norm_le (norm_aArr_le (hu j) (t j) _)]
    split_ifs with hcop
    · rw [aArr_mul_of_coprime (hmult j) (t j) (by omega) (by omega) hcop.symm, one_mul,
        ← sub_mul, norm_mul]
      calc ‖aArr (u j) (t j) d - ad‖ * ‖aArr (u j) (t j) n‖
          ≤ ‖aArr (u j) (t j) d - ad‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_aArr_le (hu j) (t j) n) (norm_nonneg _)
        _ = _ := mul_one _
    · rw [zero_mul, norm_zero]; exact norm_nonneg _
  have hav := hξ'.tendsto_real H
  have hupper : ∀ j, ((Finset.Icc 1 (M j)).card : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), H (modelPoint N u t j n) ≤ ‖aArr (u j) (t j) d - ad‖ := by
    intro j
    rcases Nat.eq_zero_or_pos (M j) with h0 | hpos
    · simp [h0]
    · have hc : (0 : ℝ) < (Finset.Icc 1 (M j)).card := by
        rw [Nat.card_Icc]; exact_mod_cast (show 0 < M j + 1 - 1 by omega)
      rw [inv_mul_le_iff₀ hc]
      calc ∑ n ∈ Finset.Icc 1 (M j), H (modelPoint N u t j n)
          ≤ ∑ n ∈ Finset.Icc 1 (M j), ‖aArr (u j) (t j) d - ad‖ := Finset.sum_le_sum (hsample j)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlim0 : Tendsto (fun j => ‖aArr (u j) (t j) d - ad‖) atTop (𝓝 0) := by
    have := (had.sub_const ad).norm
    simpa using this
  have hint_le : ∫ ω, H ω ∂ξ' ≤ 0 := le_of_tendsto_of_tendsto' hav hlim0 hupper
  have hH0 : ∀ ω, 0 ≤ H ω := fun ω => by show 0 ≤ h ω; exact norm_nonneg _
  have hint : ∫ ω, H ω ∂ξ' = 0 := le_antisymm hint_le (integral_nonneg hH0)
  have hae : (fun ω => H ω) =ᵐ[ξ'] 0 :=
    (integral_eq_zero_iff_of_nonneg hH0 (H.integrable ξ')).mp hint
  filter_upwards [hae, hgood] with ω hω hωg
  have hz : h ω = 0 := hω
  simp only [hhdef, norm_eq_zero] at hz
  have hA0 : modelA ω = clampC 1 (ω.2.2.1 (0, 0)) := by
    rw [modelA, ballPart_of (hωg _), clampC_of_norm_le (hωg _)]
  have hA1 : modelA (multPt d ω) = clampC 1 (ω.2.2.1 i₀) := by
    show ballPart (ω.2.2.1 i₀) = _
    rw [ballPart_of (hωg _), clampC_of_norm_le (hωg _)]
  rw [hA0, hA1]
  linear_combination hz

/-- Paper, (d:projected-multiplicativity): `J_d A° = a(d) A°` on `(n, d) = 1`. For limits `ξ`
along the windows `M_j` and `ξ'` along `⌊M_j/d⌋` (models at heights `c` and `c/d`), with
`A° = A − 𝓡A` in each model, the pullback `J_d` along evaluation on multiples satisfies
`1_{(n,d)=1} · J_d A° = a(d) · 1_{(n,d)=1} · A°` in `L²(ξ')`, where `a(d) = lim_j a_j(d)`. -/
theorem projectedMultiplicativity {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξ' : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξ' : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξ')
    (hS : MeasurePreserving modelShift ξ ξ) (hS' : MeasurePreserving modelShift ξ' ξ')
    (hA : MemLp modelA 2 ξ) (hA' : MemLp modelA 2 ξ')
    (hu : ∀ j n, ‖u j n‖ ≤ 1) (hmult : ∀ j, CoprimeMultiplicative (u j)) {ad : ℂ}
    (had : Tendsto (fun j => aArr (u j) (t j) d) atTop (𝓝 ad)) :
    mulOp (continuous_resFun d (copIndicator d)).aestronglyMeasurable
        (norm_resFun_le d (copIndicator d))
        (pullbackOp (measurable_multPt d) (ENNReal.natCast_ne_top d)
          (map_multPt_le hM hd hξ hξ')
          (hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA))) =
      ad • mulOp (continuous_resFun d (copIndicator d)).aestronglyMeasurable
        (norm_resFun_le d (copIndicator d))
        (hA'.toLp modelA - rationalProjection (koopman hS') (hA'.toLp modelA)) := by
  haveI := hξ.1
  haveI := hξ'.1
  set J := pullbackOp (measurable_multPt d) (ENNReal.natCast_ne_top d)
    (map_multPt_le hM hd hξ hξ') with hJ
  set Mul := mulOp (continuous_resFun d (copIndicator d)).aestronglyMeasurable
    (norm_resFun_le d (copIndicator d)) (ξ := ξ') with hMul
  set A := hA.toLp modelA with hAdef
  set A' := hA'.toLp modelA with hA'def
  have hJA : J A = (memLp_modelA_multPt ξ' d).toLp (modelA ∘ multPt d) :=
    pullbackOp_toLp _ _ _ hA _
  have hJR : J (rationalProjection (koopman hS) A) = rationalProjection (koopman hS') (J A) :=
    rationalProjection_pullback (measurable_multPt d) _ _ hS hS' hd
      (modelShift_iterate_multPt hd) A
  have hMR : ∀ f, Mul (rationalProjection (koopman hS') f) =
      rationalProjection (koopman hS') (Mul f) := fun f =>
    rationalProjection_mulOp hS' hd _ _ (resFun_modelShift_iterate hd _) f
  have hMd : Tendsto (fun j => M j / d) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by omega)).comp hM
  have hMJA : Mul (J A) = ad • Mul A' := by
    refine Lp.ext ?_
    have hmul := ae_multiplicative hMd hd hξ' hu hmult had
    filter_upwards [mulOp_ae (continuous_resFun d (copIndicator d)).aestronglyMeasurable
        (norm_resFun_le d (copIndicator d)) (J A),
      mulOp_ae (continuous_resFun d (copIndicator d)).aestronglyMeasurable
        (norm_resFun_le d (copIndicator d)) A',
      Lp.coeFn_smul ad (Mul A'), hmul,
      (show ((J A : Lp ℂ 2 ξ') : ModelPt → ℂ) =ᵐ[ξ'] modelA ∘ multPt d by
        rw [hJA]; exact MemLp.coeFn_toLp _),
      MemLp.coeFn_toLp hA'] with ω h1 h2 h3 h4 h5 h6
    rw [h3, Pi.smul_apply, smul_eq_mul, h2, h1, h5, h6, Function.comp_apply, h4]
  calc Mul (J (A - rationalProjection (koopman hS) A))
      = Mul (J A) - Mul (J (rationalProjection (koopman hS) A)) := by rw [map_sub, map_sub]
    _ = Mul (J A) - rationalProjection (koopman hS') (Mul (J A)) := by rw [hJR, hMR]
    _ = ad • Mul A' - rationalProjection (koopman hS') (ad • Mul A') := by rw [hMJA]
    _ = ad • (Mul A' - Mul (rationalProjection (koopman hS') A')) := by
        rw [map_smul, hMR, smul_sub]
    _ = ad • Mul (A' - rationalProjection (koopman hS') A') := by rw [map_sub]

end

end GelfondSarnak.Morphic
