import GelfondSarnak.Morphic.WeightJoint
import GelfondSarnak.Morphic.RationalRestrict
import GelfondSarnak.Morphic.CrossType

/-!
# Operators commuting with the rational projection

Paper, proof of Theorem `d:weight-spectrum`, "A common model and removal of a moving twist":
"Write `𝓡_c` for projection onto all rational eigenspaces of this entire model. It is the strong
limit of the projections onto `Fix(S^{l!})` [...]. Thus `𝓡_c` [...] commutes [...] with
multiplication by every fixed periodic function. [...] Evaluation on multiples defines a pullback
`J_d` [...] `J_d S^d = S J_d` [...]. In the projection limits one may use `d l!` on the domain and
`l!` on the target, so `J_d 𝓡_c = 𝓡_{c/d} J_d`."

We prove the two commutation statements by the orthogonality characterization of `𝓡` instead of
the strong limits:

* `mem_span_rationalEigenvectors_of_iterate`: a vector fixed by `U^m` is a finite sum of rational
  eigenvectors (the eigenvalues are `m`-th roots of unity).
* `rationalProjection_comm_of`: a bounded operator which, together with its adjoint, maps rational
  eigenvectors into the closed rational eigenspans commutes with the rational projections.
* `rationalProjection_intertwine`: this applies to every bounded `J` with `J U^d = U' J`, `d ≥ 1`
  (the adjoint of `J` carries an eigenvector of `U'` with eigenvalue `λ` to an eigenvector of
  `U^d` with eigenvalue `λ`, hence to a vector fixed by a power of `U`).
* `pullbackOp`: composition with a map `Φ` whose image measure is dominated, `Φ_* ν' ≤ K ν`, and
  `rationalProjection_pullback`: if `S^d ∘ Φ = Φ ∘ S'`, the pullback commutes with the rational
  projections.
* `mulOp`, `rationalProjection_mulOp`: multiplication by a bounded `S^m`-invariant function
  commutes with the rational projection (periodic functions of the residue coordinates).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

/-! ### Rational points and roots of unity -/

theorem fourier_one_div_eq_rootQ_pow (Q k : ℕ) :
    fourier (1 : ℤ) ((((k : ℝ) / Q : ℝ)) : Circle1) = rootQ Q ^ k := by
  rw [fourier_coe_apply, rootQ, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exists_rationalPoint_rootQ_pow (Q k : ℕ) :
    ∃ α ∈ rationalPoints, fourier (1 : ℤ) α = rootQ Q ^ k :=
  ⟨((((k : ℝ) / Q : ℝ)) : Circle1), ⟨(k : ℚ) / Q, by simp⟩, fourier_one_div_eq_rootQ_pow Q k⟩

theorem fourier_rat_mul (r : ℚ) (d : ℕ) :
    fourier (1 : ℤ) (((((d * r : ℚ) : ℝ)) : Circle1)) = fourier (1 : ℤ) ((((r : ℝ)) : Circle1)) ^ d := by
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem fourier_rat_pow_den (r : ℚ) : fourier (1 : ℤ) ((((r : ℝ)) : Circle1)) ^ r.den = 1 := by
  rw [← fourier_rat_mul]
  have h : ((r.den : ℚ) * r) = (r.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num r
  rw [h, fourier_coe_apply]
  convert Complex.exp_int_mul_two_pi_mul_I r.num using 2
  push_cast
  ring

theorem norm_fourier_one (α : Circle1) : ‖fourier (1 : ℤ) α‖ = 1 := by
  induction α using QuotientAddGroup.induction_on with
  | H x =>
    rw [show ((QuotientAddGroup.mk x : AddCircle (1 : ℝ))) = ((x : ℝ) : Circle1) from rfl,
      fourier_coe_apply]
    have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

/-! ### Iterates -/

section Iterates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem iterate_eigen (U : H →ₗᵢ[ℂ] H) {c : ℂ} {v : H} (hv : U v = c • v) (n : ℕ) :
    (⇑U)^[n] v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, hv, smul_smul, ← pow_succ]

theorem iterate_map_smul (U : H →ₗᵢ[ℂ] H) (c : ℂ) (v : H) (n : ℕ) :
    (⇑U)^[n] (c • v) = c • (⇑U)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

theorem norm_iterate (U : H →ₗᵢ[ℂ] H) (v : H) (n : ℕ) : ‖(⇑U)^[n] v‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', LinearIsometry.norm_map, ih]

/-- A vector fixed by `U^m`, `m ≥ 1`, is a finite sum of eigenvectors of `U` whose eigenvalues are
`m`-th roots of unity. -/
theorem mem_span_rationalEigenvectors_of_iterate (U : H →ₗᵢ[ℂ] H) {m : ℕ} (hm : 1 ≤ m) {x : H}
    (hx : (⇑U)^[m] x = x) : x ∈ Submodule.span ℂ (rationalEigenvectors U) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set m := m' + 1 with hmdef
  set ζ := rootQ m with hζ
  have hp : IsPrimitiveRoot ζ m := isPrimitiveRoot_rootQ hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  -- the cyclic sums
  set cyc : ℂ → H := fun c => ∑ i ∈ Finset.range m, c ^ i • (⇑U)^[i] x with hcyc
  have hshift : ∀ c : ℂ, c ^ m = 1 → c • U (cyc c) = cyc c := by
    intro c hc
    simp only [hcyc]
    rw [map_sum, Finset.smul_sum]
    have h1 : ∀ i, c • U (c ^ i • (⇑U)^[i] x) = c ^ (i + 1) • (⇑U)^[i + 1] x := by
      intro i
      rw [map_smul, smul_smul, ← pow_succ', Function.iterate_succ_apply']
    simp_rw [h1]
    have h2 := Finset.sum_range_succ (fun i => c ^ i • (⇑U)^[i] x) m
    have h3 := Finset.sum_range_succ' (fun i => c ^ i • (⇑U)^[i] x) m
    rw [hc, hx, one_smul] at h2
    simp only [pow_zero, Function.iterate_zero, id, one_smul] at h3
    exact add_right_cancel (h3.symm.trans h2)
  set y : ℕ → H := fun k => (m : ℂ)⁻¹ • cyc (ζ ^ k) with hy
  have heig : ∀ k, U (y k) = ζ ^ (m' * k) • y k := by
    intro k
    have hck : (ζ ^ k) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    have hinv : ζ ^ (m' * k) * ζ ^ k = 1 := by
      rw [← pow_add, show m' * k + k = m * k by rw [hmdef]; ring, pow_mul, hp.pow_eq_one, one_pow]
    have hU : U (cyc (ζ ^ k)) = ζ ^ (m' * k) • cyc (ζ ^ k) := by
      calc U (cyc (ζ ^ k)) = (ζ ^ (m' * k) * ζ ^ k) • U (cyc (ζ ^ k)) := by rw [hinv, one_smul]
        _ = ζ ^ (m' * k) • (ζ ^ k • U (cyc (ζ ^ k))) := by rw [smul_smul]
        _ = ζ ^ (m' * k) • cyc (ζ ^ k) := by rw [hshift _ hck]
    simp only [hy]
    rw [map_smul, hU, smul_comm]
  have hmem : ∀ k, y k ∈ rationalEigenvectors U := by
    intro k
    obtain ⟨α, hα, hfα⟩ := exists_rationalPoint_rootQ_pow m (m' * k)
    exact ⟨α, hα, by rw [hfα]; exact heig k⟩
  have hsum : ∑ k ∈ Finset.range m, y k = x := by
    simp only [hy, hcyc]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have h1 : ∀ i ∈ Finset.range m, ∑ k ∈ Finset.range m, (ζ ^ k) ^ i • (⇑U)^[i] x =
        (if m ∣ i then (m : ℂ) else 0) • (⇑U)^[i] x := by
      intro i _
      rw [← Finset.sum_smul, ← geom_rootQ hm i]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_single 0]
    · simp only [dvd_zero, if_true, Function.iterate_zero, id, smul_smul, inv_mul_cancel₀ hm0,
        one_smul]
    · intro i hi hi0
      have : ¬ m ∣ i := fun h =>
        hi0 (Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.mp hi))
      simp [this]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [← hsum]
  exact Submodule.sum_mem _ fun k _ => Submodule.subset_span (hmem k)

end Iterates

/-! ### Operators commuting with the rational projection -/

section Abstract

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

omit [CompleteSpace H] [CompleteSpace H'] in
/-- A bounded operator mapping rational eigenvectors into the closed rational eigenspan maps the
closed rational eigenspan into the closed rational eigenspan. -/
theorem map_mem_rationalEigenspan {U : H →ₗᵢ[ℂ] H} {U' : H' →ₗᵢ[ℂ] H'} (T : H →L[ℂ] H')
    (h : ∀ v ∈ rationalEigenvectors U, T v ∈ rationalEigenspan U') {v : H}
    (hv : v ∈ rationalEigenspan U) : T v ∈ rationalEigenspan U' := by
  have hle : rationalEigenspan U ≤ (rationalEigenspan U').comap (T : H →ₗ[ℂ] H') := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · exact Submodule.span_le.mpr fun w hw => h w hw
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact hle hv

/-- Paper, proof of Theorem `d:weight-spectrum` (commutation of `𝓡`): an operator which,
together with its adjoint, maps rational eigenvectors into the closed rational eigenspans commutes
with the rational projections. -/
theorem rationalProjection_comm_of (U : H →ₗᵢ[ℂ] H) (U' : H' →ₗᵢ[ℂ] H') (J : H →L[ℂ] H')
    (h1 : ∀ v ∈ rationalEigenvectors U, J v ∈ rationalEigenspan U')
    (h2 : ∀ w ∈ rationalEigenvectors U', ContinuousLinearMap.adjoint J w ∈ rationalEigenspan U)
    (v : H) : J (rationalProjection U v) = rationalProjection U' (J v) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact map_mem_rationalEigenspan J h1 (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_left_of_mem_orthogonal
      (map_mem_rationalEigenspan (ContinuousLinearMap.adjoint J) h2 hw)
      (Submodule.sub_starProjection_mem_orthogonal v)

/-- Paper, proof of Theorem `d:weight-spectrum`: `J_d 𝓡_c = 𝓡_{c/d} J_d`. A bounded operator
with `J U^d = U' J`, `d ≥ 1`, commutes with the rational projections. -/
theorem rationalProjection_intertwine (U : H →ₗᵢ[ℂ] H) (U' : H' →ₗᵢ[ℂ] H') (J : H →L[ℂ] H')
    {d : ℕ} (hd : 1 ≤ d) (hJ : ∀ v, J ((⇑U)^[d] v) = U' (J v)) (v : H) :
    J (rationalProjection U v) = rationalProjection U' (J v) := by
  refine rationalProjection_comm_of U U' J ?_ ?_ v
  · rintro v ⟨α, ⟨r, rfl⟩, hv⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, ⟨d * r, rfl⟩, ?_⟩)
    rw [← hJ, iterate_eigen U hv d, map_smul, fourier_rat_mul]
  · rintro w ⟨α, ⟨r, rfl⟩, hw⟩
    set c := fourier (1 : ℤ) ((((r : ℝ)) : Circle1)) with hc
    set x := ContinuousLinearMap.adjoint J w with hx
    have hnc : ‖c‖ = 1 := norm_fourier_one _
    have hcc : c * conj c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnc]; simp
    -- `x` is an eigenvector of `U^d` with eigenvalue `c`
    have hw' : w = conj c • U' w := by
      rw [hw, smul_smul, mul_comm, hcc, one_smul]
    have hinner : ⟪(⇑U)^[d] x, c • x⟫_ℂ = ⟪x, x⟫_ℂ := by
      have h1 : ⟪(⇑U)^[d] x, x⟫_ℂ = conj c * ⟪x, x⟫_ℂ := by
        calc ⟪(⇑U)^[d] x, x⟫_ℂ = ⟪J ((⇑U)^[d] x), w⟫_ℂ := by
              rw [hx, ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪U' (J x), conj c • U' w⟫_ℂ := by rw [hJ, ← hw']
          _ = conj c * ⟪J x, w⟫_ℂ := by rw [inner_smul_right, LinearIsometry.inner_map_map]
          _ = conj c * ⟪x, x⟫_ℂ := by
              rw [hx, ContinuousLinearMap.adjoint_inner_right]
      rw [inner_smul_right, h1, ← mul_assoc, hcc, one_mul]
    have heig : (⇑U)^[d] x = c • x := by
      have hsq : ‖(⇑U)^[d] x - c • x‖ ^ 2 = 0 := by
        rw [@norm_sub_sq ℂ, hinner, norm_iterate, norm_smul, hnc, one_mul,
          inner_self_eq_norm_sq]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp hsq))
    have hpow : ∀ n : ℕ, (⇑U)^[d * n] x = c ^ n • x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show d * (n + 1) = d + d * n by ring, Function.iterate_add_apply, ih,
          iterate_map_smul, heig, smul_smul, ← pow_succ]
    have hfix : (⇑U)^[d * r.den] x = x := by rw [hpow, hc, fourier_rat_pow_den, one_smul]
    exact Submodule.le_topologicalClosure _
      (mem_span_rationalEigenvectors_of_iterate U (Nat.mul_pos hd r.den_pos) hfix)

end Abstract

/-! ### Pullbacks along maps with dominated image measure -/

section Pullback

variable {Z Z' : Type} [MeasurableSpace Z] [MeasurableSpace Z'] {ν : Measure Z} {ν' : Measure Z'}
  {Φ : Z' → Z} {K : ENNReal}

/-- Composition with `Φ`, `L²(ν) → L²(ν')`, when `Φ_* ν' ≤ K ν`. -/
def pullbackOp (hΦ : Measurable Φ) (hK : K ≠ ⊤) (hle : ν'.map Φ ≤ K • ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν' :=
  (Lp.compMeasurePreservingₗᵢ ℂ Φ ⟨hΦ, rfl⟩).toContinuousLinearMap.comp (lpRestrict hK hle)

theorem pullbackOp_ae (hΦ : Measurable Φ) (hK : K ≠ ⊤) (hle : ν'.map Φ ≤ K • ν)
    (f : Lp ℂ 2 ν) : (pullbackOp hΦ hK hle f : Z' → ℂ) =ᵐ[ν'] (f : Z → ℂ) ∘ Φ := by
  have h1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK hle f)
    (show MeasurePreserving Φ ν' (ν'.map Φ) from ⟨hΦ, rfl⟩)
  have h2 := (lpRestrict_ae hK hle f).comp_tendsto
    (show MeasurePreserving Φ ν' (ν'.map Φ) from ⟨hΦ, rfl⟩).quasiMeasurePreserving.tendsto_ae
  exact h1.trans h2

theorem pullbackOp_toLp (hΦ : Measurable Φ) (hK : K ≠ ⊤) (hle : ν'.map Φ ≤ K • ν)
    {G : Z → ℂ} (hG : MemLp G 2 ν) (hG' : MemLp (G ∘ Φ) 2 ν') :
    pullbackOp hΦ hK hle (hG.toLp G) = hG'.toLp (G ∘ Φ) := by
  refine Lp.ext ?_
  have h2' : ((hG.toLp G : Lp ℂ 2 ν) : Z → ℂ) ∘ Φ =ᵐ[ν'] G ∘ Φ := by
    have hac := Measure.absolutelyContinuous_of_le_smul hle
    have : ((hG.toLp G : Lp ℂ 2 ν) : Z → ℂ) =ᵐ[ν'.map Φ] G := hac.ae_le (MemLp.coeFn_toLp hG)
    exact this.comp_tendsto
      (show MeasurePreserving Φ ν' (ν'.map Φ) from ⟨hΦ, rfl⟩).quasiMeasurePreserving.tendsto_ae
  exact (pullbackOp_ae hΦ hK hle _).trans (h2'.trans (MemLp.coeFn_toLp hG').symm)

/-- Paper, proof of Theorem `d:weight-spectrum`: if `S^d ∘ Φ = Φ ∘ S'` then the pullback
intertwines `S^d` with `S'`, and hence commutes with the rational projections. -/
theorem pullbackOp_koopman_iterate (hΦ : Measurable Φ) (hK : K ≠ ⊤) (hle : ν'.map Φ ≤ K • ν)
    {S : Z → Z} {S' : Z' → Z'} (hS : MeasurePreserving S ν ν) (hS' : MeasurePreserving S' ν' ν')
    {d : ℕ} (hcomm : S^[d] ∘ Φ = Φ ∘ S') (f : Lp ℂ 2 ν) :
    pullbackOp hΦ hK hle ((⇑(koopman hS))^[d] f) = koopman hS' (pullbackOp hΦ hK hle f) := by
  refine Lp.ext ?_
  have hd := koopman_iterate_ae_Lp hS f d
  have hac := Measure.absolutelyContinuous_of_le_smul hle
  have hΦmp : MeasurePreserving Φ ν' (ν'.map Φ) := ⟨hΦ, rfl⟩
  have h1 : (pullbackOp hΦ hK hle ((⇑(koopman hS))^[d] f) : Z' → ℂ) =ᵐ[ν'] (f : Z → ℂ) ∘ S^[d] ∘ Φ := by
    refine (pullbackOp_ae hΦ hK hle _).trans ?_
    have hd' : ((⇑(koopman hS))^[d] f : Z → ℂ) =ᵐ[ν'.map Φ] (f : Z → ℂ) ∘ S^[d] := hac.ae_le hd
    exact hd'.comp_tendsto hΦmp.quasiMeasurePreserving.tendsto_ae
  have h2 : (koopman hS' (pullbackOp hΦ hK hle f) : Z' → ℂ) =ᵐ[ν'] (f : Z → ℂ) ∘ Φ ∘ S' := by
    refine (Lp.coeFn_compMeasurePreserving _ hS').trans ?_
    exact (pullbackOp_ae hΦ hK hle f).comp_tendsto hS'.quasiMeasurePreserving.tendsto_ae
  refine h1.trans (h2.trans (Eventually.of_forall fun z => ?_)).symm
  show (f : Z → ℂ) (Φ (S' z)) = (f : Z → ℂ) (S^[d] (Φ z))
  rw [show S^[d] (Φ z) = (S^[d] ∘ Φ) z from rfl, hcomm]
  rfl

theorem rationalProjection_pullback (hΦ : Measurable Φ) (hK : K ≠ ⊤) (hle : ν'.map Φ ≤ K • ν)
    {S : Z → Z} {S' : Z' → Z'} (hS : MeasurePreserving S ν ν) (hS' : MeasurePreserving S' ν' ν')
    {d : ℕ} (hd : 1 ≤ d) (hcomm : S^[d] ∘ Φ = Φ ∘ S') (f : Lp ℂ 2 ν) :
    pullbackOp hΦ hK hle (rationalProjection (koopman hS) f) =
      rationalProjection (koopman hS') (pullbackOp hΦ hK hle f) :=
  rationalProjection_intertwine (koopman hS) (koopman hS') (pullbackOp hΦ hK hle) hd
    (pullbackOp_koopman_iterate hΦ hK hle hS hS' hcomm) f

end Pullback

/-! ### Multiplication by bounded invariant functions -/

section Multiplication

variable {Z : Type} [MeasurableSpace Z] {ξ : Measure Z}

theorem memLp_mul_of_bound {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) {C : ℝ}
    (hC : ∀ z, ‖e z‖ ≤ C) (f : Lp ℂ 2 ξ) : MemLp (fun z => e z * (f : Z → ℂ) z) 2 ξ :=
  (Lp.memLp f).of_le_mul (he.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

/-- Multiplication by a bounded measurable function on `L²(ξ)`. -/
def mulOp {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C) :
    Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bound he hC f).toLp (fun z => e z * (f : Z → ℂ) z)
      map_add' := fun f g =>
        (MemLp.toLp_congr (memLp_mul_of_bound he hC (f + g))
          ((memLp_mul_of_bound he hC f).add (memLp_mul_of_bound he hC g))
          ((Lp.coeFn_add f g).mono fun z hz => by
            simp only [Pi.add_apply, hz, mul_add])).trans
          (MemLp.toLp_add _ _)
      map_smul' := fun c f =>
        (MemLp.toLp_congr (memLp_mul_of_bound he hC (c • f))
          ((memLp_mul_of_bound he hC f).const_smul c)
          ((Lp.coeFn_smul c f).mono fun z hz => by
            simp only [Pi.smul_apply, hz, smul_eq_mul]; ring)).trans
          (MemLp.toLp_const_smul c _) }
    C (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bound he hC f)] with z hz
      rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

theorem mulOp_ae {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C)
    (f : Lp ℂ 2 ξ) : (mulOp he hC f : Z → ℂ) =ᵐ[ξ] fun z => e z * (f : Z → ℂ) z :=
  MemLp.coeFn_toLp (memLp_mul_of_bound he hC f)

theorem conj_aestronglyMeasurable {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) :
    AEStronglyMeasurable (fun z => conj (e z)) ξ :=
  Complex.continuous_conj.comp_aestronglyMeasurable he

omit [MeasurableSpace Z] in
theorem norm_conj_le {e : Z → ℂ} {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C) (z : Z) : ‖conj (e z)‖ ≤ C := by
  rw [Complex.norm_conj]; exact hC z

/-- The adjoint of multiplication by `e` is multiplication by `conj e`. -/
theorem adjoint_mulOp {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C) :
    ContinuousLinearMap.adjoint (mulOp he hC) =
      mulOp (conj_aestronglyMeasurable he) (norm_conj_le hC) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae (conj_aestronglyMeasurable he) (norm_conj_le hC) x, mulOp_ae he hC y]
    with z h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- Multiplication by a bounded function invariant under `S^m` maps rational eigenvectors into
the closed rational eigenspan. -/
theorem mulOp_mem_rationalEigenspan {S : Z → Z} (hS : MeasurePreserving S ξ ξ) {m : ℕ}
    (hm : 1 ≤ m) {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C)
    (hinv : ∀ z, e (S^[m] z) = e z) {v : Lp ℂ 2 ξ} (hv : v ∈ rationalEigenvectors (koopman hS)) :
    mulOp he hC v ∈ rationalEigenspan (koopman hS) := by
  obtain ⟨α, ⟨r, rfl⟩, hv⟩ := hv
  set k := m * r.den with hk
  have hk1 : 1 ≤ k := Nat.mul_pos hm r.den_pos
  have hvk : (⇑(koopman hS))^[k] v = v := by
    rw [iterate_eigen _ hv, hk, mul_comm, pow_mul, fourier_rat_pow_den, one_pow, one_smul]
  have hek : ∀ z, e (S^[k] z) = e z := by
    intro z
    rw [hk, Function.iterate_mul]
    induction r.den with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hfix : (⇑(koopman hS))^[k] (mulOp he hC v) = mulOp he hC v := by
    refine Lp.ext ?_
    have h1 := koopman_iterate_ae_Lp hS (mulOp he hC v) k
    have h2 := (mulOp_ae he hC v).comp_tendsto (hS.iterate k).quasiMeasurePreserving.tendsto_ae
    have h3 := koopman_iterate_ae_Lp hS v k
    rw [hvk] at h3
    filter_upwards [h1, h2, h3, mulOp_ae he hC v] with z hz1 hz2 hz3 hz4
    rw [hz1, hz2, hz4]
    simp only [Function.comp_apply]
    rw [hek, hz3]
    rfl
  exact Submodule.le_topologicalClosure _
    (mem_span_rationalEigenvectors_of_iterate _ hk1 hfix)

/-- Paper, proof of Theorem `d:weight-spectrum`: "`𝓡_c` [...] commutes [...] with multiplication
by every fixed periodic function". Multiplication by a bounded function invariant under `S^m`,
`m ≥ 1`, commutes with the rational projection. -/
theorem rationalProjection_mulOp {S : Z → Z} (hS : MeasurePreserving S ξ ξ) {m : ℕ}
    (hm : 1 ≤ m) {e : Z → ℂ} (he : AEStronglyMeasurable e ξ) {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C)
    (hinv : ∀ z, e (S^[m] z) = e z) (f : Lp ℂ 2 ξ) :
    mulOp he hC (rationalProjection (koopman hS) f) =
      rationalProjection (koopman hS) (mulOp he hC f) := by
  refine rationalProjection_comm_of _ _ _ ?_ ?_ f
  · exact fun v hv => mulOp_mem_rationalEigenspan hS hm he hC hinv hv
  · intro w hw
    rw [adjoint_mulOp]
    exact mulOp_mem_rationalEigenspan hS hm _ _ (fun z => by rw [hinv]) hw

end Multiplication

end

end GelfondSarnak.Morphic
