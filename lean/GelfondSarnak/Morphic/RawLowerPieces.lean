import GelfondSarnak.Morphic.RawLowerTools

/-!
# Pieces of (d:raw-lower): evaluation on multiples

Paper, proof of Proposition d:projected-flatness, (d:raw-lower): "On multiples of `d` its
summand, before the divisor weight, is `d⁻¹ E_{Hc/d}[(J_d w_d) conj(J_d A°) S^h((J_d w_d)
J_d A°)]`. Here `J_d w_d = w_d`. Equation (d:projected-multiplicativity) replaces `J_d A°` by
`a(d) A°` except on `(n(n+h), d) > 1` …"

* `integral_divF_mul_eq`: `E_{c'}[1_{d∣n} g] = d⁻¹ E_{c'/d}[g ∘ J_d]` (from `map_multPt_eq`);
* `modelShift_iterate_mul_multPt`: `S^{kd} ∘ J_d = J_d ∘ S^k`;
* `ae_cutoffF_multPt`: `J_d w_d = w_d` (the count `k_d` ignores the primes of `d`);
* `copF`, `ae_one_sub_copF_le`: `1_{(n,d)>1} ≤ ∑_{p∣d} 1_{p∣n}` on the model;
* `ae_projMult`: on `(n,d) = 1`, `J_d A° = a(d) A°` (from `projectedMultiplicativity`);
* `integral_corr_normRestrict`: the correlation of the projected coordinate of a normalized
  height restriction is the normalized restricted correlation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

theorem tendsto_div_const_of_tendsto {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {d : ℕ}
    (hd : 1 ≤ d) : Tendsto (fun j => M j / d) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp hM (b * d)
  exact ⟨i, fun a ha => (Nat.le_div_iff_mul_le (by omega)).mpr (hi a ha)⟩

theorem modelShift_iterate_mul_multPt {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (ω : ModelPt) :
    modelShift^[k * d] (multPt d ω) = multPt d (modelShift^[k] ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply']
    exact congrFun (modelShift_iterate_multPt hd) (modelShift^[k] ω)

/-- `E_{c'}[1_{d∣n} g] = d⁻¹ E_{c'/d}[g ∘ J_d]`. -/
theorem integral_divF_mul_eq {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξd : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    {g : ModelPt → ℂ} (hg : AEStronglyMeasurable g ξ) :
    ∫ ω, (divF d ω : ℂ) * g ω ∂ξ = (d : ℂ)⁻¹ * ∫ ω, g (multPt d ω) ∂ξd := by
  haveI := hξ.1
  haveI := hξd.1
  have hsupp : ∀ᵐ ω ∂ξ, ω ∈ resSupport d :=
    hξ.ae_mem_of_eventually (hM.eventually_ge_atTop 1) (isClosed_resSupport d)
      (fun j n _ => modelPoint_mem_resSupport hd N u t j n)
  have h1 : ∫ ω, (divF d ω : ℂ) * g ω ∂ξ = ∫ ω in divSet d, g ω ∂ξ := by
    rw [← integral_indicator (measurableSet_divSet d)]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with ω hω
    have e := resFun_div_eq_indicator hd hω
    unfold divF
    rw [e]
    by_cases hm : ω ∈ divSet d
    · simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_of_notMem hm]
  have hmap := map_multPt_eq hM hd hξ hξd
  have h2 : ∫ ω, g (multPt d ω) ∂ξd = (d : ℝ) • ∫ ω in divSet d, g ω ∂ξ := by
    rw [← integral_map (measurable_multPt d).aemeasurable
      (by rw [hmap]; exact hg.restrict.smul_measure _), hmap, integral_smul_measure,
      ENNReal.toReal_natCast]
  rw [h1, h2]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [Complex.real_smul]
  push_cast
  field_simp

theorem coreCount_mul_self (B : ℝ) (d n : ℕ) :
    coreCount B d ((d * n : ℕ) : ℤ) = coreCount B d (n : ℤ) := by
  unfold coreCount
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [Int.natCast_dvd_natCast] at h1 ⊢
    exact (hpr.dvd_mul.mp h1).resolve_left h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [Int.natCast_dvd_natCast] at h1 ⊢
    exact h1.mul_left d

/-- `J_d w_d = w_d` almost surely on the model at height `c'/d`. -/
theorem ae_cutoffF_multPt {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {d : ℕ}
    (hd : 1 ≤ d) {ξd : Measure ModelPt}
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hMd : ∀ᶠ j in atTop, 1 ≤ M j / d) {φ : ℝ → ℝ} (hφ : Continuous φ) (B : ℝ) :
    ∀ᵐ ω ∂ξd, cutoffF φ B d (multPt d ω) = cutoffF φ B d ω := by
  refine hξd.ae_mem_of_eventually hMd
    (F := {ω | cutoffF φ B d (multPt d ω) = cutoffF φ B d ω})
    (isClosed_eq ((continuous_cutoffF hφ B d).comp (continuous_multPt d))
      (continuous_cutoffF hφ B d)) ?_
  intro j n _
  show cutoffF φ B d (multPt d (modelPoint N u t j n)) = cutoffF φ B d (modelPoint N u t j n)
  rw [multPt_modelPoint hd, cutoffF_modelPoint, cutoffF_modelPoint]
  unfold cutoffZ
  rw [coreCount_mul_self]

/-! ### The coprime part -/

/-- `1_{(n,d)=1}` on the model. -/
def copF (d : ℕ) (ω : ModelPt) : ℝ := (resFun d (copIndicator d) ω).re

theorem continuous_copF (d : ℕ) : Continuous (copF d) :=
  Complex.continuous_re.comp (continuous_resFun d _)

theorem copF_modelPoint {d : ℕ} (hd : 1 ≤ d) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) : copF d (modelPoint N u t j n) = if Nat.Coprime n d then 1 else 0 := by
  rw [copF, resFun_cop_modelPoint hd]
  split_ifs <;> simp

theorem ae_copF_mem {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {d : ℕ}
    (hd : 1 ≤ d) {ξd : Measure ModelPt}
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hMd : ∀ᶠ j in atTop, 1 ≤ M j / d) : ∀ᵐ ω ∂ξd, copF d ω = 0 ∨ copF d ω = 1 := by
  refine hξd.ae_mem_of_eventually hMd (F := {ω | copF d ω = 0 ∨ copF d ω = 1})
    ((isClosed_eq (continuous_copF d) continuous_const).union
      (isClosed_eq (continuous_copF d) continuous_const)) ?_
  intro j n _
  show copF d _ = 0 ∨ copF d _ = 1
  rw [copF_modelPoint hd]
  split_ifs <;> simp

theorem ae_resFun_cop_eq {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {d : ℕ}
    (hd : 1 ≤ d) {ξd : Measure ModelPt}
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hMd : ∀ᶠ j in atTop, 1 ≤ M j / d) :
    ∀ᵐ ω ∂ξd, resFun d (copIndicator d) ω = (copF d ω : ℂ) := by
  refine hξd.ae_mem_of_eventually hMd
    (F := {ω | resFun d (copIndicator d) ω = (copF d ω : ℂ)})
    (isClosed_eq (continuous_resFun d _)
      (Complex.continuous_ofReal.comp (continuous_copF d))) ?_
  intro j n _
  show resFun d (copIndicator d) _ = (copF d _ : ℂ)
  rw [copF_modelPoint hd, resFun_cop_modelPoint hd]
  split_ifs <;> simp

theorem ae_one_sub_copF_le {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {d : ℕ}
    (hd : 1 ≤ d) {ξd : Measure ModelPt}
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hMd : ∀ᶠ j in atTop, 1 ≤ M j / d) :
    ∀ᵐ ω ∂ξd, 1 - copF d ω ≤ ∑ p ∈ d.primeFactors, divF p ω := by
  refine hξd.ae_mem_of_eventually hMd
    (F := {ω | 1 - copF d ω ≤ ∑ p ∈ d.primeFactors, divF p ω})
    (isClosed_le (continuous_const.sub (continuous_copF d))
      (continuous_finset_sum _ fun p _ => continuous_divF p)) ?_
  intro j n _
  show 1 - copF d (modelPoint N u t j n) ≤ ∑ p ∈ d.primeFactors, divF p (modelPoint N u t j n)
  have hnn : ∀ q ∈ d.primeFactors, 0 ≤ divF q (modelPoint N u t j n) := fun q hq => by
    rw [divF_modelPoint (Nat.prime_of_mem_primeFactors hq).one_lt.le]
    split_ifs <;> norm_num
  rw [copF_modelPoint hd]
  split_ifs with hcop
  · linarith [Finset.sum_nonneg hnn]
  · obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hpd' : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
    have h1 : divF p (modelPoint N u t j n) = 1 := by
      rw [divF_modelPoint hp.one_lt.le, if_pos hpn]
    have := Finset.single_le_sum (f := fun q => divF q (modelPoint N u t j n)) hnn hpd'
    linarith

theorem integral_one_sub_copF_le {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξd : Measure ModelPt}
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd) :
    ∫ ω, (1 - copF d ω) ∂ξd ≤ ∑ p ∈ d.primeFactors, (1 : ℝ) / p := by
  haveI := hξd.1
  have hMd := tendsto_div_const_of_tendsto hM hd
  have hint1 : Integrable (fun ω => 1 - copF d ω) ξd :=
    Integrable.of_bound ((continuous_const.sub (continuous_copF d)).aestronglyMeasurable) 3
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        have h := (Complex.abs_re_le_norm _).trans (norm_resFun_le d (copIndicator d) ω)
        calc |1 - copF d ω| ≤ |1| + |copF d ω| := abs_sub _ _
          _ ≤ 1 + 2 := by rw [abs_one]; exact add_le_add le_rfl h
          _ = 3 := by norm_num)
  have hint2 : Integrable (fun ω => ∑ p ∈ d.primeFactors, divF p ω) ξd :=
    integrable_finsetSum _ fun p _ => integrable_divF p
  calc ∫ ω, (1 - copF d ω) ∂ξd ≤ ∫ ω, ∑ p ∈ d.primeFactors, divF p ω ∂ξd :=
        integral_mono_ae hint1 hint2
          (ae_one_sub_copF_le hd hξd (hMd.eventually_ge_atTop 1))
    _ = ∑ p ∈ d.primeFactors, (1 : ℝ) / p :=
        integral_sum_divF hMd hξd _ fun p hp => Nat.prime_of_mem_primeFactors hp

/-- On `(n, d) = 1`: `J_d A° = a(d) A°` (from (d:projected-multiplicativity)). -/
theorem ae_projMult {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξd : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξd : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξd)
    (hS : MeasurePreserving modelShift ξ ξ) (hSd : MeasurePreserving modelShift ξd ξd)
    (hA : MemLp modelA 2 ξ) (hAd : MemLp modelA 2 ξd)
    (hu : ∀ j n, ‖u j n‖ ≤ 1) (hmult : ∀ j, CoprimeMultiplicative (u j)) {ad : ℂ}
    (had : Tendsto (fun j => aArr (u j) (t j) d) atTop (𝓝 ad)) :
    ∀ᵐ ω ∂ξd, copF d ω = 1 →
      projCoordFun ξ hS hA (multPt d ω) = ad * projCoordFun ξd hSd hAd ω := by
  have hE := projectedMultiplicativity hM hd hξ hξd hS hSd hA hAd hu hmult had
  have hMd := tendsto_div_const_of_tendsto hM hd
  set e := resFun d (copIndicator d) with hedef
  set X := hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA) with hX
  set Xd := hAd.toLp modelA - rationalProjection (koopman hSd) (hAd.toLp modelA) with hXd
  set J := pullbackOp (measurable_multPt d) (ENNReal.natCast_ne_top d)
    (map_multPt_le hM hd hξ hξd) with hJ
  set Mul := mulOp (continuous_resFun d (copIndicator d)).aestronglyMeasurable
    (norm_resFun_le d (copIndicator d)) (ξ := ξd) with hMul
  have h1 : (Mul (J X) : ModelPt → ℂ) =ᵐ[ξd] fun z => e z * (J X : ModelPt → ℂ) z :=
    mulOp_ae _ _ _
  have h2 : (J X : ModelPt → ℂ) =ᵐ[ξd] (X : ModelPt → ℂ) ∘ multPt d := pullbackOp_ae _ _ _ _
  have h3 : ((ad • Mul Xd : Lp ℂ 2 ξd) : ModelPt → ℂ) =ᵐ[ξd] ad • (Mul Xd : ModelPt → ℂ) :=
    Lp.coeFn_smul _ _
  have h4 : (Mul Xd : ModelPt → ℂ) =ᵐ[ξd] fun z => e z * (Xd : ModelPt → ℂ) z :=
    mulOp_ae _ _ _
  have h5 := ae_resFun_cop_eq hd hξd (hMd.eventually_ge_atTop 1)
  filter_upwards [h1, h2, h3, h4, h5] with ω e1 e2 e3 e4 e5 hω
  have key : (Mul (J X) : ModelPt → ℂ) ω = ((ad • Mul Xd : Lp ℂ 2 ξd) : ModelPt → ℂ) ω := by
    rw [hE]
  have e5' : e ω = (copF d ω : ℂ) := e5
  rw [e1, e3, Pi.smul_apply, e4, e2, e5', hω] at key
  simp only [Complex.ofReal_one, one_mul, Function.comp_apply, smul_eq_mul] at key
  exact key

/-! ### Correlations under normalized height restriction -/

/-- The correlation of the projected coordinate of a normalized restriction to an invariant
set `E` equals `ξ(E)⁻¹ ∫_E conj(A°) S^k A° dξ`. -/
theorem integral_corr_normRestrict {ξ : Measure ModelPt} [IsProbabilityMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ) {E : Set ModelPt}
    (hEm : MeasurableSet E) (hinv : modelShift ⁻¹' E = E) (hE0 : ξ E ≠ 0)
    (hSν : MeasurePreserving modelShift (normRestrict ξ E) (normRestrict ξ E))
    (hAν : MemLp modelA 2 (normRestrict ξ E)) (k : ℕ) :
    ∫ ω, conj (projCoordFun (normRestrict ξ E) hSν hAν ω) *
        projCoordFun (normRestrict ξ E) hSν hAν (modelShift^[k] ω) ∂(normRestrict ξ E) =
      ((ξ E)⁻¹).toReal • ∫ ω in E, conj (projCoordFun ξ hS hA ω) *
        projCoordFun ξ hS hA (modelShift^[k] ω) ∂ξ := by
  set Φ := lpRestrict (ENNReal.inv_ne_top.mpr hE0) (normRestrict_le_smul ξ E) with hΦ
  have hproj : hAν.toLp modelA - rationalProjection (koopman hSν) (hAν.toLp modelA) =
      Φ (hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA)) := by
    have e1 : Φ (hA.toLp modelA) = hAν.toLp modelA := lpRestrict_toLp _ _ hA hAν
    rw [map_sub, e1, ← rationalProjection_lpRestrict hE0 hEm hinv hS hSν, e1]
  have hae : (Φ (hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA)) :
      ModelPt → ℂ) =ᵐ[normRestrict ξ E] projCoordFun ξ hS hA := lpRestrict_ae _ _ _
  have haeS : (Φ (hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA)) :
      ModelPt → ℂ) ∘ modelShift^[k] =ᵐ[normRestrict ξ E]
      (projCoordFun ξ hS hA) ∘ modelShift^[k] :=
    hae.comp_tendsto (hSν.iterate k).quasiMeasurePreserving.tendsto_ae
  have hae' : projCoordFun (normRestrict ξ E) hSν hAν =ᵐ[normRestrict ξ E]
      projCoordFun ξ hS hA := by
    unfold projCoordFun; rw [hproj]; exact hae
  have haeS' : (projCoordFun (normRestrict ξ E) hSν hAν) ∘ modelShift^[k] =ᵐ[normRestrict ξ E]
      (projCoordFun ξ hS hA) ∘ modelShift^[k] := by
    unfold projCoordFun; rw [hproj]; exact haeS
  calc ∫ ω, conj (projCoordFun (normRestrict ξ E) hSν hAν ω) *
        projCoordFun (normRestrict ξ E) hSν hAν (modelShift^[k] ω) ∂(normRestrict ξ E)
      = ∫ ω, conj (projCoordFun ξ hS hA ω) * projCoordFun ξ hS hA (modelShift^[k] ω)
          ∂(normRestrict ξ E) := by
        refine integral_congr_ae ?_
        filter_upwards [hae', haeS'] with ω h1 h2
        simp only [Function.comp_apply] at h2
        rw [h1, h2]
    _ = _ := integral_smul_measure _ _

end

end GelfondSarnak.Morphic
