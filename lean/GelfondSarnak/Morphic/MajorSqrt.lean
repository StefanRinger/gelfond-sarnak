import GelfondSarnak.Morphic.ZeroFreqSqrt

/-!
# Major arcs of Lemma d:short-projected with the rate `(log H)^{−1/2}` at frequency zero

The squared zero-frequency bound is `C/(log H)^{1/2}`. At `H' = ⌊H/W²⌋`,
`W = (log H)^{1/10}`, the rational frequencies `q ≤ W` cost `q⁴ ≤ W⁴` and `(log H')^{1/2} ≥ W⁵/2`,
so the block bound is `O(W^{−1/2})` in norm, still below the claimed `(log H)^{−1/100} = W^{−1/10}`.

* `ZeroFreqShortSqrt`, `zeroFreqShortSqrt_of : ZeroFreqHeightSqrt → ZeroFreqShortSqrt`;
* `RationalShortSqrt`, `rationalShortSqrt_of : ZeroFreqShortSqrt → … → RationalShortSqrt`;
* `shortProjectedMajor_of_sqrt : RationalShortSqrt → ShortProjectedMajor`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped BigOperators ComplexConjugate InnerProductSpace

/-- Paper, Lemma d:short-projected, frequency zero: `∫|L_{H,0}(g b_θ A°)|² ≤ C/(log H)^{1/2}` for the
periodic character-like multipliers `g`. -/
def ZeroFreqShortSqrt : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ c' : ℝ, 0 < c' → ∀ ξ : Measure ModelPt,
        IsPointLimit (fun j => ⌊c' * N (ψ j)⌋₊)
          (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ →
        ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ)
          (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (θ : ℝ) (Q : ℕ) (g : ℕ → ℂ), 1 ≤ Q →
          IsCharLike g → (∀ n, 1 ≤ n → g (n + Q) = g n) → ∀ H : ℕ, 2 ≤ H →
          ∫ ω, ‖shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω *
              countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ ≤ C / Real.sqrt (Real.log H)

/-- "Rational projection fixes those functions and commutes with `b, S`, giving the same bound
for `L_{H,0}(bA°)`", with the rate `(log H)^{−1/2}`. -/
theorem zeroFreqShortSqrt_of (h : ZeroFreqHeightSqrt) : ZeroFreqShortSqrt := by
  intro N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  obtain ⟨C, hC, hZ⟩ := h N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  refine ⟨C, hC, ?_⟩
  intro ψ hψ c' hc' ξ hξ hS hA P hP θ Q g hQ hg hper H hH
  obtain ⟨φ, -, hφ, hint⟩ := hZ ψ hψ c' hc' ξ hξ hS P hP θ Q g hQ hg hper H hH
  set G : ModelPt → ℂ := fun ω =>
    resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω * countTwist P θ ω with hG
  have hGc : Continuous G := (continuous_resFun _ _).mul (continuous_countTwist_right P θ)
  have hGC : ∀ ω, ‖G ω‖ ≤ 2 := fun ω => by
    rw [hG, norm_mul, norm_countTwist, mul_one]; exact norm_resFun_le _ _ _
  set U := koopman hS with hU
  set R := rationalProjection U with hRdef
  set F₀ := hA.toLp modelA with hF₀
  set MG := mulOp hGc.aestronglyMeasurable hGC with hMG
  set T := shortLin U H 0 with hT
  set hL := hφ.toLp (fun ω : ModelPt => φ ω.1) with hhL
  have hm1 : 1 ≤ Q * ∏ p ∈ P, p :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero))
  have hGinv : ∀ ω, G (modelShift^[Q * ∏ p ∈ P, p] ω) = G ω := by
    intro ω
    have h1 : resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) (modelShift^[Q * ∏ p ∈ P, p] ω) =
        resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω :=
      iterate_mul_invariant (resFun_modelShift_iterate hQ _) _ ω
    have h2 : countTwist P θ (modelShift^[Q * ∏ p ∈ P, p] ω) = countTwist P θ ω := by
      rw [Nat.mul_comm Q]
      exact iterate_mul_invariant (countTwist_modelShift_iterate P hP θ) _ ω
    simp only [hG, h1, h2]
  have hMR : ∀ v, MG (R v) = R (MG v) := fun v =>
    rationalProjection_mulOp hS hm1 hGc.aestronglyMeasurable hGC hGinv v
  have hUR : ∀ v, R (U v) = U (R v) := fun v =>
    (rationalProjection_intertwine U U U.toContinuousLinearMap le_rfl (fun _ => rfl) v).symm
  have hURk : ∀ k v, R ((⇑U)^[k] v) = (⇑U)^[k] (R v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hUR, ih]
  have hTR : ∀ v, T (R v) = R (T v) := by
    intro v
    simp only [hT, shortLin_apply, map_sum, map_smul, hURk]
  have hRh : R hL = hL := height_fixed hS hφ
  have hproj : ∀ z, ‖z - R z‖ ≤ ‖z‖ := by
    intro z
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection z (rationalEigenspan U)
    rw [Submodule.starProjection_orthogonal_val] at h
    have h' : ‖z - R z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [h, hRdef, rationalProjection]
      nlinarith [sq_nonneg ‖(rationalEigenspan U).starProjection z‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
  set V := MG (F₀ - R F₀) with hV
  have hVae : (V : ModelPt → ℂ) =ᵐ[ξ] fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω *
      countTwist P θ ω * projCoordFun ξ hS hA ω :=
    mulOp_ae hGc.aestronglyMeasurable hGC _
  have h1 : ∫ ω, ‖shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω *
      countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ = ‖T V‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [shortSum_ae hS hVae H 0] with ω e
    rw [hT, e]
  set Z := T (MG F₀) with hZ
  have e1 : T V = Z - R Z := by
    rw [hV, map_sub, map_sub, hMR, hTR]
  have hTV : T V = (Z - hL) - R (Z - hL) := by
    rw [e1, map_sub, hRh]; abel
  have hMF : (MG F₀ : ModelPt → ℂ) =ᵐ[ξ] fun ω =>
      resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω * countTwist P θ ω * modelA ω := by
    filter_upwards [mulOp_ae hGc.aestronglyMeasurable hGC F₀, hA.coeFn_toLp] with ω e1 e2
    rw [e1, e2]
  have h2 : ‖Z - hL‖ ^ 2 = ∫ ω, ‖shortAvg H 0 (fun ω =>
      resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω * countTwist P θ ω * modelA ω) ω -
        φ ω.1‖ ^ 2 ∂ξ := by
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Z hL, shortSum_ae hS hMF H 0, hφ.coeFn_toLp] with ω e1 e2 e3
    rw [e1, Pi.sub_apply, hZ, hT, e2, hhL, e3]
  rw [h1, hTV]
  calc ‖(Z - hL) - R (Z - hL)‖ ^ 2 ≤ ‖Z - hL‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hproj _) 2
    _ = _ := h2
    _ ≤ C / Real.sqrt (Real.log H) := hint

/-- Paper, proof of Lemma d:short-projected, major arcs, rational frequencies:
`∫|L_{H,b/q}(b_θA°)|² ≤ C q⁴/(log H)^{1/2}`. -/
def RationalShortSqrt : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ c' : ℝ, 0 < c' → ∀ ξ : Measure ModelPt,
        IsPointLimit (fun j => ⌊c' * N (ψ j)⌋₊)
          (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ →
        ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ)
          (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (θ : ℝ) (q : ℕ) (b : ℤ) (H : ℕ), 1 ≤ q →
          2 ≤ H →
          ∫ ω, ‖shortAvg H (b / q) (fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2
              ∂ξ ≤ C * (q : ℝ) ^ 4 / Real.sqrt (Real.log H)

/-- The rational frequencies from the zero-frequency bound with the rate `(log H)^{−1/2}` and
the `LambertDigits` residue expansion. -/
theorem rationalShortSqrt_of (hZ : ZeroFreqShortSqrt) (hres : ResidueIndicatorComponentsStatement) :
    RationalShortSqrt := by
  intro N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  obtain ⟨C, hC, hZ'⟩ := hZ N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  refine ⟨C, hC, ?_⟩
  intro ψ hψ c' hc' ξ hξ hS hA P hP θ q b H hq hH
  have := hξ.1
  have hL0 : 0 < Real.sqrt (Real.log H) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < H)))
  have hsupp : ∀ᵐ ω ∂ξ, ω ∈ resSupport q := by
    have hNψ : Tendsto (fun j => N (ψ j)) atTop atTop := hN.comp hψ.tendsto_atTop
    have hM' : Tendsto (fun j => ⌊c' * N (ψ j)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hNψ).const_mul_atTop hc')
    exact hξ.ae_mem_of_eventually (hM'.eventually_ge_atTop 1) (isClosed_resSupport q)
      (fun j n _ => modelPoint_mem_resSupport hq _ _ _ j n)
  set X : ModelPt → ℂ := fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω with hX
  set U := koopman hS with hU
  set R := rationalProjection U with hRdef
  set F₀ := hA.toLp modelA with hF₀
  have hbm : AEStronglyMeasurable (countTwist P θ) ξ :=
    (continuous_countTwist_right P θ).aestronglyMeasurable
  have hbC : ∀ ω, ‖countTwist P θ ω‖ ≤ 1 := fun ω => (norm_countTwist P θ ω).le
  set V := mulOp hbm hbC (F₀ - R F₀) with hV
  have hVae : (V : ModelPt → ℂ) =ᵐ[ξ] X := mulOp_ae hbm hbC _
  set T := shortLin U H 0 with hT
  set s₀ := Real.sqrt (C / Real.sqrt (Real.log H)) with hs₀
  have hs₀0 : 0 ≤ s₀ := Real.sqrt_nonneg _
  -- frequency zero for the permitted multipliers
  have hcomp : ∀ g : ℕ → ℂ, IsCharLike g → (∀ n, 1 ≤ n → g (n + q) = g n) →
      ‖T (mulOp (continuous_resFun q (fun s : Fin q => g ((s : ℕ) + q))).aestronglyMeasurable
        (norm_resFun_le q _) V)‖ ≤ s₀ := by
    intro g hg hper
    have hint := hZ' ψ hψ c' hc' ξ hξ hS hA P hP θ q g hq hg hper H hH
    have hae : ((mulOp (continuous_resFun q (fun s : Fin q => g ((s : ℕ) + q))).aestronglyMeasurable
        (norm_resFun_le q _) V : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ]
          fun ω => resFun q (fun s : Fin q => g ((s : ℕ) + q)) ω * countTwist P θ ω *
            projCoordFun ξ hS hA ω := by
      filter_upwards [mulOp_ae (continuous_resFun q (fun s : Fin q => g ((s : ℕ) + q))).aestronglyMeasurable
        (norm_resFun_le q _) V, hVae] with ω e1 e2
      rw [e1, e2, hX, mul_assoc]
    have h2 := norm_sq_shortSum_eq hS hae H 0
    rw [← h2, ← shortLin_apply] at hint
    exact Real.le_sqrt_of_sq_le hint
  -- one residue class at a time
  have hcls : ∀ r ∈ Finset.range q, ∃ W : Lp ℂ 2 ξ,
      ((W : ModelPt → ℂ) =ᵐ[ξ] fun ω => resFun q (resIndicator q r) ω * X ω) ∧
        ‖T W‖ ≤ q * s₀ := fun r hr =>
    residueClass_bound hres T V X hVae hq hsupp (Finset.mem_range.mp hr) hs₀0 hcomp
  choose! Wr hWr using hcls
  set W := ∑ r ∈ Finset.range q, ephase ((b : ℝ) * (r : ℝ) / q) • Wr r with hW
  have hWae : (W : ModelPt → ℂ) =ᵐ[ξ] fun ω => resFun q (freqPhase q b) ω * X ω := by
    have hv : ∀ r ∈ Finset.range q, ((ephase ((b : ℝ) * (r : ℝ) / q) • Wr r : Lp ℂ 2 ξ) :
        ModelPt → ℂ) =ᵐ[ξ] fun ω => ephase ((b : ℝ) * (r : ℝ) / q) *
          (resFun q (resIndicator q r) ω * X ω) := by
      intro r hr
      filter_upwards [Lp.coeFn_smul (ephase ((b : ℝ) * (r : ℝ) / q)) (Wr r), (hWr r hr).1]
        with ω e1 e2
      rw [e1, Pi.smul_apply, e2, smul_eq_mul]
    filter_upwards [ae_coeFn_sum hv, hsupp] with ω e1 hω
    rw [e1, resFun_freqPhase_eq_sum hq b hω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hTW : ‖T W‖ ≤ q * (q * s₀) := by
    rw [hW, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range q, ‖T (ephase ((b : ℝ) * (r : ℝ) / q) • Wr r)‖
        = ∑ r ∈ Finset.range q, ‖T (Wr r)‖ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, norm_smul, norm_ephase, one_mul]
      _ ≤ ∑ _r ∈ Finset.range q, (q : ℝ) * s₀ :=
          Finset.sum_le_sum fun r hr => (hWr r hr).2
      _ = q * (q * s₀) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : ∫ ω, ‖shortAvg H ((b : ℝ) / q) X ω‖ ^ 2 ∂ξ =
      ∫ ω, ‖shortAvg H 0 (fun ω => resFun q (freqPhase q b) ω * X ω) ω‖ ^ 2 ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with ω hω
    rw [shortAvg_freq_eq hq b H X hω, norm_mul, norm_resFun_freqPhase hq b hω, one_mul]
  have h2 : ∫ ω, ‖shortAvg H 0 (fun ω => resFun q (freqPhase q b) ω * X ω) ω‖ ^ 2 ∂ξ =
      ‖T W‖ ^ 2 := by
    rw [hT, shortLin_apply]
    exact (norm_sq_shortSum_eq hS hWae H 0).symm
  show ∫ ω, ‖shortAvg H ((b : ℝ) / q) X ω‖ ^ 2 ∂ξ ≤ C * (q : ℝ) ^ 4 / Real.sqrt (Real.log H)
  rw [h1, h2]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ‖T W‖ ^ 2 ≤ (q * (q * s₀)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTW 2
    _ = (q : ℝ) ^ 4 * s₀ ^ 2 := by ring
    _ = C * (q : ℝ) ^ 4 / Real.sqrt (Real.log H) := by
        rw [hs₀, Real.sq_sqrt (div_nonneg hC.le hL0.le)]
        ring

set_option maxHeartbeats 400000 in
/-- Lemma d:short-projected on the major arcs from `RationalShortSqrt`, with the
block bound `O(W^{−1/2})`. -/
theorem shortProjectedMajor_of_sqrt (h : RationalShortSqrt) : ShortProjectedMajor := by
  intro N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  obtain ⟨C, hC, hR⟩ := h N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  set K : ℝ := Real.sqrt (2 * C) + 4 * π + 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max (K ^ 2) 8, lt_max_of_lt_right (by norm_num), ?_⟩
  intro ψ hψ c' hc' ξ hξ hS hA P hP θ α H hH hmaj
  haveI := hξ.1
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hL0 : 0 < Real.log H := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  set U := koopman hS with hU
  set R := rationalProjection U with hRdef
  set F₀ := hA.toLp modelA with hF₀
  have hbm : AEStronglyMeasurable (countTwist P θ) ξ :=
    (continuous_countTwist_right P θ).aestronglyMeasurable
  have hbC : ∀ ω, ‖countTwist P θ ω‖ ≤ 1 := fun ω => (norm_countTwist P θ ω).le
  set V := mulOp hbm hbC (F₀ - R F₀) with hV
  have hVae : (V : ModelPt → ℂ) =ᵐ[ξ]
      fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω := mulOp_ae hbm hbC _
  have hint : ∀ (H₁ : ℕ) (β : ℝ), ∫ ω, ‖shortAvg H₁ β
      (fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ =
        ‖(H₁ : ℂ)⁻¹ • rawShort U H₁ β V‖ ^ 2 := fun H₁ β => by
    rw [← norm_sq_shortSum_eq hS hVae H₁ β, shortSum_eq_rawShort]
  have hV2 : ‖V‖ ≤ 2 := by
    have h1 : ‖V‖ ^ 2 ≤ 4 := by
      rw [L2_norm_sq_eq_integral]
      calc ∫ ω, ‖V ω‖ ^ 2 ∂ξ ≤ ∫ _ω, (4 : ℝ) ∂ξ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
              (integrable_const _) ?_
            filter_upwards [hVae, ae_norm_projCoord_le hS hA] with ω e1 e2
            rw [e1, norm_mul, norm_countTwist, one_mul]
            have e3 : ‖projCoordFun ξ hS hA ω‖ ≤ 2 := e2
            nlinarith [norm_nonneg (projCoordFun ξ hS hA ω)]
        _ = 4 := by simp
    nlinarith [norm_nonneg V]
  rw [hint]
  set w : ℝ := Real.log H ^ (1 / 10 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hL0 _
  have hLw : Real.log H = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hP100 : Real.log H ^ (-(1 / 100 : ℝ)) = w ^ (-(1 / 10 : ℝ)) := by
    rw [hw, ← Real.rpow_mul hL0.le]; norm_num
  by_cases hw2 : 2 ≤ w
  · -- the major arc
    simp only [minorArc, not_forall, not_lt, exists_prop] at hmaj
    obtain ⟨q, hq1, hqw, b, hb⟩ := hmaj
    rw [← hw] at hqw hb
    obtain ⟨hf1, hf2, hf3, hf4⟩ := major_block_facts H w hw2 hLw (by omega)
    set H' := ⌊(H : ℝ) / w ^ 2⌋₊ with hH'
    have hH'1 : 1 ≤ H' := by omega
    have hH'0 : (0 : ℝ) < H' := by exact_mod_cast hH'1
    have hH'H : H' ≤ H := by
      have h1 : (H' : ℝ) ≤ H' * w ^ 2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg H') (by nlinarith)
      have : (H' : ℝ) ≤ H := by linarith
      exact_mod_cast this
    have hmain := norm_shortOp_le U H H' hH'1 hH'H α (b / q) V
    have hA1w : 2 * π * H' * |α - b / q| ≤ 2 * π / w := by
      have h1 : (H' : ℝ) * (w / H) ≤ 1 / w := by
        rw [mul_div_assoc', div_le_div_iff₀ hH0 hw0]; nlinarith
      have h2 : 2 * π * H' * |α - b / q| ≤ 2 * π * H' * (w / H) := by gcongr
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
      calc 2 * π * H' * |α - b / q| ≤ 2 * π * H' * (w / H) := h2
        _ = 2 * π * ((H' : ℝ) * (w / H)) := by ring
        _ ≤ 2 * π * (1 / w) := h3
        _ = 2 * π / w := by ring
    have hA2 : (H' : ℝ) / H ≤ 1 / w ^ 2 := by
      rw [div_le_div_iff₀ hH0 (by positivity)]; linarith
    have hq4 : (q : ℝ) ^ 4 ≤ w ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hqw 4
    have hlogpos : 0 < Real.log H' := lt_of_lt_of_le (by positivity) hf3
    have hsl : w ^ 5 / 2 ≤ Real.sqrt (Real.log H') := by
      rw [Real.le_sqrt (by positivity) hlogpos.le]
      have h10 : w ^ 10 / 4 ≤ w ^ 10 / 2 := by have := pow_pos hw0 10; linarith
      have e : (w ^ 5 / 2) ^ 2 = w ^ 10 / 4 := by ring
      rw [e]; linarith
    have hslpos : 0 < Real.sqrt (Real.log H') := Real.sqrt_pos.mpr hlogpos
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.sqrt w := ⟨_, rfl⟩
    have hv0 : 0 < v := hv ▸ Real.sqrt_pos.mpr hw0
    have hvw : v ^ 2 = w := by rw [hv]; exact Real.sq_sqrt hw0.le
    have hv1 : 1 ≤ v := by rw [hv]; exact Real.one_le_sqrt.mpr (by linarith)
    have hvlw : v ≤ w := by rw [← hvw]; nlinarith
    have hx2 : ‖(H' : ℂ)⁻¹ • rawShort U H' ((b : ℝ) / q) V‖ ^ 2 ≤ 2 * C / v ^ 2 := by
      rw [← hint]
      refine (hR ψ hψ c' hc' ξ hξ hS hA P hP θ q b H' hq1 hf4).trans ?_
      rw [hvw, div_le_div_iff₀ hslpos hw0]
      have h1 : C * (q : ℝ) ^ 4 * w ≤ C * w ^ 4 * w := by gcongr
      have h2 : 2 * C * (w ^ 5 / 2) ≤ 2 * C * Real.sqrt (Real.log H') := by gcongr
      have h3 : C * w ^ 4 * w = 2 * C * (w ^ 5 / 2) := by ring
      linarith
    have hx : ‖(H' : ℂ)⁻¹ • rawShort U H' ((b : ℝ) / q) V‖ ≤ Real.sqrt (2 * C) / v := by
      have hy : (Real.sqrt (2 * C) / v) ^ 2 = 2 * C / v ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [← hy] at hx2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hx2
    have hA1 : 2 * π * H' * |α - b / q| ≤ 2 * π / v :=
      hA1w.trans (div_le_div_of_nonneg_left (by positivity) hv0 hvlw)
    have h1w : 1 / w ^ 2 ≤ 1 / v := by
      refine one_div_le_one_div_of_le hv0 (hvlw.trans ?_)
      nlinarith
    have hy : ‖(H : ℂ)⁻¹ • rawShort U H α V‖ ≤ K / v := by
      calc ‖(H : ℂ)⁻¹ • rawShort U H α V‖
          ≤ ‖(H' : ℂ)⁻¹ • rawShort U H' ((b : ℝ) / q) V‖ +
            (2 * π * H' * |α - b / q| + (H' : ℝ) / H) * ‖V‖ := hmain
        _ ≤ Real.sqrt (2 * C) / v + (2 * π / v + 1 / v) * 2 :=
            add_le_add hx (mul_le_mul (add_le_add hA1 (hA2.trans h1w)) hV2 (norm_nonneg _)
              (by positivity))
        _ = K / v := by rw [hK]; ring
    have hy2 : ‖(H : ℂ)⁻¹ • rawShort U H α V‖ ^ 2 ≤ K ^ 2 * w⁻¹ := by
      have := pow_le_pow_left₀ (norm_nonneg _) hy 2
      rw [div_pow, hvw] at this
      simpa [div_eq_mul_inv] using this
    have hw' : w⁻¹ ≤ w ^ (-(1 / 10 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [hP100]
    calc ‖(H : ℂ)⁻¹ • rawShort U H α V‖ ^ 2 ≤ K ^ 2 * w⁻¹ := hy2
      _ ≤ K ^ 2 * w ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ ≤ max (K ^ 2) 8 * w ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw0.le _)
  · -- small heights: the trivial bound
    push Not at hw2
    have htriv : ‖(H : ℂ)⁻¹ • rawShort U H α V‖ ≤ 2 := by
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have := norm_rawShort_le U H α V
      calc (H : ℝ)⁻¹ * ‖rawShort U H α V‖ ≤ (H : ℝ)⁻¹ * (H * ‖V‖) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ‖V‖ := by field_simp
        _ ≤ 2 := hV2
    have hsq : ‖(H : ℂ)⁻¹ • rawShort U H α V‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((H : ℂ)⁻¹ • rawShort U H α V)]
    have hw10 : w ^ (1 / 10 : ℝ) ≤ 2 := by
      calc w ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow hw0.le hw2.le (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hpos : 0 < w ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hw0 _
    have hhalf : 1 / 2 ≤ w ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg hw0.le, ← one_div, div_le_div_iff₀ (by norm_num) hpos]; linarith
    rw [hP100]
    calc ‖(H : ℂ)⁻¹ • rawShort U H α V‖ ^ 2 ≤ 4 := hsq
      _ = 8 * (1 / 2) := by norm_num
      _ ≤ max (K ^ 2) 8 * w ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul (le_max_right _ _) hhalf (by norm_num) (by positivity)

end

end GelfondSarnak.Morphic
