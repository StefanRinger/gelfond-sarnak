import GelfondSarnak.Morphic.GraphInput
import GelfondSarnak.Morphic.RationalBounded
import GelfondSarnak.Morphic.FlatnessReduction

/-!
# Assembly of Proposition d:projected-flatness (convergent defect sum)

Paper, proof of Proposition d:projected-flatness, after the reduction to convergent defect
sums: "Suppose the left side of (d:flat-eq) has modulus `γ > 0`. Choose `ξ` close enough to one
that `8(ξ−1) < γ/8`, then `T₀` with `128/T₀² < γ/8`. Apply [OAI, Lemma 11.2] to the pointwise
limits `ā, a`. … It supplies fixed `C₀, c₀ > 0` and, for all large `B₀`, an admissible family
with (d:divisor-mass). Use `c′ = Hc`, `F = conj(A°)`, `G = A°` in (d:graph-input). Let `𝒰` be
its sum with `Γ_d` replaced by `1_{d∣n}`. … Thus (d:raw-lower) `|𝒰| ≥ (γc₀/4)L₀/B₀`. Expand the
centering product and remove its leading term. … Summing the `u` weights gives `o(L₀/B₀)` for
all centering terms. Together with (d:graph-input) this contradicts (d:raw-lower) and proves
(d:flat-eq)."

Here the interval ratio of the paper (called `ξ` there) is `τ'`, the profile `φ` is the
trapezoid `trapezoid T₀` (one on `[−T₀/2, T₀/2]`, zero outside `(−T₀, T₀)`), and the model at
height `Hc` is a limit along a subsequence (`exists_pointLimit`). Proved here: the choice of the
parameters, the properties of `a` needed for Lemma 11.2, the extraction, `|A°| ≤ 2`, the split
`Γ_d = 1_{d∣n} + (Γ_d − 1_{d∣n})` and the final contradiction. Used from other files:
`RawLowerBound` (d:raw-lower) and `CenteringNegligible` (the centering terms are `o(L₀/B₀)`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

/-! ### The cutoff profile -/

/-- The trapezoid profile `φ`: one on `[−T/2, T/2]`, zero outside `(−T, T)`. -/
def trapezoid (T x : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |x| / T))

theorem continuous_trapezoid (T : ℝ) : Continuous (trapezoid T) := by
  unfold trapezoid
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul continuous_abs).div_const T)))

theorem trapezoid_mem (T x : ℝ) : 0 ≤ trapezoid T x ∧ trapezoid T x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem trapezoid_eq_zero {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : T ≤ |x|) : trapezoid T x = 0 := by
  unfold trapezoid
  have : 2 - 2 * |x| / T ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hT]; linarith
  exact max_eq_left ((min_le_right _ _).trans this)

theorem trapezoid_eq_one {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : |x| ≤ T / 2) :
    trapezoid T x = 1 := by
  unfold trapezoid
  have h1 : 2 * |x| / T ≤ 1 := by rw [div_le_one hT]; linarith
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem trapezoid_below {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : x < -T) : trapezoid T x = 0 :=
  trapezoid_eq_zero hT (by rw [abs_of_neg (by linarith)]; linarith)

/-- `A° = A − 𝓡A` as a function on the model. -/
def projCoordFun (ξ : Measure ModelPt) (hS : MeasurePreserving modelShift ξ ξ)
    (hA : MemLp modelA 2 ξ) : ModelPt → ℂ :=
  ⇑(hA.toLp modelA - rationalProjection (koopman hS) (hA.toLp modelA))

/-! ### The statements -/

/-- Statement, proved (`rawLowerBound_holds` in `RawLowerProof.lean`) (Paper, proof of
d:projected-flatness, (d:raw-lower)):
"Let `𝒰` be its sum with `Γ_d` replaced by `1_{d∣n}`. On multiples of `d` its summand, before
the divisor weight, is `d⁻¹ E_{Hc/d}[(J_d w_d) conj(J_d A°) S^h((J_d w_d) J_d A°)]`. Here
`J_d w_d = w_d`. Equation (d:projected-multiplicativity) replaces `J_d A°` by `a(d) A°` except
on `(n(n+h), d) > 1`, costing at most `16J/P₀` inside the expectation. Residue counting gives
mean `v + O(J/P₀)` and variance at most `v` for `k_d`. Since `v → ∞`, Chebyshev bounds each
failure of `w_d = 1` by `16/T₀²`. Removing both cutoffs costs at most `128|a(d)|²/T₀²`.
Finally the correlation at height `Hc/d ∈ [c/ξ, c]` differs from that at `c` by at most
`8(ξ − 1)`, by normalized restriction. Rotate by the conjugate direction of the correlation.
For large `B₀` each resulting real part before `1/d` is at least `γ/4`. Thus
`|𝒰| ≥ (γc₀/4) L₀/B₀`."
Here `𝒰 = ∑_{d∈D} A₀^{ω_C(d)} E_{Hc}[1_{d∣n} w_d conj(A°) S^{hd}(w_d A°)]` on a limit `η_{Hc}`
along a subsequence, the interval ratio is `τ'` and `w_d = φ((k_d − v)/√v)` with the trapezoid
`φ = trapezoid T₀`; the hypotheses `64(τ' − 1) < γ` and `1024 < γT₀²` are the paper's
`8(ξ − 1) < γ/8` and `128/T₀² < γ/8`. -/
def RawLowerBound : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∀ c : ℝ, 0 < c → ∀ ξ : Measure ModelPt,
      IsPointLimit (fun j => ⌊c * N j⌋₊) (modelPoint N u t) ξ →
      ∀ (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ), ∀ k : ℕ, 1 ≤ k →
      ∀ γ : ℝ, 0 < γ →
      γ ≤ ‖∫ ω, conj (projCoordFun ξ hS hA ω) *
        projCoordFun ξ hS hA (modelShift^[k] ω) ∂ξ‖ →
      ∀ τ' : ℝ, 1 < τ' → τ' < 2 → 64 * (τ' - 1) < γ →
      ∀ T₀ : ℝ, 0 < T₀ → 1024 < γ * T₀ ^ 2 →
      ∀ C₀ c₀ : ℝ, 1 ≤ C₀ → 0 < c₀ →
      ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ' C₀ H D →
        (∀ d ∈ D, (1 / 2 : ℝ) ≤ ‖a d‖ ^ 2) →
        c₀ * oaiL0 B / B ≤ ∑ d ∈ D, oaiA ^ omegaCore B d / (d : ℝ) →
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ξ' : Measure ModelPt,
          IsPointLimit (fun j => ⌊H * c * N (ψ j)⌋₊)
            (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ' →
          (∀ j, 1 ≤ ⌊H * c * N (ψ j)⌋₊) →
          ∀ (hS' : MeasurePreserving modelShift ξ' ξ') (hA' : MemLp modelA 2 ξ'),
          γ * c₀ / 4 * (oaiL0 B / B) ≤
            ‖graphSumW ξ' (fun d => divF d) (trapezoid T₀) B k D
              (fun ω => conj (projCoordFun ξ' hS' hA' ω)) (projCoordFun ξ' hS' hA')‖

/-- Statement, proved (`centeringNegligible_of` in `CenteringAssembly.lean`) from
d:short-arcs for the cutoff coordinates `V = w_u A°` (`ShortArcsCutoff`, proved by
`shortArcsCutoff_of`), the `LambertDigits` theorems `QualitativeRoughFourierStatement`,
`PrimeReciprocalInput` (OAI Lemma 12.3 with (12.10)) and `MorphicInputs.HerglotzIsometry` (Paper,
proof of d:projected-flatness, the centering terms): "Expand the centering product and remove its
leading term. Each remaining term has `d = uw`, `w > 1` a product of a nonempty subset of its
`Z`-primes, coefficient `(−ϑ)^{ω(w)}/w`, and divisibility condition `u ∣ n`. Its cutoff is
`w_d = w_u`. Restrict to multiples of `u` and use (d:projected-multiplicativity), with total
replacement error `O(L₀J/P₀)`. … (d:centering-inner) … Fourier inversion of `φ` … (d:arc-mass)
holds for `V` uniformly. For `Q_M(α) = ∑(c_w/w) e(hwα)`, [OAI, Lemma 12.3, (12.10)] gives
`∫_𝕋 |Q_M|⁴ ≪ M⁻¹ B₀^{−4+4ε} (log B₀)⁶`. … Summing the `u` weights gives `o(L₀/B₀)` for all
centering terms." Stated for every admissible family and every limit `η_{Hc}` along a
subsequence: for every `ε > 0` and all large `B₀`, the sum with `Γ_d − 1_{d∣n}` in place of `Γ_d`
has modulus at most `ε L₀/B₀`. -/
def CenteringNegligible : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∀ c : ℝ, 0 < c → ∀ k : ℕ, 1 ≤ k →
    ∀ τ' : ℝ, 1 < τ' → τ' < 2 → ∀ T₀ : ℝ, 0 < T₀ → ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ' C₀ H D →
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ξ' : Measure ModelPt,
          IsPointLimit (fun j => ⌊H * c * N (ψ j)⌋₊)
            (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ' →
          (∀ j, 1 ≤ ⌊H * c * N (ψ j)⌋₊) →
          ∀ (hS' : MeasurePreserving modelShift ξ' ξ') (hA' : MemLp modelA 2 ξ'),
          ‖graphSumW ξ' (fun d ω => centerF B d ω - divF d ω) (trapezoid T₀) B k D
              (fun ω => conj (projCoordFun ξ' hS' hA' ω)) (projCoordFun ξ' hS' hA')‖ ≤
            ε * (oaiL0 B / B)

/-! ### Auxiliary facts -/

/-- Limits at any height `c' > 0` are shift invariant. -/
theorem IsPointLimit.measurePreserving_modelShift {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hN1 : ∀ j, 1 ≤ N j) (hb : ∀ j n, ‖u j n‖ ≤ 1) {c' : ℝ}
    (hc' : 0 < c') {ξ : Measure ModelPt}
    (h : IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t) ξ)
    (hM1 : ∀ j, 1 ≤ ⌊c' * N j⌋₊) : MeasurePreserving modelShift ξ ξ := by
  have hM : Tendsto (fun j => ⌊c' * N j⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc')
  refine IsPointLimit.measurePreserving h hM hM1 continuous_modelShift fun f => ?_
  have hNpos : ∀ j, (0 : ℝ) < N j := fun j => by exact_mod_cast hN1 j
  have hle : ∀ j, ∀ n ∈ Finset.Icc 1 ⌊c' * N j⌋₊, (n : ℝ) ≤ c' * N j := fun j n hn =>
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
  refine eventually_norm_sub_le_of_uniform (isCompact_modelBox (c' + 1)) f
    (W := fun j => Finset.Icc 1 ⌊c' * N j⌋₊)
    (x := fun j n => modelShift (modelPoint N u t j n))
    (y := fun j n => modelPoint N u t j (n + 1)) ?_ ?_ ?_
  · intro j n hn
    refine modelShift_mem_modelBox (modelPoint_mem_modelBox t hb ?_)
    rw [div_le_iff₀ (hNpos j)]
    have := hle j n hn
    have h2 : (1 : ℝ) ≤ N j := by exact_mod_cast hN1 j
    nlinarith
  · intro j n hn
    refine modelPoint_mem_modelBox t hb ?_
    rw [div_le_iff₀ (hNpos j)]
    have := hle j n hn
    have h2 : (1 : ℝ) ≤ N j := by exact_mod_cast hN1 j
    push_cast
    nlinarith
  · intro U hU
    obtain ⟨δ, hδ, hδU⟩ := exists_dist_of_mem_uniformity_prod hU
    have hlim : Tendsto (fun j => 1 / (N j : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hN
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with j hj n _
    refine hδU _ _ ?_ ?_
    · rw [modelShift_modelPoint]
      show |(n : ℝ) / N j - ((n + 1 : ℕ) : ℝ) / N j| < δ
      have e : (n : ℝ) / N j - ((n + 1 : ℕ) : ℝ) / N j = -(1 / N j) := by push_cast; ring
      rw [e, abs_neg, abs_of_pos (by have := hNpos j; positivity)]
      exact hj
    · rw [modelShift_modelPoint]

theorem integrable_graphTerm {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) {W V : ModelPt → ℝ} (hW : Measurable W)
    (hV : Measurable V) {CW : ℝ} (hWb : ∀ ω, |W ω| ≤ CW) (hVb : ∀ ω, |V ω| ≤ 1) (k : ℕ)
    {F G : ModelPt → ℂ} (hF : AEStronglyMeasurable F ξ) (hG : AEStronglyMeasurable G ξ) {R : ℝ}
    (hFb : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ R) (hGb : ∀ᵐ ω ∂ξ, ‖G ω‖ ≤ R) :
    Integrable (graphTerm W V k F G) ξ := by
  have hSk := hS.iterate k
  have hGS : AEStronglyMeasurable (fun ω => G (modelShift^[k] ω)) ξ :=
    hG.comp_measurePreserving hSk
  have hGSb : ∀ᵐ ω ∂ξ, ‖G (modelShift^[k] ω)‖ ≤ R := hSk.quasiMeasurePreserving.ae hGb
  have hm : AEStronglyMeasurable (graphTerm W V k F G) ξ := by
    unfold graphTerm
    exact ((Complex.measurable_ofReal.comp hW).aestronglyMeasurable.mul hF).mul
      ((Complex.measurable_ofReal.comp (hV.comp (hS.measurable.iterate k))).aestronglyMeasurable.mul
        hGS)
  refine Integrable.of_bound hm (CW * R * R) ?_
  filter_upwards [hFb, hGSb] with ω h1 h2
  exact norm_graphTerm_le hWb hVb k ω h1 h2

/-- The split `Γ_d = 1_{d∣n} + (Γ_d − 1_{d∣n})` of the graph sum. -/
theorem graphSum_eq_add {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (B : ℝ) (h : ℕ) (D : Finset ℕ) {F G : ModelPt → ℂ}
    (hF : AEStronglyMeasurable F ξ) (hG : AEStronglyMeasurable G ξ) {R : ℝ}
    (hFb : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ R) (hGb : ∀ᵐ ω ∂ξ, ‖G ω‖ ≤ R) :
    graphSum ξ φ B h D F G = graphSumW ξ (fun d => divF d) φ B h D F G +
      graphSumW ξ (fun d ω => centerF B d ω - divF d ω) φ B h D F G := by
  unfold graphSum graphSumW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hV := continuous_cutoffF hφc B d
  have hVb := abs_cutoffF_le hφ01 B d
  have hbd : ∀ (W : ModelPt → ℝ) (C : ℝ), (∀ ω, |W ω| ≤ C) →
      ∀ ω, |W ω * cutoffF φ B d ω| ≤ C := fun W C hW ω => by
    rw [abs_mul]
    have hC : 0 ≤ C := (abs_nonneg _).trans (hW ω)
    calc |W ω| * |cutoffF φ B d ω| ≤ C * 1 := mul_le_mul (hW ω) (hVb ω) (abs_nonneg _) hC
      _ = C := mul_one C
  have i1 : Integrable (graphTerm (fun ω => divF d ω * cutoffF φ B d ω) (cutoffF φ B d) (h * d)
      F G) ξ := integrable_graphTerm hS ((continuous_divF d).mul hV).measurable hV.measurable
    (hbd _ 2 (abs_divF_le d)) hVb (h * d) hF hG hFb hGb
  have i2 : Integrable (graphTerm (fun ω => (centerF B d ω - divF d ω) * cutoffF φ B d ω)
      (cutoffF φ B d) (h * d) F G) ξ := integrable_graphTerm hS
    (((continuous_centerF B d).sub (continuous_divF d)).mul hV).measurable hV.measurable
    (hbd _ (centerBound B d + 2) fun ω => (abs_sub _ _).trans
      (add_le_add (abs_centerF_le B d ω) (abs_divF_le d ω))) hVb (h * d) hF hG hFb hGb
  beta_reduce
  rw [← mul_add, ← integral_add i1 i2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [graphTerm]
  push_cast
  ring

/-! ### The assembly -/

/-- Proposition d:projected-flatness for convergent defect sums, from (d:graph-input)
(proved from OAI Proposition 10.1, `graphInput_of`), OAI Lemma 11.2
(`OAIDivisorIntervalMass`), (d:raw-lower) (`RawLowerBound`) and the centering estimate
(`CenteringNegligible`). -/
theorem projectedFlatnessConvergent_of (hO : OAIDivisorGraphEstimate)
    (hM : OAIDivisorIntervalMass) (hRL : RawLowerBound) (hCT : CenteringNegligible) :
    ProjectedFlatnessConvergent := by
  intro N u t τ hN hN1 hu hmult hu1 ht hU a ha hs c hc ξ hξ hS hA k hk
  by_contra hne
  set γ := ‖∫ ω, conj (projCoordFun ξ hS hA ω) * projCoordFun ξ hS hA (modelShift^[k] ω) ∂ξ‖
    with hγ
  have hγ0 : 0 < γ := norm_pos_iff.mpr hne
  -- the pointwise limit `a`
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := fun n =>
    le_of_tendsto' (ha n).norm fun j => norm_aArr_le (hu j) (t j) n
  have haone : a 1 = 1 := by
    have h1 : ∀ j, aArr (u j) (t j) 1 = 1 := fun j => by simp [aArr, hu1 j]
    refine tendsto_nhds_unique (ha 1) ?_
    simp only [h1]
    exact tendsto_const_nhds
  have hamult : CoprimeMultiplicative a := by
    intro m n hm hn hmn
    refine tendsto_nhds_unique (ha (m * n)) ?_
    exact ((ha m).mul (ha n)).congr fun j =>
      (aArr_mul_of_coprime (hmult j) (t j) hm hn hmn).symm
  set b : ℕ → ℂ := fun n => conj (a n) with hb
  have hb1 : ∀ n, ‖b n‖ ≤ 1 := fun n => by
    simp only [hb, Complex.norm_conj]; exact ha1 n
  have hbmult : CoprimeMultiplicative b := fun m n hm hn hmn => by
    simp only [hb, hamult m n hm hn hmn, map_mul]
  have hbone : b 1 = 1 := by simp [hb, haone]
  have hbs : Summable (fun p : Nat.Primes => (1 - ‖b p‖) / (p : ℝ)) := by
    simpa only [hb, Complex.norm_conj] using hs
  -- the parameters
  set τ' : ℝ := 1 + min (γ / 128) (1 / 2) with hτ'
  have hmin0 : 0 < min (γ / 128) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hτ1 : 1 < τ' := by linarith
  have hτ2 : τ' < 2 := by have := min_le_right (γ / 128) (1 / 2 : ℝ); linarith
  have hτγ : 64 * (τ' - 1) < γ := by
    have := min_le_left (γ / 128) (1 / 2 : ℝ); linarith
  set T₀ : ℝ := 64 / Real.sqrt γ with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  have hT₀γ : 1024 < γ * T₀ ^ 2 := by
    have e : γ * T₀ ^ 2 = 4096 := by
      rw [hT₀, div_pow, Real.sq_sqrt hγ0.le]; field_simp; norm_num
    rw [e]; norm_num
  -- OAI Lemma 11.2 for `ā, a`
  obtain ⟨C₀, c₀, hC₀, hc₀, hLM⟩ :=
    hM b a hb1 ha1 hbmult hamult hbone haone hbs hs τ' hτ1 hτ2
  -- (d:graph-input)
  obtain ⟨K, hK, hGI⟩ := graphInput_of hO hk hτ1 hτ2 hC₀ hT₀0 (continuous_trapezoid T₀)
    (trapezoid_mem T₀) (fun x hx => trapezoid_below hT₀0 hx)
  have hRL' := hRL N u t τ hN hN1 hu hmult hu1 ht hU a ha hs c hc ξ hξ hS hA k hk γ hγ0 le_rfl
    τ' hτ1 hτ2 hτγ T₀ hT₀0 hT₀γ C₀ c₀ hC₀ hc₀
  have hCT' := hCT N u t τ hN hN1 hu hmult hu1 ht hU a ha hs c hc k hk τ' hτ1 hτ2 T₀ hT₀0 C₀ hC₀
    (γ * c₀ / 8) (by positivity)
  have hcs : 0 < oaiCstar / 2 := by unfold oaiCstar oaiEps; norm_num
  have hsmall : ∀ᶠ B : ℝ in atTop, 16 * K * B ^ (-(oaiCstar / 2)) < γ * c₀ / 8 := by
    have h0 : Tendsto (fun B : ℝ => 16 * K * B ^ (-(oaiCstar / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hcs).const_mul (16 * K)
    exact h0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨B, hB_LM, hB_GI, hB_RL, hB_CT, hB_small, hB_pos⟩ :=
    (hLM.and (hGI.and (hRL'.and (hCT'.and (hsmall.and (eventually_gt_atTop 0)))))).exists
  obtain ⟨H, D, hD, hD5, hD6⟩ := hB_LM
  have hH : 0 < H := zero_lt_one.trans_le hD.1
  have hHc : 0 < H * c := mul_pos hH hc
  -- the model at height `Hc` along a subsequence
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hHc)).eventually_ge_atTop 1)
  have hmem : ∀ j, ∀ n ∈ Finset.Icc 1 ⌊H * c * N (j + j₀)⌋₊,
      modelPoint N u t (j + j₀) n ∈ modelBox (H * c) := by
    intro j n hn
    refine modelPoint_mem_modelBox t hu ?_
    have hNj : (0 : ℝ) < N (j + j₀) := by exact_mod_cast hN1 _
    rw [div_le_iff₀ hNj]
    exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
  obtain ⟨φ, hφ, ξ', hξ'0⟩ := exists_pointLimit (fun j => ⌊H * c * N (j + j₀)⌋₊)
    (fun j => modelPoint N u t (j + j₀)) (isCompact_modelBox (H * c)) hmem
    (fun j => hj₀ _ (by omega))
  set ψ : ℕ → ℕ := fun j => φ j + j₀ with hψdef
  have hψ : StrictMono ψ := fun x y hxy => by
    simp only [hψdef]; exact Nat.add_lt_add_right (hφ hxy) j₀
  have hξ' : IsPointLimit (fun j => ⌊H * c * N (ψ j)⌋₊)
      (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ' := hξ'0
  have hM1 : ∀ j, 1 ≤ ⌊H * c * N (ψ j)⌋₊ := fun j => hj₀ _ (by simp only [hψdef]; omega)
  haveI := hξ'.1
  have hS' : MeasurePreserving modelShift ξ' ξ' :=
    IsPointLimit.measurePreserving_modelShift (hN.comp hψ.tendsto_atTop) (fun j => hN1 _)
      (fun j n => hu _ n) hHc hξ' hM1
  have hA' : MemLp modelA 2 ξ' := memLp_modelA_of ξ'
  set G : ModelPt → ℂ := projCoordFun ξ' hS' hA' with hGdef
  set F : ModelPt → ℂ := fun ω => conj (G ω) with hFdef
  have hGb : ∀ᵐ ω ∂ξ', ‖G ω‖ ≤ 2 := ae_norm_projCoord_le hS' hA'
  have hFb : ∀ᵐ ω ∂ξ', ‖F ω‖ ≤ 2 := hGb.mono fun ω h => by
    simp only [hFdef, Complex.norm_conj]; exact h
  have hGm : AEStronglyMeasurable G ξ' := Lp.aestronglyMeasurable _
  have hFm : AEStronglyMeasurable F ξ' :=
    Complex.continuous_conj.comp_aestronglyMeasurable hGm
  have h1 := hB_GI H D hD (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))
    (hN.comp hψ.tendsto_atTop) (fun j => hN1 _) (fun j n => hu _ n) (H * c) hHc ξ' hξ' hS'
    F G hFm hGm hFb hGb
  have hD5' : ∀ d ∈ D, (1 / 2 : ℝ) ≤ ‖a d‖ ^ 2 := fun d hd => by
    have := hD5 d hd
    rwa [hb, norm_mul, Complex.norm_conj, ← sq] at this
  have h2 := hB_RL H D hD hD5' hD6 ψ hψ ξ' hξ' hM1 hS' hA'
  have h3 := hB_CT H D hD ψ hψ ξ' hξ' hM1 hS' hA'
  have hsplit := graphSum_eq_add hS' (continuous_trapezoid T₀) (trapezoid_mem T₀) B k D
    hFm hGm hFb hGb
  -- the contradiction
  set X : ℝ := oaiL0 B / B with hX
  have hA0 : 0 < oaiA := Real.exp_pos _
  have hL0 : 0 < oaiL0 B := by
    unfold oaiL0
    exact mul_pos (Finset.prod_pos fun p _ =>
        add_pos_of_pos_of_nonneg one_pos (div_nonneg hA0.le (Nat.cast_nonneg _)))
      (Finset.prod_pos fun p _ => by positivity)
  have hX0 : 0 < X := div_pos hL0 hB_pos
  have hpow : oaiL0 B * B ^ (-1 - oaiCstar / 2) = B ^ (-(oaiCstar / 2)) * X := by
    rw [show (-1 - oaiCstar / 2 : ℝ) = -1 + -(oaiCstar / 2) by ring,
      Real.rpow_add hB_pos, Real.rpow_neg_one, hX]
    ring
  rw [mul_assoc K, hpow] at h1
  have hU' : ‖graphSumW ξ' (fun d => divF d) (trapezoid T₀) B k D F G‖ ≤
      ‖graphSum ξ' (trapezoid T₀) B k D F G‖ +
        ‖graphSumW ξ' (fun d ω => centerF B d ω - divF d ω) (trapezoid T₀) B k D F G‖ := by
    rw [hsplit]
    have := norm_sub_le (graphSumW ξ' (fun d => divF d) (trapezoid T₀) B k D F G +
      graphSumW ξ' (fun d ω => centerF B d ω - divF d ω) (trapezoid T₀) B k D F G)
      (graphSumW ξ' (fun d ω => centerF B d ω - divF d ω) (trapezoid T₀) B k D F G)
    rwa [add_sub_cancel_right] at this
  have h4 := mul_lt_mul_of_pos_right hB_small hX0
  have h2' : γ * c₀ / 4 * X ≤ 16 * (K * (B ^ (-(oaiCstar / 2)) * X)) + γ * c₀ / 8 * X :=
    h2.trans (hU'.trans (add_le_add h1 h3))
  nlinarith

end

end GelfondSarnak.Morphic
