import GelfondSarnak.Morphic.ShortArcsReduction
import GelfondSarnak.Morphic.RationalIntertwine
import GelfondSarnak.Morphic.ProjectedMultiplicativity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma d:short-projected: the minor arcs

Paper, proof of Lemma d:short-projected, last paragraph: "For clarity, we include the uniform
minor-arc estimate used on the complement. For every one-bounded multiplicative `f`, even varying
with `Y`, (d:minor-short) … if `‖α − a/q‖ > W/H` for all `q ≤ W`. … Apply it to `a_j b`,
`Y = cN_j`. The squared mean is at most the absolute mean, and projection onto the rational
complement can only reduce its norm. Since `W^{−1/6} = (log H)^{−1/60}`, it implies
(d:short-projected-eq) on the remaining arcs."

* `minorArc H α`: `|α − a/q| > W/H` for all `1 ≤ q ≤ W`, `a ∈ ℤ`, with `W = (log H)^{1/10}`;
* `MinorShort`: display (d:minor-short), a statement about multiplicative functions
  only;
* `ShortProjectedMinor`, `ShortProjectedMajor`: Lemma d:short-projected on the minor and on the
  major arcs; `shortProjected_of` combines them;
* `integral_shortAvg_projCoord_le`: the projection onto the rational complement only reduces the
  short averages (it commutes with the count twist and with `S`);
* `shortProjectedMinor_of : MinorShort → ShortProjectedMinor`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### The operator inequality -/

/-- The coefficients `H⁻¹ e((j+1)α)` of `L_{H,α}`. -/
def shortCoeff (H : ℕ) (α : ℝ) (j : ℕ) : ℂ :=
  (H : ℂ)⁻¹ * Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * α) * Complex.I)

/-- `‖∑_j c_j U^{j+1} V‖² = ∫ |L_{H,α}F|²` for `V = F`. -/
theorem norm_sq_shortSum_eq {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    {F : ModelPt → ℂ} {V : Lp ℂ 2 ξ} (hV : (V : ModelPt → ℂ) =ᵐ[ξ] F) (H : ℕ) (α : ℝ) :
    ‖∑ j ∈ Finset.range H, shortCoeff H α j • (⇑(koopman hS))^[j + 1] V‖ ^ 2 =
      ∫ ω, ‖shortAvg H α F ω‖ ^ 2 ∂ξ := by
  rw [L2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  have hsum := Lp.coeFn_fun_finsetSum (Finset.range H)
    (fun j => shortCoeff H α j • (⇑(koopman hS))^[j + 1] V)
  have hk : ∀ k : ℕ, (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ]
      fun ω => F (modelShift^[k] ω) := fun k =>
    (koopman_iterate_ae_Lp hS V k).trans (hV.comp_tendsto
      (hS.iterate k).quasiMeasurePreserving.tendsto_ae)
  have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ,
      (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) ω = F (modelShift^[k] ω) :=
    ae_all_iff.mpr hk
  have hsm : ∀ j : ℕ, ∀ᵐ ω ∂ξ, ((shortCoeff H α j • (⇑(koopman hS))^[j + 1] V : Lp ℂ 2 ξ) :
      ModelPt → ℂ) ω =
        shortCoeff H α j * (((⇑(koopman hS))^[j + 1] V : Lp ℂ 2 ξ) : ModelPt → ℂ) ω :=
    fun j => (Lp.coeFn_smul _ _).mono fun ω h => by rw [h]; rfl
  have hsm' := ae_all_iff.mpr hsm
  filter_upwards [hsum, hall, hsm'] with ω e1 e2 e3
  rw [e1]
  congr 1
  simp_rw [e3, e2]
  simp only [shortAvg, shortCoeff]

theorem divF_modelShift_iterate_mul {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (ω : ModelPt) :
    divF p (modelShift^[p * k] ω) = divF p ω := by
  induction k generalizing ω with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, ih]
    unfold divF
    rw [resFun_modelShift_iterate hp]

/-- The count twist is `S^m`-invariant for `m = ∏_{p ∈ P} p`. -/
theorem countTwist_modelShift_iterate (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (θ : ℝ)
    (ω : ModelPt) : countTwist P θ (modelShift^[∏ p ∈ P, p] ω) = countTwist P θ ω := by
  have h : ∑ p ∈ P, divF p (modelShift^[∏ p ∈ P, p] ω) = ∑ p ∈ P, divF p ω := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p => p) hp
    rw [hk]
    exact divF_modelShift_iterate_mul (hP p hp).one_lt.le k ω
  rw [countTwist, countTwist, h]

/-- "Projection onto the rational complement can only reduce its norm": the short averages of
`b·A°` are bounded by those of `b·A` in `L²`. -/
theorem integral_shortAvg_projCoord_le {ξ : Measure ModelPt}
    (hS : MeasurePreserving modelShift ξ ξ) (hA : MemLp modelA 2 ξ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (θ α : ℝ) (H : ℕ) :
    ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ ≤
      ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω‖ ^ 2 ∂ξ := by
  set U := koopman hS with hU
  set R := rationalProjection U with hR
  set F₀ := hA.toLp modelA with hF₀
  have hbm : AEStronglyMeasurable (countTwist P θ) ξ :=
    (continuous_countTwist_right P θ).aestronglyMeasurable
  have hbC : ∀ ω, ‖countTwist P θ ω‖ ≤ 1 := fun ω => (norm_countTwist P θ ω).le
  set Mb := mulOp hbm hbC with hMb
  set T : Lp ℂ 2 ξ → Lp ℂ 2 ξ := fun v =>
    ∑ j ∈ Finset.range H, shortCoeff H α j • (⇑U)^[j + 1] v with hT
  have h1 : ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ =
      ‖T (Mb (F₀ - R F₀))‖ ^ 2 :=
    (norm_sq_shortSum_eq hS (mulOp_ae hbm hbC _) H α).symm
  have h2 : ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω‖ ^ 2 ∂ξ =
      ‖T (Mb F₀)‖ ^ 2 := by
    refine (norm_sq_shortSum_eq hS ?_ H α).symm
    filter_upwards [mulOp_ae hbm hbC F₀, hA.coeFn_toLp] with ω e1 e2
    rw [e1, e2]
  have hm1 : 1 ≤ ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hMR : Mb (R F₀) = R (Mb F₀) :=
    rationalProjection_mulOp hS hm1 hbm hbC (countTwist_modelShift_iterate P hP θ) F₀
  have hUR : ∀ v, R (U v) = U (R v) := fun v =>
    (rationalProjection_intertwine U U U.toContinuousLinearMap le_rfl (fun _ => rfl) v).symm
  have hURk : ∀ k v, R ((⇑U)^[k] v) = (⇑U)^[k] (R v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hUR, ih]
  have hit_sub : ∀ k (v w : Lp ℂ 2 ξ), (⇑U)^[k] (v - w) = (⇑U)^[k] v - (⇑U)^[k] w := by
    intro k
    induction k with
    | zero => intro v w; rfl
    | succ k ih =>
      intro v w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hTR : ∀ v, T (R v) = R (T v) := by
    intro v
    simp only [hT, map_sum, map_smul, hURk]
  have hTsub : ∀ v w, T (v - w) = T v - T w := by
    intro v w
    simp only [hT, hit_sub, smul_sub, Finset.sum_sub_distrib]
  have hproj : ∀ z, ‖z - R z‖ ≤ ‖z‖ := by
    intro z
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection z (rationalEigenspan U)
    rw [Submodule.starProjection_orthogonal_val] at h
    have h' : ‖z - R z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [h, hR, rationalProjection]
      nlinarith [sq_nonneg ‖(rationalEigenspan U).starProjection z‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
  rw [h1, h2, map_sub, hMR, hTsub, hTR]
  exact pow_le_pow_left₀ (norm_nonneg _) (hproj _) 2

/-! ### Minor and major arcs -/

/-- `α` lies on a minor arc of level `H`: `|α − a/q| > W/H` for all `1 ≤ q ≤ W` and `a ∈ ℤ`,
`W = (log H)^{1/10}` (the complement of the arcs `|α − a/q| ≤ W/H`, `q ≤ W`, of the paper). -/
def minorArc (H : ℕ) (α : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log H ^ (1 / 10 : ℝ) → ∀ a : ℤ,
    Real.log H ^ (1 / 10 : ℝ) / H < |α - a / q|

/-- Paper, proof of Lemma d:short-projected, display (d:minor-short). Statement, proved
(`minorShort_holds` in `PrimeWindowCount.lean`): "For every one-bounded multiplicative `f`, even varying
with `Y`, `limsup_{Y→∞} Y⁻¹ ∑_{x≤Y} |H⁻¹ ∑_{h=1}^{H} f(x+h) e(α(x+h))| ≪ W^{−1/6}` if
`‖α − a/q‖ > W/H` for all `q ≤ W`", `W = (log H)^{1/10}`, so `W^{−1/6} = (log H)^{−1/60}`.
"Multiplicative" is multiplicativity on coprime arguments; "even varying with `Y`" is the
uniformity of the threshold `Y₀` in `f`. A statement about multiplicative functions alone. The
paper uses RV Lemma 14 (Brun–Titchmarsh in short intervals), Mertens' estimate and the Chinese
remainder theorem; the Lean proof uses the upper bound for primes in progressions of
`LambertDigits` and Chebyshev's bounds. -/
def MinorShort : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → ∀ α : ℝ, minorArc H α → ∀ ε : ℝ, 0 < ε →
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ f : ℕ → ℂ, CoprimeMultiplicative f → (∀ n, ‖f n‖ ≤ 1) →
      (Y : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y,
        ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
          f (x + h) * Complex.exp (↑(2 * π * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖ ≤
        C * Real.log H ^ (-(1 / 60 : ℝ)) + ε

/-- Lemma d:short-projected, first assertion, for the frequencies `α` with `arc H α`
(the statement `ShortProjected` with this extra hypothesis). -/
def ShortProjectedOn (arc : ℕ → ℝ → Prop) : Prop :=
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
          (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (θ α : ℝ) (H : ℕ), 2 ≤ H → arc H α →
          ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ ≤
            C * Real.log H ^ (-(1 / 100 : ℝ))

/-- Lemma d:short-projected (first assertion) on the minor arcs. Proved from `MinorShort` by
`shortProjectedMinor_of`. -/
def ShortProjectedMinor : Prop := ShortProjectedOn minorArc

/-- Statement, proved (`shortProjectedMajor_of_sqrt` in `MajorSqrt.lean`). Paper, Lemma
d:short-projected, first assertion, on the major arcs `|α − a/q| ≤ W/H`, `q ≤ W`: the frequency-zero
case (MR Theorem 1.7 with Definition 1.6, Halász (1.2)) and its transport to the major arcs (OAI
Lemmas 18.2–18.3 with (18.3)–(18.5), block decomposition at `H' = ⌊H/W²⌋`). -/
def ShortProjectedMajor : Prop := ShortProjectedOn fun H α => ¬ minorArc H α

/-- Lemma d:short-projected (first assertion): major and minor arcs together. -/
theorem shortProjected_of (hMaj : ShortProjectedMajor) (hMin : ShortProjectedMinor) :
    ShortProjected := by
  intro N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  obtain ⟨C1, hC1, h1⟩ := hMaj N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  obtain ⟨C2, hC2, h2⟩ := hMin N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro ψ hψ c' hc' ξ hξ hS hA P hP θ α H hH
  have hlog : 0 ≤ Real.log H ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))) _
  by_cases hm : minorArc H α
  · exact (h2 ψ hψ c' hc' ξ hξ hS hA P hP θ α H hH hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog)
  · exact (h1 ψ hψ c' hc' ξ hξ hS hA P hP θ α H hH hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)

/-! ### Evaluation at the sample points -/

/-- The continuous coordinate `A`, equal to `modelA` where the arrays lie in the unit disc. -/
def aCoord (ω : ModelPt) : ℂ := clampC 1 (ω.2.2.1 (0, 0))

theorem continuous_aCoord : Continuous aCoord :=
  (continuous_clampC 1).comp ((continuous_apply _).comp (continuous_fst.comp
    (continuous_snd.comp continuous_snd)))

theorem norm_aCoord_le (ω : ModelPt) : ‖aCoord ω‖ ≤ 2 :=
  (norm_clampC_le zero_le_one _).trans (by norm_num)

theorem modelA_eq_aCoord {ω : ModelPt} (hω : ω ∈ aGood) : modelA ω = aCoord ω := by
  unfold modelA aCoord
  rw [ballPart_of (hω (0, 0)), clampC_of_norm_le (hω (0, 0))]

theorem continuous_shortAvg (H : ℕ) (α : ℝ) {F : ModelPt → ℂ} (hF : Continuous F) :
    Continuous (shortAvg H α F) := by
  unfold shortAvg
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hF.comp (continuous_modelShift.iterate (j + 1)))

/-- `f(m) = e(θ·#{p ∈ P : p ∣ m}) a(m)`: the function `a_j b` of the paper. -/
def twistArr (P : Finset ℕ) (θ : ℝ) (u : ℕ → ℂ) (t : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (↑(2 * π * θ * ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0)) * Complex.I) * aArr u t m

theorem norm_twistArr_le {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (P : Finset ℕ) (θ t : ℝ) (m : ℕ) :
    ‖twistArr P θ u t m‖ ≤ 1 := by
  rw [twistArr, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_aArr_le hu t m

theorem coprimeMultiplicative_twistArr (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (θ : ℝ)
    {u : ℕ → ℂ} (hmult : CoprimeMultiplicative u) (t : ℝ) :
    CoprimeMultiplicative (twistArr P θ u t) := by
  intro m n hm hn hmn
  have hcount : ∑ p ∈ P, (if p ∣ m * n then (1 : ℝ) else 0) =
      ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) + ∑ p ∈ P, (if p ∣ n then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := hP p hp
    by_cases h1 : p ∣ m <;> by_cases h2 : p ∣ n
    · exact absurd (Nat.dvd_gcd h1 h2) (by rw [Nat.Coprime.gcd_eq_one hmn]; exact hpp.not_dvd_one)
    · simp [h1, h2, Dvd.dvd.mul_right h1 n]
    · simp [h1, h2, Dvd.dvd.mul_left h2 m]
    · have : ¬ p ∣ m * n := fun h => (hpp.dvd_mul.mp h).elim h1 h2
      simp [h1, h2, this]
  have e : ∀ A B : ℝ, Complex.exp (↑(2 * π * θ * (A + B)) * Complex.I) =
      Complex.exp (↑(2 * π * θ * A) * Complex.I) * Complex.exp (↑(2 * π * θ * B) * Complex.I) := by
    intro A B
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [twistArr, twistArr, twistArr, hcount, aArr_mul_of_coprime hmult t hm hn hmn, e]
  ring

/-- `L_{H,α}(bA)` at the sample point `n ≥ 1` is the short sum of `a_j b`. -/
theorem shortAvg_twist_modelPoint {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (θ α : ℝ) (H : ℕ)
    (N : ℕ → ℕ) {u : ℕ → ℕ → ℂ} (hu : ∀ j n, ‖u j n‖ ≤ 1) (t : ℕ → ℝ) (j : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) (modelPoint N u t j n) =
      ∑ i ∈ Finset.range H, shortCoeff H α i * twistArr P θ (u j) (t j) (n + (i + 1)) := by
  simp only [shortAvg]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : ∑ p ∈ P, divF p (modelShift^[i + 1] (modelPoint N u t j n)) =
      ∑ p ∈ P, (if p ∣ n + (i + 1) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun p hp => divF_modelShift_iterate (hP p hp).one_lt.le N u t j n (i + 1)
  have ha : aCoord (modelShift^[i + 1] (modelPoint N u t j n)) =
      aArr (u j) (t j) (n + (i + 1)) := by
    rw [modelShift_iterate_modelPoint]
    show clampC 1 ((modelPoint N u t j (n + (i + 1))).2.2.1 (0, 0)) = _
    rw [modelPoint_a00 N u t j (by omega : 1 ≤ n + (i + 1)),
      clampC_of_norm_le (norm_aArr_le (hu j) _ _)]
  rw [countTwist, hsum, ha, twistArr, shortCoeff]

theorem sum_Icc_one_eq_sum_range (H : ℕ) (g : ℕ → ℂ) :
    ∑ h ∈ Finset.Icc 1 H, g h = ∑ j ∈ Finset.range H, g (j + 1) := by
  refine Finset.sum_nbij' (fun h => h - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Set.mem_Icc,
      Finset.coe_range, Set.mem_Iio] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Set.mem_Icc,
      Finset.coe_range, Set.mem_Iio] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Icc, Finset.mem_coe, Finset.coe_Icc, Set.mem_Icc] at ha
    omega
  · intro a _
    simp
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    congr 1
    omega

/-- The display (d:minor-short) and the short sum differ by the unimodular factor `e(αx)`. -/
theorem norm_minorSum_eq (H x : ℕ) (α : ℝ) (f : ℕ → ℂ) :
    ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
        f (x + h) * Complex.exp (↑(2 * π * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖ =
      ‖∑ i ∈ Finset.range H, shortCoeff H α i * f (x + (i + 1))‖ := by
  have e : (H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
        f (x + h) * Complex.exp (↑(2 * π * (α * ((x + h : ℕ) : ℝ))) * Complex.I) =
      Complex.exp (↑(2 * π * (α * (x : ℝ))) * Complex.I) *
        ∑ i ∈ Finset.range H, shortCoeff H α i * f (x + (i + 1)) := by
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : Complex.exp (↑(2 * π * (α * ((x + (i + 1) : ℕ) : ℝ))) * Complex.I) =
        Complex.exp (↑(2 * π * (α * (x : ℝ))) * Complex.I) *
          Complex.exp (↑(2 * π * ((i + 1 : ℕ) : ℝ) * α) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h2, shortCoeff]
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem log_rpow_sixty_le {H : ℕ} (hH : 2 ≤ H) :
    Real.log H ^ (-(1 / 60 : ℝ)) ≤ 2 * Real.log H ^ (-(1 / 100 : ℝ)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log H := by
    have h1 : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) (by exact_mod_cast hH)
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    linarith
  have hpos : 0 < Real.log H := by linarith
  by_cases h1 : 1 ≤ Real.log H
  · have := Real.rpow_le_rpow_of_exponent_le h1 (show -(1 / 60 : ℝ) ≤ -(1 / 100) by norm_num)
    have h0 : 0 ≤ Real.log H ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hpos.le _
    linarith
  · push Not at h1
    have hA : Real.log H ^ (-(1 / 60 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 60 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hlog2 (by norm_num)
    have hB : (1 / 2 : ℝ) ^ (-(1 / 60 : ℝ)) ≤ 2 := by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
      calc (2 : ℝ) ^ (1 / 60 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hC : 1 ≤ Real.log H ^ (-(1 / 100 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos h1.le (by norm_num)
    linarith

/-! ### Transfer from the model to (d:minor-short) -/

/-- Paper, proof of Lemma d:short-projected, minor arcs: "Apply it to `a_j b`, `Y = cN_j`. The
squared mean is at most the absolute mean, and projection onto the rational complement can only
reduce its norm. Since `W^{−1/6} = (log H)^{−1/60}`, it implies (d:short-projected-eq) on the
remaining arcs." -/
theorem shortProjectedMinor_of (hM : MinorShort) : ShortProjectedMinor := by
  obtain ⟨C₀, hC₀, hM⟩ := hM
  intro N u t τ hN hN1 hu hmult hu1 ht hUT a ha hsum
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro ψ hψ c' hc' ξ hξ hS hA P hP θ α H hH hmin
  haveI := hξ.1
  have hH1 : 1 ≤ H := by omega
  refine (integral_shortAvg_projCoord_le hS hA P hP θ α H).trans ?_
  -- the squared mean is at most the absolute mean
  have hmeasA : Measurable modelA :=
    measurable_ballPart.comp ((continuous_apply _).comp (continuous_fst.comp
      (continuous_snd.comp continuous_snd))).measurable
  have hmeasF : Measurable fun ω => countTwist P θ ω * modelA ω :=
    (continuous_countTwist_right P θ).measurable.mul hmeasA
  have hsAm := measurable_shortAvg H α hmeasF
  have hFle : ∀ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω‖ ≤ 1 := fun ω =>
    norm_shortAvg_le hH1 α fun i => by
      rw [norm_mul, norm_countTwist, one_mul]
      exact norm_ballPart_le _
  have hint1 : Integrable
      (fun ω => ‖shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω‖ ^ 2) ξ :=
    Integrable.of_bound (hsAm.norm.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have := hFle ω
        have h0 := norm_nonneg (shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω)
        nlinarith)
  have hint2 : Integrable
      (fun ω => ‖shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω‖) ξ :=
    Integrable.of_bound hsAm.norm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_norm]; exact hFle ω)
  refine (integral_mono hint1 hint2 fun ω => ?_).trans ?_
  · have := hFle ω
    have h0 := norm_nonneg (shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω)
    show _ ≤ _
    nlinarith
  -- the continuous version of `A`
  set M : ℕ → ℕ := fun j => ⌊c' * N (ψ j)⌋₊ with hMdef
  have hMt : Tendsto M atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hc'
      (tendsto_natCast_atTop_atTop.comp (hN.comp hψ.tendsto_atTop)))
  have hMev : ∀ᶠ j in atTop, 1 ≤ M j := hMt.eventually (eventually_ge_atTop 1)
  have hgood : ∀ᵐ ω ∂ξ, ω ∈ aGood :=
    hξ.ae_mem_of_eventually hMev isClosed_aGood
      (fun j n _ => modelPoint_mem_aGood _ (fun j n => hu (ψ j) n) j n)
  have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ, modelShift^[k] ω ∈ aGood :=
    ae_all_iff.mpr fun k => (hS.iterate k).quasiMeasurePreserving.tendsto_ae.eventually hgood
  have heq : (fun ω => ‖shortAvg H α (fun ω => countTwist P θ ω * modelA ω) ω‖) =ᵐ[ξ]
      fun ω => ‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ := by
    filter_upwards [hall] with ω hω
    have hω' : ∀ k, modelA (modelShift^[k] ω) = aCoord (modelShift^[k] ω) := fun k =>
      modelA_eq_aCoord (hω k)
    simp only [shortAvg, hω']
  rw [integral_congr_ae heq]
  -- the limit of the empirical means
  have hcont : Continuous fun ω =>
      ((‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_shortAvg H α
      ((continuous_countTwist_right P θ).mul continuous_aCoord)).norm
  have hbd : ∀ ω, ‖((‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ : ℝ) : ℂ)‖ ≤ 2 := by
    intro ω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_norm]
    refine norm_shortAvg_le hH1 α fun i => ?_
    rw [norm_mul, norm_countTwist, one_mul]
    exact norm_aCoord_le _
  set g : BoundedContinuousFunction ModelPt ℂ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 2 hbd with hg
  have hlim := hξ.2 g
  have hgint : ∫ x, g x ∂ξ =
      ((∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ ∂ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    rfl
  set r : ℕ → ℝ := fun j => (M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
    ‖∑ i ∈ Finset.range H, shortCoeff H α i *
      twistArr P θ (u (ψ j)) (t (ψ j)) (n + (i + 1))‖ with hr
  have hseq : ∀ j, ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
      g (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j)) j n) =
        ((r j : ℝ) : ℂ) := by
    intro j
    rw [Nat.card_Icc, Nat.add_sub_cancel, hr]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    show ((‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) _‖ : ℝ) : ℂ) = _
    rw [shortAvg_twist_modelPoint hP θ α H _ (fun j n => hu (ψ j) n) _ j hn1]
  simp_rw [hseq, hgint] at hlim
  have hlimr : Tendsto r atTop
      (𝓝 (∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ ∂ξ)) := by
    have := (Complex.continuous_re.tendsto _).comp hlim
    simpa [Function.comp_def] using this
  have hL : ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ ∂ξ ≤
      C₀ * Real.log H ^ (-(1 / 60 : ℝ)) := by
    refine le_of_forall_sub_le fun ε hε => ?_
    obtain ⟨Y₀, hY₀⟩ := hM H hH α hmin ε hε
    have hle : ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ ∂ξ ≤
        C₀ * Real.log H ^ (-(1 / 60 : ℝ)) + ε := by
      refine le_of_tendsto hlimr ?_
      filter_upwards [hMt.eventually (eventually_ge_atTop Y₀)] with j hj
      have := hY₀ (M j) hj (twistArr P θ (u (ψ j)) (t (ψ j)))
        (coprimeMultiplicative_twistArr P hP θ (hmult (ψ j)) (t (ψ j)))
        (norm_twistArr_le (hu (ψ j)) P θ (t (ψ j)))
      simp_rw [norm_minorSum_eq] at this
      exact this
    linarith
  calc ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * aCoord ω) ω‖ ∂ξ
      ≤ C₀ * Real.log H ^ (-(1 / 60 : ℝ)) := hL
    _ ≤ C₀ * (2 * Real.log H ^ (-(1 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left (log_rpow_sixty_le hH) hC₀.le
    _ = 2 * C₀ * Real.log H ^ (-(1 / 100 : ℝ)) := by ring

end

end GelfondSarnak.Morphic
