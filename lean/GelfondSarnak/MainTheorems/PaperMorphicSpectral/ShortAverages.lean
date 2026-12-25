import GelfondSarnak.Morphic.Master

/-!
# Short averages on the common model

Closing statements for the averages `L_{H,α} = H⁻¹ ∑_{h ≤ H} e(hα) S^h` on the common model of
Appendix `app:morphic`.

* `CommonModel`, `IsModelMeasure`: the standing assumptions of the model and its measures `η_c`;
* `shortProjected` (`d:short-projected`), `shortArcs` (`d:short-arcs`);
* `projectedFlatnessAtHeight` (`d:projected-flatness`);
* `rationalProjection_modelA_mem`: `𝓡A ∈ 𝓗`, the first assertion of `d:height-projection`.

The coordinate `A` of the model is `modelA`, the shift is `modelShift`, `𝓡` is the projection onto
the closed span of the eigenfunctions with root-of-unity eigenvalues, and `A° = A - 𝓡A` is
`projCoordFun`. The multipliers `b` are products of a periodic function of modulus at most one
and a twist `e(θ·#{p ∈ P : p ∣ n})` in the count of divisors from a finite set `P` of primes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.MorphicSpectral

open Filter Topology MeasureTheory GelfondSarnak.Morphic GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

/-! ### The model -/

/-- The standing assumptions of the common model of `d:projected-flatness`: one-bounded
multiplicative arrays `u_j` with `u_j(1) = 1`, twists `t_j` with `t_j / N_j → τ`, unique
twists, and pointwise limits `a(n)` of the untwisted arrays with summable defects. -/
structure CommonModel (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ) (a : ℕ → ℂ) :
    Prop where
  tendsto_N : Tendsto N atTop atTop
  one_le_N : ∀ j, 1 ≤ N j
  norm_le_one : ∀ j n, ‖u j n‖ ≤ 1
  multiplicative : ∀ j, CoprimeMultiplicative (u j)
  map_one : ∀ j, u j 1 = 1
  tendsto_twist : Tendsto (fun j => t j / N j) atTop (𝓝 τ)
  uniqueTwist : UniqueTwist N (fun j => aArr (u j) (t j))
  tendsto_a : ∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))
  summable_defect : Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ))

/-- The model measure `η_{c'}` at height `c'` along the subsequence `ψ`. -/
def IsModelMeasure (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (ψ : ℕ → ℕ) (c' : ℝ)
    (ξ : Measure ModelPt) : Prop :=
  StrictMono ψ ∧ 0 < c' ∧ IsPointLimit (fun j => ⌊c' * N (ψ j)⌋₊)
    (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ

/-- Almost every residue phase of order `Q` is a `Q`-th root of unity. -/
theorem IsModelMeasure.ae_mem_resSupport {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {ψ : ℕ → ℕ}
    {c' : ℝ} {ξ : Measure ModelPt} (hξ : IsModelMeasure N u t ψ c' ξ)
    (hN : Tendsto N atTop atTop) {Q : ℕ} (hQ : 1 ≤ Q) : ∀ᵐ ω ∂ξ, ω ∈ resSupport Q := by
  have hM' : Tendsto (fun j => ⌊c' * N (ψ j)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (((tendsto_natCast_atTop_atTop.comp
      (hN.comp hξ.1.tendsto_atTop))).const_mul_atTop hξ.2.1)
  exact hξ.2.2.ae_mem_of_eventually (hM'.eventually_ge_atTop 1) (isClosed_resSupport Q)
    fun j n _ => modelPoint_mem_resSupport hQ _ _ _ j n

/-! ### Short averages and arcs -/

/-- `d:short-projected`, first assertion, for the count twists: one constant for all prime sets,
all `θ`, all frequencies and all heights. -/
theorem shortProjected_countTwist : ShortProjected :=
  shortProjected_of (shortProjectedMajor_of_sqrt (rationalShortSqrt_of
    (zeroFreqShortSqrt_of (zeroFreqHeightSqrt_holds_near mrPretentiousNear_holds))
    residueIndicatorComponents_holds)) (shortProjectedMinor_of minorShort_holds)

/-- If `|F| ≤ ∑ w_i |f_i|` and `∫ |f_i|² ≤ q_i² E`, then `∫ |F|² ≤ (∑ w_i q_i)² E`. -/
theorem integral_sq_le_of_le_sum {ι : Type*} {ξ : Measure ModelPt} (s : Finset ι)
    (w q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 < q i) (F : ModelPt → ℂ)
    (f : ι → ModelPt → ℂ) (hF : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ ∑ i ∈ s, w i * ‖f i ω‖)
    (hfi : ∀ i ∈ s, Integrable (fun ω => ‖f i ω‖ ^ 2) ξ) (E : ℝ)
    (hf : ∀ i ∈ s, ∫ ω, ‖f i ω‖ ^ 2 ∂ξ ≤ q i ^ 2 * E) :
    ∫ ω, ‖F ω‖ ^ 2 ∂ξ ≤ (∑ i ∈ s, w i * q i) ^ 2 * E := by
  set W := ∑ i ∈ s, w i * q i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hq i).le
  have hpt : ∀ᵐ ω ∂ξ, ‖F ω‖ ^ 2 ≤ W * ∑ i ∈ s, w i / q i * ‖f i ω‖ ^ 2 := by
    filter_upwards [hF] with ω h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i _ => mul_nonneg (hw i) (hq i).le)
      (fun i _ => mul_nonneg (div_nonneg (hw i) (hq i).le) (by positivity)) fun i _ => le_of_eq ?_
    have := (hq i).ne'
    field_simp
  have hi : ∀ i ∈ s, Integrable (fun ω => w i / q i * ‖f i ω‖ ^ 2) ξ := fun i hi =>
    (hfi i hi).const_mul _
  calc ∫ ω, ‖F ω‖ ^ 2 ∂ξ ≤ ∫ ω, W * ∑ i ∈ s, w i / q i * ‖f i ω‖ ^ 2 ∂ξ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
          ((integrable_finsetSum _ hi).const_mul _) hpt
    _ = W * ∑ i ∈ s, w i / q i * ∫ ω, ‖f i ω‖ ^ 2 ∂ξ := by
        rw [integral_const_mul, integral_finsetSum _ hi]
        simp_rw [integral_const_mul]
    _ ≤ W * ∑ i ∈ s, w i / q i * (q i ^ 2 * E) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hW0
        exact mul_le_mul_of_nonneg_left (hf i hi) (div_nonneg (hw i) (hq i).le)
    _ = W ^ 2 * E := by
        have : ∑ i ∈ s, w i / q i * (q i ^ 2 * E) = W * E := by
          rw [hW, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := (hq i).ne'
          field_simp
        rw [this]
        ring

/-- A periodic function of modulus at most one times a count twist, read on the residue
coordinates of the model: `b(n) = G(n mod Q) e(θ·#{p ∈ P : p ∣ n})`. -/
def periodicTwist (Q : ℕ) (G : Fin Q → ℂ) (P : Finset ℕ) (θ : ℝ) (ω : ModelPt) : ℂ :=
  resFun Q G ω * countTwist P θ ω

theorem continuous_periodicTwist (Q : ℕ) (G : Fin Q → ℂ) (P : Finset ℕ) (θ : ℝ) :
    Continuous (periodicTwist Q G P θ) :=
  (continuous_resFun Q G).mul (continuous_countTwist_right P θ)

theorem norm_periodicTwist_le (Q : ℕ) (G : Fin Q → ℂ) (P : Finset ℕ) (θ : ℝ) (ω : ModelPt) :
    ‖periodicTwist Q G P θ ω‖ ≤ 2 := by
  rw [periodicTwist, norm_mul, norm_countTwist, mul_one]
  exact norm_resFun_le Q G ω

/-- On the residue support a periodic multiplier shifts the frequencies of a short average:
`L_{H,α}(bF) = ∑_k a_k e(kn/Q) L_{H,α+k/Q}F` with the Fourier coefficients `a_k` of `b`. -/
theorem shortAvg_periodic_eq {Q : ℕ} (hQ : 1 ≤ Q) {G : Fin Q → ℂ} (hG : ∀ r, ‖G r‖ ≤ 1)
    {ω : ModelPt} (hω : ω ∈ resSupport Q) (F : ModelPt → ℂ) (H : ℕ) (α : ℝ) :
    shortAvg H α (fun ω => resFun Q G ω * F ω) ω =
      ∑ k ∈ Finset.range Q, interpCoeff Q G k * ω.2.1 (Q - 1) ^ k *
        shortAvg H (α + k / Q) F ω := by
  obtain ⟨r, hr⟩ := hω
  have hr' : ω.2.1 (Q - 1) = rootQ Q ^ (r : ℕ) := hr.symm
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hres : ∀ j : ℕ, resFun Q G (modelShift^[j + 1] ω) =
      ∑ k ∈ Finset.range Q, interpCoeff Q G k * (ω.2.1 (Q - 1) ^ k * rootQ Q ^ ((j + 1) * k)) := by
    intro j
    have h1 : (modelShift^[j + 1] ω).2.1 (Q - 1) = rootQ Q ^ ((r : ℕ) + (j + 1)) := by
      rw [modelShift_iterate_res, Nat.sub_add_cancel hQ, hr', ← pow_add]
    rw [resFun_rootQ_pow hQ hG h1, ← interpPoly_rootQ_pow hQ G, interpPoly]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr', ← pow_mul, ← pow_mul, ← pow_add, ← add_mul]
  have hexp : ∀ j k : ℕ, Complex.exp (↑(2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (α + k / Q)) *
      Complex.I) = Complex.exp (↑(2 * Real.pi * ((j + 1 : ℕ) : ℝ) * α) * Complex.I) *
        rootQ Q ^ ((j + 1) * k) := by
    intro j k
    rw [rootQ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  unfold shortAvg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hres, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hexp]
  ring

/-- Square integrability of short averages of bounded functions. -/
theorem integrable_shortAvg_sq {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) {F : ModelPt → ℂ} (hF : Measurable F) {b : ℝ}
    (hb : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ b) {H : ℕ} (hH : 1 ≤ H) (α : ℝ) :
    Integrable (fun ω => ‖shortAvg H α F ω‖ ^ 2) ξ := by
  have hgood : ∀ᵐ ω ∂ξ, ∀ k : ℕ, ‖F (modelShift^[k] ω)‖ ≤ b :=
    ae_all_iff.mpr fun k => (hS.iterate k).quasiMeasurePreserving.ae hb
  refine Integrable.mono' (integrable_const (b ^ 2))
    ((measurable_shortAvg H α hF).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hgood] with ω hω
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_shortAvg_le hH α fun j => hω (j + 1)) 2

/-- `d:short-projected`. For the multipliers `b(n) = G(n mod Q) e(θ·#{p ∈ P : p ∣ n})` one has
`‖L_{H,α}(bA°)‖² ≤ C Q² (log H)^{-1/100}`, with `C` independent of `α`, of the height `c'`, of the
count twist and of `G`; for a pure count twist (`Q = 1`, `G = 1`) the constant is uniform. Moreover,
if the periodic factor is multiplicative and agrees with a character at almost all primes, then
`L_{H,0}(bA)` has distance at most `(C / √(log H))^{1/2}` from a bounded Lipschitz function of the
height alone, with `C` independent of `b`. The rate `(log H)^{-1/4}` of this distance is weaker than
the rate `(log H)^{-1/2}` in the paper, which rests on the full short-interval theorem of
Matomäki and Radziwiłł; the first assertion needs only a power of the logarithm. -/
theorem shortProjected {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {τ : ℝ} {a : ℕ → ℂ}
    (hM : CommonModel N u t τ a) :
    (∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℕ → ℕ) (c' : ℝ) (ξ : Measure ModelPt),
      IsModelMeasure N u t ψ c' ξ → ∀ (hS : MeasurePreserving modelShift ξ ξ)
        (hA : MemLp modelA 2 ξ) (Q : ℕ) (G : Fin Q → ℂ) (P : Finset ℕ), 1 ≤ Q →
        (∀ r, ‖G r‖ ≤ 1) → (∀ p ∈ P, p.Prime) → ∀ (θ α : ℝ) (H : ℕ), 2 ≤ H →
          ∫ ω, ‖shortAvg H α (fun ω => periodicTwist Q G P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2
            ∂ξ ≤ (Q : ℝ) ^ 2 * (C * Real.log H ^ (-(1 / 100 : ℝ)))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℕ → ℕ) (c' : ℝ) (ξ : Measure ModelPt),
      IsModelMeasure N u t ψ c' ξ → MeasurePreserving modelShift ξ ξ →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (θ : ℝ) (Q : ℕ) (g : ℕ → ℂ), 1 ≤ Q →
          IsCharLike g → (∀ n, 1 ≤ n → g (n + Q) = g n) → ∀ H : ℕ, 2 ≤ H →
          ∃ φ : ℝ → ℂ, (∃ K : NNReal, LipschitzWith K φ) ∧ (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) ∧
            MemLp (fun ω : ModelPt => φ ω.1) 2 ξ ∧
            ∫ ω, ‖shortAvg H 0 (fun ω => periodicTwist Q (fun s => g ((s : ℕ) + Q)) P θ ω *
              modelA ω) ω - φ ω.1‖ ^ 2 ∂ξ ≤ C / √(Real.log H) := by
  constructor
  · obtain ⟨C, hC, h⟩ := shortProjected_countTwist N u t τ hM.1 hM.2 hM.3 hM.4 hM.5 hM.6 hM.7 a
      hM.8 hM.9
    refine ⟨C, hC, fun ψ c' ξ hξ hS hA Q G P hQ hG hP θ α H hH => ?_⟩
    have := hξ.2.2.1
    have hsupp := hξ.ae_mem_resSupport hM.tendsto_N hQ
    set A := projCoordFun ξ hS hA with hAdef
    have hAm : Measurable A := (Lp.stronglyMeasurable _).measurable
    have hAb : ∀ᵐ ω ∂ξ, ‖countTwist P θ ω * A ω‖ ≤ 2 := by
      filter_upwards [ae_norm_projCoord_le hS hA] with ω hω
      rw [norm_mul, norm_countTwist, one_mul]
      exact hω
    have key := integral_sq_le_of_le_sum (ξ := ξ) (Finset.range Q) (fun _ => 1) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => one_pos)
      (shortAvg H α (fun ω => periodicTwist Q G P θ ω * A ω))
      (fun k => shortAvg H (α + k / Q) (fun ω => countTwist P θ ω * A ω)) ?_
      (fun k _ => integrable_shortAvg_sq hS
        ((continuous_countTwist_right P θ).measurable.mul hAm) hAb (by omega) _)
      (C * Real.log H ^ (-(1 / 100 : ℝ))) (fun k _ => by
        rw [one_pow, one_mul]
        exact h ψ hξ.1 c' hξ.2.1 ξ hξ.2.2 hS hA P hP θ _ H hH)
    · simpa using key
    filter_upwards [hsupp] with ω hω
    have e : shortAvg H α (fun ω => periodicTwist Q G P θ ω * A ω) ω =
        shortAvg H α (fun ω => resFun Q G ω * (countTwist P θ ω * A ω)) ω := by
      simp only [periodicTwist, mul_assoc]
    rw [e, shortAvg_periodic_eq hQ hG hω]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨r, hr⟩ := hω
    rw [norm_mul, norm_pow, ← hr, norm_pow, norm_rootQ, one_pow, one_pow, mul_one]
    exact norm_interpCoeff_le hQ G hG k
  · obtain ⟨C, hC, h⟩ := zeroFreqHeightSqrt_holds_near mrPretentiousNear_holds N u t τ hM.1 hM.2
      hM.3 hM.4 hM.5 hM.6 hM.7 a hM.8 hM.9
    refine ⟨C, hC, fun ψ c' ξ hξ hS P hP θ Q g hQ hg hper H hH => ?_⟩
    obtain ⟨φ, ⟨h1, h2, -⟩, h3, h4⟩ := h ψ hξ.1 c' hξ.2.1 ξ hξ.2.2 hS P hP θ Q g hQ hg hper H hH
    exact ⟨φ, h1, h2, h3, h4⟩

/-- Conjugation reverses the frequency of a short average. -/
theorem norm_shortAvg_conj (H : ℕ) (α : ℝ) (F : ModelPt → ℂ) (ω : ModelPt) :
    ‖shortAvg H α (fun ω => conj (F ω)) ω‖ = ‖shortAvg H (-α) F ω‖ := by
  rw [← Complex.norm_conj (shortAvg H (-α) F ω)]
  congr 1
  unfold shortAvg
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_inv₀, Complex.conj_natCast, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 3
  push_cast
  ring

/-- `d:short-arcs`. Let `V = ∑ c_i b_i A°` be a finite combination of the functions of
`shortProjected`, or the complex conjugate of such a combination. Every arc of length `1/M`,
`M ≥ 3`, has mass at most `C (∑ |c_i| Q_i)² (log M)^{-1/100}` for the spectral measure of `V`, with
`C` independent of the arc, the height, the multipliers `b_i` and the coefficients `c_i`. -/
theorem shortArcs {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {τ : ℝ} {a : ℕ → ℂ}
    (hM : CommonModel N u t τ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℕ → ℕ) (c' : ℝ) (ξ : Measure ModelPt),
      IsModelMeasure N u t ψ c' ξ → ∀ (hS : MeasurePreserving modelShift ξ ξ)
        (hA : MemLp modelA 2 ξ) (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → ℕ)
        (G : ∀ i, Fin (Q i) → ℂ) (P : Fin m → Finset ℕ) (θ : Fin m → ℝ),
        (∀ i, 1 ≤ Q i) → (∀ i r, ‖G i r‖ ≤ 1) → (∀ i, ∀ p ∈ P i, p.Prime) →
        ∀ V : Lp ℂ 2 ξ,
          ((V : ModelPt → ℂ) =ᵐ[ξ] (fun ω => ∑ i, c i *
              (periodicTwist (Q i) (G i) (P i) (θ i) ω * projCoordFun ξ hS hA ω)) ∨
            (V : ModelPt → ℂ) =ᵐ[ξ] fun ω => conj (∑ i, c i *
              (periodicTwist (Q i) (G i) (P i) (θ i) ω * projCoordFun ξ hS hA ω))) →
        ∀ σ : Measure Circle1, IsSpectralMeasure (koopman hS) V σ →
        ∀ M : ℝ, 3 ≤ M → ∀ x : ℝ, σ (arc x (1 / M)) ≤
          ENNReal.ofReal (C * (∑ i, ‖c i‖ * Q i) ^ 2 * Real.log M ^ (-(1 / 100 : ℝ))) := by
  obtain ⟨C, hC, h⟩ := (shortProjected hM).1
  refine ⟨max (16 * 7 ^ (1 / 100 : ℝ)) (24 * C), lt_max_of_lt_left (by positivity), ?_⟩
  intro ψ c' ξ hξ hS hA m c Q G P θ hQ hG hP V hV σ hσ M hM3 x
  have := hξ.2.2.1
  set A := projCoordFun ξ hS hA with hAdef
  set W : ℝ := ∑ i, ‖c i‖ * Q i with hW
  set F : ModelPt → ℂ := fun ω => ∑ i, c i * (periodicTwist (Q i) (G i) (P i) (θ i) ω * A ω)
    with hF
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by positivity
  have hAm : Measurable A := (Lp.stronglyMeasurable _).measurable
  have hAb : ∀ᵐ ω ∂ξ, ‖A ω‖ ≤ 2 := ae_norm_projCoord_le hS hA
  have hFib : ∀ i, ∀ᵐ ω ∂ξ, ‖periodicTwist (Q i) (G i) (P i) (θ i) ω * A ω‖ ≤ 4 := fun i => by
    filter_upwards [hAb] with ω hω
    rw [norm_mul]
    have := norm_periodicTwist_le (Q i) (G i) (P i) (θ i) ω
    nlinarith [norm_nonneg (A ω), norm_nonneg (periodicTwist (Q i) (G i) (P i) (θ i) ω)]
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hL : 0 ≤ Real.log M ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hlogM.le _
  rcases lt_or_ge M 8 with hM8 | hM8
  · -- `3 ≤ M < 8`: total mass
    have hFb : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ 4 * W := by
      filter_upwards [ae_all_iff.mpr hFib] with ω hω
      refine (norm_sum_le _ _).trans ?_
      rw [hW, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      have h1 : (1 : ℝ) ≤ Q i := by exact_mod_cast hQ i
      calc ‖c i‖ * _ ≤ ‖c i‖ * 4 := mul_le_mul_of_nonneg_left (hω i) (norm_nonneg _)
        _ ≤ 4 * (‖c i‖ * Q i) := by nlinarith [norm_nonneg (c i)]
    have hVb : ∀ᵐ ω ∂ξ, ‖V ω‖ ≤ 4 * W := by
      rcases hV with hV | hV
      · filter_upwards [hV, hFb] with ω e h
        rw [e]
        exact h
      · filter_upwards [hV, hFb] with ω e h
        rw [e, Complex.norm_conj]
        exact h
    have hVn : ‖V‖ ≤ 4 * W := by
      have h := Lp.norm_le_of_ae_bound (f := V) (by positivity : (0 : ℝ) ≤ 4 * W) hVb
      simpa [measureUnivNNReal] using h
    refine (hσ.measure_le _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h7 : Real.log M ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < M)
      linarith
    have hr : (7 : ℝ) ^ (-(1 / 100 : ℝ)) ≤ Real.log M ^ (-(1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlogM h7 (by norm_num)
    have h77 : (7 : ℝ) ^ (1 / 100 : ℝ) * 7 ^ (-(1 / 100 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc ‖V‖ ^ 2 ≤ (4 * W) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVn 2
      _ = 16 * 7 ^ (1 / 100 : ℝ) * W ^ 2 * 7 ^ (-(1 / 100 : ℝ)) := by
          rw [mul_right_comm, mul_assoc 16, h77]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- `M ≥ 8`
    set H := ⌊M / 4⌋₊ with hHdef
    have hH2 : 2 ≤ H := Nat.le_floor (by norm_num; linarith)
    have hbound : ∀ α : ℝ, ∫ ω, ‖shortAvg H α F ω‖ ^ 2 ∂ξ ≤
        W ^ 2 * (C * Real.log H ^ (-(1 / 100 : ℝ))) := by
      intro α
      refine integral_sq_le_of_le_sum (ξ := ξ) Finset.univ (fun i => ‖c i‖) (fun i => (Q i : ℝ))
        (fun i => norm_nonneg _) (fun i => by exact_mod_cast hQ i) (shortAvg H α F)
        (fun i => shortAvg H α (fun ω => periodicTwist (Q i) (G i) (P i) (θ i) ω * A ω))
        (Eventually.of_forall fun ω => ?_)
        (fun i _ => integrable_shortAvg_sq hS
          ((continuous_periodicTwist _ _ _ _).measurable.mul hAm) (hFib i) (by omega) _) _
        (fun i _ => h ψ c' ξ hξ hS hA (Q i) (G i) (P i) (hQ i) (hG i) (hP i) (θ i) α H hH2)
      have e : shortAvg H α F ω = ∑ i, c i *
          shortAvg H α (fun ω => periodicTwist (Q i) (G i) (P i) (θ i) ω * A ω) ω := by
        simp only [shortAvg, hF, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
    have hpoly : ‖∑ k ∈ Finset.range (H + 1), arcCoeff M x k • (⇑(koopman hS))^[k] V‖ ^ 2 ≤
        W ^ 2 * (C * Real.log H ^ (-(1 / 100 : ℝ))) := by
      rcases hV with hV | hV
      · rw [norm_sq_arcSum_eq hS hV M x]
        exact hbound _
      · rw [norm_sq_arcSum_eq hS hV M x]
        simp_rw [norm_shortAvg_conj]
        exact hbound _
    refine (measure_arc_le_of_poly hσ hM8 x).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 4 * ‖∑ k ∈ Finset.range (H + 1), arcCoeff M x k • (⇑(koopman hS))^[k] V‖ ^ 2
        ≤ 4 * (W ^ 2 * (C * (6 * Real.log M ^ (-(1 / 100 : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left (hpoly.trans ?_) (by norm_num)
          gcongr
          exact logFloor_rpow_le hM8
      _ = 24 * C * W ^ 2 * Real.log M ^ (-(1 / 100 : ℝ)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `d:projected-flatness`. On the common model at every height `c > 0`, for one-bounded
multiplicative arrays with unique twists, `E_c(conj(A°) S^h A°) = 0` for every `h ≥ 1`. -/
theorem projectedFlatnessAtHeight : ProjectedFlatnessAtHeight :=
  projectedFlatnessAtHeight_of
    (projectedFlatnessConvergent_of (oaiDivisorGraphEstimate_of_highTrace oaiHighTrace_holds)
      oaiDivisorIntervalMass_holds rawLowerBound_holds
      (centeringNegligible_of (shortArcsCutoff_of herglotzIsometry_holds shortProjected_countTwist)
        qualitativeRoughFourier_holds primeReciprocalInput_holds herglotzIsometry_holds))

/-! ### The height and residue projection -/

/-- The functions `φ(x) r_q^k` of the height `x` and of the residue phase `r_q = e(n/q)`. -/
def heightResidue (φ : ℝ → ℂ) (q k : ℕ) (ω : ModelPt) : ℂ := φ ω.1 * ω.2.1 (q - 1) ^ k

/-- The space `𝓗` of functions of the height and of all residues: the closed span in `L²` of the
functions `φ(x) r_q^k` with `φ` bounded and Lipschitz. -/
def heightResidueSpace (ξ : Measure ModelPt) : Submodule ℂ (Lp ℂ 2 ξ) :=
  (Submodule.span ℂ {v | ∃ (φ : ℝ → ℂ) (q k : ℕ) (hm : MemLp (heightResidue φ q k) 2 ξ),
    1 ≤ q ∧ (∃ K : NNReal, LipschitzWith K φ) ∧ (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) ∧
      v = hm.toLp _}).topologicalClosure

theorem heightResidue_modelShift (φ : ℝ → ℂ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) (ω : ModelPt) :
    heightResidue φ q k (modelShift ω) = rootQ q ^ k * heightResidue φ q k ω := by
  show φ ω.1 * (ω.2.1 (q - 1) * rootQ (q - 1 + 1)) ^ k = _
  rw [Nat.sub_add_cancel hq, heightResidue, mul_pow]
  ring

/-- The functions `φ(x) r_q^k` are eigenfunctions of the shift for `e(k/q)`. -/
theorem koopman_heightResidue {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    {φ : ℝ → ℂ} {q k : ℕ} (hq : 1 ≤ q) (hm : MemLp (heightResidue φ q k) 2 ξ) :
    koopman hS (hm.toLp _) = (rootQ q ^ k) • hm.toLp _ := by
  refine Lp.ext ?_
  have a1 := Lp.coeFn_compMeasurePreserving (hm.toLp (heightResidue φ q k)) hS
  have a2 := (MemLp.coeFn_toLp hm).comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
  have a3 := Lp.coeFn_smul (rootQ q ^ k) (hm.toLp (heightResidue φ q k))
  refine (a1.trans a2).trans (EventuallyEq.trans ?_ a3.symm)
  filter_upwards [MemLp.coeFn_toLp hm] with ω hω
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [hω, heightResidue_modelShift φ hq]

/-- An `S`-invariant function sees the short averages of `v` as it sees `v`. -/
theorem inner_shortLin_of_fixed {ξ : Measure ModelPt} (U : Lp ℂ 2 ξ →ₗᵢ[ℂ] Lp ℂ 2 ξ)
    {e : Lp ℂ 2 ξ} (he : U e = e) {H : ℕ} (hH : 1 ≤ H) (v : Lp ℂ 2 ξ) :
    ⟪e, shortLin U H 0 v⟫_ℂ = ⟪e, v⟫_ℂ := by
  have h1 : U e = (1 : ℂ) • e := by rw [he, one_smul]
  have hterm : ∀ j ∈ Finset.range H, ⟪e, shortCoeff H 0 j • (⇑U)^[j + 1] v⟫_ℂ =
      (H : ℂ)⁻¹ * ⟪e, v⟫_ℂ := by
    intro j _
    rw [inner_smul_right, inner_iterate_eigen U norm_one h1]
    simp [shortCoeff]
  rw [shortLin_apply, inner_sum, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (show H ≠ 0 by omega)), one_mul]

/-- The short average as a function: `L_{H,α} v = L_{H,α} F` almost everywhere for `v = F`. -/
theorem shortLin_ae {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    {F : ModelPt → ℂ} {v : Lp ℂ 2 ξ} (hv : (v : ModelPt → ℂ) =ᵐ[ξ] F) (H : ℕ) (α : ℝ) :
    ((shortLin (koopman hS) H α v : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] shortAvg H α F := by
  rw [shortLin_apply]
  refine ae_coeFn_sum fun j _ => ?_
  have h1 := (koopman_iterate_ae_Lp hS v (j + 1)).trans
    (hv.comp_tendsto (hS.iterate (j + 1)).quasiMeasurePreserving.tendsto_ae)
  filter_upwards [Lp.coeFn_smul (shortCoeff H α j) ((⇑(koopman hS))^[j + 1] v), h1] with ω e1 e2
  rw [e1, Pi.smul_apply, e2]
  rfl

/-- `e(sk/m) e(-ks/m) = 1`. -/
theorem rootQ_pow_mul_freqPhase {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (s : Fin m) :
    (rootQ m ^ (s : ℕ)) ^ k * freqPhase m (-(k : ℤ)) s = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [freqPhase, ephase, rootQ, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    Complex.exp_eq_one_iff]
  refine ⟨0, ?_⟩
  push_cast
  field_simp
  ring

/-- `d:height-projection`, first assertion: `𝓡A ∈ 𝓗`. A rational eigenfunction `e` orthogonal to
`𝓗` is orthogonal to `A`: after multiplication by `e(-kn/m)` it is invariant, so it sees the
periodic multiples `bA` as it sees the averages `L_{H,0}(bA)`, which approach functions of the
height by `d:short-projected`. -/
theorem rationalProjection_modelA_mem {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {τ : ℝ}
    {a : ℕ → ℂ} (hM : CommonModel N u t τ a) {ψ : ℕ → ℕ} {c' : ℝ} {ξ : Measure ModelPt}
    (hξ : IsModelMeasure N u t ψ c' ξ) (hS : MeasurePreserving modelShift ξ ξ)
    (hA : MemLp modelA 2 ξ) :
    rationalProjection (koopman hS) (hA.toLp modelA) ∈ heightResidueSpace ξ := by
  have := hξ.2.2.1
  refine rationalProjection_mem_closure_span (koopman hS) ?_ _ ?_
  · rintro s ⟨φ, q, k, hm, hq, -, -, rfl⟩
    obtain ⟨α, hα, he⟩ := exists_rationalPoint_rootQ_pow q k
    exact ⟨α, hα, by rw [koopman_heightResidue hS hq, he]⟩
  rintro e ⟨α, hα, he⟩ horth
  obtain ⟨m, hm, k, hk⟩ := exists_rootQ_pow_of_rationalPoint hα
  rw [hk] at he
  have hsupp := hξ.ae_mem_resSupport hM.tendsto_N hm
  set U := koopman hS with hU
  set F₀ := hA.toLp modelA with hF₀
  -- `e' = r_m^{-k} e` is invariant
  set w : ModelPt → ℂ := resFun m (freqPhase m (-(k : ℤ))) with hw
  have hwm : AEStronglyMeasurable w ξ := (continuous_resFun m _).aestronglyMeasurable
  have hwb : ∀ ω, ‖w ω‖ ≤ 2 := norm_resFun_le m _
  have hwz : ∀ᵐ ω ∂ξ, ω.2.1 (m - 1) ^ k * w ω = 1 := by
    filter_upwards [hsupp] with ω hω
    obtain ⟨s, hs⟩ := hω
    rw [hw, resFun_eq_of_res hm (norm_freqPhase_le m _) hs.symm, ← hs]
    exact rootQ_pow_mul_freqPhase hm k s
  have hwn : ∀ᵐ ω ∂ξ, conj (w ω) * w ω = 1 := by
    filter_upwards [hsupp] with ω hω
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_resFun_freqPhase hm _ hω]
    simp
  have hwc : ∀ᵐ ω ∂ξ, conj (w ω) = ω.2.1 (m - 1) ^ k := by
    filter_upwards [hwz, hwn] with ω h1 h2
    have h0 : w ω ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    exact mul_right_cancel₀ h0 (h2.trans h1.symm)
  set e' := mulOp hwm hwb e with he'
  have he'ae : (e' : ModelPt → ℂ) =ᵐ[ξ] fun ω => w ω * (e : ModelPt → ℂ) ω := mulOp_ae hwm hwb e
  have hfix : U e' = e' := by
    refine Lp.ext ?_
    have a1 : ((U e' : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] (e' : ModelPt → ℂ) ∘ modelShift :=
      Lp.coeFn_compMeasurePreserving e' hS
    have a2 := he'ae.comp_tendsto hS.quasiMeasurePreserving.tendsto_ae
    have a3 : ((U e : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] (e : ModelPt → ℂ) ∘ modelShift :=
      Lp.coeFn_compMeasurePreserving e hS
    rw [he] at a3
    have a4 := Lp.coeFn_smul (rootQ m ^ k) e
    have hz' := hS.quasiMeasurePreserving.ae hwz
    filter_upwards [a1, a2, a3, a4, he'ae, hwz, hz'] with ω h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h5]
    show w (modelShift ω) * (e : ModelPt → ℂ) (modelShift ω) = _
    have h8 : (e : ModelPt → ℂ) (modelShift ω) = rootQ m ^ k * (e : ModelPt → ℂ) ω := by
      have := h3.symm.trans h4
      simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using this
    have h9 : (modelShift ω).2.1 (m - 1) = ω.2.1 (m - 1) * rootQ m := by
      show ω.2.1 (m - 1) * rootQ (m - 1 + 1) = _
      rw [Nat.sub_add_cancel hm]
    rw [h9, mul_pow] at h7
    rw [h8]
    calc w (modelShift ω) * (rootQ m ^ k * (e : ModelPt → ℂ) ω)
        = (ω.2.1 (m - 1) ^ k * w ω) * (w (modelShift ω) * (rootQ m ^ k * (e : ModelPt → ℂ) ω)) :=
          by rw [h6, one_mul]
      _ = (ω.2.1 (m - 1) ^ k * rootQ m ^ k * w (modelShift ω)) * (w ω * (e : ModelPt → ℂ) ω) := by
          ring
      _ = w ω * (e : ModelPt → ℂ) ω := by rw [h7, one_mul]
  -- `e'` is orthogonal to `φ(x)`
  have hheight : ∀ (φ : ℝ → ℂ) (hφ : MemLp (fun ω : ModelPt => φ ω.1) 2 ξ),
      (∃ K : NNReal, LipschitzWith K φ) → (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) →
      ⟪e', hφ.toLp _⟫_ℂ = 0 := by
    rintro φ hφ ⟨K, hK⟩ ⟨B, hB⟩
    have hgm : MemLp (heightResidue φ m k) 2 ξ := by
      refine MemLp.of_bound ?_ B ?_
      · exact ((hK.continuous.comp continuous_fst).mul (((continuous_apply (m - 1)).comp
          (continuous_fst.comp continuous_snd)).pow k)).aestronglyMeasurable
      · filter_upwards [hsupp] with ω hω
        obtain ⟨s, hs⟩ := hω
        rw [heightResidue, norm_mul, norm_pow, ← hs, norm_pow, norm_rootQ, one_pow, one_pow,
          mul_one]
        exact hB _
    have h0 := horth _ ⟨φ, m, k, hgm, hm, ⟨K, hK⟩, ⟨B, hB⟩, rfl⟩
    rw [← inner_conj_symm, map_eq_zero] at h0
    rw [← h0, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he'ae, hφ.coeFn_toLp, hgm.coeFn_toLp, hwc] with ω h1 h2 h3 h4
    rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, h4, heightResidue]
    ring
  -- `e'` is orthogonal to the permitted periodic multiples of `A`
  obtain ⟨C, hC, hZ⟩ := zeroFreqHeightSqrt_holds_near mrPretentiousNear_holds N u t τ hM.1 hM.2
    hM.3 hM.4 hM.5 hM.6 hM.7 a hM.8 hM.9
  have hperm : ∀ g : ℕ → ℂ, IsCharLike g → (∀ n, 1 ≤ n → g (n + m) = g n) →
      ⟪e', mulOp (continuous_resFun m (fun s : Fin m => g ((s : ℕ) + m))).aestronglyMeasurable
        (norm_resFun_le m _) F₀⟫_ℂ = 0 := by
    intro g hg hper
    set v := mulOp (continuous_resFun m (fun s : Fin m => g ((s : ℕ) + m))).aestronglyMeasurable
        (norm_resFun_le m _) F₀ with hv
    have hvae : (v : ModelPt → ℂ) =ᵐ[ξ] fun ω => resFun m (fun s : Fin m => g ((s : ℕ) + m)) ω *
        countTwist ∅ 0 ω * modelA ω := by
      filter_upwards [mulOp_ae (continuous_resFun m
        (fun s : Fin m => g ((s : ℕ) + m))).aestronglyMeasurable (norm_resFun_le m _) F₀,
        hA.coeFn_toLp] with ω h1 h2
      rw [hv, h1, hF₀, h2]
      simp [countTwist]
    have hbd : ∀ H : ℕ, 2 ≤ H → ‖⟪e', v⟫_ℂ‖ ≤ ‖e'‖ * √(C / √(Real.log H)) := by
      intro H hH
      obtain ⟨φ, ⟨hφK, hφB, -⟩, hφm, hφ⟩ := hZ ψ hξ.1 c' hξ.2.1 ξ hξ.2.2 hS ∅ (by simp) 0 m g hm hg
        hper H hH
      have hdist : ‖shortLin U H 0 v - hφm.toLp _‖ ≤ √(C / √(Real.log H)) := by
        refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hφ)
        rw [L2_norm_sq_eq_integral]
        refine integral_congr_ae ?_
        have hsum := shortLin_ae hS hvae H 0
        filter_upwards [Lp.coeFn_sub (shortLin U H 0 v) (hφm.toLp _), hsum, hφm.coeFn_toLp]
          with ω h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      calc ‖⟪e', v⟫_ℂ‖ = ‖⟪e', shortLin U H 0 v - hφm.toLp _⟫_ℂ‖ := by
            rw [inner_sub_right, hheight φ hφm hφK hφB, sub_zero,
              inner_shortLin_of_fixed U hfix (by omega)]
        _ ≤ ‖e'‖ * ‖shortLin U H 0 v - hφm.toLp _‖ := norm_inner_le_norm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    have hlim : Tendsto (fun H : ℕ => ‖e'‖ * √(C / √(Real.log H))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun H : ℕ => √(Real.log H)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.const_div_atTop C)
      rw [Real.sqrt_zero] at h2
      simpa using h2.const_mul ‖e'‖
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim
      ((eventually_ge_atTop 2).mono fun H hH => hbd H hH))
  -- hence to every residue class and to `r_m^{-k} A`
  by_cases he0 : e' = 0
  · have : e = 0 := by
      refine Lp.ext ?_
      filter_upwards [he'ae, hwz, (Lp.coeFn_zero ℂ 2 ξ : _), (by rw [he0] :
        (e' : ModelPt → ℂ) =ᵐ[ξ] ((0 : Lp ℂ 2 ξ) : ModelPt → ℂ))] with ω h1 h2 h3 h4
      rw [h4, h3] at h1
      rw [h3]
      calc (e : ModelPt → ℂ) ω = ω.2.1 (m - 1) ^ k * (w ω * (e : ModelPt → ℂ) ω) := by
            rw [← mul_assoc, h2, one_mul]
        _ = 0 := by rw [← h1]; simp
    rw [this, inner_zero_left]
  set T : Lp ℂ 2 ξ →ₗ[ℂ] Lp ℂ 2 ξ := (innerSL ℂ e').toLinearMap.smulRight e' with hT
  have hTv : ∀ v, T v = ⟪e', v⟫_ℂ • e' := fun v => rfl
  have hcls : ∀ r ∈ Finset.range m, ∃ W : Lp ℂ 2 ξ,
      ((W : ModelPt → ℂ) =ᵐ[ξ] fun ω => resFun m (resIndicator m r) ω * modelA ω) ∧
        ‖T W‖ ≤ m * 0 := fun r hr =>
    residueClass_bound residueIndicatorComponents_holds T F₀ modelA hA.coeFn_toLp hm
      hsupp (Finset.mem_range.mp hr) le_rfl fun g hg hper => by
        rw [hTv, hperm g hg hper, zero_smul, norm_zero]
  choose! Wr hWr using hcls
  have hWr0 : ∀ r ∈ Finset.range m, ⟪e', Wr r⟫_ℂ = 0 := by
    intro r hr
    have h := (hWr r hr).2
    rw [mul_zero, norm_le_zero_iff, hTv] at h
    exact (smul_eq_zero.mp h).resolve_right he0
  set W := ∑ r ∈ Finset.range m, ephase (((-(k : ℤ) : ℤ) : ℝ) * (r : ℝ) / m) • Wr r with hW
  have hWae : (W : ModelPt → ℂ) =ᵐ[ξ] fun ω => w ω * modelA ω := by
    have hv : ∀ r ∈ Finset.range m, ((ephase (((-(k : ℤ) : ℤ) : ℝ) * (r : ℝ) / m) • Wr r :
        Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ] fun ω => ephase (((-(k : ℤ) : ℤ) : ℝ) * (r : ℝ) / m) *
          (resFun m (resIndicator m r) ω * modelA ω) := by
      intro r hr
      filter_upwards [Lp.coeFn_smul (ephase (((-(k : ℤ) : ℤ) : ℝ) * (r : ℝ) / m)) (Wr r),
        (hWr r hr).1] with ω e1 e2
      rw [e1, Pi.smul_apply, e2, smul_eq_mul]
    filter_upwards [ae_coeFn_sum hv, hsupp] with ω e1 hω
    rw [e1, hw, resFun_freqPhase_eq_sum hm _ hω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hW0 : ⟪e', W⟫_ℂ = 0 := by
    rw [hW, inner_sum]
    exact Finset.sum_eq_zero fun r hr => by rw [inner_smul_right, hWr0 r hr, mul_zero]
  rw [← hW0, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he'ae, hWae, hA.coeFn_toLp, hwn] with ω h1 h2 h3 h4
  rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  calc modelA ω * conj ((e : ModelPt → ℂ) ω)
      = (conj (w ω) * w ω) * (modelA ω * conj ((e : ModelPt → ℂ) ω)) := by rw [h4, one_mul]
    _ = _ := by ring

end GelfondSarnak.MainTheorems.MorphicSpectral
