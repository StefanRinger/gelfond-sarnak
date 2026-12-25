import GelfondSarnak.Morphic.CenteringInner
import GelfondSarnak.Morphic.TrapezoidFourier
import GelfondSarnak.Morphic.SpectralClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Corollary d:short-arcs for the cutoff coordinates from Lemma d:short-projected

Paper, Corollary d:short-arcs: "For `M ≥ 8`, apply Lemma d:short-projected with
`H = ⌊M/4⌋` and the negative midpoint frequency. Its multiplier has modulus bounded below on `I`,
by the real parts of its terms. For combinations use the triangle inequality …", and in the proof
of d:projected-flatness: "Fourier inversion of `φ` expresses `w_u` as an integral of permitted
periodic multiplicative functions `b_t(n) = e(tk_u(n)/√v)`, with coefficient mass `‖φ̂‖₁`
independent of `B₀, u`. Therefore (d:arc-mass) holds for `V` uniformly."

* `ShortProjected`: Lemma d:short-projected (first assertion) for the count
  twists `b(n) = e(θ·#{p ∈ P : p ∣ n})`, `P` a finite set of primes;
* `shortArcsCutoff_of : HerglotzIsometry → ShortProjected → ShortArcsCutoff`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real
open scoped BigOperators ComplexConjugate InnerProductSpace

/-- The count twist `b_θ(n) = e(θ·#{p ∈ P : p ∣ n})` on the model (a periodic multiplicative
function agreeing with the trivial character outside `P`, read through the residue
coordinates). -/
def countTwist (P : Finset ℕ) (θ : ℝ) (ω : ModelPt) : ℂ :=
  Complex.exp (↑(2 * π * θ * ∑ p ∈ P, divF p ω) * Complex.I)

/-- The short average `L_{H,α}F = H⁻¹ ∑_{h=1}^{H} e(hα) F∘S^h`. -/
def shortAvg (H : ℕ) (α : ℝ) (F : ModelPt → ℂ) (ω : ModelPt) : ℂ :=
  ∑ j ∈ Finset.range H, (H : ℂ)⁻¹ * Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * α) * Complex.I) *
    F (modelShift^[j + 1] ω)

/-- Statement, proved (`shortProjected_of` in `ShortProjectedArcs.lean`, from
`ShortProjectedMajor` on the major arcs and `MinorShort`, display (d:minor-short), with
`shortProjectedMinor_of`) (Paper, Lemma d:short-projected, first assertion (d:short-projected-eq)):
"Here `b` is a fixed periodic multiplicative function of modulus at most one agreeing at almost
all primes with a character. It can include arbitrary twists in the count of distinct divisors
from any fixed finite prime set. All constants after the limit `j → ∞` below are independent of
that set and of `b, c`. … Uniformly in `α ∈ 𝕋`, `‖L_{H,α}(bA°)‖²_{L²(η_c)} ≪ (log H)^{−1/100}`."
Stated for the count twists `b(n) = e(θ·#{p ∈ P : p ∣ n})` (the functions `b_t` used for the
cutoff coordinates), on every model `η_{c'}` along every subsequence, with one constant for all
heights, prime sets, `θ`, `α` and `H ≥ 2`. -/
def ShortProjected : Prop :=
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
          (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (θ α : ℝ) (H : ℕ), 2 ≤ H →
          ∫ ω, ‖shortAvg H α (fun ω => countTwist P θ ω * projCoordFun ξ hS hA ω) ω‖ ^ 2 ∂ξ ≤
            C * Real.log H ^ (-(1 / 100 : ℝ))

/-! ### The multiplier of `L_{H,α}` on an arc -/

/-- The coefficients of `L_{H,α}` with `H = ⌊M/4⌋` and `α` the negative midpoint of
`[x, x + 1/M]`, indexed by the frequency `k ∈ [0, H]` (zero at `k = 0`). -/
def arcCoeff (M x : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else
    ((⌊M / 4⌋₊ : ℕ) : ℂ)⁻¹ * Complex.exp (↑(2 * π * (k : ℝ) * (-(x + 1 / (2 * M)))) * Complex.I)

theorem re_arcTerm (H : ℕ) (α y : ℝ) (k : ℕ) :
    ((H : ℂ)⁻¹ * Complex.exp (↑(2 * π * (k : ℝ) * α) * Complex.I) *
        fourier (k : ℤ) (y : Circle1)).re =
      (H : ℝ)⁻¹ * Real.cos (2 * π * k * (α + y)) := by
  rw [fourier_coe_apply]
  have e : (H : ℂ)⁻¹ * Complex.exp (↑(2 * π * (k : ℝ) * α) * Complex.I) *
      Complex.exp (2 * ↑π * Complex.I * ↑(k : ℤ) * ↑y / ↑(1 : ℝ)) =
      ↑((H : ℝ)⁻¹) * Complex.exp (↑(2 * π * k * (α + y)) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- On `[x, x + 1/M]` the multiplier of `L_{⌊M/4⌋, α}` has real part at least `1/2`. -/
theorem norm_arcPoly_ge {M : ℝ} (hM : 8 ≤ M) (x y : ℝ) (hy : y ∈ Set.Icc x (x + 1 / M)) :
    1 / 2 ≤ ‖∑ k ∈ Finset.range (⌊M / 4⌋₊ + 1), arcCoeff M x k * fourier (k : ℤ) (y : Circle1)‖ := by
  set H := ⌊M / 4⌋₊ with hHdef
  have hM0 : 0 < M := by linarith
  have hH2 : 2 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHM : (H : ℝ) ≤ M / 4 := Nat.floor_le (by positivity)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum, Finset.sum_range_succ', show arcCoeff M x 0 = 0 from if_pos rfl, zero_mul,
    Complex.zero_re, add_zero]
  simp only [arcCoeff, Nat.add_one_ne_zero, ↓reduceIte]
  have hterm : ∀ j ∈ Finset.range H, (H : ℝ)⁻¹ / 2 ≤
      ((H : ℂ)⁻¹ * Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * (-(x + 1 / (2 * M)))) *
        Complex.I) * fourier ((j + 1 : ℕ) : ℤ) (y : Circle1)).re := by
    intro j hj
    rw [re_arcTerm]
    have hjH : ((j + 1 : ℕ) : ℝ) ≤ H := by
      have := Finset.mem_range.mp hj
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
    have hya : |(-(x + 1 / (2 * M))) + y| ≤ 1 / (2 * M) := by
      obtain ⟨h1, h2⟩ := hy
      rw [abs_le]
      have : 1 / (2 * M) = (1 / M) / 2 := by field_simp
      constructor <;> linarith
    set z := 2 * π * ((j + 1 : ℕ) : ℝ) * (-(x + 1 / (2 * M)) + y) with hz
    have hzb : |z| ≤ 1 := by
      rw [hz, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π),
        abs_of_nonneg hj0]
      calc 2 * π * ((j + 1 : ℕ) : ℝ) * |(-(x + 1 / (2 * M))) + y|
          ≤ 2 * π * (M / 4) * (1 / (2 * M)) := by
            gcongr
            exact hjH.trans hHM
        _ = π / 4 := by field_simp; try ring
        _ ≤ 1 := by linarith [Real.pi_le_four]
    have hcos : 1 / 2 ≤ Real.cos z := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := z)
      have h2 : z ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hzb
      linarith
    have hinv : 0 ≤ (H : ℝ)⁻¹ := by positivity
    calc (H : ℝ)⁻¹ / 2 = (H : ℝ)⁻¹ * (1 / 2) := by ring
      _ ≤ (H : ℝ)⁻¹ * Real.cos z := mul_le_mul_of_nonneg_left hcos hinv
  calc (1 : ℝ) / 2 = ∑ j ∈ Finset.range H, (H : ℝ)⁻¹ / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ ≤ _ := Finset.sum_le_sum hterm

theorem measurableSet_arc (x ℓ : ℝ) : MeasurableSet (arc x ℓ) := by
  have hc : Continuous ((↑) : ℝ → Circle1) := AddCircle.continuous_mk' 1
  exact (isCompact_Icc.image hc).isClosed.measurableSet

/-- The spectral mass of an arc of length `1/M`, `M ≥ 8`, is at most `4‖L_{H,α}v‖²`. -/
theorem measure_arc_le_of_poly {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    {U : Hs →ₗᵢ[ℂ] Hs} {v : Hs} {σ : Measure Circle1} (hσ : IsSpectralMeasure U v σ)
    {M : ℝ} (hM : 8 ≤ M) (x : ℝ) :
    σ (arc x (1 / M)) ≤ ENNReal.ofReal
      (4 * ‖∑ k ∈ Finset.range (⌊M / 4⌋₊ + 1), arcCoeff M x k • (⇑U)^[k] v‖ ^ 2) := by
  haveI := hσ.1
  rw [norm_sq_poly_eq_integral hσ]
  set f : Circle1 → ℝ := fun t =>
    ‖∑ k ∈ Finset.range (⌊M / 4⌋₊ + 1), arcCoeff M x k * fourier (k : ℤ) t‖ ^ 2 with hf
  have hfi : Integrable f σ := integrable_poly_sq σ _ _
  have hf0 : 0 ≤ᵐ[σ] f := Eventually.of_forall fun t => by simp only [hf]; positivity
  have hge : ∀ t ∈ arc x (1 / M), (1 / 4 : ℝ) ≤ f t := by
    rintro t ⟨y, hy, rfl⟩
    have h := norm_arcPoly_ge hM x y hy
    simp only [hf]
    nlinarith
  have h1 := setIntegral_ge_of_const_le (measurableSet_arc x (1 / M)) (measure_ne_top σ _) hge
    hfi.integrableOn
  have h2 := setIntegral_le_integral hfi hf0 (s := arc x (1 / M))
  rw [smul_eq_mul] at h1
  rw [← ofReal_measureReal (measure_ne_top σ _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### `L²` norms -/

theorem L2_norm_sq_eq_integral {ξ : Measure ModelPt} (f : Lp ℂ 2 ξ) :
    ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂ξ := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have e : (((‖f‖ ^ 2 : ℝ)) : ℂ) = ((∫ ω, ‖f ω‖ ^ 2 ∂ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    exact h
  exact_mod_cast e

/-- `‖∑_k c_k U^k V‖²` for the arc coefficients is the mean square of `L_{H,α}F`, `V = F`. -/
theorem norm_sq_arcSum_eq {ξ : Measure ModelPt} [IsFiniteMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) {F : ModelPt → ℂ} {V : Lp ℂ 2 ξ}
    (hV : (V : ModelPt → ℂ) =ᵐ[ξ] F) (M x : ℝ) :
    ‖∑ k ∈ Finset.range (⌊M / 4⌋₊ + 1), arcCoeff M x k • (⇑(koopman hS))^[k] V‖ ^ 2 =
      ∫ ω, ‖shortAvg ⌊M / 4⌋₊ (-(x + 1 / (2 * M))) F ω‖ ^ 2 ∂ξ := by
  rw [L2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  have hsum := Lp.coeFn_fun_finsetSum (Finset.range (⌊M / 4⌋₊ + 1))
    (fun k => arcCoeff M x k • (⇑(koopman hS))^[k] V)
  have hk : ∀ k : ℕ, (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) =ᵐ[ξ]
      fun ω => F (modelShift^[k] ω) := fun k =>
    (koopman_iterate_ae_Lp hS V k).trans (hV.comp_tendsto
      (hS.iterate k).quasiMeasurePreserving.tendsto_ae)
  have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ,
      (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) ω = F (modelShift^[k] ω) :=
    ae_all_iff.mpr hk
  have hsm : ∀ k : ℕ, ∀ᵐ ω ∂ξ, ((arcCoeff M x k • (⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) :
      ModelPt → ℂ) ω = arcCoeff M x k * (((⇑(koopman hS))^[k] V : Lp ℂ 2 ξ) : ModelPt → ℂ) ω :=
    fun k => (Lp.coeFn_smul _ _).mono fun ω h => by rw [h]; rfl
  have hsm' := ae_all_iff.mpr hsm
  filter_upwards [hsum, hall, hsm'] with ω e1 e2 e3
  rw [e1]
  congr 1
  simp_rw [e3, e2]
  rw [Finset.sum_range_succ', show arcCoeff M x 0 = 0 from if_pos rfl, zero_mul, add_zero]
  simp only [arcCoeff, Nat.add_one_ne_zero, ↓reduceIte, shortAvg]

/-! ### Cauchy–Schwarz in the Fourier variable and Fubini -/

/-- Weighted Cauchy–Schwarz: `(∫ g f)² ≤ (∫ g)(∫ g f²)` for `g ≥ 0`. -/
theorem sq_integral_mul_le {g f : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ t, 0 ≤ g t)
    (hgf : Integrable fun t => g t * f t) (hgf2 : Integrable fun t => g t * f t ^ 2) :
    (∫ t, g t * f t) ^ 2 ≤ (∫ t, g t) * ∫ t, g t * f t ^ 2 := by
  set s := ∫ t, g t with hs
  set I := ∫ t, g t * f t with hI
  set J := ∫ t, g t * f t ^ 2 with hJ
  have key : 0 ≤ ∫ t, g t * (s * f t - I) ^ 2 :=
    integral_nonneg fun t => mul_nonneg (hg0 t) (sq_nonneg _)
  have e : ∫ t, g t * (s * f t - I) ^ 2 = s * (s * J - I ^ 2) := by
    have e1 : (fun t => g t * (s * f t - I) ^ 2) =
        fun t => s ^ 2 * (g t * f t ^ 2) - 2 * s * I * (g t * f t) + I ^ 2 * g t :=
      funext fun t => by ring
    have i3 : Integrable fun t => s ^ 2 * (g t * f t ^ 2) - 2 * s * I * (g t * f t) :=
      (hgf2.const_mul _).sub (hgf.const_mul _)
    have i4 : Integrable fun t => I ^ 2 * g t := hg.const_mul _
    rw [e1, integral_add i3 i4, integral_sub (hgf2.const_mul _) (hgf.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  rw [e] at key
  have hs0 : 0 ≤ s := integral_nonneg hg0
  rcases hs0.lt_or_eq with hpos | hzero
  · have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * (s * J - I ^ 2)) hpos
    nlinarith
  · have hg_ae : g =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t => hg0 t) hg).mp hzero.symm
    have hI0 : I = 0 := by
      have hz : (fun t => g t * f t) =ᵐ[volume] fun _ => (0 : ℝ) :=
        hg_ae.mono fun t ht => by simp only [Pi.zero_apply] at ht; simp [ht]
      rw [hI, integral_congr_ae hz]
      simp
    rw [hI0, ← hzero]
    norm_num

/-- `∫_ω |∫_t G(t) Φ_t(ω) dt|² ≤ ‖G‖₁² sup_t ∫_ω |Φ_t|²` (Minkowski in `L²`, via Cauchy–Schwarz in
`t` and Fubini). -/
theorem integral_norm_sq_integral_le {ξ : Measure ModelPt} [IsFiniteMeasure ξ] {G : ℝ → ℂ}
    (hG : Integrable G) (hGc : Continuous G) {Φ : ℝ → ModelPt → ℂ}
    (hΦm : Measurable fun p : ModelPt × ℝ => Φ p.2 p.1)
    (hΦc : ∀ ω, Continuous fun t => Φ t ω) {B₀ : ℝ} (hΦb : ∀ᵐ ω ∂ξ, ∀ t, ‖Φ t ω‖ ≤ B₀)
    {E : ℝ} (hE : ∀ t, ∫ ω, ‖Φ t ω‖ ^ 2 ∂ξ ≤ E) :
    ∫ ω, ‖∫ t, G t * Φ t ω‖ ^ 2 ∂ξ ≤ (∫ t, ‖G t‖) ^ 2 * E := by
  set g : ℝ → ℝ := fun t => ‖G t‖ with hgdef
  have hg : Integrable g := hG.norm
  have hg0 : ∀ t, 0 ≤ g t := fun t => norm_nonneg _
  set nG := ∫ t, g t with hnG
  have hnG0 : 0 ≤ nG := integral_nonneg hg0
  set F : ModelPt → ℝ → ℝ := fun ω t => g t * ‖Φ t ω‖ ^ 2 with hFdef
  -- integrability of `F` on the product
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ModelPt × ℝ => g p.2 :=
      (hGc.norm.measurable).comp measurable_snd
    have h2 : Measurable fun p : ModelPt × ℝ => ‖Φ p.2 p.1‖ ^ 2 := hΦm.norm.pow_const 2
    exact h1.mul h2
  have hbprod : ∀ᵐ p ∂(ξ.prod volume), ∀ t, ‖Φ t p.1‖ ≤ B₀ :=
    (Measure.quasiMeasurePreserving_fst (μ := ξ) (ν := (volume : Measure ℝ))).ae hΦb
  have hFi : Integrable (Function.uncurry F) (ξ.prod volume) := by
    refine Integrable.mono' (((integrable_const (B₀ ^ 2 : ℝ)).mul_prod hg))
      hFm.aestronglyMeasurable ?_
    filter_upwards [hbprod] with p hp
    have h0 : 0 ≤ ‖Φ p.2 p.1‖ := norm_nonneg _
    have h2 : ‖Φ p.2 p.1‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ h0 (hp p.2) 2
    have e : ‖Function.uncurry F p‖ = g p.2 * ‖Φ p.2 p.1‖ ^ 2 := by
      simp only [Function.uncurry, hFdef]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (by positivity))]
    show _ ≤ B₀ ^ 2 * g p.2
    rw [e, mul_comm (B₀ ^ 2)]
    exact mul_le_mul_of_nonneg_left h2 (hg0 _)
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ᵐ ω ∂ξ, ‖∫ t, G t * Φ t ω‖ ^ 2 ≤ nG * ∫ t : ℝ, F ω t := by
    filter_upwards [hΦb] with ω hω
    have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans (hω 0)
    have hcm : Continuous fun t => ‖Φ t ω‖ := (hΦc ω).norm
    have i1 : Integrable fun t => g t * ‖Φ t ω‖ :=
      hg.mul_bdd (c := B₀) hcm.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_norm]; exact hω t)
    have i2 : Integrable fun t => g t * ‖Φ t ω‖ ^ 2 :=
      hg.mul_bdd (c := B₀ ^ 2) (hcm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_pow, abs_norm]
          exact pow_le_pow_left₀ (norm_nonneg _) (hω t) 2)
    have h1 : ‖∫ t, G t * Φ t ω‖ ≤ ∫ t, g t * ‖Φ t ω‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      exact integral_congr_ae (Eventually.of_forall fun t => by simp [hgdef])
    have h2 := sq_integral_mul_le hg hg0 i1 i2
    calc ‖∫ t, G t * Φ t ω‖ ^ 2 ≤ (∫ t, g t * ‖Φ t ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ nG * ∫ t : ℝ, F ω t := h2
  have hRi : Integrable (fun ω : ModelPt => nG * ∫ t : ℝ, F ω t) ξ := (hFi.integral_prod_left).const_mul nG
  calc ∫ ω, ‖∫ t, G t * Φ t ω‖ ^ 2 ∂ξ ≤ ∫ ω, nG * (∫ t : ℝ, F ω t) ∂ξ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) hRi hpt
    _ = nG * ∫ t : ℝ, ∫ ω, F ω t ∂ξ := by
        rw [integral_const_mul, integral_integral_swap hFi]
    _ = nG * ∫ t, g t * ∫ ω, ‖Φ t ω‖ ^ 2 ∂ξ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hFdef]
        exact integral_const_mul _ _
    _ ≤ nG * ∫ t, g t * E := by
        refine mul_le_mul_of_nonneg_left ?_ hnG0
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => ?_) (hg.mul_const E)
          (Eventually.of_forall fun t => mul_le_mul_of_nonneg_left (hE t) (hg0 t))
        exact mul_nonneg (hg0 t) (integral_nonneg fun ω => by positivity)
    _ = nG ^ 2 * E := by rw [integral_mul_const]; ring

/-! ### The cutoff coordinates as integrals of count twists -/

/-- The scale `1/(√v_C T₀)` of the count twists in the Fourier representation of `w_d`. -/
def cutScale (T₀ B : ℝ) : ℝ := (Real.sqrt (coreMass B))⁻¹ * T₀⁻¹

/-- The primes counted by `k_d`: core primes not dividing `d`. -/
def cutPrimes (B : ℝ) (d : ℕ) : Finset ℕ := (coreBand B).filter fun p => ¬ p ∣ d

/-- The unimodular phase `e(−t s v_C)`. -/
def cutPhase (T₀ B t : ℝ) : ℂ :=
  Complex.exp (↑(-2 * π * t * cutScale T₀ B * coreMass B) * Complex.I)

/-- `X_t = 2 e(−tsv) b_{ts} − e(−2tsv) b_{2ts}`: `w_d = ∫ Λ̂(t) X_t dt`. -/
def cutX (T₀ B : ℝ) (d : ℕ) (t : ℝ) (ω : ModelPt) : ℂ :=
  2 * cutPhase T₀ B t * countTwist (cutPrimes B d) (t * cutScale T₀ B) ω -
    cutPhase T₀ B (2 * t) * countTwist (cutPrimes B d) (2 * t * cutScale T₀ B) ω

theorem norm_countTwist (P : Finset ℕ) (θ : ℝ) (ω : ModelPt) : ‖countTwist P θ ω‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_cutPhase (T₀ B t : ℝ) : ‖cutPhase T₀ B t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_cutX_le (T₀ B : ℝ) (d : ℕ) (t : ℝ) (ω : ModelPt) : ‖cutX T₀ B d t ω‖ ≤ 3 := by
  unfold cutX
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_cutPhase, norm_cutPhase, norm_countTwist,
    norm_countTwist, Complex.norm_ofNat]
  norm_num

theorem continuous_countTwist (P : Finset ℕ) :
    Continuous fun p : ℝ × ModelPt => countTwist P p.1 p.2 := by
  unfold countTwist
  have h : Continuous fun p : ℝ × ModelPt => 2 * π * p.1 * ∑ q ∈ P, divF q p.2 :=
    (continuous_const.mul continuous_fst).mul
      (continuous_finset_sum _ fun q _ => (continuous_divF q).comp continuous_snd)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h).mul continuous_const)

theorem continuous_cutPhase (T₀ B : ℝ) : Continuous fun t => cutPhase T₀ B t := by
  unfold cutPhase
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const))).mul
      continuous_const)

theorem continuous_cutX (T₀ B : ℝ) (d : ℕ) :
    Continuous fun p : ℝ × ModelPt => cutX T₀ B d p.1 p.2 := by
  unfold cutX
  have h1 : Continuous fun p : ℝ × ModelPt =>
      countTwist (cutPrimes B d) (p.1 * cutScale T₀ B) p.2 :=
    (continuous_countTwist (cutPrimes B d)).comp
      ((continuous_fst.mul continuous_const).prodMk continuous_snd)
  have h2 : Continuous fun p : ℝ × ModelPt =>
      countTwist (cutPrimes B d) (2 * p.1 * cutScale T₀ B) p.2 :=
    (continuous_countTwist (cutPrimes B d)).comp
      (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd)
  exact ((continuous_const.mul ((continuous_cutPhase T₀ B).comp continuous_fst)).mul h1).sub
    (((continuous_cutPhase T₀ B).comp (continuous_const.mul continuous_fst)).mul h2)

theorem continuous_cutX_left (T₀ B : ℝ) (d : ℕ) (ω : ModelPt) :
    Continuous fun t => cutX T₀ B d t ω := by
  have h := (continuous_cutX T₀ B d).comp
    (Continuous.prodMk (continuous_id (X := ℝ)) (continuous_const (y := ω)))
  exact h

/-- Fourier inversion of `φ`: `w_d = ∫ Λ̂(t) X_t dt` pointwise on the model. -/
theorem cutoffF_eq_integral {T₀ : ℝ} (hT0 : 0 < T₀) (B : ℝ) (d : ℕ) (ω : ModelPt) :
    ((cutoffF (trapezoid T₀) B d ω : ℝ) : ℂ) = ∫ t, triG t * cutX T₀ B d t ω := by
  unfold cutoffF
  rw [trapezoid_eq_integral T₀ _ hT0]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show triG t * _ = triG t * _
  congr 1
  have hK : coreCountF B d ω = ∑ p ∈ cutPrimes B d, divF p ω := rfl
  unfold cutX cutPhase countTwist cutScale
  rw [hK, mul_assoc (2 : ℂ), ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  · congr 2
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- `|L_{H,α}F| ≤ b` when `|F ∘ S^h| ≤ b` for `1 ≤ h ≤ H`. -/
theorem norm_shortAvg_le {H : ℕ} (hH : 1 ≤ H) (α : ℝ) {F : ModelPt → ℂ} {ω : ModelPt} {b : ℝ}
    (hb : ∀ j : ℕ, ‖F (modelShift^[j + 1] ω)‖ ≤ b) : ‖shortAvg H α F ω‖ ≤ b := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  unfold shortAvg
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range H, ‖(H : ℂ)⁻¹ *
      Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * α) * Complex.I) * F (modelShift^[j + 1] ω)‖ ≤
        (H : ℝ)⁻¹ * b := by
    intro j _
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_inv, Complex.norm_natCast,
      mul_one]
    exact mul_le_mul_of_nonneg_left (hb j) (by positivity)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem measurable_shortAvg (H : ℕ) (α : ℝ) {F : ModelPt → ℂ} (hF : Measurable F) :
    Measurable (shortAvg H α F) := by
  unfold shortAvg
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (hF.comp (continuous_modelShift.measurable.iterate (j + 1)))

/-- `L_{H,α}(w_d A) = ∫ Λ̂(t) L_{H,α}(X_t A) dt`. -/
theorem shortAvg_cutoff_eq {T₀ : ℝ} (hT0 : 0 < T₀) (B : ℝ) (d H : ℕ) (α : ℝ)
    (A : ModelPt → ℂ) (ω : ModelPt) :
    shortAvg H α (fun ω => (cutoffF (trapezoid T₀) B d ω : ℂ) * A ω) ω =
      ∫ t, triG t * shortAvg H α (fun ω' => cutX T₀ B d t ω' * A ω') ω := by
  have hint : ∀ j ∈ Finset.range H, Integrable fun t : ℝ =>
      (H : ℂ)⁻¹ * Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * α) * Complex.I) *
        (triG t * cutX T₀ B d t (modelShift^[j + 1] ω) * A (modelShift^[j + 1] ω)) := by
    intro j _
    have hc : Continuous fun t : ℝ => cutX T₀ B d t (modelShift^[j + 1] ω) :=
      continuous_cutX_left T₀ B d _
    have i1 : Integrable fun t : ℝ => triG t * cutX T₀ B d t (modelShift^[j + 1] ω) :=
      integrable_triG.mul_bdd (c := 3) hc.aestronglyMeasurable
        (Eventually.of_forall fun t => norm_cutX_le T₀ B d t _)
    have i2 : Integrable fun t : ℝ =>
        triG t * cutX T₀ B d t (modelShift^[j + 1] ω) * A (modelShift^[j + 1] ω) :=
      i1.mul_const _
    exact i2.const_mul _
  have hj : ∀ j ∈ Finset.range H,
      (H : ℂ)⁻¹ * Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * α) * Complex.I) *
        ((cutoffF (trapezoid T₀) B d (modelShift^[j + 1] ω) : ℂ) * A (modelShift^[j + 1] ω)) =
      ∫ t : ℝ, (H : ℂ)⁻¹ * Complex.exp (↑(2 * π * ((j + 1 : ℕ) : ℝ) * α) * Complex.I) *
        (triG t * cutX T₀ B d t (modelShift^[j + 1] ω) * A (modelShift^[j + 1] ω)) := by
    intro j _
    rw [cutoffF_eq_integral hT0, integral_const_mul, integral_mul_const]
  unfold shortAvg
  rw [Finset.sum_congr rfl hj, ← integral_finset_sum _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only []
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `L_{H,α}(X_t A) = 2e(−tsv) L_{H,α}(b_{ts}A) − e(−2tsv) L_{H,α}(b_{2ts}A)`. -/
theorem shortAvg_cutX_eq (T₀ B : ℝ) (d H : ℕ) (α t : ℝ) (A : ModelPt → ℂ) (ω : ModelPt) :
    shortAvg H α (fun ω' => cutX T₀ B d t ω' * A ω') ω =
      2 * cutPhase T₀ B t *
          shortAvg H α (fun ω' => countTwist (cutPrimes B d) (t * cutScale T₀ B) ω' * A ω') ω -
        cutPhase T₀ B (2 * t) *
          shortAvg H α (fun ω' => countTwist (cutPrimes B d) (2 * t * cutScale T₀ B) ω' * A ω')
            ω := by
  unfold shortAvg cutX
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem continuous_countTwist_right (P : Finset ℕ) (θ : ℝ) : Continuous (countTwist P θ) := by
  have h := (continuous_countTwist P).comp
    (Continuous.prodMk (continuous_const (y := θ)) (continuous_id (X := ModelPt)))
  exact h

/-- `∫|2af − bg|² ≤ 8∫|f|² + 2∫|g|²` for unimodular `a, b`. -/
theorem integral_norm_sq_sub_le {ξ : Measure ModelPt} {f g : ModelPt → ℂ} {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hf : Integrable (fun ω => ‖f ω‖ ^ 2) ξ)
    (hg : Integrable (fun ω => ‖g ω‖ ^ 2) ξ) :
    ∫ ω, ‖2 * a * f ω - b * g ω‖ ^ 2 ∂ξ ≤ 8 * ∫ ω, ‖f ω‖ ^ 2 ∂ξ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂ξ := by
  have hpt : ∀ ω, ‖2 * a * f ω - b * g ω‖ ^ 2 ≤ 8 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2 := by
    intro ω
    have h1 : ‖2 * a * f ω - b * g ω‖ ≤ 2 * ‖f ω‖ + ‖g ω‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, ha, hb, Complex.norm_ofNat]
      ring
    have h0 := norm_nonneg (2 * a * f ω - b * g ω)
    have h2 : ‖2 * a * f ω - b * g ω‖ ^ 2 ≤ (2 * ‖f ω‖ + ‖g ω‖) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    nlinarith [sq_nonneg (2 * ‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]
  have hi : Integrable (fun ω => 8 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) ξ :=
    (hf.const_mul 8).add (hg.const_mul 2)
  calc ∫ ω, ‖2 * a * f ω - b * g ω‖ ^ 2 ∂ξ ≤ ∫ ω, (8 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) ∂ξ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) hi
          (Eventually.of_forall hpt)
    _ = 8 * ∫ ω, ‖f ω‖ ^ 2 ∂ξ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂ξ := by
        rw [integral_add (hf.const_mul 8) (hg.const_mul 2), integral_const_mul,
          integral_const_mul]

/-- `(log H)^{−1/100} ≤ 6 (log M)^{−1/100}` for `H = ⌊M/4⌋`, `M ≥ 8`. -/
theorem logFloor_rpow_le {M : ℝ} (hM : 8 ≤ M) :
    Real.log (⌊M / 4⌋₊ : ℕ) ^ (-(1 / 100 : ℝ)) ≤ 6 * Real.log M ^ (-(1 / 100 : ℝ)) := by
  set H := ⌊M / 4⌋₊ with hHdef
  have hH2 : 2 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
  have hHM6 : M ≤ (H : ℝ) ^ 6 := by
    have hlt : M / 4 < (H : ℝ) + 1 := Nat.lt_floor_add_one (M / 4)
    rcases le_or_gt M 64 with h64 | h64
    · have : (2 : ℝ) ^ 6 ≤ (H : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hH2r 6
      norm_num at this
      linarith
    · have hyH : M / 8 ≤ H := by linarith
      have h1 : (M / 8) ^ 6 ≤ (H : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith) hyH 6
      have h2 : (M / 8) ^ 2 ≤ (M / 8) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : M ≤ (M / 8) ^ 2 := by nlinarith
      linarith
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog : Real.log M / 6 ≤ Real.log H := by
    have h := Real.log_le_log hM0 hHM6
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h1 : Real.log H ^ (-(1 / 100 : ℝ)) ≤ (Real.log M / 6) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by norm_num)
  have h2 : (Real.log M / 6) ^ (-(1 / 100 : ℝ)) =
      Real.log M ^ (-(1 / 100 : ℝ)) * (6 : ℝ) ^ (1 / 100 : ℝ) := by
    rw [Real.div_rpow hlogM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
      div_inv_eq_mul]
  have h3 : (6 : ℝ) ^ (1 / 100 : ℝ) ≤ 6 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6)
      (by norm_num : (1 / 100 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hpos : 0 ≤ Real.log M ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hlogM.le _
  rw [h2] at h1
  calc Real.log H ^ (-(1 / 100 : ℝ)) ≤ Real.log M ^ (-(1 / 100 : ℝ)) * (6 : ℝ) ^ (1 / 100 : ℝ) :=
        h1
    _ ≤ Real.log M ^ (-(1 / 100 : ℝ)) * 6 := mul_le_mul_of_nonneg_left h3 hpos
    _ = 6 * Real.log M ^ (-(1 / 100 : ℝ)) := by ring

/-! ### Corollary d:short-arcs for the cutoff coordinates -/

/-- Statement, proved: Corollary d:short-arcs for `V = w_u A°` (`ShortArcsCutoff`) from
Lemma d:short-projected for the count twists (`ShortProjected`): Fourier inversion of the
trapezoid, `L_{H,α}V = ∫ Λ̂(t) (2e(−tsv) L_{H,α}(b_{ts}A°) − e(−2tsv) L_{H,α}(b_{2ts}A°)) dt`,
Cauchy–Schwarz in `t` with Fubini, and the multiplier of `L_{⌊M/4⌋, α}` at the negative midpoint
frequency, bounded below on the arc; for `3 ≤ M < 8` the total mass `‖V‖² ≤ 4`. -/
theorem shortArcsCutoff_of (hH : HerglotzIsometry) (hSP : ShortProjected) : ShortArcsCutoff := by
  intro N u t τ hN hN1 hu hmult hu1 ht hU a ha hs T₀ hT0
  obtain ⟨C, hC, hSPC⟩ := hSP N u t τ hN hN1 hu hmult hu1 ht hU a ha hs
  set nG : ℝ := ∫ s, ‖triG s‖ with hnG
  have hnG0 : 0 ≤ nG := integral_nonneg fun s => norm_nonneg _
  refine ⟨max (4 * 7 ^ (1 / 100 : ℝ)) (240 * C * nG ^ 2), lt_max_of_lt_left (by positivity), ?_⟩
  intro ψ hψ c' hc' ξ hξ hS hA B d V hV σ hσ M hM x
  have := hξ.1
  set A := projCoordFun ξ hS hA with hAdef
  set C' := max (4 * 7 ^ (1 / 100 : ℝ)) (240 * C * nG ^ 2) with hC'
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hLpos : 0 < Real.log M ^ (-(1 / 100 : ℝ)) := Real.rpow_pos_of_pos hlogM _
  have hAb := ae_norm_projCoord_le hS hA
  rcases lt_or_ge M 8 with hM8 | hM8
  · -- `3 ≤ M < 8`: total mass
    have hVb : ∀ᵐ ω ∂ξ, ‖V ω‖ ≤ 2 := by
      filter_upwards [hV, hAb] with ω e h
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hw : 0 ≤ cutoffF (trapezoid T₀) B d ω ∧ cutoffF (trapezoid T₀) B d ω ≤ 1 :=
        trapezoid_mem T₀ _
      rw [abs_of_nonneg hw.1]
      calc _ ≤ 1 * 2 := mul_le_mul hw.2 h (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    have hVn : ‖V‖ ≤ 2 := by
      have h := Lp.norm_le_of_ae_bound (f := V) (by norm_num : (0 : ℝ) ≤ 2) hVb
      simpa [measureUnivNNReal] using h
    have hV4 : ‖V‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg V]
    refine (hσ.measure_le _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h7 : Real.log M ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < M)
      linarith
    have hr : (7 : ℝ) ^ (-(1 / 100 : ℝ)) ≤ Real.log M ^ (-(1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlogM h7 (by norm_num)
    have h77 : (7 : ℝ) ^ (1 / 100 : ℝ) * 7 ^ (-(1 / 100 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc ‖V‖ ^ 2 ≤ 4 := hV4
      _ = 4 * 7 ^ (1 / 100 : ℝ) * 7 ^ (-(1 / 100 : ℝ)) := by rw [mul_assoc, h77, mul_one]
      _ ≤ C' * Real.log M ^ (-(1 / 100 : ℝ)) :=
          mul_le_mul (le_max_left _ _) hr (by positivity) (by positivity)
  · -- `M ≥ 8`
    set H := ⌊M / 4⌋₊ with hHdef
    have hH2 : 2 ≤ H := Nat.le_floor (by norm_num; linarith)
    have hH1 : 1 ≤ H := by omega
    set α := -(x + 1 / (2 * M)) with hα
    set P := cutPrimes B d with hPdef
    have hP : ∀ p ∈ P, p.Prime := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    set L := Real.log H ^ (-(1 / 100 : ℝ)) with hL
    have hgood : ∀ᵐ ω ∂ξ, ∀ k : ℕ, ‖A (modelShift^[k] ω)‖ ≤ 2 :=
      ae_all_iff.mpr fun k => (hS.iterate k).quasiMeasurePreserving.ae hAb
    have hAm : Measurable A := (Lp.stronglyMeasurable _).measurable
    have hS2 : ∀ θ : ℝ, Integrable
        (fun ω => ‖shortAvg H α (fun ω' => countTwist P θ ω' * A ω') ω‖ ^ 2) ξ := by
      intro θ
      have hm : Measurable (shortAvg H α (fun ω' => countTwist P θ ω' * A ω')) :=
        measurable_shortAvg H α ((continuous_countTwist_right P θ).measurable.mul hAm)
      refine Integrable.mono' (integrable_const (4 : ℝ)) (hm.norm.pow_const 2).aestronglyMeasurable
        ?_
      filter_upwards [hgood] with ω hω
      have hb : ‖shortAvg H α (fun ω' => countTwist P θ ω' * A ω') ω‖ ≤ 2 :=
        norm_shortAvg_le hH1 α fun j => by
          rw [norm_mul, norm_countTwist, one_mul]; exact hω (j + 1)
      rw [Real.norm_eq_abs, abs_pow, abs_norm]
      nlinarith [norm_nonneg (shortAvg H α (fun ω' => countTwist P θ ω' * A ω') ω)]
    have hE : ∀ s : ℝ,
        ∫ ω, ‖shortAvg H α (fun ω' => cutX T₀ B d s ω' * A ω') ω‖ ^ 2 ∂ξ ≤ 10 * C * L := by
      intro s
      simp_rw [shortAvg_cutX_eq]
      refine (integral_norm_sq_sub_le (norm_cutPhase _ _ _) (norm_cutPhase _ _ _) (hS2 _)
        (hS2 _)).trans ?_
      have h1 := hSPC ψ hψ c' hc' ξ hξ hS hA P hP (s * cutScale T₀ B) α H hH2
      have h2 := hSPC ψ hψ c' hc' ξ hξ hS hA P hP (2 * s * cutScale T₀ B) α H hH2
      linarith
    set Φ : ℝ → ModelPt → ℂ := fun s ω => shortAvg H α (fun ω' => cutX T₀ B d s ω' * A ω') ω
      with hΦ
    have hΦm : Measurable fun p : ModelPt × ℝ => Φ p.2 p.1 := by
      simp only [hΦ, shortAvg]
      refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
      have hit : Measurable fun p : ModelPt × ℝ => modelShift^[j + 1] p.1 :=
        (continuous_modelShift.measurable.iterate (j + 1)).comp measurable_fst
      have hX : Measurable fun p : ModelPt × ℝ => cutX T₀ B d p.2 p.1 :=
        ((continuous_cutX T₀ B d).comp (continuous_snd.prodMk continuous_fst)).measurable
      exact (hX.comp (hit.prodMk measurable_snd)).mul (hAm.comp hit)
    have hΦc : ∀ ω, Continuous fun s => Φ s ω := by
      intro ω
      simp only [hΦ, shortAvg]
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_cutX_left T₀ B d _).mul continuous_const)
    have hΦb : ∀ᵐ ω ∂ξ, ∀ s, ‖Φ s ω‖ ≤ 6 := by
      filter_upwards [hgood] with ω hω s
      exact norm_shortAvg_le hH1 α fun j => by
        rw [norm_mul]
        have h1 := hω (j + 1)
        have h2 := norm_cutX_le T₀ B d s (modelShift^[j + 1] ω)
        nlinarith [norm_nonneg (cutX T₀ B d s (modelShift^[j + 1] ω)),
          norm_nonneg (A (modelShift^[j + 1] ω))]
    have hmain := integral_norm_sq_integral_le integrable_triG continuous_triG hΦm hΦc hΦb hE
    have hnorm : ‖∑ k ∈ Finset.range (H + 1), arcCoeff M x k • (⇑(koopman hS))^[k] V‖ ^ 2 ≤
        nG ^ 2 * (10 * C * L) := by
      rw [norm_sq_arcSum_eq hS hV M x]
      refine le_trans (le_of_eq ?_) hmain
      congr 1
      funext ω
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (shortAvg_cutoff_eq hT0 B d H α A ω)
    have hLle : L ≤ 6 * Real.log M ^ (-(1 / 100 : ℝ)) := logFloor_rpow_le hM8
    have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hH1)) _
    refine (measure_arc_le_of_poly hσ hM8 x).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 4 * ‖∑ k ∈ Finset.range (H + 1), arcCoeff M x k • (⇑(koopman hS))^[k] V‖ ^ 2
        ≤ 4 * (nG ^ 2 * (10 * C * L)) := by linarith
      _ ≤ 4 * (nG ^ 2 * (10 * C * (6 * Real.log M ^ (-(1 / 100 : ℝ))))) := by
          gcongr
      _ = 240 * C * nG ^ 2 * Real.log M ^ (-(1 / 100 : ℝ)) := by ring
      _ ≤ C' * Real.log M ^ (-(1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hLpos.le

end

end GelfondSarnak.Morphic
