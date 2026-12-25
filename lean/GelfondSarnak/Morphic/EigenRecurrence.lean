import GelfondSarnak.Morphic.Components
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Dynamics.Ergodic.Function

/-!
# Eigenvalues along recurring copies (`d:rational-primes`, analytic part)

Paper, Appendix E, proof of Lemma `d:tile-centres`/`d:rational-primes`: "For every
cylinder `G` of radius `w`, the event `G = G ∘ T^{d_m}` has measure at least … a constant
`c > 0` independent of `w`. For an eigenfunction `F` of modulus one and eigenvalue `ξ`,
approximate by `G` in `L¹(ν)`. Integration on that event gives
`c |ξ^{d_m} − 1| ≤ 2 ‖F − G‖₁`, whence `ξ^{d_m} → 1`. If `ξ` has finite order, that order
divides every sufficiently late `d_m`."

This file proves exactly this deduction on the one-sided orbit closure
(`eventually_pow_copyDistance_eq_one`). The approximation of an eigenfunction by functions
of finitely many coordinates is Lévy's upward theorem (Mathlib) for the filtration of
prefix σ-algebras, whose supremum is the Borel σ-algebra because cylinders generate it.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The event that the window `[0,k)` reappears at distance `d`. -/
def copyEvent (k d : ℕ) : Set D.OrbitClosure := {x | ∀ i < k, x.1 i = x.1 (d + i)}

theorem measurableSet_copyEvent (k d : ℕ) : MeasurableSet (D.copyEvent k d) := by
  have : D.copyEvent k d = ⋂ i ∈ Finset.range k, {x : D.OrbitClosure | x.1 i = x.1 (d + i)} := by
    ext x; simp [copyEvent]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ =>
    measurableSet_eq_fun (D.measurable_coord i) (D.measurable_coord (d + i))

/-- The prefix of length `k`. -/
def pre (k : ℕ) (x : D.OrbitClosure) : Fin k → ℂ := fun i => x.1 i

theorem measurable_pre (k : ℕ) : Measurable (D.pre k) :=
  measurable_pi_iff.mpr fun i => D.measurable_coord i

/-- The filtration of prefix σ-algebras. -/
def prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace D.OrbitClosure) where
  seq k := MeasurableSpace.comap (D.pre k) inferInstance
  mono' k k' hkk' := by
    have hfac : D.pre k =
        (fun w : Fin k' → ℂ => fun i : Fin k => w (Fin.castLE hkk' i)) ∘ D.pre k' := rfl
    show MeasurableSpace.comap (D.pre k) _ ≤ MeasurableSpace.comap (D.pre k') _
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _).comap_le
  le' k := (D.measurable_pre k).comap_le

theorem iSup_prefixFiltration :
    (⨆ k, D.prefixFiltration k) = (inferInstance : MeasurableSpace D.OrbitClosure) := by
  apply le_antisymm (iSup_le D.prefixFiltration.le)
  refine (D.measurableSpace_eq_generateFrom_cyl).le.trans ?_
  refine MeasurableSpace.generateFrom_le fun S ⟨k, w, hS⟩ => ?_
  have hpre : S = D.pre k ⁻¹' {w} := by
    rw [hS]; ext x; simp [cyl, pre, funext_iff]
  have : MeasurableSet[D.prefixFiltration k] S := by
    rw [hpre]
    exact ⟨{w}, measurableSet_singleton w, rfl⟩
  exact le_iSup (fun k => D.prefixFiltration k) k S this

/-- A function measurable for the prefix σ-algebra of length `k` only depends on the prefix. -/
theorem eq_of_pre_eq {k : ℕ} {h : D.OrbitClosure → ℝ}
    (hh : StronglyMeasurable[D.prefixFiltration k] h) {x y : D.OrbitClosure}
    (hxy : D.pre k x = D.pre k y) : h x = h y := by
  have hm : Measurable[D.prefixFiltration k] h := hh.measurable
  obtain ⟨S', -, hS'⟩ := (MeasurableSpace.measurableSet_comap).mp
    (hm (measurableSet_singleton (h y)))
  have hy : y ∈ h ⁻¹' {h y} := rfl
  rw [← hS'] at hy
  have hx : x ∈ h ⁻¹' {h y} := by
    rw [← hS']
    show D.pre k x ∈ S'
    rw [hxy]
    exact hy
  exact hx

theorem pre_iterate_of_mem_copyEvent {k d : ℕ} {x : D.OrbitClosure} (hx : x ∈ D.copyEvent k d) :
    D.pre k (D.orbitShift^[d] x) = D.pre k x := by
  funext i
  simp only [pre, orbitShift_iterate_val, seqShift_iterate]
  rw [Nat.add_comm]
  exact (hx i i.2).symm

/-- Approximation of an integrable complex function by functions of a prefix, in `L¹`. -/
theorem exists_prefix_approx (μ : Measure D.OrbitClosure) [IsProbabilityMeasure μ]
    {f : D.OrbitClosure → ℂ} (hfm : StronglyMeasurable f) (hfi : Integrable f μ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (k : ℕ) (G : D.OrbitClosure → ℂ), Measurable G ∧
      (∀ x y, D.pre k x = D.pre k y → G x = G y) ∧ ∫⁻ x, ‖G x - f x‖ₑ ∂μ < δ := by
  set ℱ := D.prefixFiltration
  set u : D.OrbitClosure → ℝ := fun x => (f x).re
  set v : D.OrbitClosure → ℝ := fun x => (f x).im
  have hum : StronglyMeasurable u := Complex.continuous_re.comp_stronglyMeasurable hfm
  have hvm : StronglyMeasurable v := Complex.continuous_im.comp_stronglyMeasurable hfm
  have hui : Integrable u μ := hfi.re
  have hvi : Integrable v μ := hfi.im
  have hsup := D.iSup_prefixFiltration
  have hu := hui.tendsto_eLpNorm_condExp (ℱ := ℱ) (by rw [hsup]; exact hum)
  have hv := hvi.tendsto_eLpNorm_condExp (ℱ := ℱ) (by rw [hsup]; exact hvm)
  have hsum := hu.add hv
  rw [add_zero] at hsum
  obtain ⟨k, hk⟩ := (hsum.eventually (gt_mem_nhds hδ)).exists
  set cu := condExp (ℱ k) μ u
  set cv := condExp (ℱ k) μ v
  have hcu : StronglyMeasurable[ℱ k] cu := stronglyMeasurable_condExp
  have hcv : StronglyMeasurable[ℱ k] cv := stronglyMeasurable_condExp
  have hcum : Measurable cu := (hcu.mono (ℱ.le k)).measurable
  have hcvm : Measurable cv := (hcv.mono (ℱ.le k)).measurable
  refine ⟨k, fun x => (cu x : ℂ) + (cv x : ℂ) * Complex.I, ?_, ?_, ?_⟩
  · exact (Complex.measurable_ofReal.comp hcum).add
      ((Complex.measurable_ofReal.comp hcvm).mul_const _)
  · intro x y hxy
    simp only
    rw [D.eq_of_pre_eq hcu hxy, D.eq_of_pre_eq hcv hxy]
  · have hpt : ∀ x, ‖(cu x : ℂ) + (cv x : ℂ) * Complex.I - f x‖ₑ ≤
        ‖cu x - u x‖ₑ + ‖cv x - v x‖ₑ := by
      intro x
      have hfx : f x = (u x : ℂ) + (v x : ℂ) * Complex.I := (Complex.re_add_im (f x)).symm
      have heq : (cu x : ℂ) + (cv x : ℂ) * Complex.I - f x =
          ((cu x - u x : ℝ) : ℂ) + ((cv x - v x : ℝ) : ℂ) * Complex.I := by
        rw [hfx]; push_cast; ring
      rw [heq, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm (cu x - u x),
        ← ofReal_norm_eq_enorm (cv x - v x), ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    calc ∫⁻ x, ‖(cu x : ℂ) + (cv x : ℂ) * Complex.I - f x‖ₑ ∂μ
        ≤ ∫⁻ x, (‖cu x - u x‖ₑ + ‖cv x - v x‖ₑ) ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ‖cu x - u x‖ₑ ∂μ) + ∫⁻ x, ‖cv x - v x‖ₑ ∂μ :=
          lintegral_add_left (hcum.sub hum.measurable).enorm _
      _ = eLpNorm (cu - u) 1 μ + eLpNorm (cv - v) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_enorm ((hcum.sub hum.measurable).aestronglyMeasurable),
            eLpNorm_one_eq_lintegral_enorm ((hcvm.sub hvm.measurable).aestronglyMeasurable)]
          rfl
      _ < δ := hk

/-- Paper, proof of d:rational-primes: along distances `d_m` at which every window
reappears with probability at least `c > 0`, every eigenvalue of finite order satisfies
`ξ^{d_m} = 1` for all sufficiently large `m`. -/
theorem eventually_pow_eq_one_of_copies (μ : Measure D.OrbitClosure) [IsProbabilityMeasure μ]
    (herg : Ergodic D.orbitShift μ) {f : D.OrbitClosure → ℂ} {ξ : ℂ} (hf : MemLp f 2 μ)
    (hξ : ∃ q : ℕ, 1 ≤ q ∧ ξ ^ q = 1) (heig : ∀ᵐ x ∂μ, f (D.orbitShift x) = ξ * f x)
    (hne : ¬ (f =ᵐ[μ] 0)) (d : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hd : ∀ k, ∀ᶠ m in atTop, c ≤ μ.real (D.copyEvent k (d m))) :
    ∀ᶠ m in atTop, ξ ^ d m = 1 := by
  have hT := herg.toMeasurePreserving
  -- a strongly measurable version
  set fm := hf.aestronglyMeasurable.mk f with hfmdef
  have hffm : f =ᵐ[μ] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfms : StronglyMeasurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfmi : Integrable fm μ := ((hf.integrable one_le_two).congr hffm)
  have heigm : ∀ᵐ x ∂μ, fm (D.orbitShift x) = ξ * fm x := by
    have h1 := hT.quasiMeasurePreserving.ae_eq_comp hffm
    filter_upwards [heig, hffm, h1] with x hx h2 h3
    simp only [Function.comp_apply] at h3
    rw [← h3, ← h2]; exact hx
  have hnem : ¬ (fm =ᵐ[μ] 0) := fun h => hne (hffm.trans h)
  -- `|ξ| = 1`
  obtain ⟨q, hq, hξq⟩ := hξ
  have hξn : ‖ξ‖ = 1 := by
    have : ‖ξ‖ ^ q = 1 := by rw [← norm_pow, hξq, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
  -- `|fm|` is a.e. a positive constant `r`
  obtain ⟨r, hr⟩ := herg.ae_eq_const_of_ae_eq_comp_ae
    (g := fun x => ‖fm x‖) hfms.norm.aestronglyMeasurable (by
      filter_upwards [heigm] with x hx
      simp only [Function.comp_apply, hx, norm_mul, hξn, one_mul])
  have hrpos : 0 < r := by
    by_contra hle
    push Not at hle
    apply hnem
    filter_upwards [hr] with x hx
    simp only [Function.const_apply] at hx
    have : ‖fm x‖ = 0 := le_antisymm (hx ▸ hle) (norm_nonneg _)
    simpa using this
  -- `ξ^{d_m} → 1`
  have htend : Tendsto (fun m => ξ ^ d m) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * c * r / 2) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨k, G, hGm, hGc, hGapp⟩ := D.exists_prefix_approx μ hfms hfmi hδ
    filter_upwards [hd k] with m hm
    set E := D.copyEvent k (d m)
    have hE : MeasurableSet E := D.measurableSet_copyEvent k (d m)
    have hTd := hT.iterate (d m)
    -- upper bound
    have hup : ∫⁻ x in E, ‖fm (D.orbitShift^[d m] x) - fm x‖ₑ ∂μ ≤
        2 * ∫⁻ x, ‖G x - fm x‖ₑ ∂μ := by
      have hmeas : Measurable fun x => ‖G x - fm x‖ₑ := (hGm.sub hfms.measurable).enorm
      calc ∫⁻ x in E, ‖fm (D.orbitShift^[d m] x) - fm x‖ₑ ∂μ
          ≤ ∫⁻ x in E, (‖G (D.orbitShift^[d m] x) - fm (D.orbitShift^[d m] x)‖ₑ +
              ‖G x - fm x‖ₑ) ∂μ := by
            refine setLIntegral_mono ((hmeas.comp hTd.measurable).add hmeas) fun x hx => ?_
            have hGx : G (D.orbitShift^[d m] x) = G x :=
              hGc _ _ (D.pre_iterate_of_mem_copyEvent hx)
            calc ‖fm (D.orbitShift^[d m] x) - fm x‖ₑ
                = ‖(G (D.orbitShift^[d m] x) - fm (D.orbitShift^[d m] x)) * (-1) +
                    (G x - fm x)‖ₑ := by rw [hGx]; ring_nf
              _ ≤ _ := by
                refine (enorm_add_le _ _).trans ?_
                rw [enorm_mul, enorm_neg, enorm_one, mul_one]
        _ ≤ ∫⁻ x, (‖G (D.orbitShift^[d m] x) - fm (D.orbitShift^[d m] x)‖ₑ +
              ‖G x - fm x‖ₑ) ∂μ := setLIntegral_le_lintegral _ _
        _ = (∫⁻ x, ‖G (D.orbitShift^[d m] x) - fm (D.orbitShift^[d m] x)‖ₑ ∂μ) +
              ∫⁻ x, ‖G x - fm x‖ₑ ∂μ := lintegral_add_left (hmeas.comp hTd.measurable) _
        _ = 2 * ∫⁻ x, ‖G x - fm x‖ₑ ∂μ := by
            rw [hTd.lintegral_comp hmeas, two_mul]
    -- lower bound
    have hlow : ∫⁻ x in E, ‖fm (D.orbitShift^[d m] x) - fm x‖ₑ ∂μ =
        ENNReal.ofReal (‖ξ ^ d m - 1‖ * r) * μ E := by
      have hae : ∀ᵐ x ∂μ.restrict E,
          ‖fm (D.orbitShift^[d m] x) - fm x‖ₑ = ENNReal.ofReal (‖ξ ^ d m - 1‖ * r) := by
        refine ae_restrict_of_ae ?_
        filter_upwards [iterate_eigen_ae hT heigm (d m), hr] with x hx hxr
        simp only [Function.const_apply] at hxr
        rw [hx, show ξ ^ d m * fm x - fm x = (ξ ^ d m - 1) * fm x by ring, ← ofReal_norm,
          norm_mul, hxr]
      rw [lintegral_congr_ae hae, setLIntegral_const]
    -- comparison
    have hμE : ENNReal.ofReal c ≤ μ E := by
      rw [← ofReal_measureReal (measure_ne_top μ E)]
      exact ENNReal.ofReal_le_ofReal hm
    have hchain : ENNReal.ofReal (‖ξ ^ d m - 1‖ * r) * ENNReal.ofReal c <
        ENNReal.ofReal (ε * c * r) := by
      calc ENNReal.ofReal (‖ξ ^ d m - 1‖ * r) * ENNReal.ofReal c
          ≤ ENNReal.ofReal (‖ξ ^ d m - 1‖ * r) * μ E := by gcongr
        _ ≤ 2 * ∫⁻ x, ‖G x - fm x‖ₑ ∂μ := hlow ▸ hup
        _ < 2 * ENNReal.ofReal (ε * c * r / 2) := by
            rw [mul_comm 2, mul_comm 2]; exact ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top hGapp
        _ = ENNReal.ofReal (ε * c * r) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    rw [← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hchain
    rw [dist_eq_norm]
    have : ‖ξ ^ d m - 1‖ * (c * r) < ε * (c * r) := by nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  -- finitely many values
  have hfin : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq, hξq⟩
  set S := (Finset.range (orderOf ξ)).image fun n => ξ ^ n
  have hmem : ∀ n, ξ ^ n ∈ S := fun n => by
    refine Finset.mem_image.mpr ⟨n % orderOf ξ, Finset.mem_range.mpr
      (Nat.mod_lt _ hfin.orderOf_pos), pow_mod_orderOf ξ n⟩
  have hev : ∀ᶠ m in atTop, ∀ ζ ∈ S.filter (· ≠ 1), ξ ^ d m ≠ ζ := by
    rw [eventually_all_finset]
    intro ζ hζ
    exact htend.eventually_ne (Finset.mem_filter.mp hζ).2.symm
  filter_upwards [hev] with m hm
  by_contra h1
  exact hm (ξ ^ d m) (Finset.mem_filter.mpr ⟨hmem _, h1⟩) rfl

end MorphicPresentation

end

end GelfondSarnak.Morphic
