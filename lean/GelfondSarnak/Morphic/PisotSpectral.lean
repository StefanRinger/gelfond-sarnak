import GelfondSarnak.Morphic.PisotJoining
import GelfondSarnak.Morphic.PairLimits
import GelfondSarnak.Morphic.CyclicTuples
import GelfondSarnak.Morphic.ProgressionProjection

/-!
# The orbit-table norm of `d:pisot-pair` (piecewise trigonometric approximations)

Paper, proof of Theorem `d:pisot-pair`, paragraph after (d:orbit-table-norm): "Extend `Z` by
zero outside the sample and take a joint empirical limit of `(T^{Dpn}x_N, S^n Z)` … Lemma
d:spectral-transport with `a = Dp` bounds its first marginal by `Dpν`. In this joint system the
coordinate `z₀` satisfies `∏_{θ∈Θ_w}(U − e(θ)) z₀ = 0` … Hence `z₀` has pure point spectrum …
Hence `F − F_pp ⊥ z₀`."

Formalization. On one interval of the sample, `Z(n) = ∑_k A_k e(θ_k n)` is a function of the
rotation point `(e(θ_k n))_k` on the torus `Circle^m` (`rotPt`, `torusPoly`). The joint empirical
measures of `(T^{an}x, (e(θ_k n))_k)` over an interval (`trigEmp`) have limits `ρ` invariant
under `T^a × R_θ` (`R_θ` the rotation), with first marginal `≤ a ρ(X) ν` by unique ergodicity
(`le_smul_of_map_iterate_eq`). The coordinates `t ↦ t_k` are eigenfunctions of `R_θ`, and a vector
of `L²(ν)` orthogonal to all eigenvectors pairs to zero with them (`integral_perp_coord`, by the
twisted progression averages of `PisotJoining.lean`). Cauchy–Schwarz in `L²(ρ)` gives
`pp_trig_bound`: uniformly in the point, the interval and coefficients `|A_k| ≤ C`,
`|N⁻¹ ∑_{n∈[l,r)} F(T^{an}x) conj Z(n)| ≤ √a ‖F_pp‖₂ √((r−l)/N) √(N⁻¹ ∑_{n∈[l,r)} |Z(n)|²) + ε`
for large `N`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Rotation points and trigonometric polynomials -/

section Rotation

variable {m : ℕ}

theorem fourier_one_add_circle1 (α β : Circle1) :
    fourier (1 : ℤ) (α + β) = fourier (1 : ℤ) α * fourier (1 : ℤ) β := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- The rotation point `(θ_k n mod 1)_k` on the torus `Circle1^m`. -/
def rotPt (θ : Fin m → ℝ) (n : ℕ) : Fin m → Circle1 := fun k => ((θ k * n : ℝ) : Circle1)

/-- The rotation `R_θ` of the torus. -/
def rot (θ : Fin m → ℝ) (t : Fin m → Circle1) : Fin m → Circle1 :=
  fun k => ((θ k : ℝ) : Circle1) + t k

theorem rot_rotPt (θ : Fin m → ℝ) (n : ℕ) : rot θ (rotPt θ n) = rotPt θ (n + 1) := by
  funext k
  simp only [rot, rotPt, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

theorem continuous_rot (θ : Fin m → ℝ) : Continuous (rot θ) := by
  unfold rot
  exact continuous_pi fun k => by fun_prop

/-- A trigonometric polynomial with coefficients `A` evaluated at a torus point. -/
def torusPoly (A : Fin m → ℂ) (t : Fin m → Circle1) : ℂ := ∑ k, A k * fourier (1 : ℤ) (t k)

theorem torusPoly_rotPt (A : Fin m → ℂ) (θ : Fin m → ℝ) (n : ℕ) :
    torusPoly A (rotPt θ n) =
      ∑ k, A k * Complex.exp (2 * Real.pi * Complex.I * (θ k * n)) := by
  unfold torusPoly rotPt
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_coe_apply]
  congr 2
  push_cast
  ring

theorem continuous_torusPoly (A : Fin m → ℂ) : Continuous (torusPoly A) :=
  continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((fourier (1 : ℤ)).continuous.comp (continuous_apply k))

theorem continuous_torusPoly₂ :
    Continuous fun p : (Fin m → ℂ) × (Fin m → Circle1) => torusPoly p.1 p.2 := by
  unfold torusPoly
  exact continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_fst).mul
    ((fourier (1 : ℤ)).continuous.comp ((continuous_apply k).comp continuous_snd))

theorem norm_torusPoly_le (A : Fin m → ℂ) {C : ℝ} (hA : ∀ k, ‖A k‖ ≤ C) (t : Fin m → Circle1) :
    ‖torusPoly A t‖ ≤ m * C := by
  unfold torusPoly
  calc ‖∑ k, A k * fourier (1 : ℤ) (t k)‖ ≤ ∑ k, ‖A k * fourier (1 : ℤ) (t k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, C := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, norm_fourier_one, mul_one]
        exact hA k
    _ = m * C := by simp

end Rotation

/-! ### Pairing with eigen-coordinates in a joining with a rotation -/

section Eigen

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {m : ℕ}
  {ρ : Measure (X × (Fin m → Circle1))} {K : ℝ≥0∞}

theorem ae_fst_of_le' (hle : ρ.map Prod.fst ≤ K • ν) {p : X → Prop} (h : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ z ∂ρ, p z.1 :=
  ae_of_ae_map measurable_fst.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hle).ae_le h)

/-- Pullback `L²(ν) → L²(ρ)` along the first coordinate. -/
def pullX (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ρ :=
  (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst
    (measurable_fst.measurePreserving ρ)).toContinuousLinearMap.comp (lpRestrict hK h1)

theorem pullX_ae (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) (f : Lp ℂ 2 ν) :
    (pullX hK h1 f : X × (Fin m → Circle1) → ℂ) =ᵐ[ρ] fun z => (f : X → ℂ) z.1 := by
  have hfst : MeasurePreserving Prod.fst ρ (ρ.map Prod.fst) := measurable_fst.measurePreserving ρ
  have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h1 f) hfst
  have e2 := (lpRestrict_ae hK h1 f).comp_tendsto hfst.quasiMeasurePreserving.tendsto_ae
  exact e1.trans e2

theorem norm_lpRestrict_le {Z : Type*} [MeasurableSpace Z] {μ ν' : Measure Z} (hK : K ≠ ∞)
    (hle : μ ≤ K • ν') (f : Lp ℂ 2 ν') :
    ‖lpRestrict hK hle f‖ ≤ Real.sqrt K.toReal * ‖f‖ := by
  have hC : (K ^ (1 / (2 : ℝ≥0∞)).toReal).toReal = Real.sqrt K.toReal := by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hop : ‖lpRestrict hK hle‖ ≤ (K ^ (1 / (2 : ℝ≥0∞)).toReal).toReal := by
    unfold lpRestrict
    exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
  calc ‖lpRestrict hK hle f‖ ≤ ‖lpRestrict hK hle‖ * ‖f‖ := (lpRestrict hK hle).le_opNorm f
    _ ≤ (K ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖f‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _ = Real.sqrt K.toReal * ‖f‖ := by rw [hC]

theorem norm_pullX_le (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) (f : Lp ℂ 2 ν) :
    ‖pullX hK h1 f‖ ≤ Real.sqrt K.toReal * ‖f‖ := by
  unfold pullX
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map]
  exact norm_lpRestrict_le hK h1 f

variable [IsFiniteMeasure ρ]

theorem memLp_coord (k : Fin m) :
    MemLp (fun z : X × (Fin m → Circle1) => fourier (1 : ℤ) (z.2 k)) 2 ρ := by
  have hc : Continuous fun t : Fin m → Circle1 => fourier (1 : ℤ) (t k) :=
    (fourier (1 : ℤ)).continuous.comp (continuous_apply k)
  exact MemLp.of_bound (show Measurable (fun z : X × (Fin m → Circle1) => fourier (1 : ℤ) (z.2 k)) from
    hc.measurable.comp measurable_snd).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [norm_fourier_one])

theorem memLp_torusPoly (A : Fin m → ℂ) :
    MemLp (fun z : X × (Fin m → Circle1) => torusPoly A z.2) 2 ρ :=
  MemLp.of_bound (show Measurable (fun z : X × (Fin m → Circle1) => torusPoly A z.2) from
    (continuous_torusPoly A).measurable.comp measurable_snd).aestronglyMeasurable
    (m * ∑ k, ‖A k‖) (Eventually.of_forall fun z =>
      norm_torusPoly_le A (fun k => Finset.single_le_sum (f := fun k => ‖A k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) z.2)

/-- The eigen-coordinate `z ↦ e(t_k)` in `L²(ρ)`. -/
def coordLp (k : Fin m) : Lp ℂ 2 ρ := (memLp_coord (ρ := ρ) k).toLp _

/-- The trigonometric polynomial `z ↦ ∑_k A_k e(t_k)` in `L²(ρ)`. -/
def trigLp (A : Fin m → ℂ) : Lp ℂ 2 ρ := (memLp_torusPoly (ρ := ρ) A).toLp _

theorem inner_coordLp_pullX (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) (k : Fin m)
    (g : Lp ℂ 2 ν) {G : X → ℂ} (hg : (g : X → ℂ) =ᵐ[ν] G) :
    ⟪coordLp (ρ := ρ) k, pullX hK h1 g⟫_ℂ = ∫ z, G z.1 * conj (fourier (1 : ℤ) (z.2 k)) ∂ρ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [pullX_ae hK h1 g, MemLp.coeFn_toLp (memLp_coord (ρ := ρ) k),
    ae_fst_of_le' h1 hg] with z e1 e2 e3
  rw [coordLp, e1, e2, e3, RCLike.inner_apply, mul_comm]

theorem inner_trigLp_pullX (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) (A : Fin m → ℂ)
    (g : Lp ℂ 2 ν) {G : X → ℂ} (hg : (g : X → ℂ) =ᵐ[ν] G) :
    ⟪trigLp (ρ := ρ) A, pullX hK h1 g⟫_ℂ = ∫ z, G z.1 * conj (torusPoly A z.2) ∂ρ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [pullX_ae hK h1 g, MemLp.coeFn_toLp (memLp_torusPoly (ρ := ρ) A),
    ae_fst_of_le' h1 hg] with z e1 e2 e3
  rw [trigLp, e1, e2, e3, RCLike.inner_apply, mul_comm]

theorem inner_trigLp_eq_sum (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) (A : Fin m → ℂ)
    (g : Lp ℂ 2 ν) :
    ⟪trigLp (ρ := ρ) A, pullX hK h1 g⟫_ℂ =
      ∑ k, conj (A k) * ⟪coordLp (ρ := ρ) k, pullX hK h1 g⟫_ℂ := by
  rw [inner_trigLp_pullX hK h1 A g (Eventually.of_forall fun _ => rfl)]
  simp_rw [inner_coordLp_pullX hK h1 _ g (Eventually.of_forall fun _ => rfl)]
  have hint : ∀ k : Fin m, Integrable
      (fun z : X × (Fin m → Circle1) => (g : X → ℂ) z.1 * conj (fourier (1 : ℤ) (z.2 k))) ρ := by
    intro k
    refine (L2.integrable_inner (coordLp (ρ := ρ) k) (pullX hK h1 g)).congr ?_
    filter_upwards [pullX_ae hK h1 g, MemLp.coeFn_toLp (memLp_coord (ρ := ρ) k)] with z e1 e2
    rw [coordLp, e1, e2, RCLike.inner_apply, mul_comm]
  have e : ∀ k : Fin m, conj (A k) * ∫ z, (g : X → ℂ) z.1 * conj (fourier (1 : ℤ) (z.2 k)) ∂ρ =
      ∫ z, conj (A k) * ((g : X → ℂ) z.1 * conj (fourier (1 : ℤ) (z.2 k))) ∂ρ :=
    fun k => (integral_const_mul _ _).symm
  simp_rw [e]
  rw [← integral_finsetSum _ fun k _ => (hint k).const_mul (conj (A k))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [torusPoly, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Paper, proof of `d:pisot-pair` ("Hence `F − F_pp ⊥ z₀`"): in a finite measure on
`X × Circle1^m` invariant under `T^a × R_θ` with first marginal dominated by `ν`, a vector of
`L²(ν)` orthogonal to all eigenvectors of `T` pairs to zero with every eigen-coordinate
`e(t_k)` of the rotation. -/
theorem inner_coordLp_perp {T : X → X} (hν : MeasurePreserving T ν ν) {a : ℕ} (ha : 1 ≤ a)
    (θ : Fin m → ℝ) (hρ : MeasurePreserving (Prod.map (T^[a]) (rot θ)) ρ ρ)
    (hK : K ≠ ∞) (h1 : ρ.map Prod.fst ≤ K • ν) {h : Lp ℂ 2 ν}
    (hh : h ∈ (ppEigenspan (koopman hν))ᗮ) (k : Fin m) :
    ⟪coordLp (ρ := ρ) k, pullX hK h1 h⟫_ℂ = 0 := by
  set U := koopman hν with hUdef
  set J : Lp ℂ 2 ν → ℂ := fun g => ⟪coordLp (ρ := ρ) k, pullX hK h1 g⟫_ℂ with hJdef
  set κ : ℂ := fourier (1 : ℤ) ((θ k : ℝ) : Circle1) with hκdef
  have hκ : ‖κ‖ = 1 := norm_fourier_one _
  have hJs : ∀ (c : ℂ) g, J (c • g) = c * J g := by
    intro c g
    simp only [hJdef, map_smul, inner_smul_right]
  -- one step of the joining
  have hstep : ∀ g : Lp ℂ 2 ν, J g = conj κ * J ((⇑U)^[a] g) := by
    intro g
    simp only [hJdef]
    rw [inner_coordLp_pullX hK h1 k g (Eventually.of_forall fun _ => rfl),
      inner_coordLp_pullX hK h1 k ((⇑U)^[a] g) (koopman_iterate_ae_Lp hν g a)]
    set φ : X × (Fin m → Circle1) → ℂ := fun z => (g : X → ℂ) z.1 * conj (fourier (1 : ℤ) (z.2 k))
      with hφ
    have hint : Integrable φ ρ := by
      refine (L2.integrable_inner (coordLp (ρ := ρ) k) (pullX hK h1 g)).congr ?_
      filter_upwards [pullX_ae hK h1 g, MemLp.coeFn_toLp (memLp_coord (ρ := ρ) k)] with z e1 e2
      rw [coordLp, e1, e2, RCLike.inner_apply]
    have hmap := integral_map hρ.measurable.aemeasurable
      (f := φ) (by rw [hρ.map_eq]; exact hint.aestronglyMeasurable)
    rw [hρ.map_eq] at hmap
    rw [hmap, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hφ, Prod.map_fst, Prod.map_snd, Function.comp_apply]
    rw [show rot θ z.2 k = ((θ k : ℝ) : Circle1) + z.2 k from rfl, fourier_one_add_circle1, map_mul]
    ring
  have hiter : ∀ n : ℕ, J h = conj κ ^ n * J ((⇑U)^[a * n] h) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hstep ((⇑U)^[a * n] h), ← Function.iterate_add_apply,
        show a + a * n = a * (n + 1) by ring, pow_succ]
      ring
  set μ : ℂ := conj κ with hμdef
  have hμ : ‖μ‖ = 1 := by rw [hμdef, Complex.norm_conj, hκ]
  have hkey : ∀ N : ℕ, 1 ≤ N →
      J ((N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, μ ^ n • (⇑U)^[a * n] h) = J h := by
    intro N hN
    rw [hJs]
    have hsum : J (∑ n ∈ Finset.range N, μ ^ n • (⇑U)^[a * n] h) =
        ∑ n ∈ Finset.range N, J (μ ^ n • (⇑U)^[a * n] h) := by
      simp only [hJdef, map_sum, inner_sum]
    rw [hsum]
    simp only [hJs, ← hiter]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have hlim := tendsto_twisted_progression U hh hμ ha
  have hcont : Continuous J :=
    continuous_const.inner ((pullX hK h1).continuous)
  have h0 : J 0 = 0 := by simp [hJdef]
  have ht := (hcont.tendsto 0).comp hlim
  rw [h0] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hkey N hN).symm

end Eigen

/-! ### Joint empirical measures with the rotation -/

section Empirical

variable {P : MorphicPresentation} {m : ℕ}

/-- The joint empirical measure of `(T^{an}x, (θ_k n)_k)` over `n ∈ [l, r)`, normalized by `N`. -/
def trigEmp (a : ℕ) (θ : Fin m → ℝ) (x : P.OrbitClosure) (N l r : ℕ) :
    Measure (P.OrbitClosure × (Fin m → Circle1)) :=
  (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Ico l r, Measure.dirac (P.orbitShift^[a * n] x, rotPt θ n)

theorem integral_trigEmp (a : ℕ) (θ : Fin m → ℝ) (x : P.OrbitClosure) (N l r : ℕ)
    (f : (P.OrbitClosure × (Fin m → Circle1)) →ᵇ ℂ) :
    ∫ z, f z ∂(trigEmp a θ x N l r) =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Ico l r, f (P.orbitShift^[a * n] x, rotPt θ n) := by
  rw [trigEmp, integral_smul_measure, integral_finsetSum_measure (fun n _ => f.integrable _)]
  simp only [integral_dirac' _ _ f.continuous.stronglyMeasurable]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

theorem integral_trigEmp_of_continuous (a : ℕ) (θ : Fin m → ℝ) (x : P.OrbitClosure)
    (N l r : ℕ) {g : P.OrbitClosure × (Fin m → Circle1) → ℂ} (hg : Continuous g) :
    ∫ z, g z ∂(trigEmp a θ x N l r) =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Ico l r, g (P.orbitShift^[a * n] x, rotPt θ n) :=
  integral_trigEmp a θ x N l r (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)

theorem trigEmp_univ_le (a : ℕ) (θ : Fin m → ℝ) (x : P.OrbitClosure) {N l r : ℕ} (hN : 1 ≤ N)
    (hr : r ≤ N) : trigEmp a θ x N l r Set.univ ≤ 1 := by
  simp only [trigEmp, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  rw [ENNReal.inv_mul_le_iff (by exact_mod_cast (show N ≠ 0 by omega)) (ENNReal.natCast_ne_top _),
    mul_one]
  exact_mod_cast (show r - l ≤ N by omega)

end Empirical

/-! ### Limits of integrals along weakly convergent measures -/

section Limits

variable {Y Λ : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [TopologicalSpace Λ]

/-- Integrals of a jointly continuous family `G p` against measures of mass `≤ 1` converging
against bounded continuous functions, along convergent parameters `p_j → p̄`. -/
theorem tendsto_integral_of_param {μ : ℕ → Measure Y} (hμ : ∀ j, μ j Set.univ ≤ 1)
    {ρ : Measure Y}
    (hlim : ∀ f : Y →ᵇ ℂ, Tendsto (fun j => ∫ y, f y ∂(μ j)) atTop (𝓝 (∫ y, f y ∂ρ)))
    {G : Λ → Y → ℂ} (hG : Continuous (Function.uncurry G)) {A : ℕ → Λ} {Ā : Λ}
    (hA : Tendsto A atTop (𝓝 Ā)) :
    Tendsto (fun j => ∫ y, G (A j) y ∂(μ j)) atTop (𝓝 (∫ y, G Ā y ∂ρ)) := by
  have hfin : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    ⟨lt_of_le_of_lt (hμ j) ENNReal.one_lt_top⟩
  have hGc : ∀ p, Continuous (G p) := fun p =>
    hG.comp (Continuous.prodMk continuous_const continuous_id)
  set g : Λ → C(Y, ℂ) := fun p => ⟨G p, hGc p⟩ with hgdef
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g hG
  have hgA : Tendsto (fun j => g (A j)) atTop (𝓝 (g Ā)) := (hg.tendsto Ā).comp hA
  have h1 : Tendsto (fun j => ∫ y, G Ā y ∂(μ j)) atTop (𝓝 (∫ y, G Ā y ∂ρ)) :=
    hlim (BoundedContinuousFunction.mkOfCompact (g Ā))
  have h2 : Tendsto (fun j => ∫ y, G (A j) y ∂(μ j) - ∫ y, G Ā y ∂(μ j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (tendsto_iff_dist_tendsto_zero.mp hgA)
    have := hfin j
    rw [← integral_sub (integrable_of_continuous_compact _ (hGc _))
      (integrable_of_continuous_compact _ (hGc _))]
    refine (norm_integral_le_of_norm_le_const (C := dist (g (A j)) (g Ā))
      (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := g (A j)) (g := g Ā) y
    · have hr : (μ j).real Set.univ ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ j)
      calc dist (g (A j)) (g Ā) * (μ j).real Set.univ ≤ dist (g (A j)) (g Ā) * 1 :=
            mul_le_mul_of_nonneg_left hr dist_nonneg
        _ = _ := mul_one _
  have h3 := h2.add h1
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

theorem tendsto_of_tendsto_ofReal {u : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun j => (u j : ℂ)) atTop (𝓝 (v : ℂ))) : Tendsto u atTop (𝓝 v) := by
  have h' := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def] using h'

end Limits

/-! ### The bound for piecewise trigonometric approximations -/

section Bound

variable {P : MorphicPresentation} {m : ℕ}

theorem sum_Ico_telescope {M : Type*} [AddCommGroup M] (f : ℕ → M) {l r : ℕ} (hlr : l ≤ r) :
    ∑ n ∈ Finset.Ico l r, (f (n + 1) - f n) = f r - f l := by
  rw [Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub (fun i => f (l + i)) (r - l)
  rw [show l + (r - l) = r by omega, add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show l + i + 1 = l + (i + 1) by ring]

/-- Paper, proof of `d:pisot-pair`, (d:orbit-table-norm) and the following paragraph: for a
uniquely ergodic `T` with invariant probability `ν`, uniformly in the point, the interval
`[l, r) ⊆ [0, N)` and coefficients `|A_k| ≤ C`, the correlation of `F(T^{an}x)` with the
trigonometric polynomial `Z(n) = ∑_k A_k e(θ_k n)` is bounded by
`√a ‖F_pp‖₂ √((r − l)/N) √(N⁻¹ ∑_{n∈[l,r)} |Z(n)|²) + ε` for large `N`. -/
theorem pp_trig_bound {ν : Measure P.OrbitClosure} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving P.orbitShift ν ν)
    (hUE : ∀ μ : Measure P.OrbitClosure, IsProbabilityMeasure μ → μ.map P.orbitShift = μ → μ = ν)
    {a : ℕ} (ha : 1 ≤ a) (θ : Fin m → ℝ) (F : C(P.OrbitClosure, ℂ)) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : P.OrbitClosure, ∀ l r : ℕ, l ≤ r → r ≤ N →
      ∀ A : Fin m → ℂ, (∀ k, ‖A k‖ ≤ C) →
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Ico l r,
            F (P.orbitShift^[a * n] x) * conj (torusPoly A (rotPt θ n))‖ ≤
          Real.sqrt a * ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F)‖ *
            Real.sqrt ((N : ℝ)⁻¹ * ((r - l : ℕ) : ℝ)) *
            Real.sqrt ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico l r, ‖torusPoly A (rotPt θ n)‖ ^ 2) + ε := by
  set T := P.orbitShift with hTdef
  have hT : Continuous T := P.continuous_orbitShift
  set f := ContinuousMap.toLp 2 ν ℂ F with hfdef
  set c := Real.sqrt a * ‖ppProjection (koopman hν) f‖ with hcdef
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ0, hφ0, hφ0P⟩ := extraction_of_frequently_atTop hcon
  have hbad : ∀ j, ∃ x : P.OrbitClosure, ∃ l r : ℕ, l ≤ r ∧ r ≤ φ0 j ∧ ∃ A : Fin m → ℂ,
      (∀ k, ‖A k‖ ≤ C) ∧
      c * Real.sqrt ((φ0 j : ℝ)⁻¹ * ((r - l : ℕ) : ℝ)) *
          Real.sqrt ((φ0 j : ℝ)⁻¹ * ∑ n ∈ Finset.Ico l r, ‖torusPoly A (rotPt θ n)‖ ^ 2) + ε <
        ‖((φ0 j : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico l r,
            F (T^[a * n] x) * conj (torusPoly A (rotPt θ n))‖ := by
    intro j
    have h := hφ0P j
    push Not at h
    obtain ⟨x, l, r, hlr, hr, A, hA, hlt⟩ := h
    exact ⟨x, l, r, hlr, hr, A, hA, hlt⟩
  choose x l r hlr hr A hA hlt using hbad
  have hN1 : ∀ j, 1 ≤ φ0 (j + 1) := fun j => le_trans (Nat.le_add_left 1 j) (hφ0.id_le (j + 1))
  -- extraction of the coefficients
  have hAb : Bornology.IsBounded {A' : Fin m → ℂ | ∀ k, ‖A' k‖ ≤ C} := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℂ)) (r := max C 0)).subset ?_
    intro A' hA'
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun k =>
      (hA' k).trans (le_max_left _ _)
  obtain ⟨Ā, -, ψ1, hψ1, hAlim⟩ := tendsto_subseq_of_bounded hAb (x := fun j => A (j + 1))
    (fun j => hA (j + 1))
  -- extraction of the measures
  set μ : ℕ → Measure (P.OrbitClosure × (Fin m → Circle1)) := fun j =>
    trigEmp a θ (x (ψ1 j + 1)) (φ0 (ψ1 j + 1)) (l (ψ1 j + 1)) (r (ψ1 j + 1)) with hμdef
  obtain ⟨ψ2, hψ2, ρ, hρfin, hρlim⟩ := exists_subseq_tendsto_finiteMeasure isCompact_univ μ
    (fun j => trigEmp_univ_le a θ _ (hN1 _) (hr _)) (fun j => by simp)
  have := hρfin
  set i : ℕ → ℕ := fun j => ψ1 (ψ2 j) + 1 with hidef
  have hi : StrictMono i := fun j j' h => Nat.add_lt_add_right (hψ1 (hψ2 h)) 1
  have hNi : Tendsto (fun j => ((φ0 (i j) : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (hφ0.comp hi).tendsto_atTop)
  have hAi : Tendsto (fun j => A (i j)) atTop (𝓝 Ā) := hAlim.comp hψ2.tendsto_atTop
  have hμ1 : ∀ j, μ (ψ2 j) Set.univ ≤ 1 := fun j => trigEmp_univ_le a θ _ (hN1 _) (hr _)
  have hμeq : ∀ j, μ (ψ2 j) = trigEmp a θ (x (i j)) (φ0 (i j)) (l (i j)) (r (i j)) :=
    fun j => rfl
  -- (S) the correlations converge
  have hS : Tendsto (fun j => ((φ0 (i j) : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (l (i j)) (r (i j)),
      F (T^[a * n] (x (i j))) * conj (torusPoly (A (i j)) (rotPt θ n))) atTop
      (𝓝 (∫ z, F z.1 * conj (torusPoly Ā z.2) ∂ρ)) := by
    have hG : Continuous (Function.uncurry fun (A' : Fin m → ℂ)
        (z : P.OrbitClosure × (Fin m → Circle1)) => F z.1 * conj (torusPoly A' z.2)) := by
      show Continuous fun p : (Fin m → ℂ) × (P.OrbitClosure × (Fin m → Circle1)) =>
        F p.2.1 * conj (torusPoly p.1 p.2.2)
      exact (F.continuous.comp (continuous_fst.comp continuous_snd)).mul
        (Complex.continuous_conj.comp (continuous_torusPoly₂.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    refine (tendsto_integral_of_param (μ := fun j => μ (ψ2 j)) hμ1 hρlim hG hAi).congr
      fun j => ?_
    have hgc : Continuous fun z : P.OrbitClosure × (Fin m → Circle1) =>
        F z.1 * conj (torusPoly (A (i j)) z.2) :=
      (F.continuous.comp continuous_fst).mul
        (Complex.continuous_conj.comp ((continuous_torusPoly (A (i j))).comp continuous_snd))
    rw [hμeq j, integral_trigEmp_of_continuous a θ _ _ _ _ hgc]
  -- (M) the masses converge
  have hM : Tendsto (fun j => ((φ0 (i j) : ℕ) : ℝ)⁻¹ * ((r (i j) - l (i j) : ℕ) : ℝ)) atTop
      (𝓝 (ρ.real Set.univ)) := by
    have h := hρlim (BoundedContinuousFunction.const _ (1 : ℂ))
    have e1 : ∫ z, (BoundedContinuousFunction.const (P.OrbitClosure × (Fin m → Circle1))
        (1 : ℂ)) z ∂ρ = ((ρ.real Set.univ : ℝ) : ℂ) := by
      simp [integral_const]
    rw [e1] at h
    refine tendsto_of_tendsto_ofReal (h.congr fun j => ?_)
    rw [hμeq j, integral_trigEmp]
    simp [Finset.sum_const, Nat.card_Ico]
  -- (Φ) the square means converge
  have hΦ : Tendsto (fun j => ((φ0 (i j) : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Ico (l (i j)) (r (i j)),
      ‖torusPoly (A (i j)) (rotPt θ n)‖ ^ 2) atTop (𝓝 (∫ z, ‖torusPoly Ā z.2‖ ^ 2 ∂ρ)) := by
    have hG : Continuous (Function.uncurry fun (A' : Fin m → ℂ)
        (z : P.OrbitClosure × (Fin m → Circle1)) => ((‖torusPoly A' z.2‖ ^ 2 : ℝ) : ℂ)) := by
      show Continuous fun p : (Fin m → ℂ) × (P.OrbitClosure × (Fin m → Circle1)) =>
        ((‖torusPoly p.1 p.2.2‖ ^ 2 : ℝ) : ℂ)
      exact Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_torusPoly₂.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).pow 2)
    have h : Tendsto (fun j => ∫ z, ((‖torusPoly (A (i j)) z.2‖ ^ 2 : ℝ) : ℂ) ∂(μ (ψ2 j))) atTop
        (𝓝 (∫ z, ((‖torusPoly Ā z.2‖ ^ 2 : ℝ) : ℂ) ∂ρ)) :=
      tendsto_integral_of_param (μ := fun j => μ (ψ2 j)) hμ1 hρlim hG hAi
    rw [integral_complex_ofReal] at h
    refine tendsto_of_tendsto_ofReal (h.congr fun j => ?_)
    have hgc : Continuous fun z : P.OrbitClosure × (Fin m → Circle1) =>
        ((‖torusPoly (A (i j)) z.2‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_norm.comp
        ((continuous_torusPoly (A (i j))).comp continuous_snd)).pow 2)
    rw [hμeq j, integral_trigEmp_of_continuous a θ _ _ _ _ hgc]
    push_cast
    rfl
  -- (e) invariance of the limit under `T^a × R_θ`
  set R := Prod.map (T^[a]) (rot θ) with hRdef
  have hRc : Continuous R := (hT.iterate a).prodMap (continuous_rot θ)
  have hRpt : ∀ (y : P.OrbitClosure) (n : ℕ),
      R (T^[a * n] y, rotPt θ n) = (T^[a * (n + 1)] y, rotPt θ (n + 1)) := by
    intro y n
    rw [hRdef, Prod.map_apply, rot_rotPt, ← Function.iterate_add_apply,
      show a + a * n = a * (n + 1) by ring]
  have hρinv : MeasurePreserving R ρ ρ := by
    refine measurePreserving_of_forall_integral_comp_eq hRc fun f => ?_
    have h1 := hρlim (f.compContinuous ⟨R, hRc⟩)
    have h2 := hρlim f
    have h3 : Tendsto (fun j => ∫ z, (f.compContinuous ⟨R, hRc⟩) z ∂(μ (ψ2 j)) -
        ∫ z, f z ∂(μ (ψ2 j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun j => ((φ0 (i j) : ℕ) : ℝ)⁻¹ * (2 * ‖f‖)) atTop (𝓝 0) := by
        simpa using hNi.mul_const (2 * ‖f‖)
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hb
      rw [hμeq j, integral_trigEmp, integral_trigEmp, ← mul_sub, ← Finset.sum_sub_distrib]
      have hpt : ∀ n, (f.compContinuous ⟨R, hRc⟩) (P.orbitShift^[a * n] (x (i j)), rotPt θ n) =
          f (P.orbitShift^[a * (n + 1)] (x (i j)), rotPt θ (n + 1)) :=
        fun n => congrArg f (hRpt _ n)
      rw [Finset.sum_congr rfl fun n _ => by rw [hpt n]]
      have htel := sum_Ico_telescope (fun n => f (P.orbitShift^[a * n] (x (i j)), rotPt θ n))
        (hlr (i j))
      rw [htel, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      calc _ ≤ ‖f (T^[a * r (i j)] (x (i j)), rotPt θ (r (i j)))‖ +
            ‖f (T^[a * l (i j)] (x (i j)), rotPt θ (l (i j)))‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
    have h4 := tendsto_nhds_unique (h1.sub h2) h3
    exact sub_eq_zero.mp h4
  -- (f) the first marginal is dominated by `a ρ(X) ν`
  have hmapfst : (ρ.map Prod.fst).map (T^[a]) = ρ.map Prod.fst := by
    rw [Measure.map_map (hT.iterate a).measurable measurable_fst]
    have e : (T^[a]) ∘ Prod.fst = Prod.fst ∘ R := rfl
    rw [e, ← Measure.map_map measurable_fst hRc.measurable, hρinv.map_eq]
  have hle := le_smul_of_map_iterate_eq hT.measurable hUE ha (ρ.map Prod.fst) hmapfst
  set K : ℝ≥0∞ := (a : ℝ≥0∞) * (ρ.map Prod.fst) Set.univ with hKdef
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) (measure_ne_top _ _)
  have hKr : K.toReal = a * ρ.real Set.univ := by
    rw [hKdef, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measureReal_def]
  -- (g) only the discrete part of `F` pairs with the eigen-coordinates
  set fpp := ppProjection (koopman hν) f with hfpp
  have hperp : f - fpp ∈ (ppEigenspan (koopman hν))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal f
  have hSbar : ∫ z, F z.1 * conj (torusPoly Ā z.2) ∂ρ = ⟪trigLp (ρ := ρ) Ā, pullX hK hle fpp⟫_ℂ := by
    rw [← inner_trigLp_pullX hK hle Ā f (ContinuousMap.coeFn_toLp ν F)]
    have h0 : ⟪trigLp (ρ := ρ) Ā, pullX hK hle (f - fpp)⟫_ℂ = 0 := by
      rw [inner_trigLp_eq_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [inner_coordLp_perp hν ha θ hρinv hK hle hperp k, mul_zero]
    rw [map_sub, inner_sub_right, sub_eq_zero] at h0
    exact h0
  -- (h) Cauchy–Schwarz in `L²(ρ)`
  have hnormtrig : ‖trigLp (ρ := ρ) Ā‖ = Real.sqrt (∫ z, ‖torusPoly Ā z.2‖ ^ 2 ∂ρ) := by
    rw [← Real.sqrt_sq (norm_nonneg (trigLp (ρ := ρ) Ā)), norm_sq_L2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_torusPoly (ρ := ρ) Ā)] with z hz
    rw [trigLp, hz]
  have hnormpull : ‖pullX hK hle fpp‖ ≤ Real.sqrt a * Real.sqrt (ρ.real Set.univ) * ‖fpp‖ := by
    refine (norm_pullX_le hK hle fpp).trans (le_of_eq ?_)
    rw [hKr, Real.sqrt_mul (Nat.cast_nonneg a)]
  have hbound : ‖∫ z, F z.1 * conj (torusPoly Ā z.2) ∂ρ‖ ≤
      c * Real.sqrt (ρ.real Set.univ) * Real.sqrt (∫ z, ‖torusPoly Ā z.2‖ ^ 2 ∂ρ) := by
    rw [hSbar]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hnormtrig]
    calc _ ≤ Real.sqrt (∫ z, ‖torusPoly Ā z.2‖ ^ 2 ∂ρ) *
          (Real.sqrt a * Real.sqrt (ρ.real Set.univ) * ‖fpp‖) :=
          mul_le_mul_of_nonneg_left hnormpull (Real.sqrt_nonneg _)
      _ = _ := by rw [hcdef]; ring
  -- (d) pass to the limit in the strict inequality
  have hlim_lhs : Tendsto (fun j => c * Real.sqrt (((φ0 (i j) : ℕ) : ℝ)⁻¹ *
      ((r (i j) - l (i j) : ℕ) : ℝ)) * Real.sqrt (((φ0 (i j) : ℕ) : ℝ)⁻¹ *
      ∑ n ∈ Finset.Ico (l (i j)) (r (i j)), ‖torusPoly (A (i j)) (rotPt θ n)‖ ^ 2) + ε) atTop
      (𝓝 (c * Real.sqrt (ρ.real Set.univ) * Real.sqrt (∫ z, ‖torusPoly Ā z.2‖ ^ 2 ∂ρ) + ε)) :=
    ((hM.sqrt.const_mul c).mul hΦ.sqrt).add_const ε
  have hfin := le_of_tendsto_of_tendsto' hlim_lhs hS.norm fun j => (hlt (i j)).le
  linarith

end Bound

end

end GelfondSarnak.Morphic
