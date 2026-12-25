import GelfondSarnak.Morphic.PairIntegral
import GelfondSarnak.Morphic.CrossType
import GelfondSarnak.Morphic.RationalIntertwine
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The joining identity of `d:pisot-pair` from its one-sided averaged bound

Paper, end of the proof of Theorem `d:pisot-pair`: "Integrate under an invariant
joining. The marginal bounds `Dpν, Dqν` … extend the estimate in `L²` and kill the first
continuous part. The same lemma, with `a = Dp, Dq`, makes `F_pp(x)` orthogonal to
`(G − G_pp)(y)`. This proves (d:pisot-joining); interchange the coordinates for `q > p`."

Formalization.
* `PisotPairBound` is the bound proved before this paragraph, for `p > q`:
  `limsup_N sup_{x,y} |N⁻¹ ∑_{n<N} F(T^{Dpn}x) conj G(T^{Dqn}y)| ≤ D √(pq) ‖F_pp‖₂ ‖G‖₂`
  for continuous `F, G`. It is the one-sided form of (d:pisot-pair-bound).
* The `L²` extension (`joinPair_bound_pp`) is that of `acPairsVanish_of_avg_bound`.
* Orthogonality of `F_pp(x)` and `(G − G_pp)(y)` (`pairing_pp_perp`) is proved by the mean
  ergodic theorem: an eigenvector `u` with `Uu = κu` pairs with `v` as with the averages
  `N⁻¹ ∑ conj(κ)^{an} U^{bn} v`, and these tend to zero for `v ⊥` eigenvectors
  (`tendsto_twisted_progression`, splitting the progression `bn` by the `b`-th roots of
  unity into ordinary Birkhoff averages of `ζ U`).
* `pisotPair_of` assembles Theorem `d:pisot-pair` from `PisotPairBound`.

`PisotPairBound` is the bound (d:pisot-pair-bound) of the theorem itself in one-sided form;
this file proves only the passage from the bound to the joining identity.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Twisted progression averages of vectors orthogonal to all eigenvectors -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_fourier_eq {c : ℂ} (hc : ‖c‖ = 1) : ∃ α : Circle1, fourier (1 : ℤ) α = c := by
  refine ⟨((Complex.arg c / (2 * Real.pi) : ℝ) : Circle1), ?_⟩
  rw [fourier_coe_apply]
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  have e : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((Complex.arg c / (2 * Real.pi) : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ)) = (Complex.arg c : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [e, h]

omit [CompleteSpace H] in
/-- Fixed vectors of `c • U`, `‖c‖ = 1`, are eigenvectors of `U`. -/
theorem fixed_mem_ppEigenspan (U : H →ₗᵢ[ℂ] H) {c : ℂ} (hc : ‖c‖ = 1) {w : H}
    (hw : c • U w = w) : w ∈ ppEigenspan U := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨α, hα⟩ := exists_fourier_eq (c := c⁻¹) (by rw [norm_inv, hc, inv_one])
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, ?_⟩)
  rw [hα]
  calc U w = c⁻¹ • (c • U w) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = c⁻¹ • w := by rw [hw]

omit [CompleteSpace H] in
theorem iterate_smul_isometry (U : H →ₗᵢ[ℂ] H) (c : ℂ) (m : ℕ) (v : H) :
    (⇑(c • U.toContinuousLinearMap))^[m] v = c ^ m • (⇑U)^[m] v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.map_smul, smul_smul, pow_succ]
    rw [mul_comm c]

/-- Birkhoff averages of `c • U`, `‖c‖ = 1`, tend to zero on vectors orthogonal to all
eigenvectors (von Neumann's mean ergodic theorem). -/
theorem tendsto_birkhoffAverage_perp (U : H →ₗᵢ[ℂ] H) {v : H} (hv : v ∈ (ppEigenspan U)ᗮ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    Tendsto (birkhoffAverage ℂ (⇑(c • U.toContinuousLinearMap)) _root_.id · v) atTop
      (𝓝 0) := by
  set V : H →L[ℂ] H := c • U.toContinuousLinearMap with hVdef
  have hV : ‖V‖ ≤ 1 := by
    calc ‖V‖ = ‖c • U.toContinuousLinearMap‖ := rfl
      _ ≤ ‖c‖ * ‖U.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ 1 * 1 := by
        rw [hc]
        exact mul_le_mul_of_nonneg_left (LinearIsometry.norm_toContinuousLinearMap_le U)
          zero_le_one
      _ = 1 := one_mul 1
  have h := V.tendsto_birkhoffAverage_orthogonalProjection hV v
  have h0 : (V.eqLocus (1 : H →L[ℂ] H)).orthogonalProjectionOnto v = 0 := by
    refine Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ?_
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : c • U w = w := hw
    exact Submodule.inner_right_of_mem_orthogonal (fixed_mem_ppEigenspan U hc hw') hv
  rw [h0] at h
  simpa using h

theorem sum_range_mul_dvd {M : Type*} [AddCommMonoid M] (f : ℕ → M) {b : ℕ} (hb : 1 ≤ b)
    (N : ℕ) :
    ∑ m ∈ Finset.range (b * N), (if b ∣ m then f m else 0) =
      ∑ n ∈ Finset.range N, f (b * n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show b * (N + 1) = b * N + b by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ]
    congr 1
    obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro r hr
      rw [Finset.mem_range] at hr
      have : ¬ (b' + 1) ∣ (b' + 1) * N + (r + 1) := by
        intro hd
        have h2 := (Nat.dvd_add_right (Dvd.intro N rfl)).mp hd
        have h3 := Nat.le_of_dvd (by omega) h2
        omega
      simp [this]

/-- Paper, end of the proof of d:pisot-pair (the lemma behind "makes `F_pp(x)` orthogonal
to `(G − G_pp)(y)`"): for `v` orthogonal to all eigenvectors of `U`, `‖μ‖ = 1` and
`b ≥ 1`, the twisted progression averages `N⁻¹ ∑_{n<N} μ^n U^{bn} v` tend to zero. -/
theorem tendsto_twisted_progression (U : H →ₗᵢ[ℂ] H) {v : H} (hv : v ∈ (ppEigenspan U)ᗮ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, μ ^ n • (⇑U)^[b * n] v) atTop
      (𝓝 0) := by
  obtain ⟨c, hcμ⟩ := IsAlgClosed.exists_pow_nat_eq μ (show 0 < b by omega)
  have hc : ‖c‖ = 1 := by
    have : ‖c‖ ^ b = 1 := by rw [← norm_pow, hcμ, hμ]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / b) with hωdef
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b (by omega)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hωn : ∀ j : ℕ, ‖ω ^ j * c‖ = 1 := by
    intro j
    rw [norm_mul, norm_pow, hω1, one_pow, one_mul, hc]
  have hj : ∀ j ∈ Finset.range b, Tendsto (fun N : ℕ =>
      birkhoffAverage ℂ (⇑((ω ^ j * c) • U.toContinuousLinearMap)) _root_.id (b * N) v)
      atTop (𝓝 0) := fun j _ =>
    (tendsto_birkhoffAverage_perp U hv (hωn j)).comp
      (tendsto_id.const_mul_atTop' (show 0 < b by omega))
  have hsum := tendsto_finsetSum (Finset.range b) hj
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  -- the roots of unity split the progression
  have hroot : ∀ m : ℕ, ∑ j ∈ Finset.range b, (ω ^ j) ^ m = if b ∣ m then (b : ℂ) else 0 := by
    intro m
    split_ifs with hd
    · obtain ⟨l, rfl⟩ := hd
      have : ∀ j, (ω ^ j) ^ (b * l) = 1 := fun j => by
        rw [← pow_mul, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one, one_pow, one_pow]
      simp [this]
    · have hne : ω ^ m ≠ 1 := fun h => hd (hω.pow_eq_one_iff_dvd m |>.mp h)
      have : ∑ j ∈ Finset.range b, (ω ^ j) ^ m = ∑ j ∈ Finset.range b, (ω ^ m) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [this, geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
        zero_div]
  simp only [birkhoffAverage, birkhoffSum, id, iterate_smul_isometry]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [mul_pow, mul_smul, ← Finset.sum_smul, hroot]
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have e1 : ∀ m : ℕ, (if b ∣ m then (b : ℂ) else 0) • c ^ m • (⇑U)^[m] v =
      if b ∣ m then (b : ℂ) • c ^ m • (⇑U)^[m] v else 0 := by
    intro m
    split_ifs <;> simp
  simp_rw [e1]
  rw [sum_range_mul_dvd (fun m => (b : ℂ) • c ^ m • (⇑U)^[m] v) hb N, ← Finset.smul_sum,
    smul_smul]
  have e2 : ∀ n : ℕ, c ^ (b * n) • (⇑U)^[b * n] v = μ ^ n • (⇑U)^[b * n] v := by
    intro n
    rw [pow_mul, hcμ]
  simp_rw [e2]
  congr 1
  push_cast
  field_simp

end Hilbert

/-! ### Pairings in a dominated joining -/

section Joining

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {τ : Measure (X × X)} {K : ℝ≥0∞}

/-- Pullback `L²(ν) → L²(τ)` along the first coordinate, for `τ.map fst ≤ K ν`. -/
def dPullFst (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 τ :=
  (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (measurable_fst.measurePreserving τ)).toContinuousLinearMap.comp
    (lpRestrict hK h1)

/-- Pullback `L²(ν) → L²(τ)` along the second coordinate, for `τ.map snd ≤ K ν`. -/
def dPullSnd (hK : K ≠ ∞) (h2 : τ.map Prod.snd ≤ K • ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 τ :=
  (Lp.compMeasurePreservingₗᵢ ℂ Prod.snd (measurable_snd.measurePreserving τ)).toContinuousLinearMap.comp
    (lpRestrict hK h2)

theorem dPullFst_ae (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (f : Lp ℂ 2 ν) :
    (dPullFst hK h1 f : X × X → ℂ) =ᵐ[τ] fun z => (f : X → ℂ) z.1 := by
  have hfst : MeasurePreserving Prod.fst τ (τ.map Prod.fst) := measurable_fst.measurePreserving τ
  have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h1 f) hfst
  have e2 := (lpRestrict_ae hK h1 f).comp_tendsto hfst.quasiMeasurePreserving.tendsto_ae
  exact e1.trans e2

theorem dPullSnd_ae (hK : K ≠ ∞) (h2 : τ.map Prod.snd ≤ K • ν) (f : Lp ℂ 2 ν) :
    (dPullSnd hK h2 f : X × X → ℂ) =ᵐ[τ] fun z => (f : X → ℂ) z.2 := by
  have hsnd : MeasurePreserving Prod.snd τ (τ.map Prod.snd) := measurable_snd.measurePreserving τ
  have e1 := Lp.coeFn_compMeasurePreserving (lpRestrict hK h2 f) hsnd
  have e2 := (lpRestrict_ae hK h2 f).comp_tendsto hsnd.quasiMeasurePreserving.tendsto_ae
  exact e1.trans e2

/-- The pairing `(f, g) ↦ ∫ f(x) conj g(y) dτ` on `L²(ν) × L²(ν)`. -/
def joinPair (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    (f g : Lp ℂ 2 ν) : ℂ :=
  ⟪dPullSnd hK h2 g, dPullFst hK h1 f⟫_ℂ

theorem joinPair_eq_integral (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) {F' G' : X → ℂ} {f g : Lp ℂ 2 ν} (hf : (f : X → ℂ) =ᵐ[ν] F')
    (hg : (g : X → ℂ) =ᵐ[ν] G') :
    joinPair hK h1 h2 f g = ∫ z, F' z.1 * conj (G' z.2) ∂τ := by
  unfold joinPair
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [dPullFst_ae hK h1 f, dPullSnd_ae hK h2 g, ae_fst_of_le h1 hf,
    ae_snd_of_le h2 hg] with z e1 e2 e3 e4
  rw [e1, e2, e3, e4, RCLike.inner_apply, mul_comm]

theorem continuous_joinPair (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) :
    Continuous fun p : Lp ℂ 2 ν × Lp ℂ 2 ν => joinPair hK h1 h2 p.1 p.2 :=
  continuous_inner.comp (((dPullSnd hK h2).continuous.comp continuous_snd).prodMk
    ((dPullFst hK h1).continuous.comp continuous_fst))

theorem joinPair_smul_left (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) (c : ℂ) (f g : Lp ℂ 2 ν) :
    joinPair hK h1 h2 (c • f) g = c * joinPair hK h1 h2 f g := by
  unfold joinPair
  rw [map_smul, inner_smul_right]

theorem joinPair_smul_right (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) (c : ℂ) (f g : Lp ℂ 2 ν) :
    joinPair hK h1 h2 f (c • g) = conj c * joinPair hK h1 h2 f g := by
  unfold joinPair
  rw [map_smul, inner_smul_left]

theorem joinPair_sum_right (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) (f : Lp ℂ 2 ν) (s : Finset ℕ) (g : ℕ → Lp ℂ 2 ν) :
    joinPair hK h1 h2 f (∑ n ∈ s, g n) = ∑ n ∈ s, joinPair hK h1 h2 f (g n) := by
  unfold joinPair
  rw [map_sum, sum_inner]

theorem joinPair_sub_left (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) (f f' g : Lp ℂ 2 ν) :
    joinPair hK h1 h2 (f - f') g = joinPair hK h1 h2 f g - joinPair hK h1 h2 f' g := by
  unfold joinPair
  rw [map_sub, inner_sub_right]

theorem joinPair_sub_right (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν)
    (h2 : τ.map Prod.snd ≤ K • ν) (f g g' : Lp ℂ 2 ν) :
    joinPair hK h1 h2 f (g - g') = joinPair hK h1 h2 f g - joinPair hK h1 h2 f g' := by
  unfold joinPair
  rw [map_sub, inner_sub_left]

/-- Invariance of the pairing under `T^a × T^b`. -/
theorem joinPair_koopman {T : X → X} (hν : MeasurePreserving T ν ν) {a b : ℕ}
    [IsFiniteMeasure τ] (hτ : MeasurePreserving (Prod.map (T^[a]) (T^[b])) τ τ)
    (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    (f g : Lp ℂ 2 ν) :
    joinPair hK h1 h2 ((⇑(koopman hν))^[a] f) ((⇑(koopman hν))^[b] g) =
      joinPair hK h1 h2 f g := by
  have ea := koopman_iterate_ae_Lp hν f a
  have eb := koopman_iterate_ae_Lp hν g b
  rw [joinPair_eq_integral hK h1 h2 ea eb,
    joinPair_eq_integral hK h1 h2 (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)]
  set h : X × X → ℂ := fun z => (f : X → ℂ) z.1 * conj ((g : X → ℂ) z.2) with hhdef
  have hint : Integrable h τ := integrable_pair hK h1 h2 (Lp.memLp f) (Lp.memLp g)
  have := integral_map hτ.measurable.aemeasurable
    (f := h) (by rw [hτ.map_eq]; exact hint.aestronglyMeasurable)
  rw [hτ.map_eq] at this
  rw [this]
  rfl

/-- An eigenvector in the first coordinate and a vector orthogonal to all eigenvectors in the
second coordinate pair to zero in a dominated `T^a × T^b`-invariant probability. -/
theorem joinPair_eigen_perp {T : X → X} (hν : MeasurePreserving T ν ν) {a b : ℕ} (hb : 1 ≤ b)
    [IsFiniteMeasure τ] (hτ : MeasurePreserving (Prod.map (T^[a]) (T^[b])) τ τ)
    (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    {u v : Lp ℂ 2 ν} {α : Circle1} (hu : koopman hν u = fourier (1 : ℤ) α • u)
    (hv : v ∈ (ppEigenspan (koopman hν))ᗮ) : joinPair hK h1 h2 u v = 0 := by
  set U := koopman hν with hUdef
  set κ : ℂ := fourier (1 : ℤ) α with hκdef
  have hκ : ‖κ‖ = 1 := norm_fourier_one α
  have hUu : ∀ m, (⇑U)^[m] u = κ ^ m • u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, LinearIsometry.map_smul, hu, smul_smul, pow_succ]
  have hinv : ∀ n, joinPair hK h1 h2 u v =
      joinPair hK h1 h2 ((⇑U)^[a * n] u) ((⇑U)^[b * n] v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, show a * (n + 1) = a + a * n by ring, show b * (n + 1) = b + b * n by ring,
        Function.iterate_add_apply, Function.iterate_add_apply, joinPair_koopman hν hτ]
  set μ : ℂ := conj κ ^ a with hμdef
  have hμ : ‖μ‖ = 1 := by rw [hμdef, norm_pow, Complex.norm_conj, hκ, one_pow]
  have hterm : ∀ n : ℕ, joinPair hK h1 h2 u (μ ^ n • (⇑U)^[b * n] v) = joinPair hK h1 h2 u v := by
    intro n
    rw [joinPair_smul_right, hinv n, hUu, joinPair_smul_left]
    congr 1
    simp only [hμdef, map_pow, Complex.conj_conj, ← pow_mul]
  have hkey : ∀ N : ℕ, 1 ≤ N → joinPair hK h1 h2 u
      ((N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, μ ^ n • (⇑U)^[b * n] v) = joinPair hK h1 h2 u v := by
    intro N hN
    rw [joinPair_smul_right, joinPair_sum_right]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_inv₀,
      Complex.conj_natCast]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have hlim := tendsto_twisted_progression U hv hμ hb
  have hcont : Continuous fun g : Lp ℂ 2 ν => joinPair hK h1 h2 u g :=
    (continuous_joinPair hK h1 h2).comp (continuous_const.prodMk continuous_id)
  have h0 : joinPair hK h1 h2 u 0 = 0 := by
    unfold joinPair
    rw [map_zero, inner_zero_left]
  have ht := (hcont.tendsto 0).comp hlim
  rw [h0] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hkey N hN).symm

/-- Paper, end of the proof of d:pisot-pair: in a dominated `T^a × T^b`-invariant probability,
the discrete-spectrum part in the first coordinate pairs to zero with every vector orthogonal
to all eigenvectors in the second coordinate. -/
theorem joinPair_pp_perp {T : X → X} (hν : MeasurePreserving T ν ν) {a b : ℕ} (hb : 1 ≤ b)
    [IsFiniteMeasure τ] (hτ : MeasurePreserving (Prod.map (T^[a]) (T^[b])) τ τ)
    (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    {u v : Lp ℂ 2 ν} (hu : u ∈ ppEigenspan (koopman hν))
    (hv : v ∈ (ppEigenspan (koopman hν))ᗮ) : joinPair hK h1 h2 u v = 0 := by
  set L : Lp ℂ 2 ν →L[ℂ] ℂ := (innerSL ℂ (dPullSnd hK h2 v)).comp (dPullFst hK h1) with hLdef
  have hL : ∀ w, L w = joinPair hK h1 h2 w v := fun w => rfl
  have hle : ppEigenspan (koopman hν) ≤ LinearMap.ker (L : Lp ℂ 2 ν →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    rw [Submodule.span_le]
    rintro w ⟨α, hα⟩
    show L w = 0
    rw [hL]
    exact joinPair_eigen_perp hν hb hτ hK h1 h2 hα hv
  have := hle hu
  rw [LinearMap.mem_ker] at this
  rw [← hL]
  exact this

end Joining

/-! ### From the averaged bound to the joining identity -/

section Assembly

variable {P : MorphicPresentation} {ν : Measure P.OrbitClosure} [IsProbabilityMeasure ν]

/-- The averaged bound with the discrete part of the first observable extends to `L²(ν)` in a
dominated invariant joining (as in `acPairsVanish_of_avg_bound`). -/
theorem joinPair_bound_pp (hν : MeasurePreserving P.orbitShift ν ν) {a b : ℕ} {c : ℝ}
    {τ : Measure (P.OrbitClosure × P.OrbitClosure)} [IsProbabilityMeasure τ]
    (hτ : MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ)
    {K : ℝ≥0∞} (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    (h : ∀ (F G : C(P.OrbitClosure, ℂ)) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x y : P.OrbitClosure,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            F (P.orbitShift^[a * n] x) * conj (G (P.orbitShift^[b * n] y))‖ ≤
          c * ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F)‖ *
            ‖ContinuousMap.toLp 2 ν ℂ G‖ + ε)
    (f g : Lp ℂ 2 ν) :
    ‖joinPair hK h1 h2 f g‖ ≤ c * ‖ppProjection (koopman hν) f‖ * ‖g‖ := by
  set Tset : Set (Lp ℂ 2 ν × Lp ℂ 2 ν) :=
    {p | ‖joinPair hK h1 h2 p.1 p.2‖ ≤ c * ‖ppProjection (koopman hν) p.1‖ * ‖p.2‖} with hTdef
  have hTclosed : IsClosed Tset :=
    isClosed_le (continuous_joinPair hK h1 h2).norm
      ((continuous_const.mul ((ppProjection (koopman hν)).continuous.comp continuous_fst).norm).mul
        (continuous_norm.comp continuous_snd))
  have hdense : DenseRange fun p : C(P.OrbitClosure, ℂ) × C(P.OrbitClosure, ℂ) =>
      (ContinuousMap.toLp 2 ν ℂ p.1, ContinuousMap.toLp 2 ν ℂ p.2) :=
    (ContinuousMap.toLp_denseRange ℂ ν ℂ (show (2 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top)).prodMap
      (ContinuousMap.toLp_denseRange ℂ ν ℂ (show (2 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top))
  have hsub : Set.range (fun p : C(P.OrbitClosure, ℂ) × C(P.OrbitClosure, ℂ) =>
      (ContinuousMap.toLp 2 ν ℂ p.1, ContinuousMap.toLp 2 ν ℂ p.2)) ⊆ Tset := by
    rintro _ ⟨⟨F₀, G₀⟩, rfl⟩
    simp only [hTdef, Set.mem_ofPred_eq]
    rw [joinPair_eq_integral hK h1 h2 (ContinuousMap.coeFn_toLp ν F₀)
      (ContinuousMap.coeFn_toLp ν G₀)]
    exact pair_bound_continuous τ hτ F₀ G₀ _ (h F₀ G₀)
  have hall : Tset = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_range]
    exact hTclosed.closure_subset_iff.mpr hsub
  have hmem : (f, g) ∈ Tset := hall ▸ Set.mem_univ _
  exact hmem

omit [IsProbabilityMeasure ν] in
theorem ppProjection_mem (hν : MeasurePreserving P.orbitShift ν ν) (f : Lp ℂ 2 ν) :
    ppProjection (koopman hν) f ∈ ppEigenspan (koopman hν) := by
  rw [ppProjection, Submodule.starProjection_apply]
  exact ((ppEigenspan (koopman hν)).orthogonalProjectionOnto f).2

omit [IsProbabilityMeasure ν] in
theorem ppProjection_idem (hν : MeasurePreserving P.orbitShift ν ν) (f : Lp ℂ 2 ν) :
    ppProjection (koopman hν) (ppProjection (koopman hν) f) = ppProjection (koopman hν) f :=
  Submodule.starProjection_eq_self_iff.mpr (ppProjection_mem hν f)

/-- Paper, end of the proof of d:pisot-pair: the one-sided averaged bound of
`d:pisot-pair` gives the joining identity
`∫ F(x) conj G(y) dτ = ∫ F_pp(x) conj G_pp(y) dτ` in every dominated `T^a × T^b`-invariant
probability. -/
theorem joinPair_eq_pp_of_bound (hν : MeasurePreserving P.orbitShift ν ν) {a b : ℕ}
    (hb : 1 ≤ b) {c : ℝ} {τ : Measure (P.OrbitClosure × P.OrbitClosure)} [IsProbabilityMeasure τ]
    (hτ : MeasurePreserving (Prod.map (P.orbitShift^[a]) (P.orbitShift^[b])) τ τ)
    {K : ℝ≥0∞} (hK : K ≠ ∞) (h1 : τ.map Prod.fst ≤ K • ν) (h2 : τ.map Prod.snd ≤ K • ν)
    (h : ∀ (F G : C(P.OrbitClosure, ℂ)) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x y : P.OrbitClosure,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            F (P.orbitShift^[a * n] x) * conj (G (P.orbitShift^[b * n] y))‖ ≤
          c * ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F)‖ *
            ‖ContinuousMap.toLp 2 ν ℂ G‖ + ε)
    (f g : Lp ℂ 2 ν) :
    joinPair hK h1 h2 f g =
      joinPair hK h1 h2 (ppProjection (koopman hν) f) (ppProjection (koopman hν) g) := by
  set Pp := ppProjection (koopman hν) with hPp
  have hA : joinPair hK h1 h2 (f - Pp f) g = 0 := by
    have hb' := joinPair_bound_pp hν hτ hK h1 h2 h (f - Pp f) g
    rw [map_sub, ppProjection_idem hν, sub_self, norm_zero, mul_zero, zero_mul] at hb'
    exact norm_le_zero_iff.mp hb'
  have hB : joinPair hK h1 h2 (Pp f) (g - Pp g) = 0 := by
    refine joinPair_pp_perp hν hb hτ hK h1 h2 (ppProjection_mem hν f) ?_
    rw [hPp, ppProjection]
    exact Submodule.sub_starProjection_mem_orthogonal g
  rw [joinPair_sub_left, sub_eq_zero] at hA
  rw [joinPair_sub_right, sub_eq_zero] at hB
  rw [hA, hB]

end Assembly

/-! ### The statement and Theorem `d:pisot-pair` -/

/-- Statement, proved as `pisotPairBound_of` in `Morphic/PisotOrbitTable.lean` (Appendix
G, Theorem `d:pisot-pair`, the bound proved before the final paragraph of its proof,
for `p > q`; it is (d:pisot-pair-bound) in one-sided form). Let `M` be primitive with
nonintegral Pisot Perron root `β` and `M^{i₀} f_β(M) u = 0`. There is `p₀`, independent of
`D`, such that for primes `p₀ < q < p` and continuous `F, G` `limsup_N sup_{x,y} |N⁻¹
∑_{n<N} F(T^{Dpn}x) conj G(T^{Dqn}y)| ≤ D √(pq) ‖F_pp‖₂ ‖G‖₂` (stated with an arbitrary `ε >
0` for the upper limit). -/
def PisotPairBound : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ β : ℝ, IsPisot β →
    (∀ n : ℤ, (n : ℝ) ≠ β) → P.PerronRoot β → ∀ i0 : ℕ, P.LengthRelation (minpoly ℤ β) i0 →
    ∀ (ν : Measure P.OrbitClosure) [IsProbabilityMeasure ν]
      (hν : MeasurePreserving P.orbitShift ν ν),
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < q → q < p →
    ∀ (F G : C(P.OrbitClosure, ℂ)) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x y : P.OrbitClosure,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            F (P.orbitShift^[D * p * n] x) * conj (G (P.orbitShift^[D * q * n] y))‖ ≤
          D * Real.sqrt (p * q) * ‖ppProjection (koopman hν) (ContinuousMap.toLp 2 ν ℂ F)‖ *
            ‖ContinuousMap.toLp 2 ν ℂ G‖ + ε

theorem integral_swap_conj {X : Type} [MeasurableSpace X] (τ : Measure (X × X))
    (F G : X → ℂ) :
    ∫ z, F z.1 * conj (G z.2) ∂τ = conj (∫ z, G z.1 * conj (F z.2) ∂(τ.map Prod.swap)) := by
  rw [show τ.map Prod.swap = τ.map (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X) from rfl,
    integral_map_equiv, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_conj]
  ring

/-- Paper, Appendix E, Theorem `d:pisot-pair`, from its one-sided averaged bound
`PisotPairBound` by the final paragraph of the proof: integration under the invariant
joining, extension to `L²` by marginal domination, orthogonality of `F_pp(x)` and
`(G − G_pp)(y)`, and interchange of the coordinates for `q > p`. -/
theorem pisotPair_of (hB : PisotPairBound) : PisotPair := by
  intro P hne hprim β hβ hβn hPR i0 hrel ν _ hν
  obtain ⟨p₀, hp₀⟩ := hB P hne hprim β hβ hβn hPR i0 hrel ν hν
  refine ⟨p₀, fun D hD p q hp hq hpq hp0 hq0 τ _ hτ K hK h1 h2 F G hF hG => ?_⟩
  have hDp : 1 ≤ D * p := Nat.mul_pos hD hp.pos
  have hDq : 1 ≤ D * q := Nat.mul_pos hD hq.pos
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · -- `p < q`: interchange the coordinates
    have hTa := P.measurable_iterate_shift (D * p)
    have hTb := P.measurable_iterate_shift (D * q)
    have hτ' := measurePreserving_swap_joining hTa hTb hτ
    have : IsProbabilityMeasure (τ.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    have e1 : (τ.map Prod.swap).map Prod.fst = τ.map Prod.snd := by
      rw [Measure.map_map measurable_fst measurable_swap]
      rfl
    have e2 : (τ.map Prod.swap).map Prod.snd = τ.map Prod.fst := by
      rw [Measure.map_map measurable_snd measurable_swap]
      rfl
    have h1' : (τ.map Prod.swap).map Prod.fst ≤ K • ν := e1 ▸ h2
    have h2' : (τ.map Prod.swap).map Prod.snd ≤ K • ν := e2 ▸ h1
    have key := joinPair_eq_pp_of_bound hν hDp hτ' hK h1' h2'
      (hp₀ D hD q p hq hp hp0 hlt) (hG.toLp G) (hF.toLp F)
    rw [joinPair_eq_integral hK h1' h2' (MemLp.coeFn_toLp hG) (MemLp.coeFn_toLp hF),
      joinPair_eq_integral hK h1' h2' (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)] at key
    rw [integral_swap_conj τ F G, key, ← integral_swap_conj]
  · -- `p > q`
    have key := joinPair_eq_pp_of_bound hν hDq hτ hK h1 h2
      (hp₀ D hD p q hp hq hq0 hgt) (hF.toLp F) (hG.toLp G)
    rw [joinPair_eq_integral hK h1 h2 (MemLp.coeFn_toLp hF) (MemLp.coeFn_toLp hG),
      joinPair_eq_integral hK h1 h2 (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)] at key
    exact key

end

end GelfondSarnak.Morphic
