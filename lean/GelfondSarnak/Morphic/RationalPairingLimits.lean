import GelfondSarnak.Morphic.RationalPairingSums
import GelfondSarnak.Morphic.CommonModel

/-!
# Proposition d:rational-pairing: pairings of the generators in the limit

Paper, proof of Proposition d:rational-pairing.

* `IsHRZLimit.map_fst`: the extension is an extension: its first marginal is the given joint
  limit ("The given limit is a factor of its restriction to the resulting height interval").
* `gen_sys_integral_eq_zero`: if `|t_j| → ∞` and `t_j = o(N_j)`, every generator `Z φ(x) r_q^a` is
  orthogonal to every continuous function of the system variable: the pairing is the limit of
  `|I_j|⁻¹∑_{n∈I_j} n^{−it_j} φ̄(n/N_j) e(−an/(q+1)) F(T^{Dn}y_j)`, which "vanishes by Theorem
  d:logphase" after Abel summation in the height weight.
* `gen_weight_integral_eq_zero`: if `t_j` is bounded, every generator is orthogonal to the weight
  coordinate `B`: "`B` is orthogonal to every `1_{x∈J}1_{n≡a (q)}`, by (master:D) and subtraction
  of prefixes", here with the Lipschitz weight `x^{−it_j}φ̄(x)` (the generators vanish near height
  zero).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped BigOperators ComplexConjugate NNReal

variable {P : MorphicPresentation}

/-! ### Generators -/

theorem continuous_hrzGen {φ : ℝ → ℂ} (hφ : Continuous φ) (q a : ℕ) :
    Continuous (hrzGen (P := P) φ q a) := by
  unfold hrzGen
  refine ((continuous_discPart.comp (continuous_snd.comp (continuous_snd.comp
    continuous_snd))).mul (hφ.comp (continuous_fst.comp continuous_snd))).mul
    ((continuous_discPart.comp ((continuous_apply q).comp (continuous_fst.comp
      (continuous_snd.comp continuous_snd)))).pow a)

theorem norm_hrzGen_le {φ : ℝ → ℂ} {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (q a : ℕ)
    (z : P.JointPoint × HRZ) : ‖hrzGen φ q a z‖ ≤ C := by
  unfold hrzGen
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := norm_discPart_le z.2.2.2
  have h2 := norm_discPart_le (z.2.2.1 q)
  have h3 : ‖discPart (z.2.2.1 q)‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  calc ‖discPart z.2.2.2‖ * ‖φ z.2.1‖ * ‖discPart (z.2.2.1 q)‖ ^ a ≤ 1 * C * 1 := by
        gcongr
        exact hC _
    _ = C := by ring

theorem conj_exp_ofReal_mul_I (r : ℝ) :
    conj (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (((-r : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem hrzGen_hrzSample (d : EmpiricalData P) (σ : ℕ → ℕ) (t : ℕ → ℝ) (φ : ℝ → ℂ) (q a j n : ℕ) :
    hrzGen φ q a (hrzSample d σ t j n) =
      Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * φ ((n : ℝ) / d.N (σ j)) *
        (rootQ (q + 1) ^ n) ^ a := by
  unfold hrzGen hrzSample hrzPoint
  dsimp only
  rw [discPart_of_norm_le (le_of_eq (Complex.norm_exp_ofReal_mul_I _)),
    discPart_of_norm_le (by rw [norm_pow, norm_rootQ, one_pow])]

theorem rootQ_pow_periodic (Q a : ℕ) (hQ : 1 ≤ Q) (n : ℕ) :
    conj (rootQ Q ^ (n + Q)) ^ a = conj (rootQ Q ^ n) ^ a := by
  rw [pow_add, (isPrimitiveRoot_rootQ hQ).pow_eq_one, mul_one]

/-! ### Limits along subsequences and marginals -/

theorem IsHRZLimit.comp {d : EmpiricalData P} {σ : ℕ → ℕ} {t : ℕ → ℝ}
    {ξ' : Measure (P.JointPoint × HRZ)} (h : IsHRZLimit d σ t ξ') {τ : ℕ → ℕ}
    (hτ : StrictMono τ) : IsHRZLimit d (σ ∘ τ) (t ∘ τ) ξ' :=
  ⟨h.1, fun φ => (h.2 φ).comp hτ.tendsto_atTop⟩

theorem IsHRZLimit.map_fst {d : EmpiricalData P} {σ : ℕ → ℕ} (hσ : StrictMono σ) {t : ℕ → ℝ}
    {ξ' : Measure (P.JointPoint × HRZ)} (h : IsHRZLimit d σ t ξ') {ξ : Measure P.JointPoint}
    (hξ : IsJointLimit d ξ) : ξ'.map Prod.fst = ξ := by
  haveI := h.1
  haveI := hξ.1
  haveI : IsFiniteMeasure (ξ'.map Prod.fst) := Measure.isFiniteMeasure_map _ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  set fC : P.JointPoint →ᵇ ℂ := f.comp ((↑) : ℝ → ℂ) Complex.isometry_ofReal.lipschitz with hfC
  have h1 := h.2 (fC.compContinuous ⟨Prod.fst, continuous_fst⟩)
  have h2 := (hξ.2 fC).comp hσ.tendsto_atTop
  have hlim : ∫ z, fC z.1 ∂ξ' = ∫ z, fC z ∂ξ := by
    refine tendsto_nhds_unique h1 ?_
    refine h2.congr fun j => ?_
    rfl
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have e1 : ∫ z, fC z.1 ∂ξ' = ((∫ z, f z.1 ∂ξ' : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; rfl
  have e2 : ∫ z, fC z ∂ξ = ((∫ z, f z ∂ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; rfl
  rw [e1, e2] at hlim
  exact_mod_cast hlim

/-! ### Window facts -/

theorem window_facts {d : EmpiricalData P} (hst : d.Standing) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * d.N (σ j) ≤ (d.window (σ j)).card ∧
      0 < d.N (σ j) ∧ d.lo (σ j) ≤ d.hi (σ j) := by
  obtain ⟨c, hc, hwin⟩ := hst.window_large
  refine ⟨c, hc, ?_⟩
  have hN := (hst.tendsto_N.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hσ.tendsto_atTop.eventually hwin, hN] with j h1 h2
  have h2' : 1 ≤ d.N (σ j) := h2
  have hNpos : 0 < d.N (σ j) := h2'
  refine ⟨h1, hNpos, ?_⟩
  by_contra hlt
  push Not at hlt
  have hcard : (d.window (σ j)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.Icc_eq_empty (not_le.mpr hlt))
  rw [hcard, Nat.cast_zero] at h1
  have : (0 : ℝ) < c * d.N (σ j) := mul_pos hc (by exact_mod_cast hNpos)
  linarith

/-! ### The case `|t_j| → ∞`: Theorem d:logphase -/

/-- "It vanishes by Theorem d:logphase […] Uniform approximation then gives the result for
continuous `F`." -/
theorem gen_sys_integral_eq_zero (hLP : LogPhase) {D : ℕ} (hD : 1 ≤ D) {d : EmpiricalData P}
    {base : ℕ → P.OrbitClosure} (hst : d.Standing)
    (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {t : ℕ → ℝ} (ht : Tendsto (fun j => |t j|) atTop atTop)
    (htN : Tendsto (fun j => t j / d.N (σ j)) atTop (𝓝 0)) {ξ' : Measure (P.JointPoint × HRZ)}
    (hlim : IsHRZLimit d σ t ξ') {φ : ℝ → ℂ} (hφ : AdmissibleHeight φ) (q a : ℕ)
    (G : P.SysPoint →ᵇ ℂ) :
    ∫ z, conj (hrzGen φ q a z) * G z.1.1 ∂ξ' = 0 := by
  obtain ⟨⟨K, hK⟩, ⟨C, hC⟩, -⟩ := hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hΦc : Continuous fun z : P.JointPoint × HRZ => conj (hrzGen φ q a z) * G z.1.1 :=
    (Complex.continuous_conj.comp (continuous_hrzGen hK.continuous q a)).mul
      (G.continuous.comp (continuous_fst.comp continuous_fst))
  have hΦb : ∀ z : P.JointPoint × HRZ, ‖conj (hrzGen φ q a z) * G z.1.1‖ ≤ C * ‖G‖ := by
    intro z
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_hrzGen_le hC q a z) (G.norm_coe_le_norm _) (norm_nonneg _) hC0
  set Φ := BoundedContinuousFunction.ofNormedAddCommGroup _ hΦc _ hΦb with hΦ
  have h1 := hlim.2 Φ
  refine tendsto_nhds_unique h1 ?_
  -- the data of Theorem d:logphase
  set F : C(P.OrbitClosure, ℂ) :=
    ⟨fun y => G (y, 0), G.continuous.comp (Continuous.prodMk continuous_id continuous_const)⟩
    with hF
  set b : ℕ → ℂ := fun n => conj (rootQ (q + 1) ^ n) ^ a with hb
  have hbper : ∀ n, b (n + (q + 1)) = b n := fun n => rootQ_pow_periodic (q + 1) a (by omega) n
  have hψ : LipschitzWith K (fun x => conj (φ x)) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
    exact hK.dist_le_mul x y
  have hψC : ∀ x, ‖conj (φ x)‖ ≤ C := fun x => by rw [Complex.norm_conj]; exact hC x
  have htN' : Tendsto (fun j => |-t j| / (d.N (σ j) : ℝ)) atTop (𝓝 0) := by
    have := htN.abs
    simp only [abs_zero] at this
    refine this.congr fun j => ?_
    rw [abs_neg, abs_div, Nat.abs_cast]
  have ht' : Tendsto (fun j => |-t j|) atTop atTop := by simpa only [abs_neg] using ht
  have hNσ : Tendsto (fun j => d.N (σ j)) atTop atTop := hst.tendsto_N.comp hσ.tendsto_atTop
  obtain ⟨c, hc, hwin⟩ := window_facts hst hσ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε * c / (2 * (C + K + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hLog := hLP P D hD b (q + 1) (by omega) hbper F (fun j => d.N (σ j)) (fun j => -t j)
    hNσ ht' htN' ε' hε'0
  filter_upwards [hLog, hwin] with j hj hw
  obtain ⟨hcj, hNj, hlohi⟩ := hw
  have hlo := hst.one_le_lo (σ j)
  have hhi := hst.hi_le_N (σ j)
  -- the sum as a weighted sum
  have hsum : ∑ n ∈ d.window (σ j), Φ (hrzSample d σ t j n) =
      ∑ n ∈ Finset.Icc (d.lo (σ j)) (d.hi (σ j)), conj (φ ((n : ℝ) / d.N (σ j))) *
        (Complex.exp (((-t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
          F (P.orbitShift^[D * n] (base (σ j)))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    show conj (hrzGen φ q a (hrzSample d σ t j n)) * G (hrzSample d σ t j n).1.1 = _
    rw [hrzGen_hrzSample]
    have hp : (hrzSample d σ t j n).1.1 = (P.orbitShift^[D * n] (base (σ j)), 0) := by
      show d.point (σ j) n = _
      exact hpt _ _
    rw [hp, map_mul, map_mul, map_pow, conj_exp_ofReal_mul_I, hb, hF]
    simp only [ContinuousMap.coe_mk, neg_mul]
    ring
  rw [dist_zero_right, hsum, norm_mul, norm_inv, Complex.norm_natCast]
  have hbound : ‖∑ n ∈ Finset.Icc (d.lo (σ j)) (d.hi (σ j)), conj (φ ((n : ℝ) / d.N (σ j))) *
      (Complex.exp (((-t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
        F (P.orbitShift^[D * n] (base (σ j))))‖ ≤ (C + K) * (ε' * d.N (σ j)) :=
    norm_sum_lipschitz_le hψ hψC _ hlohi hhi hNj fun m hm1 hm2 =>
      hj (base (σ j)) (d.lo (σ j)) m hlo (hm2.trans hhi)
  have hcard0 : (0 : ℝ) < (d.window (σ j)).card := by
    have : (0 : ℝ) < c * d.N (σ j) := mul_pos hc (by exact_mod_cast hNj)
    linarith
  have hN0 : (0 : ℝ) < d.N (σ j) := by exact_mod_cast hNj
  calc ((d.window (σ j)).card : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (d.lo (σ j)) (d.hi (σ j)),
        conj (φ ((n : ℝ) / d.N (σ j))) *
          (Complex.exp (((-t j * Real.log n : ℝ) : ℂ) * Complex.I) * b n *
            F (P.orbitShift^[D * n] (base (σ j))))‖
      ≤ ((d.window (σ j)).card : ℝ)⁻¹ * ((C + K) * (ε' * d.N (σ j))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (c * d.N (σ j))⁻¹ * ((C + K) * (ε' * d.N (σ j))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact inv_anti₀ (by positivity) hcj
    _ = (C + K) * ε' / c := by field_simp
    _ < ε := by
        rw [hε', div_lt_iff₀ hc]
        have hK0 := K.coe_nonneg
        have : (C + K) * (ε * c / (2 * (C + K + 1))) = ε * c * ((C + K) / (2 * (C + K + 1))) := by
          ring
        rw [this]
        have hq : (C + K) / (2 * (C + K + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have : 0 < ε * c := mul_pos hε hc
        nlinarith

/-! ### The case of bounded `t_j`: (master:D) -/

theorem abs_log_sub_log_le {u v δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / δ := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rcases le_total v u with h | h
  · have e : Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu0.ne' hv0.ne').symm
    have h0 : 0 ≤ Real.log (u / v) := Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith)
    have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ u - v)]
    calc Real.log (u / v) ≤ u / v - 1 := h1
      _ = (u - v) / v := by field_simp
      _ ≤ (u - v) / δ := div_le_div_of_nonneg_left (by linarith) hδ hv
  · have e : Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv0.ne' hu0.ne').symm
    have h0 : 0 ≤ Real.log (v / u) := Real.log_nonneg (by rw [le_div_iff₀ hu0]; linarith)
    have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [abs_sub_comm, e, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ v - u)]
    calc Real.log (v / u) ≤ v / u - 1 := h1
      _ = (v - u) / u := by field_simp
      _ ≤ (v - u) / δ := div_le_div_of_nonneg_left (by linarith) hδ hu

/-- The weight `x^{−it}φ̄(x)`, written with `log max(x, δ)` (it vanishes below `δ`). -/
def twistWeight (φ : ℝ → ℂ) (δ s : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (((-s * Real.log (max x δ) : ℝ) : ℂ) * Complex.I) * conj (φ x)

theorem lipschitz_twistWeight {φ : ℝ → ℂ} {K : ℝ≥0} (hK : LipschitzWith K φ) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) {T s : ℝ} (hs : |s| ≤ T) :
    LipschitzWith (Real.toNNReal (K + C * T / δ)) (twistWeight φ δ s) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hT0 : 0 ≤ T := (abs_nonneg s).trans hs
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
  unfold twistWeight
  set ex := Complex.exp (((-s * Real.log (max x δ) : ℝ) : ℂ) * Complex.I)
  set ey := Complex.exp (((-s * Real.log (max y δ) : ℝ) : ℂ) * Complex.I)
  have e : ex * conj (φ x) - ey * conj (φ y) = ex * (conj (φ x) - conj (φ y)) +
      (ex - ey) * conj (φ y) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖ex * (conj (φ x) - conj (φ y))‖ ≤ K * |x - y| := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← map_sub, Complex.norm_conj,
      ← dist_eq_norm, ← Real.dist_eq]
    exact hK.dist_le_mul x y
  have h2 : ‖(ex - ey) * conj (φ y)‖ ≤ C * T / δ * |x - y| := by
    rw [norm_mul, Complex.norm_conj]
    have h3 : ‖ex - ey‖ ≤ T * (|x - y| / δ) := by
      refine (norm_exp_sub_exp_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_neg]
      refine mul_le_mul hs ?_ (abs_nonneg _) hT0
      refine (abs_log_sub_log_le hδ (le_max_right _ _) (le_max_right _ _)).trans ?_
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y δ) hδ.le
    calc ‖ex - ey‖ * ‖φ y‖ ≤ T * (|x - y| / δ) * C :=
          mul_le_mul h3 (hC y) (norm_nonneg _) (by positivity)
      _ = C * T / δ * |x - y| := by ring
  calc ‖ex * (conj (φ x) - conj (φ y))‖ + ‖(ex - ey) * conj (φ y)‖
      ≤ K * |x - y| + C * T / δ * |x - y| := add_le_add h1 h2
    _ = (K + C * T / δ) * |x - y| := by ring

theorem norm_twistWeight_le {φ : ℝ → ℂ} {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (δ s x : ℝ) :
    ‖twistWeight φ δ s x‖ ≤ C := by
  unfold twistWeight
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  exact hC x

/-- At the samples, `n^{−it} φ̄(n/N) = N^{−it} · twistWeight(n/N)`. -/
theorem conj_phase_eq_twistWeight {φ : ℝ → ℂ} {δ : ℝ} (hφ0 : ∀ x, x ≤ δ → φ x = 0)
    (s : ℝ) {n N : ℕ} (hn : 1 ≤ n) (hN : 0 < N) :
    conj (Complex.exp (((s * Real.log n : ℝ) : ℂ) * Complex.I) * φ ((n : ℝ) / N)) =
      Complex.exp (((-s * Real.log N : ℝ) : ℂ) * Complex.I) *
        twistWeight φ δ s ((n : ℝ) / N) := by
  unfold twistWeight
  rw [map_mul, conj_exp_ofReal_mul_I]
  by_cases hx : (n : ℝ) / N ≤ δ
  · rw [hφ0 _ hx, map_zero, mul_zero, mul_zero, mul_zero]
  · push Not at hx
    rw [max_eq_left hx.le, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_div hn0.ne' hN0.ne']
    push_cast
    ring

/-- "`B` is orthogonal to every `1_{x∈J}1_{n≡a (q)}`, by (master:D) and subtraction of
prefixes": here for the generators, with bounded twists. -/
theorem gen_weight_integral_eq_zero {g : ℕ → ℂ} (hap : ProgressionAperiodic g)
    {d : EmpiricalData P} (hst : d.Standing) (hwt : ∀ j n, d.weight j n = conj (g n))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {t : ℕ → ℝ} {T : ℝ} (hT : ∀ j, |t j| ≤ T)
    {ξ' : Measure (P.JointPoint × HRZ)} (hlim : IsHRZLimit d σ t ξ') {φ : ℝ → ℂ}
    (hφ : AdmissibleHeight φ) (q a : ℕ) {Cg : ℝ} (hCg : ∀ n, ‖g n‖ ≤ Cg) :
    ∫ z, conj (hrzGen φ q a z) * clampC Cg (z.1.2 0) ∂ξ' = 0 := by
  obtain ⟨⟨K, hK⟩, ⟨C, hC⟩, δ, hδ, hφ0⟩ := hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  have hΦc : Continuous fun z : P.JointPoint × HRZ =>
      conj (hrzGen φ q a z) * clampC Cg (z.1.2 0) :=
    (Complex.continuous_conj.comp (continuous_hrzGen hK.continuous q a)).mul
      ((continuous_clampC Cg).comp ((continuous_apply 0).comp
        (continuous_snd.comp continuous_fst)))
  have hΦb : ∀ z : P.JointPoint × HRZ,
      ‖conj (hrzGen φ q a z) * clampC Cg (z.1.2 0)‖ ≤ C * (2 * Cg) := by
    intro z
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_hrzGen_le hC q a z) (norm_clampC_le hCg0 _) (norm_nonneg _) hC0
  set Φ := BoundedContinuousFunction.ofNormedAddCommGroup _ hΦc _ hΦb with hΦ
  have h1 := hlim.2 Φ
  refine tendsto_nhds_unique h1 ?_
  set b : ℕ → ℂ := fun n => conj (rootQ (q + 1) ^ n) ^ a with hb
  have hbper : ∀ n, b (n + (q + 1)) = b n := fun n => rootQ_pow_periodic (q + 1) a (by omega) n
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0)
  set L : ℝ≥0 := Real.toNNReal (K + C * T / δ) with hL
  obtain ⟨c, hc, hwin⟩ := window_facts hst hσ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε * c / (2 * (C + L + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N₀, hN₀⟩ := norm_sum_periodic_conj_le hap (by omega : 1 ≤ q + 1) b hbper hε'0
  have hNev : ∀ᶠ j in atTop, N₀ ≤ d.N (σ j) :=
    (hst.tendsto_N.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop N₀)
  filter_upwards [hwin, hNev] with j hw hNj0
  obtain ⟨hcj, hNj, hlohi⟩ := hw
  have hlo := hst.one_le_lo (σ j)
  have hhi := hst.hi_le_N (σ j)
  have hsum : ∑ n ∈ d.window (σ j), Φ (hrzSample d σ t j n) =
      Complex.exp (((-t j * Real.log (d.N (σ j)) : ℝ) : ℂ) * Complex.I) *
        ∑ n ∈ Finset.Icc (d.lo (σ j)) (d.hi (σ j)),
          twistWeight φ δ (t j) ((n : ℝ) / d.N (σ j)) * (b n * conj (g n)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := hlo.trans (Finset.mem_Icc.mp hn).1
    show conj (hrzGen φ q a (hrzSample d σ t j n)) *
      clampC Cg (coord0 (weightPoint (d.weight (σ j)) n)) = _
    rw [hrzGen_hrzSample, coord0_weightPoint _ hn1, hwt, clampC_of_norm_le
      (by rw [Complex.norm_conj]; exact hCg n), map_mul,
      conj_phase_eq_twistWeight hφ0 (t j) hn1 hNj, hb]
    dsimp only
    rw [map_pow]
    ring
  rw [dist_zero_right, hsum, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_inv, Complex.norm_natCast]
  have hbound : ‖∑ n ∈ Finset.Icc (d.lo (σ j)) (d.hi (σ j)),
      twistWeight φ δ (t j) ((n : ℝ) / d.N (σ j)) * (b n * conj (g n))‖ ≤
        (C + L) * (ε' * d.N (σ j)) :=
    norm_sum_lipschitz_le (lipschitz_twistWeight hK hC hδ (hT j)) (norm_twistWeight_le hC δ (t j))
      _ hlohi hhi hNj fun m hm1 hm2 => hN₀ (d.N (σ j)) hNj0 (d.lo (σ j)) m hlo (hm2.trans hhi)
  have hN0 : (0 : ℝ) < d.N (σ j) := by exact_mod_cast hNj
  calc ((d.window (σ j)).card : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (d.lo (σ j)) (d.hi (σ j)),
        twistWeight φ δ (t j) ((n : ℝ) / d.N (σ j)) * (b n * conj (g n))‖
      ≤ ((d.window (σ j)).card : ℝ)⁻¹ * ((C + L) * (ε' * d.N (σ j))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (c * d.N (σ j))⁻¹ * ((C + L) * (ε' * d.N (σ j))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact inv_anti₀ (by positivity) hcj
    _ = (C + L) * ε' / c := by field_simp
    _ < ε := by
        rw [hε', div_lt_iff₀ hc]
        have hL0 := L.coe_nonneg
        have : (C + L) * (ε * c / (2 * (C + L + 1))) = ε * c * ((C + L) / (2 * (C + L + 1))) := by
          ring
        rw [this]
        have hq : (C + L) / (2 * (C + L + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have : 0 < ε * c := mul_pos hε hc
        nlinarith

end

end GelfondSarnak.Morphic
