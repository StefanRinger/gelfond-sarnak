import GelfondSarnak.Morphic.TwistZeroSplit
import GelfondSarnak.Morphic.HRZExtension

/-!
# Lemma d:height-projection, case `τ = 0`: short means in the extension from window averages

Paper, proof of Lemma d:height-projection: "The second assertion of Lemma d:short-projected
says that the distance of the unprojected mean `L_{H,0}(bA)` to `𝓗₀` tends to zero. The same
holds for `b(n) = e(−an/q)` by its finite multiplicative decomposition, at each fixed `q`."

The twisted Cesàro mean `H⁻¹ ∑_{h<H} e(−ah/q) U^h B` in the extension is, almost everywhere,
the continuous function `z ↦ H⁻¹ ∑_{h<H} e(−ah/q) z_h` of the weight coordinates, and the
generator `Z φ(x) r_q^a` is continuous. Their `L²(ξ')` distance is therefore the limit of the
window averages of `|L_H(b ḡ)(n) − n^{it_j} φ(n/N_j)|²` with `b(n) = e(−an/q)`, by the empirical
limit along the subsequence. This file proves `ExtensionShortHeight` from the empirical statement
`WindowShortHeight` (the second assertion of Lemma d:short-projected for `b(n) = e(−an/q)` on the
windows, with the prime-power reduction and the slowly varying twist `t_j = o(N_j)`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate BoundedContinuousFunction

variable {P : MorphicPresentation}

/-! ### The statement -/

/-- Statement, proved (`windowShortHeight_of_sqrt` in `CharWindowSqrt.lean`). Paper, proof of Lemma
d:height-projection: "The second assertion of Lemma d:short-projected says that the distance of the
unprojected mean `L_{H,0}(bA)` to `𝓗₀` tends to zero. The same holds for `b(n) = e(−an/q)` by its
finite multiplicative decomposition, at each fixed `q`", for the original bounded weight `ḡ` (with
the prime-power reduction: "in a common model the original coordinate is the `L²` limit of the
reduced coordinate times `∏_{p≤R, p∣n} c_p`") and the twist `n^{it_j}` with `t_j/N_j → 0` ("If
`τ = 0`, `Z` is invariant"), stated on the windows `I_j` ("For intervals of limiting relative length
`c > 0`, positivity bounds their probability by `c⁻¹` times a full initial-interval limit") along a
further subsequence of any given one, with an admissible height function. -/
def WindowShortHeight : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ g : ℕ → ℂ, BoundedSeq g →
    CoprimeMultiplicative g → g 1 = 1 →
    ∀ (d : EmpiricalData P) (base : ℕ → P.OrbitClosure), d.Standing →
      (∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) →
      (∀ j n, d.weight j n = conj (g n)) →
    ∀ (σ : ℕ → ℕ) (t : ℕ → ℝ), IsTwistData d g σ t 0 →
    ∀ m : ℕ, 1 ≤ m → ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ φ : ℝ → ℂ, AdmissibleHeight φ ∧
        ∀ᶠ j in atTop, ((d.window (σ (ψ (ψ' j)))).card : ℝ)⁻¹ *
          ∑ n ∈ d.window (σ (ψ (ψ' j))),
            ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, conj (rootQ m ^ k) ^ (n + h) * conj (g (n + h)) -
              Complex.exp (((t (ψ (ψ' j)) * Real.log n : ℝ) : ℂ) * Complex.I) *
                φ ((n : ℝ) / d.N (σ (ψ (ψ' j))))‖ ^ 2 ≤ ε ^ 2

/-! ### The twisted mean of the weight coordinates -/

/-- `z ↦ H⁻¹ ∑_{h<H} c̄^h z_h` on the weight coordinates (clamped, which changes nothing almost
everywhere). -/
def weightMean (C : ℝ) (c : ℂ) (H : ℕ) (z : P.JointPoint × HRZ) : ℂ :=
  (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, conj c ^ h * clampC C (z.1.2 h)

theorem continuous_weightMean (C : ℝ) (c : ℂ) (H : ℕ) :
    Continuous (weightMean (P := P) C c H) := by
  unfold weightMean
  refine continuous_const.mul (continuous_finset_sum _ fun h _ => continuous_const.mul ?_)
  exact (continuous_clampC C).comp ((continuous_apply (h : ℤ)).comp (continuous_snd.comp continuous_fst))

theorem norm_weightMean_le {C : ℝ} (hC : 0 ≤ C) {c : ℂ} (hc : ‖c‖ = 1) {H : ℕ} (hH : 1 ≤ H)
    (z : P.JointPoint × HRZ) : ‖weightMean C c H z‖ ≤ 2 * C := by
  unfold weightMean
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (H : ℝ)⁻¹ * ‖∑ h ∈ Finset.range H, conj c ^ h * clampC C (z.1.2 h)‖
      ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Finset.range H, 2 * C := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        rw [norm_mul, norm_pow, Complex.norm_conj, hc, one_pow, one_mul]
        exact norm_clampC_le hC _
    _ = 2 * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem hrzStep_iterate_fst_snd (D : ℕ) (h : ℕ) (z : P.JointPoint × HRZ) :
    ((hrzStep P D)^[h] z).1.2 = shift2^[h] z.1.2 := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
      rfl

/-- The twisted Cesàro mean of the pulled-back coordinate `B` is the twisted mean of the weight
coordinates. -/
theorem twistedAvg_ae_eq {D : ℕ} {ξ : Measure P.JointPoint} {ξ' : Measure (P.JointPoint × HRZ)}
    (hstep : MeasurePreserving (hrzStep P D) ξ' ξ')
    (hπ : MeasurePreserving (fun z : P.JointPoint × HRZ => z.1.2) ξ' (ξ.map Prod.snd))
    (hB : MemLp coord0 2 (ξ.map Prod.snd)) {C : ℝ}
    (hball : ∀ᵐ z ∂ξ', z.1.2 ∈ weightBall C) (c : ℂ) (H : ℕ) :
    ((twistedAvg (koopman hstep) c H (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) :
        Lp ℂ 2 ξ') : P.JointPoint × HRZ → ℂ) =ᵐ[ξ'] weightMean C c H := by
  set w := Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0) with hw
  have hw0 : (w : P.JointPoint × HRZ → ℂ) =ᵐ[ξ'] fun z => z.1.2 0 := by
    have a1 := Lp.coeFn_compMeasurePreserving (hB.toLp coord0) hπ
    have a2 := (MemLp.coeFn_toLp hB).comp_tendsto hπ.quasiMeasurePreserving.tendsto_ae
    filter_upwards [a1, a2] with z h1 h2
    change (Lp.compMeasurePreserving _ hπ (hB.toLp coord0) : P.JointPoint × HRZ → ℂ) z = _
    rw [h1]
    exact h2
  have hterm : ∀ h ∈ Finset.range H,
      (((conj c) ^ h • (⇑(koopman hstep))^[h] w : Lp ℂ 2 ξ') : P.JointPoint × HRZ → ℂ) =ᵐ[ξ']
        fun z => conj c ^ h * clampC C (z.1.2 h) := by
    intro h _
    have b1 := koopman_iterate_ae_Lp hstep w h
    have b2 := hw0.comp_tendsto (hstep.iterate h).quasiMeasurePreserving.tendsto_ae
    filter_upwards [Lp.coeFn_smul ((conj c) ^ h) ((⇑(koopman hstep))^[h] w), b1, b2, hball]
      with z e1 e2 e3 e4
    rw [e1, Pi.smul_apply, e2, smul_eq_mul]
    simp only [Function.comp_apply] at e3 ⊢
    rw [e3, hrzStep_iterate_fst_snd, shift2_iterate]
    simp only [zero_add]
    rw [clampC_of_norm_le (e4 h)]
  unfold twistedAvg
  filter_upwards [Lp.coeFn_smul ((H : ℂ)⁻¹)
      (∑ h ∈ Finset.range H, (conj c) ^ h • (⇑(koopman hstep))^[h] w),
    Lp.coeFn_fun_finsetSum (Finset.range H)
      (fun h => (conj c) ^ h • (⇑(koopman hstep))^[h] w),
    (Filter.eventually_all_finset (Finset.range H)).mpr hterm] with z e1 e2 e3
  rw [e1, Pi.smul_apply, e2, smul_eq_mul, weightMean]
  congr 1
  exact Finset.sum_congr rfl fun h hh => e3 h hh

/-! ### Norms and limits -/

theorem L2_norm_sq_eq_integral' {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have e : (((‖f‖ ^ 2 : ℝ)) : ℂ) = ((∫ z, ‖f z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    exact h
  exact_mod_cast e

/-- An integral bound from eventual bounds on the window averages of a bounded continuous
nonnegative function. -/
theorem IsHRZLimit.integral_le {d : EmpiricalData P} {σ : ℕ → ℕ} {t : ℕ → ℝ}
    {ξ' : Measure (P.JointPoint × HRZ)} (h : IsHRZLimit d σ t ξ') {F : P.JointPoint × HRZ → ℝ}
    (hF : Continuous F) {M : ℝ} (hM : ∀ z, |F z| ≤ M) {e : ℝ}
    (hev : ∀ᶠ j in atTop, ((d.window (σ j)).card : ℝ)⁻¹ *
      ∑ n ∈ d.window (σ j), F (hrzSample d σ t j n) ≤ e) :
    ∫ z, F z ∂ξ' ≤ e := by
  set Φ : (P.JointPoint × HRZ) →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨fun z => ((F z : ℝ) : ℂ),
      Complex.continuous_ofReal.comp hF⟩ (2 * M) (fun x y => by
        show dist ((F x : ℝ) : ℂ) ((F y : ℝ) : ℂ) ≤ 2 * M
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have := abs_sub (F x) (F y)
        linarith [hM x, hM y]) with hΦ
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (h.2 Φ)
  have hint : (∫ z, Φ z ∂ξ').re = ∫ z, F z ∂ξ' := by
    have : ∫ z, Φ z ∂ξ' = ((∫ z, F z ∂ξ' : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      rfl
    rw [this, Complex.ofReal_re]
  rw [hint] at hlim
  refine le_of_tendsto hlim (hev.mono fun j hj => ?_)
  have e1 : ((((d.window (σ j)).card : ℂ))⁻¹ *
      ∑ n ∈ d.window (σ j), Φ (hrzSample d σ t j n)) =
        ((((d.window (σ j)).card : ℝ)⁻¹ * ∑ n ∈ d.window (σ j), F (hrzSample d σ t j n) : ℝ) :
          ℂ) := by
    push_cast
    rfl
  simp only [Function.comp_apply]
  rw [e1, Complex.ofReal_re]
  exact hj

/-! ### The values on the samples -/

theorem weightMean_sub_hrzGen_hrzSample {d : EmpiricalData P} {g : ℕ → ℂ}
    (hwt : ∀ j n, d.weight j n = conj (g n)) {C : ℝ} (hC : ∀ j n, ‖d.weight j n‖ ≤ C)
    (σ : ℕ → ℕ) (t : ℕ → ℝ) (φ : ℝ → ℂ) {m : ℕ} (hm : 1 ≤ m) (k H j n : ℕ) (hn : 1 ≤ n) :
    ‖weightMean C (rootQ m ^ k) H (hrzSample d σ t j n) -
        hrzGen φ (m - 1) k (hrzSample d σ t j n)‖ =
      ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, conj (rootQ m ^ k) ^ (n + h) * conj (g (n + h)) -
        Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) *
          φ ((n : ℝ) / d.N (σ j))‖ := by
  set c := rootQ m ^ k with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_pow, norm_rootQ, one_pow]
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    norm_num
  rw [hrzGen_hrzSample, Nat.sub_add_cancel hm]
  have hw : ∀ h : ℕ, clampC C ((hrzSample d σ t j n).1.2 h) = conj (g (n + h)) := by
    intro h
    have e : (hrzSample d σ t j n).1.2 h = d.weight (σ j) (n + h) := by
      have hpos : (0 : ℤ) < (n : ℤ) + (h : ℤ) := by omega
      show extendByZero (d.weight (σ j)) ((n : ℤ) + (h : ℤ)) = _
      simp only [extendByZero, hpos, ↓reduceIte]
      rfl
    rw [e, clampC_of_norm_le (hC _ _), hwt]
  have key : weightMean C c H (hrzSample d σ t j n) -
      Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) * φ ((n : ℝ) / d.N (σ j)) *
        (rootQ m ^ n) ^ k =
      c ^ n * ((H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, conj c ^ (n + h) * conj (g (n + h)) -
        Complex.exp (((t j * Real.log n : ℝ) : ℂ) * Complex.I) *
          φ ((n : ℝ) / d.N (σ j))) := by
    rw [weightMean]
    simp only [hw]
    have e1 : ∀ h, conj c ^ h * conj (g (n + h)) =
        c ^ n * (conj c ^ (n + h) * conj (g (n + h))) := by
      intro h
      rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, hcc, one_pow, one_mul]
    simp only [e1]
    rw [← Finset.mul_sum, hc, ← pow_mul, ← pow_mul, mul_comm n k]
    ring
  rw [key, norm_mul, norm_pow, hc1, one_pow, one_mul]

/-! ### The reduction -/

/-- Paper, Lemma d:height-projection, case `τ = 0`: the short twisted means of `B` in the
extension are close to the span of the generators, from the window statement. -/
theorem extensionShortHeight_of (h : WindowShortHeight) : ExtensionShortHeight := by
  intro P D hD g hgb hmult hg1 d base hst hpt hwt ξ hξ hB σ t hdata ψ ξ' hψ hlim hstep hπ m hm k
    ε hε
  have := hlim.1
  obtain ⟨Cw, hCw⟩ := hst.weight_bounded
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0 0)
  have hne : ∀ᶠ j in atTop, (d.window j).Nonempty := by
    obtain ⟨c, hc, hwin⟩ := hst.window_large
    filter_upwards [hwin, hst.tendsto_N.eventually (eventually_ge_atTop 1)] with j hj hN
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (d.window j).card :=
      lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hN)) hj
    exact_mod_cast this
  have hball := hξ.ae_weightBall_of hCw0 hCw hne
  have hball' : ∀ᵐ z ∂ξ', z.1.2 ∈ weightBall Cw :=
    hπ.quasiMeasurePreserving.tendsto_ae.eventually hball
  obtain ⟨ψ', hψ', H, hH, φ, hφ, hev⟩ := h P D hD g hgb hmult hg1 d base hst hpt hwt σ t hdata m hm
    k ε hε ψ hψ
  obtain ⟨⟨K, hK⟩, ⟨Cφ, hCφ⟩, -⟩ := id hφ
  have hφc : Continuous φ := hK.continuous
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  set c := rootQ m ^ k with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_pow, norm_rootQ, one_pow]
  have hGc : Continuous (hrzGen (P := P) φ (m - 1) k) := continuous_hrzGen hφc _ _
  have hGb : ∀ z, ‖hrzGen (P := P) φ (m - 1) k z‖ ≤ Cφ := fun z => norm_hrzGen_le hCφ _ _ z
  have hGm : MemLp (hrzGen (P := P) φ (m - 1) k) 2 ξ' :=
    MemLp.of_bound hGc.aestronglyMeasurable Cφ (Eventually.of_forall hGb)
  refine ⟨H, hH, hGm.toLp _, Submodule.subset_span ⟨φ, m - 1, k, hφ, hGm, rfl⟩, ?_⟩
  set v := twistedAvg (koopman hstep) c H (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0)) -
    hGm.toLp _ with hvdef
  have hv : (v : P.JointPoint × HRZ → ℂ) =ᵐ[ξ'] fun z =>
      weightMean Cw c H z - hrzGen φ (m - 1) k z := by
    filter_upwards [Lp.coeFn_sub (twistedAvg (koopman hstep) c H
        (Lp.compMeasurePreservingₗᵢ ℂ _ hπ (hB.toLp coord0))) (hGm.toLp _),
      twistedAvg_ae_eq hstep hπ hB hball' c H, MemLp.coeFn_toLp hGm] with z e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  set F : P.JointPoint × HRZ → ℝ := fun z => ‖weightMean Cw c H z - hrzGen φ (m - 1) k z‖ ^ 2
    with hFdef
  have hFc : Continuous F :=
    (((continuous_weightMean Cw c H).sub hGc).norm).pow 2
  have hFb : ∀ z, |F z| ≤ (2 * Cw + Cφ) ^ 2 := by
    intro z
    rw [hFdef, abs_of_nonneg (by positivity)]
    have : ‖weightMean Cw c H z - hrzGen φ (m - 1) k z‖ ≤ 2 * Cw + Cφ :=
      (norm_sub_le _ _).trans (add_le_add (norm_weightMean_le hCw0 hc1 hH z) (hGb z))
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hsq : ‖v‖ ^ 2 ≤ ε ^ 2 := by
    rw [L2_norm_sq_eq_integral', integral_congr_ae (hv.mono fun z hz => by
      show ‖(v : P.JointPoint × HRZ → ℂ) z‖ ^ 2 = F z
      rw [hz])]
    refine (hlim.comp hψ').integral_le hFc hFb ?_
    filter_upwards [hev] with j hj
    refine le_of_eq_of_le ?_ hj
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (hst.one_le_lo _).trans (Finset.mem_Icc.mp hn).1
    rw [hFdef]
    dsimp only
    rw [weightMean_sub_hrzGen_hrzSample hwt hCw ((σ ∘ ψ) ∘ ψ') ((t ∘ ψ) ∘ ψ') φ hm k H j n hn1]
    rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp hsq

end

end GelfondSarnak.Morphic
