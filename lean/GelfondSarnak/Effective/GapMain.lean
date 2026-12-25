import GelfondSarnak.Effective.GapBinary

/-!
# Effective savings: the gap data for both classes

Paper: e:effective. The strict first moments of master:E give a level `h` at which the
nonaveraging part of every trigonometric polynomial below `θ^{-h/2} ‖B_h‖_F` is strictly below
one. The nonaveraging part is the mean over the full torus, over the Perron circle, or over all
circles in the Perron direction, according to the second eigenvalue.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

variable {d : ℕ}

/-! ### Averaging over a base -/

/-- Paper: e:effective. If the mean of every character over a base is its nonaveraging part, then
the nonaveraging part of a trigonometric polynomial is bounded by the first moment on the base. -/
theorem effGap_mean {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (φ : X → Fin d → FrequencyCircle)
    (hφ : Continuous φ) (σ : Substitution (Fin d)) (θ : ℝ) (h : ℕ)
    (kind : (Fin d → ℤ) → EffKind) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (δ : ℝ)
    (hS : ∀ z, ∑ k ∈ S, (c k * torusPhase k z).re ≤
      θ ^ (-((h : ℝ) / 2)) * frobeniusNorm (additiveFourierProduct σ h z) + δ)
    (z : Fin d → FrequencyCircle)
    (hk : ∀ k, ∀ a : ℂ, ∫ x, (a * torusPhase k (φ x)).re ∂μ = effMeanPart (kind k) a k z) :
    ∑ k ∈ S, effMeanPart (kind k) (c k) k z ≤
      θ ^ (-((h : ℝ) / 2)) * ∫ x, frobeniusNorm (additiveFourierProduct σ h (φ x)) ∂μ + δ := by
  have hint : ∀ k, Integrable (fun x => (c k * torusPhase k (φ x)).re) μ := fun k =>
    ampIntegrable_of_continuous _ (Complex.continuous_re.comp
      (continuous_const.mul ((torusPhase k).continuous.comp hφ)))
  have hB : Integrable (fun x => θ ^ (-((h : ℝ) / 2)) *
      frobeniusNorm (additiveFourierProduct σ h (φ x))) μ :=
    ampIntegrable_of_continuous _ (continuous_const.mul ((ampContinuous_norm σ h).comp hφ))
  calc ∑ k ∈ S, effMeanPart (kind k) (c k) k z
      = ∫ x, ∑ k ∈ S, (c k * torusPhase k (φ x)).re ∂μ := by
        rw [integral_finsetSum _ fun k _ => hint k]
        exact Finset.sum_congr rfl fun k _ => (hk k (c k)).symm
    _ ≤ ∫ x, (θ ^ (-((h : ℝ) / 2)) * frobeniusNorm (additiveFourierProduct σ h (φ x)) + δ) ∂μ :=
        integral_mono (integrable_finsetSum _ fun k _ => hint k)
          (hB.add (integrable_const _)) fun x => hS (φ x)
    _ = _ := by
        rw [integral_add hB (integrable_const _), integral_const_mul]
        simp

/-- The mean of a character over a circle in an integral direction. -/
theorem effGap_line_mean (V : Fin d → ℤ) (z : Fin d → FrequencyCircle) (k : Fin d → ℤ) (a : ℂ) :
    ∫ t, (a * torusPhase k (torusAffineLine V z t)).re ∂circleHaar =
      if integerLineFrequency V k = 0 then (a * torusPhase k z).re else 0 := by
  have hint : Integrable (fun t => a * torusPhase k z * (fourier (integerLineFrequency V k) t : ℂ))
      circleHaar :=
    ampIntegrable_of_continuous _ (continuous_const.mul (fourier _).continuous)
  have h := integral_re hint
  simp only [RCLike.re_eq_complex_re] at h
  simp only [torusPhase_affineLine, ← mul_assoc]
  rw [h, integral_const_mul, integral_fourier_circleHaar]
  split <;> simp

/-- A linear factor does not destroy the exponential saving. -/
theorem effGap_level (C ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧
      4 * (2 * (((h + 1) * K : ℕ) : ℝ) + 1) * (C * Real.exp (-ε * h)) < 1 := by
  have hr0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
  have hr1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h2 : Tendsto (fun h : ℕ => (8 * K * C) * ((h : ℝ) * Real.exp (-ε) ^ h) +
      (4 * (2 * K + 1) * C) * Real.exp (-ε) ^ h) atTop (𝓝 0) := by
    simpa using (h1.const_mul (8 * K * C)).add (h0.const_mul (4 * (2 * K + 1) * C))
  obtain ⟨h, hh, h3⟩ := ((eventually_ge_atTop 1).and
    (h2.eventually (gt_mem_nhds one_pos))).exists
  refine ⟨h, hh, lt_of_eq_of_lt ?_ h3⟩
  rw [← Real.exp_nat_mul, show (h : ℝ) * -ε = -ε * h by ring]
  push_cast
  ring

/-- Normalization of a first moment bound. -/
theorem effGap_normalize (θ : ℝ) (hθ : 0 < θ) (h : ℕ) (C e I : ℝ)
    (hI : I ≤ C * θ ^ ((h : ℝ) / 2) * e) : θ ^ (-((h : ℝ) / 2)) * I ≤ C * e := by
  have h1 : 0 < θ ^ ((h : ℝ) / 2) := Real.rpow_pos_of_pos hθ _
  rw [Real.rpow_neg hθ.le, inv_mul_le_iff₀ h1]
  linarith

/-! ### The three kinds of classification -/

/-- The torus moment bound used below. -/
def EffGapTorus (σ : Substitution (Fin d)) (θ C ε : ℝ) : Prop :=
  0 ≤ C ∧ 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
    (∫ z, frobeniusNorm (additiveFourierProduct σ n z) ∂letterTorusHaar d) ≤
      C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)

theorem effGap_free_zero (a : ℂ) (z : Fin d → FrequencyCircle) :
    effMeanPart .free a 0 z = a.re := by
  simp [effMeanPart, torusPhase]

/-- Paper: e:effective. Only the zero frequency does not average out. -/
theorem effGap_of_torus (σ : Substitution (Fin d)) (θ : ℝ) (hθ : 0 < θ) (base : EffBase d)
    (C ε : ℝ) (htor : EffGapTorus σ θ C ε) (kind : (Fin d → ℤ) → EffKind)
    (hok : ∀ k, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      effKindOK σ base n G k (kind k) = true)
    (h0 : kind 0 = .free) (hne : ∀ k, k ≠ 0 → ∀ a z, effMeanPart (kind k) a k z = 0) :
    EffGapData σ θ base := by
  obtain ⟨hC, hε, htor⟩ := htor
  obtain ⟨h, hh, hlt⟩ := effGap_level C ε hε 0
  refine ⟨h, C * Real.exp (-ε * h), kind, hh, ?_, hok, fun S c δ hS z => ?_⟩
  · have : 0 ≤ C * Real.exp (-ε * h) := by positivity
    simp only [mul_zero, Nat.cast_zero, zero_add, mul_one] at hlt
    linarith
  · have : IsProbabilityMeasure (letterTorusHaar d) := by unfold letterTorusHaar; infer_instance
    refine (effGap_mean (letterTorusHaar d) id continuous_id σ θ h kind S c δ hS z ?_).trans
      (add_le_add_left (effGap_normalize θ hθ h C _ _ (htor h hh)) δ)
    intro k a
    simp only [id]
    rw [bin_integral_re_torusPhase]
    by_cases hk : k = 0
    · subst hk; rw [h0, effGap_free_zero, ite_eq_left rfl]
    · rw [hne k hk, ite_eq_right hk]

/-- Paper: e:effective. The frequencies which vanish on the Perron circle do not average out, but
are constant along the orbit. -/
theorem effGap_of_line (σ : Substitution (Fin d)) (θ : ℝ) (hθ : 0 < θ) (base : EffBase d)
    (V : Fin d → ℕ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hline : ∀ n : ℕ, 1 ≤ n →
      (∫ t, frobeniusNorm (additiveFourierProduct σ n (fun i => V i • t)) ∂circleHaar) ≤
        C * θ ^ ((n : ℝ) / 2) * Real.exp (-ε * n)) (kind : (Fin d → ℤ) → EffKind)
    (hok : ∀ k, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      effKindOK σ base n G k (kind k) = true)
    (h0 : ∀ k, integerLineFrequency (fun i => (V i : ℤ)) k = 0 →
      ∀ a z, effMeanPart (kind k) a k z = a.re)
    (hne : ∀ k, integerLineFrequency (fun i => (V i : ℤ)) k ≠ 0 →
      ∀ a z, effMeanPart (kind k) a k z = 0) :
    EffGapData σ θ base := by
  obtain ⟨h, hh, hlt⟩ := effGap_level C ε hε 0
  refine ⟨h, C * Real.exp (-ε * h), kind, hh, ?_, hok, fun S c δ hS z => ?_⟩
  · have : 0 ≤ C * Real.exp (-ε * h) := by positivity
    simp only [mul_zero, Nat.cast_zero, zero_add, mul_one] at hlt
    linarith
  · have hφ : (fun (t : FrequencyCircle) i => V i • t) =
        torusAffineLine (fun i => (V i : ℤ)) (0 : Fin d → FrequencyCircle) := by
      funext t i
      simp [torusAffineLine]
    refine (effGap_mean circleHaar (fun t i => V i • t) (hφ ▸ effGap_line_continuous _ _)
      σ θ h kind S c δ hS z ?_).trans
      (add_le_add_left (effGap_normalize θ hθ h C _ _ (hline h hh)) δ)
    intro k a
    have h1 : ∀ t : FrequencyCircle, (fun i => V i • t) =
        torusAffineLine (fun i => (V i : ℤ)) (0 : Fin d → FrequencyCircle) t :=
      fun t => congrFun hφ t
    simp only [h1]
    rw [effGap_line_mean]
    by_cases hk : integerLineFrequency (fun i => (V i : ℤ)) k = 0
    · rw [h0 k hk, ite_eq_left hk]; simp [torusPhase]
    · rw [hne k hk, ite_eq_right hk]

/-- Paper: e:effective. The frequencies which vanish on the Perron direction are free. The first
moment on every circle in this direction is strictly below one after normalization. -/
theorem effGap_of_fibre (σ : Substitution (Fin 2)) (θ : ℝ) (hθ : 0 < θ) (base : EffBase 2)
    (C ε : ℝ) (htor : EffGapTorus σ θ C ε) (V W : Fin 2 → ℤ) (w : ℤ)
    (hdet : V 0 * W 1 - W 0 * V 1 ≠ 0) (hw0 : 0 ≤ w)
    (hw : ∀ h a, |((iterateSubstitution σ h a).map W).sum| ≤ w)
    (kind : (Fin 2 → ℤ) → EffKind)
    (hok : ∀ k, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      effKindOK σ base n G k (kind k) = true)
    (h0 : ∀ k, integerLineFrequency V k = 0 → kind k = .free)
    (hne : ∀ k, integerLineFrequency V k ≠ 0 → ∀ a z, effMeanPart (kind k) a k z = 0) :
    EffGapData σ θ base := by
  obtain ⟨hC, hε, htor⟩ := htor
  obtain ⟨K, hK⟩ := effGapBand_iterate σ W w hw0 hw
  obtain ⟨h, hh, hlt⟩ := effGap_level C ε hε K
  refine ⟨h, _, kind, hh, hlt, hok, fun S c δ hS z => ?_⟩
  refine (effGap_mean circleHaar (torusAffineLine V z) (effGap_line_continuous V z)
    σ θ h kind S c δ hS z ?_).trans (add_le_add_left ?_ δ)
  · intro k a
    rw [effGap_line_mean]
    by_cases hk : integerLineFrequency V k = 0
    · rw [h0 k hk, ite_eq_left hk]; rfl
    · rw [hne k hk, ite_eq_right hk]
  · have h1 := effGap_norm_fibre σ h ((h + 1) * K) V W hdet (hK h) z
    have h2 := effGap_normalize θ hθ h C _ _ (htor h hh)
    have h3 : 0 < θ ^ (-((h : ℝ) / 2)) := Real.rpow_pos_of_pos hθ _
    refine (mul_le_mul_of_nonneg_left h1 h3.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The gap data -/

/-- Paper: e:effective. The gap data if no nonzero integral row annihilates the Perron
column. -/
theorem effGap_independent (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : 1 < θ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (hd : 0 < d) (hind : ∀ k : Fin d → ℤ, ∑ i, (k i : ℝ) * v i = 0 → k = 0)
    (C ε : ℝ) (htor : EffGapTorus σ θ C ε) (base : EffBase d) : EffGapData σ θ base := by
  classical
  refine effGap_of_torus σ θ (by linarith) base C ε htor
    (fun k => if k = 0 then .free else .perron) (fun k => ?_) (by simp) (fun k hk a z => ?_)
  · by_cases hk : k = 0
    · simp only [hk, ite_true]
      exact ⟨0, fun n _ => ⟨0, fun G _ => rfl⟩⟩
    · simp only [hk, ite_false]
      exact effGap_perron_ok σ θ hprim hθ v hv hev hd base k fun h => hk (hind k h)
  · simp only [hk, ite_false]; rfl

/-- On two letters a base which kills one nonzero row annihilating a positive column `V` kills all
of them. -/
theorem effGap_kills_all (base : EffBase 2) (V : Fin 2 → ℕ) (hV : ∀ i, 0 < V i)
    (k l : Fin 2 → ℤ) (hk : effGapPair V k = 0) (hl : effGapPair V l = 0) (hk0 : k ≠ 0)
    (h : base.kills k = true) : base.kills l = true := by
  cases base with
  | torus =>
      simp only [EffBase.kills, decide_eq_true_eq] at h
      exact absurd (funext h) hk0
  | line u =>
      simp only [EffBase.kills, decide_eq_true_eq, Fin.sum_univ_two] at h ⊢
      unfold effGapPair at hk hl
      have hV0 : (0 : ℤ) < V 0 := by exact_mod_cast hV 0
      have hV1 : (0 : ℤ) < V 1 := by exact_mod_cast hV 1
      have hk1 : k 1 ≠ 0 := by
        intro h1
        rw [h1, zero_mul, add_zero] at hk
        have h2 := (mul_eq_zero.mp hk).resolve_right hV0.ne'
        exact hk0 (by funext i; fin_cases i <;> assumption)
      have hpar : k 1 * l 0 = k 0 * l 1 := by
        have : (k 1 * l 0 - k 0 * l 1) * V 0 = 0 := by
          linear_combination (k 1) * hl - (l 1) * hk
        linarith [(mul_eq_zero.mp this).resolve_right hV0.ne']
      have : k 1 * (l 0 * u 0 + l 1 * u 1) = 0 := by
        linear_combination (u 0 : ℤ) * hpar + (l 1) * h
      exact (mul_eq_zero.mp this).resolve_left hk1

/-- Paper: e:effective. The gap data for two letters. -/
theorem effGap_binary (σ : Substitution (Fin 2)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (base : EffBase 2) : EffGapData σ θ base := by
  classical
  have hE := masterE_binary σ θ hprim hθ
  obtain ⟨hθ1, v, hv, hev'⟩ := hθ
  have hev : ampRealIncidence σ *ᵥ v = θ • v := hev'
  have hθ0 : 0 < θ := by linarith
  obtain ⟨C, ε, hC, hε, hmom, -⟩ := hE.torus
  have htor : EffGapTorus σ θ C ε := ⟨hC, hε, fun n hn => (hmom n hn).2⟩
  by_cases hind : ∀ k : Fin 2 → ℤ, ∑ i, (k i : ℝ) * v i = 0 → k = 0
  · exact effGap_independent σ θ hprim hθ1 v hv hev two_pos hind C ε htor base
  push Not at hind
  obtain ⟨k₀, h0, hk₀⟩ := hind
  obtain ⟨V, β, hV, hiff, hstep, hβW⟩ := effGap_binary_data σ θ hθ1 v hv hev k₀ hk₀ h0
  have hfreq : ∀ k, integerLineFrequency (fun i => (V i : ℤ)) k = effGapPair V k := fun k => by
    simp [integerLineFrequency, effGapPair, Fin.sum_univ_two]
  have hperron : ∀ k, effGapPair V k ≠ 0 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      effKindOK σ base n G k .perron = true := fun k hk =>
    effGap_perron_ok σ θ hprim hθ1 v hv hev two_pos base k fun h => hk ((hiff k).mp h)
  have hfree : ∀ k, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G₀ : ℕ, ∀ G ≥ G₀,
      effKindOK σ base n G k .free = true := fun k => ⟨0, fun n _ => ⟨0, fun G _ => rfl⟩⟩
  by_cases hβ1 : |β| = 1
  · -- the resonant frequencies are free
    obtain ⟨W, w, hdet, hw0, hw⟩ := hβW hβ1
    refine effGap_of_fibre σ θ hθ0 base C ε htor (fun i => (V i : ℤ)) W w hdet hw0 hw
      (fun k => if effGapPair V k = 0 then .free else .perron) (fun k => ?_) (fun k hk => ?_)
      (fun k hk a z => ?_)
    · by_cases hk : effGapPair V k = 0
      · simp only [hk, ite_true]; exact hfree k
      · simp only [hk, ite_false]; exact hperron k hk
    · rw [hfreq] at hk; simp only [hk, ite_true]
    · rw [hfreq] at hk; simp only [hk, ite_false]; rfl
  by_cases hzero : ∀ k, effGapPair V k = 0 → β = 0 ∨ base.kills k = true
  · -- the resonant frequencies are constant along the orbit
    obtain ⟨C', ε', hC', hε', hmom', -⟩ := hE.line V hV
    refine effGap_of_line σ θ hθ0 base V C' ε' hC' hε' (fun n hn => (hmom' n hn).2)
      (fun k => if effGapPair V k = 0 then .zero β else .perron) (fun k => ?_)
      (fun k hk a z => ?_) (fun k hk a z => ?_)
    · by_cases hk : effGapPair V k = 0
      · simp only [hk, ite_true]
        refine ⟨0, fun n _ => ⟨0, fun G _ => ?_⟩⟩
        simp only [effKindOK, decide_eq_true_eq]
        exact ⟨hstep k hk, hzero k hk⟩
      · simp only [hk, ite_false]; exact hperron k hk
    · rw [hfreq] at hk; simp only [hk, ite_true]; rfl
    · rw [hfreq] at hk; simp only [hk, ite_false]; rfl
  · -- the resonant frequencies grow like a power of the second eigenvalue
    push Not at hzero
    obtain ⟨k₁, hk₁, hβ0, hkill⟩ := hzero
    have hβ2 : 2 ≤ |β| := by
      have := abs_pos.mpr hβ0
      omega
    refine effGap_of_torus σ θ hθ0 base C ε htor
      (fun k => if k = 0 then .free else if effGapPair V k = 0 then .eigen β else .perron)
      (fun k => ?_) (by simp) (fun k hk a z => ?_)
    · by_cases hk0 : k = 0
      · simp only [hk0, ite_true]; exact hfree 0
      by_cases hk : effGapPair V k = 0
      · simp only [hk0, hk, ite_true, ite_false]
        refine effGap_eigen_ok σ base k β (hstep k hk) hβ2 ?_
        by_contra hcon
        exact hkill (effGap_kills_all base V hV k k₁ hk hk₁ hk0 (by simpa using hcon))
      · simp only [hk0, hk, ite_false]; exact hperron k hk
    · by_cases hk' : effGapPair V k = 0
      · simp only [hk, hk', ite_true, ite_false]; rfl
      · simp only [hk, hk', ite_false]; rfl

set_option linter.unusedVariables false in
/-- Paper: e:effective. The gap data for both classes of the theorem. The positivity of the
base is not needed here. -/
theorem effGapData_holds (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hclass : EffClass σ θ) (base : EffBase d)
    (hbase : base.Positive) : EffGapData σ θ base := by
  rcases hclass with ⟨hirr, hpisot⟩ | hd
  · obtain ⟨C, ε, hC, hε, hmom, -⟩ := (masterE_pisot σ θ hprim hθ hirr hpisot).torus
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h
        exact absurd hirr (by
          simp [IrreducibleIncidence, Matrix.charpoly_isEmpty])
      · exact h
    obtain ⟨hθ1, v, hv, hev⟩ := hθ
    refine effGap_independent σ θ hprim hθ1 v hv hev hd (fun k hk => ?_) C ε
      ⟨hC, hε, fun n hn => (hmom n hn).2⟩ base
    by_contra hk0
    have hv0 : v ≠ 0 := fun h => (hv ⟨0, hd⟩).ne' (congrFun h _)
    refine ampRow_dot_ne_zero σ hirr θ v hv0 hev (fun i => (k i : ℚ)) (fun h => hk0 ?_) ?_
    · funext i
      have := congrFun h i
      simpa using this
    · simpa using hk
  · subst hd
    exact effGap_binary σ θ hprim hθ base

end GelfondSarnak.Spectral
