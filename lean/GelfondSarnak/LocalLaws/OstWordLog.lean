import GelfondSarnak.LocalLaws.OstWordRatio
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# The cumulant expansion of the word law (Lemma `cllt:o-mgf`)

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:o-mgf`: "There are `τ > 0` and an analytic `F`
on `|t| < τ` with `E exp(t z(U)) = exp(F(t))`, `F(0) = 0`,
`F(t) = M_L t + V_L t²/2 + O(L|t|³)`, `M_L, V_L ≍ L`, and `M_{L+1} − M_L, V_{L+1} − V_L = O(1)`."

* `ost_cauchy_taylor`: the Cauchy estimate for the cubic Taylor remainder;
* `ost_logmgf_derivs`: `F'(0) = mean`, `F''(0) = variance` for the logarithm of a finite mgf;
* `ostWordMoments_holds : OstWordMomentsStatement` and `ostMeanVarOrder_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter Topology
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Cauchy estimates -/

theorem ost_closedBall_sub {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.closedBall (0 : ℂ) (3 * ρ / 4) ⊆ Metric.ball (0 : ℂ) ρ := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  rw [Metric.mem_ball]
  linarith

/-- Cauchy's estimate for the Taylor coefficients at `0`, radius `3ρ/4`. -/
theorem ost_cauchy_coeff {f : ℂ → ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (hK : ∀ t ∈ Metric.ball (0 : ℂ) ρ, ‖f t‖ ≤ K)
    (n : ℕ) : ‖iteratedDeriv n f 0‖ ≤ n.factorial * K / (3 * ρ / 4) ^ n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity)
    (hf.diffContOnCl_ball (ost_closedBall_sub hρ)) fun z hz => hK z ?_
  exact ost_closedBall_sub hρ (Metric.sphere_subset_closedBall hz)

/-- The cubic Taylor remainder: for `|t| < ρ/2`,
`|f(t) − f(0) − f'(0)t − f''(0)t²/2| ≤ 8K|t|³/ρ³`. -/
theorem ost_cauchy_taylor {f : ℂ → ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (hK : ∀ t ∈ Metric.ball (0 : ℂ) ρ, ‖f t‖ ≤ K)
    {t : ℂ} (ht : ‖t‖ < ρ / 2) :
    ‖f t - (f 0 + deriv f 0 * t + iteratedDeriv 2 f 0 * t ^ 2 / 2)‖ ≤ 8 * K / ρ ^ 3 * ‖t‖ ^ 3 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Metric.mem_ball_self hρ))
  have hR0 : 0 < 3 * ρ / 4 := by positivity
  have htb : t ∈ Metric.ball (0 : ℂ) ρ := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf htb
  rw [← hasSum_nat_add_iff' 3] at hs
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ‖t‖ / (3 * ρ / 4) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x < 2 / 3 := by
    rw [hx, div_lt_iff₀ hR0]; linarith
  have hg : HasSum (fun n : ℕ => K * x ^ 3 * x ^ n) (K * x ^ 3 * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left _
  have hbd : ∀ n : ℕ, ‖((n + 3).factorial : ℂ)⁻¹ • (t - 0) ^ (n + 3) •
      iteratedDeriv (n + 3) f 0‖ ≤ K * x ^ 3 * x ^ n := by
    intro n
    have hc := ost_cauchy_coeff hρ hf hK (n + 3)
    rw [norm_smul, norm_smul, sub_zero, norm_pow, norm_inv, Complex.norm_natCast]
    have hf0 : (0 : ℝ) < ((n + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc ((n + 3).factorial : ℝ)⁻¹ * (‖t‖ ^ (n + 3) * ‖iteratedDeriv (n + 3) f 0‖)
        ≤ ((n + 3).factorial : ℝ)⁻¹ *
            (‖t‖ ^ (n + 3) * ((n + 3).factorial * K / (3 * ρ / 4) ^ (n + 3))) := by
          gcongr
      _ = K * (‖t‖ ^ (n + 3) / (3 * ρ / 4) ^ (n + 3)) := by field_simp
      _ = K * x ^ (n + 3) := by rw [hx, ← div_pow]
      _ = K * x ^ 3 * x ^ n := by ring
  have hle := hs.norm_le_of_bounded hg hbd
  have hsum : ∑ i ∈ range 3, ((i.factorial : ℂ)⁻¹ • (t - 0) ^ i • iteratedDeriv i f 0) =
      f 0 + deriv f 0 * t + iteratedDeriv 2 f 0 * t ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_zero, smul_eq_mul,
      iteratedDeriv_zero, iteratedDeriv_one]
    norm_num
    ring
  rw [hsum] at hle
  refine hle.trans ?_
  have h3 : (1 - x)⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc K * x ^ 3 * (1 - x)⁻¹ ≤ K * x ^ 3 * 3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 64 / 9 * K / ρ ^ 3 * ‖t‖ ^ 3 := by
        rw [hx, div_pow]; field_simp; ring
    _ ≤ 8 * K / ρ ^ 3 * ‖t‖ ^ 3 := by
        gcongr; norm_num

/-! ### Derivatives of a logarithm of a finite mgf -/

theorem ost_hasDerivAt_expsum (s : Finset ℕ) (x : ℕ → ℕ) (k : ℕ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => ∑ v ∈ s, (x v : ℂ) ^ k * Complex.exp (t * x v))
      (∑ v ∈ s, (x v : ℂ) ^ (k + 1) * Complex.exp (t * x v)) t := by
  refine HasDerivAt.fun_sum fun v _ => ?_
  have h := ((hasDerivAt_mul_const (x := t) (x v : ℂ)).cexp).const_mul ((x v : ℂ) ^ k)
  convert h using 1
  ring

theorem ost_eventually_ball {ρ : ℝ} {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) ρ) :
    ∀ᶠ y in 𝓝 t, y ∈ Metric.ball (0 : ℂ) ρ :=
  Metric.isOpen_ball.mem_nhds ht

/-- `F'(0)` and `F''(0)` for `exp F = E exp(t x)`. -/
theorem ost_logmgf_derivs {Q : ℕ} (hQ : 0 < Q) (x : ℕ → ℕ) {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 ρ))
    (hexp : ∀ t ∈ Metric.ball (0 : ℂ) ρ,
      Complex.exp (F t) = (∑ v ∈ range Q, Complex.exp (t * x v)) / Q) :
    deriv F 0 = (∑ v ∈ range Q, (x v : ℂ)) / Q ∧
      iteratedDeriv 2 F 0 =
        (∑ v ∈ range Q, (x v : ℂ) ^ 2) / Q - ((∑ v ∈ range Q, (x v : ℂ)) / Q) ^ 2 := by
  set m : ℕ → ℂ → ℂ := fun k t => ∑ v ∈ range Q, (x v : ℂ) ^ k * Complex.exp (t * x v) with hm
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hm0 : ∀ t, m 0 t = ∑ v ∈ range Q, Complex.exp (t * x v) := by
    intro t; simp [hm]
  have hmd : ∀ k t, HasDerivAt (m k) (m (k + 1) t) t := fun k t =>
    ost_hasDerivAt_expsum (range Q) x k t
  have hm0ne : ∀ t ∈ Metric.ball (0 : ℂ) ρ, m 0 t ≠ 0 := by
    intro t ht h0
    have := hexp t ht
    rw [← hm0, h0, zero_div] at this
    exact Complex.exp_ne_zero _ this
  -- `F' = m₁/m₀` on the ball
  have hderiv : ∀ t ∈ Metric.ball (0 : ℂ) ρ, deriv F t = m 1 t / m 0 t := by
    intro t ht
    have hFt : HasDerivAt F (deriv F t) t :=
      (hF.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
    have h1 := hFt.cexp
    have h2 : HasDerivAt (fun y => Complex.exp (F y)) (m 1 t / Q) t := by
      have := (hmd 0 t).div_const (Q : ℂ)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [ost_eventually_ball ht] with y hy
      rw [hexp y hy, hm0]
    have h3 := h1.unique h2
    rw [hexp t ht, ← hm0] at h3
    field_simp [hm0ne t ht] at h3 ⊢
    linear_combination h3
  have h0b : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hm00 : ∀ k, m k 0 = ∑ v ∈ range Q, (x v : ℂ) ^ k := by
    intro k; simp [hm]
  refine ⟨?_, ?_⟩
  · rw [hderiv 0 h0b, hm00, hm00]
    simp only [pow_one, pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hev : deriv F =ᶠ[𝓝 0] fun t => m 1 t / m 0 t := by
      filter_upwards [ost_eventually_ball h0b] with y hy
      exact hderiv y hy
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hdiv := (hmd 1 0).div (hmd 0 0) (hm0ne 0 h0b)
    rw [show (fun t => m 1 t / m 0 t) = m 1 / m 0 from rfl, hdiv.deriv, hm00, hm00, hm00]
    simp only [pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one, pow_one,
      show (1 + 1 : ℕ) = 2 from rfl]
    field_simp

/-! ### The word law -/

theorem ostWordMean_complex (a : ℕ → ℕ) (L : ℕ) :
    (ostWordMean a L : ℂ) = (∑ v ∈ range (q a L), (z a v : ℂ)) / (q a L : ℂ) := by
  unfold ostWordMean; push_cast; rfl

theorem ostWordVar_eq (hb : Bounded a A) (L : ℕ) :
    ostWordVar a L = (∑ v ∈ range (q a L), (z a v : ℝ) ^ 2) / q a L - ostWordMean a L ^ 2 := by
  have hq := cost_q_pos_real hb L
  unfold ostWordVar
  have e : ∀ v ∈ range (q a L), ((z a v : ℝ) - ostWordMean a L) ^ 2 =
      (z a v : ℝ) ^ 2 - 2 * ostWordMean a L * (z a v : ℝ) + ostWordMean a L ^ 2 := by
    intro v _; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  have hM : ∑ v ∈ range (q a L), (z a v : ℝ) = q a L * ostWordMean a L := by
    unfold ostWordMean; field_simp
  rw [hM]
  field_simp
  ring

theorem ostWordVar_complex (hb : Bounded a A) (L : ℕ) :
    (ostWordVar a L : ℂ) = (∑ v ∈ range (q a L), (z a v : ℂ) ^ 2) / (q a L : ℂ) -
      ((∑ v ∈ range (q a L), (z a v : ℂ)) / (q a L : ℂ)) ^ 2 := by
  rw [ostWordVar_eq hb, ← ostWordMean_complex]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_natCast]

/-- `F_L'(0) = M_L`, `F_L''(0) = V_L`. -/
theorem ostF_derivs (hb : Bounded a A) (L : ℕ) :
    deriv (ostF a L) 0 = (ostWordMean a L : ℂ) ∧
      iteratedDeriv 2 (ostF a L) 0 = (ostWordVar a L : ℂ) := by
  have h := ost_logmgf_derivs (cost_q_pos hb L) (z a) (ostTau_pos hb) (ostF_differentiableOn hb L)
    (fun t ht => by
      rw [ostF_exp hb (by simpa using (Metric.mem_ball.mp ht).le) L]; rfl)
  rw [ostWordMean_complex, ostWordVar_complex hb]
  exact h

theorem ostF_succ (a : ℕ → ℕ) (L : ℕ) : ostF a (L + 1) = ostF a L + ostG a L := by
  funext t; unfold ostF; rw [Finset.sum_range_succ]; rfl

theorem ost_mem_ball_le {t : ℂ} {ρ : ℝ} (ht : t ∈ Metric.ball (0 : ℂ) ρ) : ‖t‖ ≤ ρ := by
  simpa using (Metric.mem_ball.mp ht).le

/-- Paper: `cllt:o-mgf`. `M_{L+1} − M_L = O(1)` and `V_{L+1} − V_L = O(1)`. -/
theorem ost_increments (hb : Bounded a A) : ∃ C : ℝ, ∀ L : ℕ,
    |ostWordMean a (L + 1) - ostWordMean a L| ≤ C ∧
      |ostWordVar a (L + 1) - ostWordVar a L| ≤ C := by
  set τ := ostTau A
  have hτ : 0 < τ := ostTau_pos hb
  refine ⟨1 / (3 * τ) + 8 / (9 * τ ^ 2), fun L => ?_⟩
  have hgD := ostG_differentiableOn hb (a := a) L
  have hFD := ostF_differentiableOn hb (a := a) L
  have hgK : ∀ t ∈ Metric.ball (0 : ℂ) τ, ‖ostG a L t‖ ≤ 1 / 4 := fun t ht =>
    ostG_norm_le hb (ost_mem_ball_le ht) L
  have h0b : (0 : ℂ) ∈ Metric.ball (0 : ℂ) τ := Metric.mem_ball_self hτ
  have hnhds := Metric.isOpen_ball.mem_nhds h0b
  have hc1 := ost_cauchy_coeff hτ hgD hgK 1
  have hc2 := ost_cauchy_coeff hτ hgD hgK 2
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hc1 hc2
  have hb1 : 1 / 4 / (3 * τ / 4) = 1 / (3 * τ) := by ring
  have hb2 : 2 * (1 / 4 : ℝ) / (3 * τ / 4) ^ 2 = 8 / (9 * τ ^ 2) := by ring
  have hp1 : 0 ≤ 1 / (3 * τ) := by positivity
  have hp2 : 0 ≤ 8 / (9 * τ ^ 2) := by positivity
  obtain ⟨hM1, hV1⟩ := ostF_derivs hb (a := a) (L + 1)
  obtain ⟨hM0, hV0⟩ := ostF_derivs hb (a := a) L
  rw [ostF_succ] at hM1 hV1
  constructor
  · rw [deriv_add (hFD.differentiableAt hnhds) (hgD.differentiableAt hnhds), hM0] at hM1
    have : ((ostWordMean a (L + 1) - ostWordMean a L : ℝ) : ℂ) = deriv (ostG a L) 0 := by
      push_cast; rw [← hM1]; ring
    have h := congrArg norm this
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [h]
    have : ‖deriv (ostG a L) 0‖ ≤ 1 / (3 * τ) := hc1.trans_eq hb1
    linarith
  · have hev : deriv (ostF a L + ostG a L) =ᶠ[𝓝 0] deriv (ostF a L) + deriv (ostG a L) := by
      filter_upwards [ost_eventually_ball h0b] with y hy
      have hn := Metric.isOpen_ball.mem_nhds hy
      rw [Pi.add_apply, deriv_add (hFD.differentiableAt hn) (hgD.differentiableAt hn)]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      deriv_add ((hFD.deriv Metric.isOpen_ball).differentiableAt hnhds)
        ((hgD.deriv Metric.isOpen_ball).differentiableAt hnhds)] at hV1
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hV0 hc2
    rw [hV0] at hV1
    have : ((ostWordVar a (L + 1) - ostWordVar a L : ℝ) : ℂ) = deriv (deriv (ostG a L)) 0 := by
      push_cast; rw [← hV1]; ring
    have h := congrArg norm this
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [h]
    have : ‖deriv (deriv (ostG a L)) 0‖ ≤ 8 / (9 * τ ^ 2) := hc2.trans_eq hb2
    linarith

theorem ostWordVar_zero (a : ℕ → ℕ) : ostWordVar a 0 = 0 := by
  simp [ostWordVar, ostWordMean, ost_z_zero]

theorem ostWordMean_le (hb : Bounded a A) (L : ℕ) : ostWordMean a L ≤ A * L := by
  have hq := cost_q_pos_real hb L
  unfold ostWordMean
  rw [div_le_iff₀ hq]
  calc ∑ v ∈ range (q a L), (z a v : ℝ) ≤ ∑ _v ∈ range (q a L), ((A * L : ℕ) : ℝ) :=
        Finset.sum_le_sum fun v hv => by exact_mod_cast ost_z_le hb (Finset.mem_range.mp hv)
    _ = A * L * q a L := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Paper: `cllt:o-llt`, "We have `M_L, V_L ≍ L`". -/
theorem ostMeanVarOrder_holds : OstMeanVarOrderStatement := by
  intro a A hb
  obtain ⟨C, hC⟩ := ost_increments hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  have hVup : ∀ L : ℕ, ostWordVar a L ≤ C * L := by
    intro L
    induction L with
    | zero => rw [ostWordVar_zero]; simp
    | succ L ih =>
      have := (abs_le.mp (hC L).2).2
      push_cast; linarith
  have hg := ostGain_pos A
  refine ⟨ostGain A / 6, max (A : ℝ) C, by positivity, 6, fun L hL => ?_⟩
  have hL6 : (6 : ℝ) ≤ L := by exact_mod_cast hL
  have hlow : ∀ F : ℕ → ℝ, (F = ostWordVar a ∨ F = ostWordMean a) →
      ostGain A / 6 * L ≤ F L := by
    intro F hF
    have := ost_lower hb F hF L
    have h2 : ostGain A / 6 * L ≤ ostGain A * ((L : ℝ) - 3) / 3 := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      have : (L : ℝ) / 6 ≤ ((L : ℝ) - 3) / 3 := by linarith
      calc ostGain A * ((L : ℝ) / 6) ≤ ostGain A * (((L : ℝ) - 3) / 3) :=
            mul_le_mul_of_nonneg_left this hg.le
        _ = _ := by ring
    linarith
  have hL0 : (0 : ℝ) ≤ L := by positivity
  refine ⟨hlow _ (Or.inr rfl), ?_, hlow _ (Or.inl rfl), ?_⟩
  · exact (ostWordMean_le hb L).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
  · exact (hVup L).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0)

/-- Paper: `cllt:o-mgf`. -/
theorem ostWordMoments_holds : OstWordMomentsStatement := by
  intro a A hb
  set τ := ostTau A
  have hτ : 0 < τ := ostTau_pos hb
  refine ⟨⟨τ / 2, 8 * (1 / 4) / τ ^ 3, by positivity, fun L _ => ⟨ostF a L, ?_, ostF_zero hb L,
    fun t ht => ostF_exp hb ((ost_mem_ball_le ht).trans (by linarith)) L, fun t ht => ?_⟩⟩,
    ostMeanVarOrder_holds a A hb, ost_increments hb⟩
  · exact (ostF_differentiableOn hb L).mono (Metric.ball_subset_ball (by linarith))
  · have hK : ∀ s ∈ Metric.ball (0 : ℂ) τ, ‖ostF a L s‖ ≤ L / 4 := fun s hs =>
      ostF_norm_le hb (ost_mem_ball_le hs) L
    have htt : ‖t‖ < τ / 2 := by simpa using Metric.mem_ball.mp ht
    have h := ost_cauchy_taylor hτ (ostF_differentiableOn hb L) hK htt
    obtain ⟨hM, hV⟩ := ostF_derivs hb (a := a) L
    rw [ostF_zero hb, hM, hV, zero_add] at h
    refine h.trans (le_of_eq ?_)
    ring

end GelfondSarnak.LocalLaws
