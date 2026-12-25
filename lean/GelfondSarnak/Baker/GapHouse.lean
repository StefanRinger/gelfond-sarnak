import GelfondSarnak.Baker.GapDenominator

/-!
# House of the algebraic half-lattice jet of three logarithms

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Lemma 10 (p. 188), house bound.

Generalizes `ValueGapHouse.lean` of `LambertDigits`. Every conjugate of `√x`
(`x ∈ {u, v, w}`) has absolute value at most `mulHeight₁ x = exp(logHeight₁ x)`
(`norm_embedding_le_mulHeight₁`), so the third root costs `exp(2 L₃ S H)` through
`logHeight₁ w ≤ H`, uniformly in `w`. Deviation from the analytic budget: the fixed numbers
enter through `logHeight₁ u`, `logHeight₁ v` instead of `log u`, `log v` (conjugates of `√u`
need not be bounded by `√u`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms
open Height

/-- Summand bound with free logarithmic heights `hu, hv` (shape of `tripleSummandBound`). -/
def tripleHouseBound (P : TripleParameters) (hu hv B Hw K : ℝ) : ℝ :=
  K * (((P.T.factorial : ℝ) *
      Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
    ((((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ P.T) *
    Real.exp (6 * (P.S : ℝ) * ((P.L₁ : ℝ) * hu + (P.L₂ : ℝ) * hv + (P.L₃ : ℝ) * (Hw + 1))))

/-- Conjugates of a square root of `x ∈ K` are bounded by `mulHeight₁ x`. -/
theorem tripleRoot_embedding_norm_le (b : BakerPair) (w : b.K) (x : b.K)
    (ρ : tripleRootField b w) (hρ : ρ ^ 2 = algebraMap b.K (tripleRootField b w) x)
    (σ : tripleRootField b w →+* ℂ) : ‖σ ρ‖ ≤ mulHeight₁ x := by
  have hsq : ‖σ ρ‖ ^ 2 ≤ mulHeight₁ x := by
    rw [← norm_pow, ← map_pow, hρ]
    exact norm_embedding_le_mulHeight₁ x (σ.comp (algebraMap b.K (tripleRootField b w)))
  have h1 := one_le_mulHeight₁ x
  have h0 := norm_nonneg (σ ρ)
  nlinarith

theorem tripleRoot_pow_embedding_norm_le (b : BakerPair) (w : b.K) (x : b.K)
    (ρ : tripleRootField b w) (hρ : ρ ^ 2 = algebraMap b.K (tripleRootField b w) x)
    (σ : tripleRootField b w →+* ℂ) (n m : ℕ) (hnm : n ≤ m) (Hx : ℝ) (hHx : logHeight₁ x ≤ Hx) :
    ‖σ (ρ ^ n)‖ ≤ Real.exp ((m : ℝ) * Hx) := by
  have hm : mulHeight₁ x = Real.exp (logHeight₁ x) := (Real.exp_log (mulHeight₁_pos x)).symm
  have hρ' := tripleRoot_embedding_norm_le b w x ρ hρ σ
  rw [hm] at hρ'
  have hH0 : 0 ≤ Hx := (zero_le_logHeight₁ x).trans hHx
  rw [map_pow, norm_pow]
  calc
    _ ≤ Real.exp (logHeight₁ x) ^ n := pow_le_pow_left₀ (norm_nonneg _) hρ' _
    _ = Real.exp ((n : ℝ) * logHeight₁ x) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hn : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact mul_le_mul hn hHx (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

/-- The three root powers of a supported summand. -/
theorem tripleRoot_powers_embedding_norm_le (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (J s : ℕ) (hs : s ≤ 2 ^ (J + 1) * P.S) (i j l : ℕ)
    (hi : i * 2 ^ J ≤ P.L₁) (hj : j * 2 ^ J ≤ P.L₂) (hl : l * 2 ^ J ≤ P.L₃) (Hw : ℝ)
    (hHw : logHeight₁ w ≤ Hw) (σ : tripleRootField b w →+* ℂ) :
    ‖σ (tripleRootU b w ^ (i * s) * tripleRootV b w ^ (j * s) * tripleRootW b w ^ (l * s))‖ ≤
      Real.exp (6 * (P.S : ℝ) * ((P.L₁ : ℝ) * logHeight₁ b.u + (P.L₂ : ℝ) * logHeight₁ b.v +
        (P.L₃ : ℝ) * (Hw + 1))) := by
  have eu := tripleRoot_pow_embedding_norm_le b w b.u _ (tripleRootU_sq b w) σ (i * s)
    (2 * P.L₁ * P.S) (dyadic_support_exponent_le P.L₁ P.S J i s hi hs) _ le_rfl
  have ev := tripleRoot_pow_embedding_norm_le b w b.v _ (tripleRootV_sq b w) σ (j * s)
    (2 * P.L₂ * P.S) (dyadic_support_exponent_le P.L₂ P.S J j s hj hs) _ le_rfl
  have ew := tripleRoot_pow_embedding_norm_le b w w _ (tripleRootW_sq b w hw) σ (l * s)
    (2 * P.L₃ * P.S) (dyadic_support_exponent_le P.L₃ P.S J l s hl hs) _ hHw
  rw [map_mul, map_mul, norm_mul, norm_mul]
  calc
    _ ≤ Real.exp (((2 * P.L₁ * P.S : ℕ) : ℝ) * logHeight₁ b.u) *
        Real.exp (((2 * P.L₂ * P.S : ℕ) : ℝ) * logHeight₁ b.v) *
        Real.exp (((2 * P.L₃ * P.S : ℕ) : ℝ) * Hw) :=
      mul_le_mul (mul_le_mul eu ev (norm_nonneg _) (Real.exp_nonneg _)) ew (norm_nonneg _)
        (by positivity)
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hu := zero_le_logHeight₁ b.u
      have hv := zero_le_logHeight₁ b.v
      have hH0 : 0 ≤ Hw := (zero_le_logHeight₁ w).trans hHw
      have h1 : (0 : ℝ) ≤ (P.L₁ : ℝ) * P.S := by positivity
      have h2 : (0 : ℝ) ≤ (P.L₂ : ℝ) * P.S := by positivity
      have h3 : (0 : ℝ) ≤ (P.L₃ : ℝ) * P.S := by positivity
      push_cast
      nlinarith [mul_nonneg h1 hu, mul_nonneg h2 hv, mul_nonneg h3 hH0]

/-- Raw bound for every conjugate of the algebraic half jet. -/
theorem tripleHalfJetAlgebraic_embedding_norm_le (b : BakerPair) (w : b.K) (hw : 0 < (w : ℝ))
    (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ s : ℕ) (c : TripleCoefficients P)
    (B K Hw : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B)
    (hL : 1 ≤ P.L₁) (hr : r ≤ P.T) (hk : k₁ + k₂ ≤ P.T) (hs : s ≤ 2 ^ (J + 1) * P.S)
    (hK : 0 ≤ K) (hcoeff : tripleCoefficientBound P c K) (hsupport : tripleSupport P J c)
    (hHw : logHeight₁ w ≤ Hw) (σ : tripleRootField b w →+* ℂ) :
    ‖σ (tripleHalfJetAlgebraic b w P b₁ b₂ N J r k₁ k₂ s c)‖ ≤
      (tripleCard P : ℝ) *
        tripleHouseBound P (logHeight₁ b.u) (logHeight₁ b.v) B Hw K := by
  classical
  set U := tripleHouseBound P (logHeight₁ b.u) (logHeight₁ b.v) B Hw K with hUdef
  have hB0 : 0 ≤ B := by linarith
  have hU : 0 ≤ U := by rw [hUdef]; unfold tripleHouseBound; positivity
  have hpoint : (s : ℝ) / (2 : ℝ) ^ (J + 1) ≤ P.S := by
    apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
    have hh : (s : ℝ) ≤ (2 : ℝ) ^ (J + 1) * (P.S : ℝ) := by exact_mod_cast hs
    nlinarith
  have hfac : (r.factorial : ℝ) ≤ P.T.factorial := by exact_mod_cast Nat.factorial_le hr
  have hsum : ‖σ (∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : tripleRootField b w) *
      (((Polynomial.derivative^[r]) (dyadicFeldmanBasis (F := tripleRootField b w) P.R P.M t)).eval
        ((s : tripleRootField b w) / (2 : tripleRootField b w) ^ (J + 1))) *
      (((i : ℕ) : tripleRootField b w) -
        ((l : ℕ) : tripleRootField b w) * ((b₁ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₁ *
      (((j : ℕ) : tripleRootField b w) -
        ((l : ℕ) : tripleRootField b w) * ((b₂ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₂ *
      (tripleRootU b w ^ ((i : ℕ) * s) * tripleRootV b w ^ ((j : ℕ) * s) *
        tripleRootW b w ^ ((l : ℕ) * s)))‖ ≤ (tripleCard P : ℝ) * U := by
    simp only [map_sum]
    apply triple_fourfold_norm_sum_le
    intro t i j l
    by_cases hc : c t i j l = 0
    · simpa only [hc, Int.cast_zero, zero_mul, map_zero, norm_zero] using hU
    obtain ⟨hi, hj, hl⟩ := tripleSupport_index_bounds P J c hsupport t i j l hc
    have hd : ‖σ (((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := tripleRootField b w) P.R P.M t)).eval
          ((s : tripleRootField b w) / (2 : tripleRootField b w) ^ (J + 1)))‖ ≤
        (P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by
      have hh := dyadicFeldmanBasis_rational_derivative_embedding_norm_le
        σ P.R P.M t r s (2 ^ (J + 1))
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
      apply hh.trans
      have hS0 : (0 : ℝ) ≤ P.S := Nat.cast_nonneg _
      apply mul_le_mul hfac
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg P.M)))
        (Real.exp_nonneg _) (by positivity)
    have hα : σ ((((i : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
        ((b₁ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₁) *
        σ ((((j : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
        ((b₂ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₂) =
        tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂ := by
      simp only [map_pow, map_sub, map_mul, map_div₀, map_natCast, map_intCast, tripleAlphaC]
    have hf := triple_direction_power_norm_le P b₁ b₂ N k₁ k₂ B i j l hN hB hb₁ hb₂ hL hk
    rw [← hα, norm_mul] at hf
    have hv := tripleRoot_powers_embedding_norm_le b w hw P J s hs (i : ℕ) (j : ℕ) (l : ℕ)
      hi hj hl Hw hHw σ
    have hcoef : ‖σ (c t i j l : tripleRootField b w)‖ ≤ K := by
      simpa only [map_intCast, Complex.norm_intCast] using hcoeff t i j l
    rw [hUdef]
    unfold tripleHouseBound
    simp only [map_mul, norm_mul] at hv hf ⊢
    have e1 : 0 ≤ (P.T.factorial : ℝ) *
        Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by positivity
    have e2 : 0 ≤ (((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ P.T := by positivity
    calc
      _ = ‖σ (c t i j l : tripleRootField b w)‖ *
          ‖σ (((Polynomial.derivative^[r])
            (dyadicFeldmanBasis (F := tripleRootField b w) P.R P.M t)).eval
            ((s : tripleRootField b w) / (2 : tripleRootField b w) ^ (J + 1)))‖ *
          (‖σ ((((i : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
            ((b₁ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₁)‖ *
          ‖σ ((((j : ℕ) : tripleRootField b w) - ((l : ℕ) : tripleRootField b w) *
            ((b₂ : tripleRootField b w) / (N : tripleRootField b w))) ^ k₂)‖) *
          (‖σ (tripleRootU b w ^ ((i : ℕ) * s))‖ * ‖σ (tripleRootV b w ^ ((j : ℕ) * s))‖ *
            ‖σ (tripleRootW b w ^ ((l : ℕ) * s))‖) := by
        simp only [map_pow, norm_pow]; ring
      _ ≤ K * ((P.T.factorial : ℝ) *
          Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
          ((((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ P.T) *
          Real.exp (6 * (P.S : ℝ) * ((P.L₁ : ℝ) * logHeight₁ b.u +
            (P.L₂ : ℝ) * logHeight₁ b.v + (P.L₃ : ℝ) * (Hw + 1))) := by
        gcongr
      _ = _ := by ring
  have hinv : ‖σ (((2 : tripleRootField b w) ^ (J * r))⁻¹)‖ ≤ 1 := by
    have hh : (1 : ℝ) ≤ 2 ^ (J * r) := one_le_pow₀ (by norm_num)
    simpa only [map_inv₀, map_pow, map_ofNat, norm_inv, norm_pow, Complex.norm_ofNat] using
      inv_le_one_of_one_le₀ hh
  rw [tripleHalfJetAlgebraic, map_mul, norm_mul]
  calc
    _ ≤ 1 * ((tripleCard P : ℝ) * U) := mul_le_mul hinv hsum (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

/-! ## Budget of the house -/

/-- House constant: `C_h = a_c + 204 d + 3(h(u) + h(v)) + 20`. -/
def tripleHouseConstant (b : BakerPair) (a_c : ℝ) : ℝ :=
  a_c + 204 * (b.degree : ℝ) + 3 * (logHeight₁ b.u + logHeight₁ b.v) + 20

/-- Copy of `triple_outer_raw_le_exp` (AnalyticBudget) with logarithmic heights in place of
`log u`, `log v`: `card · U ≤ exp(C_h X)`. -/
theorem triple_house_raw_le_exp (b : BakerPair) (ν H ℓ W : ℕ) (B a_c : ℝ)
    (h : TripleScaleHyp ν H ℓ W B) :
    (tripleCard (tripleParameters b.degree ν H ℓ W) : ℝ) *
        tripleHouseBound (tripleParameters b.degree ν H ℓ W) (logHeight₁ b.u)
          (logHeight₁ b.v) B (H : ℝ) (Real.exp (a_c * tripleScale ν 9 H ℓ W)) ≤
      Real.exp (tripleHouseConstant b a_c * tripleScale ν 9 H ℓ W) := by
  set X := tripleScale ν 9 H ℓ W
  have hcard := h.card_le b.degree
  rw [← tripleParameters_card] at hcard
  have hfac := h.factorial_T_le (tripleParameters b.degree ν H ℓ W).T (by
    simp only [tripleParameters]; push_cast; ring)
  have hfel := h.feldman_exponent_le (ℓ := ℓ) b.degree
  have hdir := h.direction_pow_le
  have hph := h.phase_le (logHeight₁ b.u) (logHeight₁ b.v) (zero_le_logHeight₁ _)
    (zero_le_logHeight₁ _)
  unfold tripleHouseBound
  simp only [tripleParameters] at hfac ⊢
  have hB0 : (0 : ℝ) ≤ B := by linarith [h.B_one]
  have hU : Real.exp (a_c * X) * ((((ν ^ 8 * H * ℓ).factorial : ℝ) *
        Real.exp (((12 * b.degree * ν ^ 7 * H : ℕ) : ℝ) *
          (6 * ((ν ^ 2 * W : ℕ) : ℝ) + 2 * ((ν * W : ℕ) : ℝ) + 1))) *
        ((((ν ^ 6 * H * ℓ : ℕ) : ℝ) + ((ν ^ 6 * H * ℓ : ℕ) : ℝ) + ((ν ^ 6 * ℓ : ℕ) : ℝ)) * B) ^
          (ν ^ 8 * H * ℓ) *
        Real.exp (6 * ((ν ^ 2 * W : ℕ) : ℝ) * (((ν ^ 6 * H * ℓ : ℕ) : ℝ) * logHeight₁ b.u +
          ((ν ^ 6 * H * ℓ : ℕ) : ℝ) * logHeight₁ b.v + ((ν ^ 6 * ℓ : ℕ) : ℝ) * ((H : ℝ) + 1)))) ≤
      Real.exp (a_c * X) * ((Real.exp (5 * X) * Real.exp (108 * (b.degree : ℝ) * X)) *
          Real.exp (3 * X) *
          Real.exp (3 * (logHeight₁ b.u + logHeight₁ b.v + 2) * X)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact mul_le_mul (mul_le_mul (mul_le_mul hfac (Real.exp_le_exp.mpr hfel) (Real.exp_nonneg _)
      (Real.exp_nonneg _)) hdir (pow_nonneg (mul_nonneg (by positivity) hB0) _) (by positivity))
      (Real.exp_le_exp.mpr hph) (Real.exp_nonneg _) (by positivity)
  calc
    _ ≤ Real.exp ((96 * (b.degree : ℝ) + 5) * X) *
        (Real.exp (a_c * X) * ((Real.exp (5 * X) * Real.exp (108 * (b.degree : ℝ) * X)) *
          Real.exp (3 * X) *
          Real.exp (3 * (logHeight₁ b.u + logHeight₁ b.v + 2) * X))) :=
      mul_le_mul hcard hU (by positivity) (Real.exp_nonneg _)
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold tripleHouseConstant
      have := h.one_le_scale
      nlinarith

end GelfondSarnak.Baker
