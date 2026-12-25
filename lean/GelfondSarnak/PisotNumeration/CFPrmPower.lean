import GelfondSarnak.PisotNumeration.CFPrmCauchy

/-!
# The power estimate at the growing level

Paper, proof of Theorem `c:finite-state-primes`, rate paragraph: "For a rate take
`H ≍ X^ε` … comparison, failure, smoothing and `C_R − C` do so too, including the `log(2X)` in
the growing-scale failure bound." From the level estimate `CFPrmLevelEstimate` at
`R = ⌊ε₁ log_β X⌋` and `|C_R(b) − C(b)| ≤ K β^{−cR}`:
`sup_{b ≥ 0, I ⊂ [1, X]} |∑_{n ∈ I} Λ(n) a₀(P(n)+b) − |I|C(b)| ≤ K X^{1−η}` (`cfprm_power`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology

/-- The trivial bound `|∑_{n ∈ I} Λ(n) f(P(n)+b)| ≤ |I| log X`. -/
theorem cfprm_sum_norm_le {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) (P : Polynomial ℚ) {X : ℝ}
    (b m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X) :
    ‖cfprmSum f P b m₁ m₂‖ ≤ (Finset.Icc m₁ m₂).card * Real.log X := by
  unfold cfprmSum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc m₁ m₂, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * f (intEval P n + b).toNat‖
      ≤ ∑ _n ∈ Finset.Icc m₁ m₂, Real.log X := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hm₁ hn.1
        have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn.2) hm₂
        calc ArithmeticFunction.vonMangoldt n * ‖f (intEval P n + b).toNat‖
            ≤ ArithmeticFunction.vonMangoldt n * 1 :=
              mul_le_mul_of_nonneg_left (hf _) ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log n := by rw [mul_one]; exact ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log X := Real.log_le_log (by linarith) hnX
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cfprm_card_Icc_le {m₁ m₂ : ℕ} {X : ℝ} (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X) :
    ((Finset.Icc m₁ m₂).card : ℝ) ≤ X := by
  rw [Nat.card_Icc]
  have : m₂ + 1 - m₁ ≤ m₂ := by omega
  exact le_trans (by exact_mod_cast this) hm₂

/-- `X^{1−a} ≤ X^{1−η}` for `X ≥ 1` and `η ≤ a`. -/
theorem cfprm_rpow_mono {X : ℝ} (hX : 1 ≤ X) {a η : ℝ} (h : η ≤ a) :
    X ^ (1 - a) ≤ X ^ (1 - η) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

/-- `β^{−aR} ≤ β^a X^{−aε}` for `R = ⌊ε log_β X⌋`, `a ≥ 0`. -/
theorem cfprm_level_rpow {β : ℝ} (hβ : 1 < β) {X ε a : ℝ} (hX : 0 < X) (ha : 0 ≤ a) {R : ℕ}
    (hR : ε * Real.logb β X < R + 1) :
    β ^ (-(a * (R : ℝ))) ≤ β ^ a * X ^ (-(a * ε)) := by
  have hβ0 : 0 < β := by linarith
  have hX' : X ^ (-(a * ε)) = β ^ (-(a * ε * Real.logb β X)) := by
    rw [show -(a * ε * Real.logb β X) = Real.logb β X * (-(a * ε)) by ring, Real.rpow_mul hβ0.le,
      Real.rpow_logb hβ0 hβ.ne' hX]
  rw [hX', ← Real.rpow_add hβ0]
  apply Real.rpow_le_rpow_of_exponent_le hβ.le
  nlinarith

/-- Paper, proof of c:finite-state-primes (rate paragraph and dyadic summation): the power
estimate `|∑_{n ∈ I} Λ(n) f(P(n)+b) − |I|C(b)| ≤ K X^{1−η}` uniformly in `b ≥ 0` and
`I ⊂ [1, X]`. -/
theorem cfprm_power {β : ℝ} (hβ : 1 < β) {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) {P : Polynomial ℚ}
    {M₀ N : ℕ} (hL : CFPrmLevelEstimate β f P M₀ N) {C : ℕ → ℂ} (hCb : ∀ b, ‖C b‖ ≤ 1)
    {c K₃ : ℝ} (hc : 0 < c) {R₁ : ℕ}
    (hC : ∀ R : ℕ, R₁ ≤ R → ∀ b : ℕ, ‖cfprmCR f P M₀ N R b - C b‖ ≤ K₃ * β ^ (-(c * (R : ℝ)))) :
    ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖cfprmSum f P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤ K * X ^ (1 - η) := by
  obtain ⟨ε₁, c₂, η, K, hε₁, hc₂, hη, R₀, hL⟩ := hL
  have hβ0 : 0 < β := by linarith
  set K' := max K 0
  set K₃' := max K₃ 0
  set R₂ := max R₀ R₁
  set δ := c₂ * ε₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set η₂ := min (min δ η) (min (c * ε₁) 1) with hη₂
  have hη₂0 : 0 < η₂ := lt_min (lt_min hδ0 hη) (lt_min (by positivity) one_pos)
  have hη₂δ : η₂ ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη₂η : η₂ ≤ η := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη₂c : η₂ ≤ c * ε₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη₂1 : η₂ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  set X₀ : ℝ := β ^ ((R₂ : ℝ) / ε₁)
  have hX₀ : 1 ≤ X₀ := Real.one_le_rpow hβ.le (by positivity)
  set K₀ := X₀ * (Real.log X₀ + 1)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hX₀])
  refine ⟨η₂, K' * (2 ^ δ * β ^ c₂ / δ) + K' + K₃' * β ^ c + K₀, hη₂0, ?_⟩
  intro X hX b m₁ m₂ hm₁ hm₂
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlogbX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX1
  have hI := cfprm_card_Icc_le hm₁ hm₂
  have hpowX : 1 ≤ X ^ (1 - η₂) := Real.one_le_rpow hX1 (by linarith)
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hK₃'0 : 0 ≤ K₃' := le_max_right _ _
  have hA : 0 ≤ K' * (2 ^ δ * β ^ c₂ / δ) := by positivity
  have hB : 0 ≤ K₃' * β ^ c := by positivity
  set R := ⌊ε₁ * Real.logb β X⌋₊ with hRdef
  by_cases hR : R₂ ≤ R
  · -- the growing level `R = ⌊ε₁ log_β X⌋`
    have hRle : (R : ℝ) ≤ ε₁ * Real.logb β X := Nat.floor_le (by positivity)
    have hRlt : ε₁ * Real.logb β X < R + 1 := Nat.lt_floor_add_one _
    have h1 := hL X hX R (le_trans (le_max_left _ _) hR) hRle b m₁ m₂ hm₁ hm₂
    have h2 := hC R (le_trans (le_max_right _ _) hR) b
    have hsplit : cfprmSum f P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b =
        (cfprmSum f P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * cfprmCR f P M₀ N R b) +
          ((Finset.Icc m₁ m₂).card : ℂ) * (cfprmCR f P M₀ N R b - C b) := by ring
    have hlog : Real.log (2 * X) ≤ 2 ^ δ * X ^ δ / δ := by
      have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 * X) hδ0
      rwa [Real.mul_rpow (by norm_num) hXpos.le] at this
    have hβc₂ := cfprm_level_rpow hβ hXpos hc₂.le hRlt
    have hβc := cfprm_level_rpow hβ hXpos hc.le hRlt
    -- first term
    have hT1 : X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) ≤
        (2 ^ δ * β ^ c₂ / δ) * X ^ (1 - η₂) := by
      have e : X * (2 ^ δ * X ^ δ / δ) * (β ^ c₂ * X ^ (-(c₂ * ε₁))) =
          (2 ^ δ * β ^ c₂ / δ) * X ^ (1 - δ) := by
        have : X * X ^ δ * X ^ (-(c₂ * ε₁)) = X ^ (1 - δ) := by
          rw [← Real.rpow_one_add' hXpos.le (by positivity), ← Real.rpow_add hXpos]
          congr 1; rw [hδ]; ring
        rw [← this]; ring
      calc X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ)))
          ≤ X * (2 ^ δ * X ^ δ / δ) * (β ^ c₂ * X ^ (-(c₂ * ε₁))) := by
            gcongr
          _ = _ := e
          _ ≤ _ := by gcongr
    have hT2 : X ^ (1 - η) ≤ X ^ (1 - η₂) := cfprm_rpow_mono hX1 hη₂η
    have hT3 : ((Finset.Icc m₁ m₂).card : ℝ) * (K₃ * β ^ (-(c * (R : ℝ)))) ≤
        K₃' * β ^ c * X ^ (1 - η₂) := by
      calc ((Finset.Icc m₁ m₂).card : ℝ) * (K₃ * β ^ (-(c * (R : ℝ))))
          ≤ ((Finset.Icc m₁ m₂).card : ℝ) * (K₃' * β ^ (-(c * (R : ℝ)))) := by
            gcongr
            exact le_max_left _ _
        _ ≤ X * (K₃' * (β ^ c * X ^ (-(c * ε₁)))) := by
            refine mul_le_mul hI (mul_le_mul_of_nonneg_left hβc hK₃'0) ?_ hXpos.le
            exact mul_nonneg hK₃'0 (Real.rpow_nonneg hβ0.le _)
          _ = K₃' * β ^ c * X ^ (1 - c * ε₁) := by
            rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]; ring
          _ ≤ _ := by gcongr
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have hE : 0 ≤ X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η) := by
      have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      positivity
    have h1' := le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left K 0) hE)
    calc _ ≤ K' * (X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) + X ^ (1 - η)) +
          ((Finset.Icc m₁ m₂).card : ℝ) * (K₃ * β ^ (-(c * (R : ℝ)))) := by
          gcongr
      _ ≤ K' * ((2 ^ δ * β ^ c₂ / δ) * X ^ (1 - η₂) + X ^ (1 - η₂)) +
          K₃' * β ^ c * X ^ (1 - η₂) := by gcongr
      _ ≤ _ := by nlinarith
  · -- small `X`: the trivial bound
    push Not at hR
    have hlt : ε₁ * Real.logb β X < R₂ := by
      have := Nat.lt_of_floor_lt hR
      exact this
    have hXX₀ : X ≤ X₀ := by
      have hlb : Real.logb β X ≤ (R₂ : ℝ) / ε₁ := by
        rw [le_div_iff₀ hε₁]; linarith
      calc X = β ^ Real.logb β X := (Real.rpow_logb hβ0 hβ.ne' hXpos).symm
        _ ≤ X₀ := Real.rpow_le_rpow_of_exponent_le hβ.le hlb
    have htriv : ‖cfprmSum f P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤ K₀ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast]
      have hs := cfprm_sum_norm_le hf P b m₁ m₂ hm₁ hm₂
      have hlX : Real.log X ≤ Real.log X₀ := Real.log_le_log hXpos hXX₀
      have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
      calc _ ≤ ((Finset.Icc m₁ m₂).card : ℝ) * Real.log X +
            ((Finset.Icc m₁ m₂).card : ℝ) * 1 := add_le_add hs (by gcongr; exact hCb b)
        _ ≤ X₀ * Real.log X₀ + X₀ * 1 := by
            have hI0 : (0 : ℝ) ≤ (Finset.Icc m₁ m₂).card := Nat.cast_nonneg _
            have hIX₀ : ((Finset.Icc m₁ m₂).card : ℝ) ≤ X₀ := le_trans hI hXX₀
            gcongr
        _ = K₀ := by ring
    calc _ ≤ K₀ := htriv
      _ ≤ K₀ * X ^ (1 - η₂) := le_mul_of_one_le_right hK₀ hpowX
      _ ≤ _ := by nlinarith

end GelfondSarnak.PisotNumeration
