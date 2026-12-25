import GelfondSarnak.Baker.AnalyticJets
import LambertDigits.Transcendence.LinearForms.AnalyticNormSum

/-!
# Raw growth and perturbation bounds for the three-logarithm jets

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Lemma 9 (p. 187).

Generalizes `AnalyticFrequencies.lean`, `AnalyticNormSum.lean` and
`AnalyticPerturbation.lean` of `LambertDigits`. The decisive difference to `LambertDigits`:
the approximating frequency `α log u + β log v` is bounded through the identity
`α log u + β log v = i log u + j log v + l log w − l Λ/N`, i.e. through `|log w| ≤ H_w` and
`|Λ| ≤ 1`; bounding it by `|α| log u + |β| log v` would put `B` into the exponent.

All bounds are raw: every parameter appears explicitly; the absorption into `exp(C·ν⁹HℓW)` is
in `AnalyticBudget.lean`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms

/-! ## Summands -/

def tripleAnalyticSummand (b : BakerPair) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (t : Fin P.R × Fin P.M)
    (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) (z : ℂ) : ℂ :=
  (c t i j l : ℂ) *
    (((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
    tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂ *
    Complex.exp ((tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
      tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ)) * z)

def tripleComplexSummand (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (t : Fin P.R × Fin P.M)
    (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) (z : ℂ) : ℂ :=
  (c t i j l : ℂ) *
    (((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
    tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂ *
    Complex.exp ((((i : ℕ) : ℂ) * (Real.log (b.u : ℝ) : ℂ) +
      ((j : ℕ) : ℂ) * (Real.log (b.v : ℝ) : ℂ) + ((l : ℕ) : ℂ) * (Real.log (w : ℝ) : ℂ)) * z)

theorem tripleAnalyticJet_eq_sum (b : BakerPair) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (z : ℂ) :
    tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c z =
      ((2 : ℂ) ^ (J * r))⁻¹ * ∑ t, ∑ i, ∑ j, ∑ l,
        tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z := rfl

theorem tripleComplexJet_eq_sum (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (z : ℂ) :
    tripleComplexJet b w P b₁ b₂ N J r k₁ k₂ c z =
      ((2 : ℂ) ^ (J * r))⁻¹ * ∑ t, ∑ i, ∑ j, ∑ l,
        tripleComplexSummand b w P b₁ b₂ N J r k₁ k₂ c t i j l z := rfl

/-! ## Frequencies -/

/-- The real first direction. -/
theorem tripleAlphaC_eq_ofReal (b₁ : ℤ) (N i l : ℕ) :
    tripleAlphaC b₁ N i l = (((i : ℝ) - (l : ℝ) * ((b₁ : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  unfold tripleAlphaC
  push_cast
  rfl

/-- The true frequency is the approximating one plus `l Λ / N`. -/
theorem triple_frequency_split (b : BakerPair) (w : b.K) (b₁ b₂ : ℤ) (N i j l : ℕ)
    (hN : 1 ≤ N) :
    (i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * Real.log (b.v : ℝ) + (l : ℝ) * Real.log (w : ℝ) =
      ((i : ℝ) - (l : ℝ) * ((b₁ : ℝ) / (N : ℝ))) * Real.log (b.u : ℝ) +
        ((j : ℝ) - (l : ℝ) * ((b₂ : ℝ) / (N : ℝ))) * Real.log (b.v : ℝ) +
        (l : ℝ) * (tripleLinearForm b w b₁ b₂ N / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold tripleLinearForm
  field_simp
  ring

theorem bakerPair_log_u_nonneg (b : BakerPair) : 0 ≤ Real.log (b.u : ℝ) :=
  (Real.log_pos b.u_gt_one).le

theorem bakerPair_log_v_nonneg (b : BakerPair) : 0 ≤ Real.log (b.v : ℝ) :=
  (Real.log_pos b.v_gt_one).le

/-- Approximating frequency, bounded without `B`. -/
theorem triple_analytic_frequency_abs_le (b : BakerPair) (w : b.K) (b₁ b₂ : ℤ) (N i j l : ℕ)
    (Hw : ℝ) (hN : 1 ≤ N) (hw : |Real.log (w : ℝ)| ≤ Hw)
    (hΛ : |tripleLinearForm b w b₁ b₂ N| ≤ 1) :
    |((i : ℝ) - (l : ℝ) * ((b₁ : ℝ) / (N : ℝ))) * Real.log (b.u : ℝ) +
        ((j : ℝ) - (l : ℝ) * ((b₂ : ℝ) / (N : ℝ))) * Real.log (b.v : ℝ)| ≤
      (i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * Real.log (b.v : ℝ) + (l : ℝ) * (Hw + 1) := by
  have hsplit := triple_frequency_split b w b₁ b₂ N i j l hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : |tripleLinearForm b w b₁ b₂ N / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < N)]
    exact (div_le_self (abs_nonneg _) hNr).trans hΛ
  have hu := bakerPair_log_u_nonneg b
  have hv := bakerPair_log_v_nonneg b
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have heq : ((i : ℝ) - (l : ℝ) * ((b₁ : ℝ) / (N : ℝ))) * Real.log (b.u : ℝ) +
        ((j : ℝ) - (l : ℝ) * ((b₂ : ℝ) / (N : ℝ))) * Real.log (b.v : ℝ) =
      (i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * Real.log (b.v : ℝ) +
        (l : ℝ) * (Real.log (w : ℝ) - tripleLinearForm b w b₁ b₂ N / (N : ℝ)) := by
    linarith
  rw [heq]
  have h1 : |(l : ℝ) * (Real.log (w : ℝ) - tripleLinearForm b w b₁ b₂ N / (N : ℝ))| ≤
      (l : ℝ) * (Hw + 1) := by
    rw [abs_mul, abs_of_nonneg hl]
    apply mul_le_mul_of_nonneg_left _ hl
    exact (abs_sub _ _).trans (add_le_add hw hq)
  calc
    _ ≤ |(i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * Real.log (b.v : ℝ)| +
        |(l : ℝ) * (Real.log (w : ℝ) - tripleLinearForm b w b₁ b₂ N / (N : ℝ))| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (by positivity)]
      linarith

/-- The phase of a supported approximating summand on the outer disk. -/
theorem triple_analytic_phase_norm_le (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J i j l : ℕ) (Hw : ℝ) (hN : 1 ≤ N) (hw : |Real.log (w : ℝ)| ≤ Hw)
    (hΛ : |tripleLinearForm b w b₁ b₂ N| ≤ 1) (hi : i * 2 ^ J ≤ P.L₁) (hj : j * 2 ^ J ≤ P.L₂)
    (hl : l * 2 ^ J ≤ P.L₃) (z : ℂ) (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) :
    ‖(tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
        tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ)) * z‖ ≤
      6 * (P.S : ℝ) * ((P.L₁ : ℝ) * Real.log (b.u : ℝ) + (P.L₂ : ℝ) * Real.log (b.v : ℝ) +
        (P.L₃ : ℝ) * (Hw + 1)) := by
  have hf := triple_analytic_frequency_abs_le b w b₁ b₂ N i j l Hw hN hw hΛ
  have hcast : tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
      tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ) =
      ((((i : ℝ) - (l : ℝ) * ((b₁ : ℝ) / (N : ℝ))) * Real.log (b.u : ℝ) +
        ((j : ℝ) - (l : ℝ) * ((b₂ : ℝ) / (N : ℝ))) * Real.log (b.v : ℝ) : ℝ) : ℂ) := by
    rw [tripleAlphaC_eq_ofReal, tripleAlphaC_eq_ofReal]
    push_cast
    ring
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hi' := cw_support_radius_bound P.L₁ P.S J i z hi hz
  have hj' := cw_support_radius_bound P.L₂ P.S J j z hj hz
  have hl' := cw_support_radius_bound P.L₃ P.S J l z hl hz
  have hu := bakerPair_log_u_nonneg b
  have hv := bakerPair_log_v_nonneg b
  have hW1 : 0 ≤ Hw + 1 := by linarith [abs_nonneg (Real.log (w : ℝ))]
  calc
    _ ≤ ((i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * Real.log (b.v : ℝ) + (l : ℝ) * (Hw + 1)) *
        ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg z)
    _ = ((i : ℝ) * ‖z‖) * Real.log (b.u : ℝ) + ((j : ℝ) * ‖z‖) * Real.log (b.v : ℝ) +
        ((l : ℝ) * ‖z‖) * (Hw + 1) := by ring
    _ ≤ (6 * (P.L₁ : ℝ) * (P.S : ℝ)) * Real.log (b.u : ℝ) +
        (6 * (P.L₂ : ℝ) * (P.S : ℝ)) * Real.log (b.v : ℝ) +
        (6 * (P.L₃ : ℝ) * (P.S : ℝ)) * (Hw + 1) := by gcongr
    _ = _ := by ring

/-- Size of a direction: `|i − l b₁/N| ≤ (L₁ + L₂ + L₃) B`. -/
theorem tripleAlphaC_norm_le (b₁ : ℤ) (N i l L₁ L₂ L₃ : ℕ) (B : ℝ) (hN : 1 ≤ N)
    (hB : 1 ≤ B) (hb : |(b₁ : ℝ)| ≤ B) (hi : i ≤ L₁ ∨ i ≤ L₂) (hl : l ≤ L₃) :
    ‖tripleAlphaC b₁ N i l‖ ≤ ((L₁ : ℝ) + L₂ + L₃) * B := by
  rw [tripleAlphaC_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : |(b₁ : ℝ) / (N : ℝ)| ≤ B := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < N)]
    exact (div_le_self (abs_nonneg _) hNr).trans hb
  have hlr : (l : ℝ) ≤ L₃ := by exact_mod_cast hl
  have hir : (i : ℝ) ≤ (L₁ : ℝ) + L₂ := by
    rcases hi with h | h
    · have : (i : ℝ) ≤ L₁ := by exact_mod_cast h
      linarith [(Nat.cast_nonneg L₂ : (0 : ℝ) ≤ L₂)]
    · have : (i : ℝ) ≤ L₂ := by exact_mod_cast h
      linarith [(Nat.cast_nonneg L₁ : (0 : ℝ) ≤ L₁)]
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  calc
    _ ≤ |(i : ℝ)| + |(l : ℝ) * ((b₁ : ℝ) / (N : ℝ))| := abs_sub _ _
    _ = (i : ℝ) + (l : ℝ) * |(b₁ : ℝ) / (N : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg i), abs_mul, abs_of_nonneg h0]
    _ ≤ ((L₁ : ℝ) + L₂) + (L₃ : ℝ) * B := by gcongr
    _ ≤ _ := by
      have h1 : (0 : ℝ) ≤ (L₁ : ℝ) + L₂ := by positivity
      nlinarith

/-! ## Raw summand bound and outer growth -/

/-- Raw bound for one summand. `Q = (L₁ + L₂ + L₃) B` bounds both directions. -/
def tripleSummandBound (P : TripleParameters) (b : BakerPair) (B Hw K : ℝ) : ℝ :=
  K * (((P.T.factorial : ℝ) *
      Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
    ((((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ P.T) *
    Real.exp (6 * (P.S : ℝ) * ((P.L₁ : ℝ) * Real.log (b.u : ℝ) +
      (P.L₂ : ℝ) * Real.log (b.v : ℝ) + (P.L₃ : ℝ) * (Hw + 1))))

/-- Number of summands. -/
def tripleCard (P : TripleParameters) : ℕ := P.R * P.M * (P.L₁ + 1) * (P.L₂ + 1) * (P.L₃ + 1)

theorem tripleSummandBound_nonneg (P : TripleParameters) (b : BakerPair) (B Hw K : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) : 0 ≤ tripleSummandBound P b B Hw K := by
  unfold tripleSummandBound
  positivity

theorem triple_fourfold_norm_sum_le (P : TripleParameters)
    (f : (Fin P.R × Fin P.M) → Fin (P.L₁ + 1) → Fin (P.L₂ + 1) → Fin (P.L₃ + 1) → ℂ)
    (U : ℝ) (hf : ∀ t i j l, ‖f t i j l‖ ≤ U) :
    ‖∑ t, ∑ i, ∑ j, ∑ l, f t i j l‖ ≤ (tripleCard P : ℝ) * U := by
  classical
  calc
    _ ≤ ∑ _t : Fin P.R × Fin P.M, ∑ _i : Fin (P.L₁ + 1), ∑ _j : Fin (P.L₂ + 1),
        ∑ _l : Fin (P.L₃ + 1), U := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro t _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro j _
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun l _ => hf t i j l)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, tripleCard]
      push_cast
      ring

/-- Feldman factor on the outer disk. -/
theorem triple_feldman_outer_norm_le (P : TripleParameters) (J r : ℕ) (t : Fin P.R × Fin P.M)
    (hr : r ≤ P.T) (z : ℂ) (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) :
    ‖((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)‖ ≤
      (P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * (6 * (P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by
  have hpoint := cw_scaled_point_norm_le J P.S z hz
  have hfac : (r.factorial : ℝ) ≤ P.T.factorial := by exact_mod_cast Nat.factorial_le hr
  apply (dyadicFeldmanBasis_derivative_eval_norm_le P.R P.M t r _).trans
  exact mul_le_mul hfac
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg P.M)))
    (Real.exp_nonneg _) (by positivity)

/-- Directional factors of a supported summand. -/
theorem triple_direction_power_norm_le (P : TripleParameters) (b₁ b₂ : ℤ) (N k₁ k₂ : ℕ)
    (B : ℝ) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) (hN : 1 ≤ N)
    (hB : 1 ≤ B) (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B) (hL : 1 ≤ P.L₁)
    (hk : k₁ + k₂ ≤ P.T) :
    ‖tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂‖ ≤
      (((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ P.T := by
  have hl : (l : ℕ) ≤ P.L₃ := Nat.lt_succ_iff.mp l.isLt
  have ha := tripleAlphaC_norm_le b₁ N i l P.L₁ P.L₂ P.L₃ B hN hB hb₁
    (Or.inl (Nat.lt_succ_iff.mp i.isLt)) hl
  have hb := tripleAlphaC_norm_le b₂ N j l P.L₁ P.L₂ P.L₃ B hN hB hb₂
    (Or.inr (Nat.lt_succ_iff.mp j.isLt)) hl
  have hQ : 1 ≤ ((P.L₁ : ℝ) + P.L₂ + P.L₃) * B := by
    have : (1 : ℝ) ≤ P.L₁ := by exact_mod_cast hL
    have h2 : (0 : ℝ) ≤ P.L₂ := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ P.L₃ := Nat.cast_nonneg _
    nlinarith
  rw [norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ k₁ * (((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ k₂ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
        (by positivity) (by positivity)
    _ = (((P.L₁ : ℝ) + P.L₂ + P.L₃) * B) ^ (k₁ + k₂) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ hQ hk

theorem tripleSupport_index_bounds (P : TripleParameters) (J : ℕ) (c : TripleCoefficients P)
    (hsupport : tripleSupport P J c) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1))
    (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) (hc : c t i j l ≠ 0) :
    (i : ℕ) * 2 ^ J ≤ P.L₁ ∧ (j : ℕ) * 2 ^ J ≤ P.L₂ ∧ (l : ℕ) * 2 ^ J ≤ P.L₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra! h <;> exact hc (hsupport t i j l (by tauto))

/-- Raw bound for one approximating summand on the outer disk. -/
theorem tripleAnalyticSummand_norm_le (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (B Hw K : ℝ) (hN : 1 ≤ N)
    (hB : 1 ≤ B) (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B) (hL : 1 ≤ P.L₁)
    (hr : r ≤ P.T) (hk : k₁ + k₂ ≤ P.T) (hK : 0 ≤ K) (hcoeff : tripleCoefficientBound P c K)
    (hsupport : tripleSupport P J c) (hw : |Real.log (w : ℝ)| ≤ Hw)
    (hΛ : |tripleLinearForm b w b₁ b₂ N| ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1))
    (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1)) :
    ‖tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z‖ ≤
      tripleSummandBound P b B Hw K := by
  have hU := tripleSummandBound_nonneg P b B Hw K (by linarith) hK
  by_cases hc : c t i j l = 0
  · simpa only [tripleAnalyticSummand, hc, Int.cast_zero, zero_mul, norm_zero] using hU
  obtain ⟨hi, hj, hl⟩ := tripleSupport_index_bounds P J c hsupport t i j l hc
  have hd := triple_feldman_outer_norm_le P J r t hr z hz
  have hf := triple_direction_power_norm_le P b₁ b₂ N k₁ k₂ B i j l hN hB hb₁ hb₂ hL hk
  have he : ‖Complex.exp ((tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
      tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ)) * z)‖ ≤
      Real.exp (6 * (P.S : ℝ) * ((P.L₁ : ℝ) * Real.log (b.u : ℝ) +
        (P.L₂ : ℝ) * Real.log (b.v : ℝ) + (P.L₃ : ℝ) * (Hw + 1))) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (triple_analytic_phase_norm_le b w P b₁ b₂ N J i j l Hw hN hw hΛ hi hj hl z hz))
  have hcoef : ‖(c t i j l : ℂ)‖ ≤ K := by
    simpa only [Complex.norm_intCast] using hcoeff t i j l
  have hrw : tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z =
      (c t i j l : ℂ) * ((((Polynomial.derivative^[r])
        (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
        (tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂) *
        Complex.exp ((tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
          tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ)) * z)) := by
    unfold tripleAnalyticSummand; ring
  rw [hrw, tripleSummandBound, norm_mul, norm_mul, norm_mul]
  exact mul_le_mul hcoef (mul_le_mul (mul_le_mul hd hf (norm_nonneg _) (by positivity)) he
    (norm_nonneg _) (by positivity)) (by positivity) hK

theorem triple_jet_scaling_norm_le_one (J r : ℕ) : ‖((2 : ℂ) ^ (J * r))⁻¹‖ ≤ 1 :=
  cw_jet_scaling_norm_le_one J r

/-- Raw outer growth bound of the approximating jet. -/
theorem tripleAnalyticJet_norm_le_raw (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (B Hw K : ℝ) (hN : 1 ≤ N)
    (hB : 1 ≤ B) (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B) (hL : 1 ≤ P.L₁)
    (hr : r ≤ P.T) (hk : k₁ + k₂ ≤ P.T) (hK : 0 ≤ K) (hcoeff : tripleCoefficientBound P c K)
    (hsupport : tripleSupport P J c) (hw : |Real.log (w : ℝ)| ≤ Hw)
    (hΛ : |tripleLinearForm b w b₁ b₂ N| ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) :
    ‖tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c z‖ ≤
      (tripleCard P : ℝ) * tripleSummandBound P b B Hw K := by
  have hsum := triple_fourfold_norm_sum_le P
    (fun t i j l => tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z)
    (tripleSummandBound P b B Hw K)
    (tripleAnalyticSummand_norm_le b w P b₁ b₂ N J r k₁ k₂ c B Hw K hN hB hb₁ hb₂ hL hr hk hK
      hcoeff hsupport hw hΛ z hz)
  rw [tripleAnalyticJet_eq_sum, norm_mul]
  exact (mul_le_mul (triple_jet_scaling_norm_le_one J r) hsum (norm_nonneg _)
    (by norm_num)).trans (by rw [one_mul])

/-! ## Perturbation by `Λ` -/

theorem tripleComplexSummand_eq_perturbed (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (hN : 1 ≤ N)
    (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1)) (l : Fin (P.L₃ + 1))
    (z : ℂ) :
    tripleComplexSummand b w P b₁ b₂ N J r k₁ k₂ c t i j l z =
      tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z *
        Complex.exp ((((l : ℕ) : ℝ) * (tripleLinearForm b w b₁ b₂ N / (N : ℝ)) : ℝ) * z) := by
  have hsplit := triple_frequency_split b w b₁ b₂ N i j l hN
  have he : Complex.exp ((((i : ℕ) : ℂ) * (Real.log (b.u : ℝ) : ℂ) +
      ((j : ℕ) : ℂ) * (Real.log (b.v : ℝ) : ℂ) + ((l : ℕ) : ℂ) * (Real.log (w : ℝ) : ℂ)) * z) =
      Complex.exp ((tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
        tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ)) * z) *
      Complex.exp ((((l : ℕ) : ℝ) * (tripleLinearForm b w b₁ b₂ N / (N : ℝ)) : ℝ) * z) := by
    rw [← Complex.exp_add]
    congr 1
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hsplit
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] at hc
    rw [tripleAlphaC_eq_ofReal, tripleAlphaC_eq_ofReal]
    push_cast at hc ⊢
    linear_combination z * hc
  unfold tripleComplexSummand tripleAnalyticSummand
  rw [he]
  ring

/-- Raw comparison of the true and the approximating jets on the outer disk. -/
theorem tripleComplexJet_sub_analytic_norm_le_raw (b : BakerPair) (w : b.K)
    (P : TripleParameters) (b₁ b₂ : ℤ) (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P)
    (B Hw K ε : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B)
    (hL : 1 ≤ P.L₁) (hr : r ≤ P.T) (hk : k₁ + k₂ ≤ P.T) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcoeff : tripleCoefficientBound P c K) (hsupport : tripleSupport P J c)
    (hw : |Real.log (w : ℝ)| ≤ Hw) (hΛ1 : |tripleLinearForm b w b₁ b₂ N| ≤ 1)
    (hΛ : |tripleLinearForm b w b₁ b₂ N| ≤ ε) (hsmall : 6 * (P.L₃ : ℝ) * (P.S : ℝ) * ε ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) :
    ‖tripleComplexJet b w P b₁ b₂ N J r k₁ k₂ c z - tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c z‖ ≤
      (tripleCard P : ℝ) * tripleSummandBound P b B Hw K *
        (2 * (6 * (P.L₃ : ℝ) * (P.S : ℝ) * ε)) := by
  let E : ℝ := 6 * (P.L₃ : ℝ) * (P.S : ℝ) * ε
  let U := tripleSummandBound P b B Hw K
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hU : 0 ≤ U := tripleSummandBound_nonneg P b B Hw K (by linarith) hK
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hterm (t : Fin P.R × Fin P.M) (i : Fin (P.L₁ + 1)) (j : Fin (P.L₂ + 1))
      (l : Fin (P.L₃ + 1)) :
      ‖tripleComplexSummand b w P b₁ b₂ N J r k₁ k₂ c t i j l z -
        tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z‖ ≤ U * (2 * E) := by
    by_cases hc : c t i j l = 0
    · simpa only [tripleComplexSummand, tripleAnalyticSummand, hc, Int.cast_zero, zero_mul,
        sub_self, norm_zero] using mul_nonneg hU (mul_nonneg (by norm_num) hE)
    obtain ⟨_, _, hl⟩ := tripleSupport_index_bounds P J c hsupport t i j l hc
    have hphase : ‖((((l : ℕ) : ℝ) * (tripleLinearForm b w b₁ b₂ N / (N : ℝ)) : ℝ) : ℂ) * z‖ ≤
        E := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hq : |tripleLinearForm b w b₁ b₂ N / (N : ℝ)| ≤ ε := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < N)]
        exact (div_le_self (abs_nonneg _) hNr).trans hΛ
      have hlz := cw_support_radius_bound P.L₃ P.S J (l : ℕ) z hl hz
      calc
        _ = ((l : ℝ) * ‖z‖) * |tripleLinearForm b w b₁ b₂ N / (N : ℝ)| := by ring
        _ ≤ (6 * (P.L₃ : ℝ) * (P.S : ℝ)) * ε := by gcongr
        _ = E := rfl
    have hnorm := tripleAnalyticSummand_norm_le b w P b₁ b₂ N J r k₁ k₂ c B Hw K hN hB hb₁ hb₂
      hL hr hk hK hcoeff hsupport hw hΛ1 z hz t i j l
    rw [tripleComplexSummand_eq_perturbed b w P b₁ b₂ N J r k₁ k₂ c hN]
    apply (complex_mul_exp_sub_self_norm_le _ _ (hphase.trans hsmall)).trans
    exact mul_le_mul hnorm (mul_le_mul_of_nonneg_left hphase (by norm_num)) (by positivity) hU
  have hsum := triple_fourfold_norm_sum_le P
    (fun t i j l => tripleComplexSummand b w P b₁ b₂ N J r k₁ k₂ c t i j l z -
      tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z) (U * (2 * E)) hterm
  have hid : tripleComplexJet b w P b₁ b₂ N J r k₁ k₂ c z -
      tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c z =
      ((2 : ℂ) ^ (J * r))⁻¹ * ∑ t, ∑ i, ∑ j, ∑ l,
        (tripleComplexSummand b w P b₁ b₂ N J r k₁ k₂ c t i j l z -
          tripleAnalyticSummand b P b₁ b₂ N J r k₁ k₂ c t i j l z) := by
    rw [tripleComplexJet_eq_sum, tripleAnalyticJet_eq_sum]
    simp only [Finset.sum_sub_distrib, mul_sub]
  rw [hid, norm_mul]
  calc
    _ ≤ 1 * ((tripleCard P : ℝ) * (U * (2 * E))) :=
      mul_le_mul (triple_jet_scaling_norm_le_one J r) hsum (norm_nonneg _) (by norm_num)
    _ = _ := by dsimp [U, E]; ring

end GelfondSarnak.Baker
