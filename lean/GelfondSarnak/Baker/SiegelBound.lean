import GelfondSarnak.Baker.SiegelMatrix
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Size of the Siegel solution for three logarithms

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Cijsouw–Waldschmidt, Compositio Math. 34 (1977),
§4, Step 1 (pp. 185–186). With `X = ν⁹ H ℓ W` and `Y = ν⁸ H ℓ W ≤ X/2`, every factor of a matrix
entry is at most `exp(O(X))` uniformly in `ν, H, ℓ, W, B`:
* `lcm(1..R)^T ≤ e^{7RT} = e^{7X}`, `N^{2T} ≤ e^{2TW}`, `D_w^{L₃ S} ≤ e^{H L₃ S} = e^Y`;
* `T! ≤ T^T`, `log T ≤ 10 W`; Feldman `exp(M (S + 2R + 1)) ≤ e^{36 d X}`;
* frequencies `(2 L₁ B)^T ≤ e^{10 T W}`; `u^{is}, v^{js} ≤ e^{h_u L S}`, `w^{ls} ≤ e^{H L₃ S}`.
The dimension reserve `R M L₁ L₂ L₃ = 12 d T³ S` makes the Siegel exponent at most one.
This proves `tripleAuxiliaryFunction`. Structure follows
`LambertDigits/Transcendence/LinearForms/AuxiliaryFunctionEntry.lean` and
`AuxiliaryFunctionExponent.lean`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix NumberField

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms Height

attribute [local instance] Matrix.seminormedAddCommGroup

/-! ## House bounds for the entries -/

theorem house_mul_le_of_le {K : Type*} [Field K] [NumberField K] {x y : K} {a b : ℝ}
    (hx : NumberField.house x ≤ a) (hy : NumberField.house y ≤ b) (ha : 0 ≤ a) :
    NumberField.house (x * y) ≤ a * b :=
  (NumberField.house_mul_le x y).trans (mul_le_mul hx hy (NumberField.house_nonneg y) ha)

theorem house_le_mulHeight₁ {K : Type*} [Field K] [NumberField K] (x : K) :
    NumberField.house x ≤ mulHeight₁ x := by
  classical
  unfold NumberField.house
  apply (pi_norm_le_iff_of_nonneg (mulHeight₁_nonneg x)).mpr
  intro σ
  exact norm_embedding_le_mulHeight₁ x σ

/-- The shifted frequencies `i − l a / N`. -/
theorem triple_frequency_house_le (b : BakerPair) (L i l : ℕ) (a : ℤ) (N : ℕ) (B : ℝ)
    (hN : 1 ≤ N) (ha : |(a : ℝ)| ≤ B) (hB : 1 ≤ B) (hi : i ≤ L) (hl : l ≤ L) :
    NumberField.house ((i : b.K) - (l : b.K) * ((a : b.K) / (N : b.K))) ≤
      2 * (L : ℝ) * B := by
  classical
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  unfold NumberField.house
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0)
    (by linarith))).mpr
  intro σ
  change ‖σ ((i : b.K) - (l : b.K) * ((a : b.K) / (N : b.K)))‖ ≤ _
  simp only [map_sub, map_mul, map_natCast, map_intCast, map_div₀]
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : |(a : ℝ)| / (N : ℝ) ≤ B := (div_le_self (abs_nonneg _) hNr).trans ha
  have h1 : ‖(i : ℂ) - (l : ℂ) * ((a : ℂ) / (N : ℂ))‖ ≤
      (i : ℝ) + (l : ℝ) * (|(a : ℝ)| / (N : ℝ)) := by
    calc _ ≤ ‖(i : ℂ)‖ + ‖(l : ℂ) * ((a : ℂ) / (N : ℂ))‖ := norm_sub_le _ _
      _ = _ := by simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_intCast]
  have hir : (i : ℝ) ≤ L := by exact_mod_cast hi
  have hlr : (l : ℝ) ≤ L := by exact_mod_cast hl
  have hLB : (L : ℝ) ≤ (L : ℝ) * B := le_mul_of_one_le_right hL0 hB
  have h2 : (l : ℝ) * (|(a : ℝ)| / (N : ℝ)) ≤ (L : ℝ) * B :=
    mul_le_mul hlr hdiv (div_nonneg (abs_nonneg _) (by linarith)) hL0
  linarith

/-- All seven factors of a matrix entry. -/
theorem tripleSeedEntry_house_le (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N Dw : ℕ) (B hU : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B)
    (hL₁ : P.L₃ ≤ P.L₁) (hL₂ : P.L₃ ≤ P.L₂) (hL₁pos : 1 ≤ P.L₁) (hL₂pos : 1 ≤ P.L₂)
    (hU0 : 0 ≤ hU)
    (hu : NumberField.house b.u ≤ Real.exp hU) (hv : NumberField.house b.v ≤ Real.exp hU)
    (row : TripleSeedRows P) (col : TripleSeedCols P) :
    NumberField.house (tripleSeedEntry b w P b₁ b₂ N Dw row col) ≤
      (tripleSeedDenominator P N Dw : ℝ) *
        ((P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
        (2 * (P.L₁ : ℝ) * B) ^ P.T * (2 * (P.L₂ : ℝ) * B) ^ P.T *
        Real.exp (hU * ((P.L₁ * P.S : ℕ) : ℝ)) * Real.exp (hU * ((P.L₂ * P.S : ℕ) : ℝ)) *
        mulHeight₁ w ^ (P.L₃ * P.S) := by
  have hr : (row.1 : ℕ) ≤ P.T := Nat.le_of_lt row.1.isLt
  have hk₁ : (row.2.1 : ℕ) ≤ P.T := Nat.le_of_lt row.2.1.isLt
  have hk₂ : (row.2.2.1 : ℕ) ≤ P.T := Nat.le_of_lt row.2.2.1.isLt
  have hs : (row.2.2.2 : ℕ) ≤ P.S := Nat.le_of_lt row.2.2.2.isLt
  have hi : (col.2.1 : ℕ) ≤ P.L₁ := Nat.le_of_lt_succ col.2.1.isLt
  have hj : (col.2.2.1 : ℕ) ≤ P.L₂ := Nat.le_of_lt_succ col.2.2.1.isLt
  have hl : (col.2.2.2 : ℕ) ≤ P.L₃ := Nat.le_of_lt_succ col.2.2.2.isLt
  have hD : NumberField.house (tripleSeedDenominator P N Dw : b.K) =
      (tripleSeedDenominator P N Dw : ℝ) := by
    simpa only [Int.cast_natCast, Int.abs_natCast] using
      (NumberField.house_intCast (K := b.K) ((tripleSeedDenominator P N Dw : ℕ) : ℤ))
  have hder : NumberField.house (((Polynomial.derivative^[(row.1 : ℕ)])
      (dyadicFeldmanBasis (F := b.K) P.R P.M col.1)).eval ((row.2.2.2 : ℕ) : b.K)) ≤
      (P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by
    apply (dyadicFeldmanBasis_derivative_house_le b P.R P.M col.1 _ _).trans
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hr
    · apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hsr : ((row.2.2.2 : ℕ) : ℝ) ≤ P.S := by exact_mod_cast hs
      linarith
    · exact (Real.exp_pos _).le
    · exact Nat.cast_nonneg _
  have hfreq : ∀ (L i : ℕ) (a : ℤ) (k : ℕ), |(a : ℝ)| ≤ B → i ≤ L → (col.2.2.2 : ℕ) ≤ L →
      k ≤ P.T → 1 ≤ L →
      NumberField.house
        (((i : ℕ) : b.K) - ((col.2.2.2 : ℕ) : b.K) * ((a : b.K) / (N : b.K))) ^ k ≤
        (2 * (L : ℝ) * B) ^ P.T := by
    intro L i a k ha hiL hlL hk hL1
    have hbase : 1 ≤ 2 * (L : ℝ) * B := by
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      nlinarith
    exact (pow_le_pow_left₀ (NumberField.house_nonneg _)
      (triple_frequency_house_le b L i _ a N B hN ha hB hiL hlL) _).trans
      (pow_le_pow_right₀ hbase hk)
  have hf₁ := hfreq P.L₁ (col.2.1 : ℕ) b₁ (row.2.1 : ℕ) hb₁ hi (hl.trans hL₁) hk₁ hL₁pos
  have hf₂ := hfreq P.L₂ (col.2.2.1 : ℕ) b₂ (row.2.2.1 : ℕ) hb₂ hj (hl.trans hL₂) hk₂ hL₂pos
  have huf := house_pow_le_exp_of_bound b b.u hU hU0 hu
    ((col.2.1 : ℕ) * (row.2.2.2 : ℕ)) (P.L₁ * P.S) (Nat.mul_le_mul hi hs)
  have hvf := house_pow_le_exp_of_bound b b.v hU hU0 hv
    ((col.2.2.1 : ℕ) * (row.2.2.2 : ℕ)) (P.L₂ * P.S) (Nat.mul_le_mul hj hs)
  have hwf : NumberField.house (w ^ ((col.2.2.2 : ℕ) * (row.2.2.2 : ℕ))) ≤
      mulHeight₁ w ^ (P.L₃ * P.S) :=
    (NumberField.house_pow _ _).le.trans
      ((pow_le_pow_left₀ (NumberField.house_nonneg _) (house_le_mulHeight₁ w) _).trans
        (pow_le_pow_right₀ (one_le_mulHeight₁ w) (Nat.mul_le_mul hl hs)))
  have n0 : (0 : ℝ) ≤ (tripleSeedDenominator P N Dw : ℝ) := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ (P.T.factorial : ℝ) *
      Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) := by positivity
  have nB : (0 : ℝ) ≤ B := by linarith
  have n2 : (0 : ℝ) ≤ (2 * (P.L₁ : ℝ) * B) ^ P.T :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) nB) _
  have n3 : (0 : ℝ) ≤ (2 * (P.L₂ : ℝ) * B) ^ P.T :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) nB) _
  unfold tripleSeedEntry
  refine house_mul_le_of_le ?_ hwf (by positivity)
  refine house_mul_le_of_le ?_ hvf (by positivity)
  refine house_mul_le_of_le ?_ huf (by positivity)
  refine house_mul_le_of_le ?_ ((NumberField.house_pow _ _).le.trans hf₂) (by positivity)
  refine house_mul_le_of_le ?_ ((NumberField.house_pow _ _).le.trans hf₁) (by positivity)
  exact house_mul_le_of_le hD.le hder n0

/-- The integer coordinates are bounded by the house. -/
theorem tripleSeed_coordinate_norm_le_of_house (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N Dw : ℕ) (hN : 1 ≤ N) (hDw : IsIntegral ℤ ((Dw : b.K) * w))
    (Cb E : ℝ) (hCb : 0 ≤ Cb) (hE : 0 ≤ E)
    (hb : ∀ (α : 𝓞 b.K) (i : b.K →+* ℂ),
      ‖(cwIntegralBasis b).repr α i‖ ≤ Cb * NumberField.house (α : b.K))
    (hentry : ∀ row col, NumberField.house (tripleSeedEntry b w P b₁ b₂ N Dw row col) ≤ E) :
    ‖tripleSeedCoordinateMatrix b w P b₁ b₂ N Dw hN hDw‖ ≤ Cb * E := by
  classical
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hCb hE)).mpr
  intro row
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hCb hE)).mpr
  intro col
  change ‖(cwIntegralBasis b).repr
    (tripleSeedIntegerMatrix b w P b₁ b₂ N Dw hN hDw row.1 col) row.2‖ ≤ _
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left (hentry row.1 col) hCb)

/-! ## Absorption into `exp(a X)` -/

theorem pow_le_exp_of_log_le {x c : ℝ} (hx : 0 < x) (h : Real.log x ≤ c) (T : ℕ) :
    x ^ T ≤ Real.exp ((T : ℝ) * c) := by
  calc x ^ T = Real.exp (Real.log x) ^ T := by rw [Real.exp_log hx]
    _ = Real.exp ((T : ℝ) * Real.log x) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((T : ℝ) * c) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- Elementary logarithm budget under `TripleRange`. -/
theorem triple_log_budget {ν H ℓ W B : ℕ} (hν : 2 ≤ ν) (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ)
    (hℓH : ℓ ≤ H) (hB : 2 ≤ B) (hW : (ν : ℝ) + Real.log B + Real.log H ≤ W) :
    Real.log ((ν : ℝ) ^ 8 * H * ℓ) ≤ 10 * W ∧
      Real.log (2 * ((ν : ℝ) ^ 6 * H * ℓ) * B) ≤ 10 * W ∧
      Real.log B ≤ W ∧ (1 : ℝ) ≤ W := by
  have hνr : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓHr : (ℓ : ℝ) ≤ H := by exact_mod_cast hℓH
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlogν : Real.log ν ≤ ν := Real.log_le_self (by linarith)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hlogℓ : Real.log ℓ ≤ Real.log H := Real.log_le_log (by linarith) hℓHr
  have hlogℓ0 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓr
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hν0 : (0 : ℝ) < ν := by linarith
  have hW1 : (1 : ℝ) ≤ W := by linarith
  have hlogν0 : 0 ≤ Real.log ν := Real.log_nonneg (by linarith)
  refine ⟨?_, ?_, by linarith, hW1⟩
  · rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith),
      Real.log_pow]
    push_cast
    linarith
  · rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith),
      Real.log_pow]
    push_cast
    linarith

/-- Casts of the parameters. -/
theorem tripleParameters_casts (d ν H ℓ W : ℕ) :
    let P := tripleParameters d ν H ℓ W
    (P.R : ℝ) = ν * W ∧ (P.M : ℝ) = 12 * d * (ν : ℝ) ^ 7 * H ∧
      (P.L₁ : ℝ) = (ν : ℝ) ^ 6 * H * ℓ ∧ (P.L₂ : ℝ) = (ν : ℝ) ^ 6 * H * ℓ ∧
      (P.S : ℝ) = (ν : ℝ) ^ 2 * W ∧ (P.T : ℝ) = (ν : ℝ) ^ 8 * H * ℓ ∧
      ((P.L₁ * P.S : ℕ) : ℝ) = (ν : ℝ) ^ 8 * H * ℓ * W ∧
      ((P.L₂ * P.S : ℕ) : ℝ) = (ν : ℝ) ^ 8 * H * ℓ * W ∧
      ((P.L₃ * P.S : ℕ) : ℝ) = (ν : ℝ) ^ 8 * ℓ * W := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [P, tripleParameters] <;> push_cast <;> ring

theorem siegel_tripleScale_nine_eq (ν H ℓ W : ℕ) :
    tripleScale ν 9 H ℓ W = (ν : ℝ) * ((ν : ℝ) ^ 8 * H * ℓ * W) := by
  unfold tripleScale; ring

/-- (a) The common denominator costs `exp(7 X + 3 Y)`. -/
theorem tripleSeed_denominator_le_exp (d ν H ℓ W B N Dw : ℕ) (mw : ℝ)
    (hν : 2 ≤ ν) (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ) (hℓH : ℓ ≤ H) (hB : 2 ≤ B)
    (hW : (ν : ℝ) + Real.log B + Real.log H ≤ W) (hN : 1 ≤ N) (hNB : N ≤ B)
    (hDwmw : (Dw : ℝ) ≤ mw) (hmw : mw ≤ Real.exp H) :
    (tripleSeedDenominator (tripleParameters d ν H ℓ W) N Dw : ℝ) ≤
      Real.exp (7 * tripleScale ν 9 H ℓ W + 3 * ((ν : ℝ) ^ 8 * H * ℓ * W)) := by
  obtain ⟨cR, -, -, -, -, cT, -, -, cL₃S⟩ := tripleParameters_casts d ν H ℓ W
  obtain ⟨-, -, hlogB, -⟩ := triple_log_budget hν hH hℓ hℓH hB hW
  set P := tripleParameters d ν H ℓ W
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hNBr : (N : ℝ) ≤ B := by exact_mod_cast hNB
  have hlcm : (feldmanLcm P.R : ℝ) ^ P.T ≤ Real.exp (7 * tripleScale ν 9 H ℓ W) := by
    calc (feldmanLcm P.R : ℝ) ^ P.T ≤ Real.exp (7 * (P.R : ℝ)) ^ P.T :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (feldmanLcm_le_exp_seven_mul P.R) _
      _ = Real.exp ((P.T : ℝ) * (7 * (P.R : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (7 * tripleScale ν 9 H ℓ W) := by
          rw [cT, cR, siegel_tripleScale_nine_eq]; ring_nf
  have hNT : (N : ℝ) ^ P.T ≤ Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) := by
    calc (N : ℝ) ^ P.T ≤ (B : ℝ) ^ P.T := pow_le_pow_left₀ (Nat.cast_nonneg _) hNBr _
      _ ≤ Real.exp ((P.T : ℝ) * W) := pow_le_exp_of_log_le (by linarith) hlogB _
      _ = Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) := by rw [cT]
  have hmwpow : (Dw : ℝ) ^ (P.L₃ * P.S) ≤ Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) := by
    calc (Dw : ℝ) ^ (P.L₃ * P.S) ≤ Real.exp H ^ (P.L₃ * P.S) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hDwmw.trans hmw) _
      _ = Real.exp (((P.L₃ * P.S : ℕ) : ℝ) * H) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) := by rw [cL₃S]; ring_nf
  unfold tripleSeedDenominator
  push_cast
  calc ((feldmanLcm P.R : ℝ) ^ P.T * (N : ℝ) ^ P.T * (N : ℝ) ^ P.T * (Dw : ℝ) ^ (P.L₃ * P.S))
      ≤ Real.exp (7 * tripleScale ν 9 H ℓ W) * Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) *
          Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) * Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) := by
        apply mul_le_mul _ hmwpow (by positivity) (by positivity)
        apply mul_le_mul _ hNT (by positivity) (by positivity)
        exact mul_le_mul hlcm hNT (by positivity) (by positivity)
    _ = _ := by simp only [← Real.exp_add]; ring_nf

/-- (b) Factorial and Feldman growth cost `exp(10 Y + 36 d X)`. -/
theorem tripleSeed_feldman_le_exp (d ν H ℓ W B : ℕ)
    (hν : 2 ≤ ν) (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ) (hℓH : ℓ ≤ H) (hB : 2 ≤ B)
    (hW : (ν : ℝ) + Real.log B + Real.log H ≤ W) :
    let P := tripleParameters d ν H ℓ W
    (P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) ≤
      Real.exp (10 * ((ν : ℝ) ^ 8 * H * ℓ * W) + 36 * d * tripleScale ν 9 H ℓ W) := by
  intro P
  obtain ⟨cR, cM, -, -, cS, cT, -, -, -⟩ := tripleParameters_casts d ν H ℓ W
  obtain ⟨hlogT, -, -, hW1⟩ := triple_log_budget hν hH hℓ hℓH hB hW
  have hνr : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hTpos : (0 : ℝ) < P.T := by
    rw [cT]
    have : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    positivity
  have hfact : (P.T.factorial : ℝ) ≤ Real.exp (10 * ((ν : ℝ) ^ 8 * H * ℓ * W)) := by
    calc (P.T.factorial : ℝ) ≤ (P.T : ℝ) ^ P.T := by exact_mod_cast Nat.factorial_le_pow P.T
      _ ≤ Real.exp ((P.T : ℝ) * (10 * W)) := by
          apply pow_le_exp_of_log_le hTpos
          rw [cT]; exact hlogT
      _ = _ := by rw [cT]; ring_nf
  have hMS : (P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1) ≤ 36 * d * tripleScale ν 9 H ℓ W := by
    rw [cM, cS, cR]
    unfold tripleScale
    have hW0 : (0 : ℝ) ≤ W := by linarith
    have h2ν : 2 * (ν : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    have a1 : 2 * ((ν : ℝ) * W) ≤ (ν : ℝ) ^ 2 * W := by
      have := mul_le_mul_of_nonneg_right h2ν hW0
      linarith
    have a2 : (1 : ℝ) ≤ (ν : ℝ) ^ 2 * W :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hW1
    have h1 : (ν : ℝ) ^ 2 * W + 2 * (ν * W) + 1 ≤ 3 * ((ν : ℝ) ^ 2 * W) := by linarith
    have h2 : (0 : ℝ) ≤ 12 * d * (ν : ℝ) ^ 7 * H := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : (ν : ℝ) ^ 9 * H * W * 1 ≤ (ν : ℝ) ^ 9 * H * W * ℓ :=
      mul_le_mul_of_nonneg_left hℓr (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 36 * d by positivity)
    calc (12 * d * (ν : ℝ) ^ 7 * H) * ((ν : ℝ) ^ 2 * W + 2 * (ν * W) + 1)
        ≤ (12 * d * (ν : ℝ) ^ 7 * H) * (3 * ((ν : ℝ) ^ 2 * W)) := h3
      _ = 36 * d * ((ν : ℝ) ^ 9 * H * W * 1) := by ring
      _ ≤ 36 * d * ((ν : ℝ) ^ 9 * H * W * ℓ) := h5
      _ = _ := by ring
  rw [Real.exp_add]
  exact mul_le_mul hfact (Real.exp_le_exp.mpr hMS) (by positivity) (by positivity)

/-- (c) Frequencies cost `exp(10 Y)` each. -/
theorem tripleSeed_frequency_le_exp (d ν H ℓ W B : ℕ)
    (hν : 2 ≤ ν) (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ) (hℓH : ℓ ≤ H) (hB : 2 ≤ B)
    (hW : (ν : ℝ) + Real.log B + Real.log H ≤ W) :
    let P := tripleParameters d ν H ℓ W
    (2 * (P.L₁ : ℝ) * B) ^ P.T ≤ Real.exp (10 * ((ν : ℝ) ^ 8 * H * ℓ * W)) ∧
      (2 * (P.L₂ : ℝ) * B) ^ P.T ≤ Real.exp (10 * ((ν : ℝ) ^ 8 * H * ℓ * W)) := by
  intro P
  obtain ⟨-, -, cL₁, cL₂, -, cT, -, -, -⟩ := tripleParameters_casts d ν H ℓ W
  obtain ⟨-, hlog2L, -, -⟩ := triple_log_budget hν hH hℓ hℓH hB hW
  have hpos : (0 : ℝ) < 2 * ((ν : ℝ) ^ 6 * H * ℓ) * B := by
    have : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
    have : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    positivity
  have key : (2 * ((ν : ℝ) ^ 6 * H * ℓ) * B) ^ P.T ≤
      Real.exp (10 * ((ν : ℝ) ^ 8 * H * ℓ * W)) := by
    calc (2 * ((ν : ℝ) ^ 6 * H * ℓ) * B) ^ P.T ≤ Real.exp ((P.T : ℝ) * (10 * W)) :=
          pow_le_exp_of_log_le hpos hlog2L _
      _ = _ := by rw [cT]; ring_nf
  exact ⟨by rw [cL₁]; exact key, by rw [cL₂]; exact key⟩

/-- Every factor of an entry, absorbed into `exp((24 + 36 d + h_U) X)`. -/
theorem tripleSeed_entry_bound_le_exp (d ν H ℓ W B N Dw : ℕ) (hU mw : ℝ)
    (hν : 2 ≤ ν) (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ) (hℓH : ℓ ≤ H) (hB : 2 ≤ B)
    (hW : (ν : ℝ) + Real.log B + Real.log H ≤ W) (hN : 1 ≤ N) (hNB : N ≤ B)
    (hDwmw : (Dw : ℝ) ≤ mw) (hmw1 : 1 ≤ mw) (hmw : mw ≤ Real.exp H) (hU0 : 0 ≤ hU) :
    let P := tripleParameters d ν H ℓ W
    (tripleSeedDenominator P N Dw : ℝ) *
        ((P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
        (2 * (P.L₁ : ℝ) * B) ^ P.T * (2 * (P.L₂ : ℝ) * B) ^ P.T *
        Real.exp (hU * ((P.L₁ * P.S : ℕ) : ℝ)) * Real.exp (hU * ((P.L₂ * P.S : ℕ) : ℝ)) *
        mw ^ (P.L₃ * P.S) ≤
      Real.exp ((24 + 36 * (d : ℝ) + hU) * tripleScale ν 9 H ℓ W) := by
  intro P
  obtain ⟨-, -, -, -, -, -, cL₁S, cL₂S, cL₃S⟩ := tripleParameters_casts d ν H ℓ W
  have hDen := tripleSeed_denominator_le_exp d ν H ℓ W B N Dw mw hν hH hℓ hℓH hB hW hN hNB
    hDwmw hmw
  have hTF := tripleSeed_feldman_le_exp d ν H ℓ W B hν hH hℓ hℓH hB hW
  obtain ⟨hF₁, hF₂⟩ := tripleSeed_frequency_le_exp d ν H ℓ W B hν hH hℓ hℓH hB hW
  have hmwpow : mw ^ (P.L₃ * P.S) ≤ Real.exp ((ν : ℝ) ^ 8 * H * ℓ * W) := by
    calc mw ^ (P.L₃ * P.S) ≤ Real.exp H ^ (P.L₃ * P.S) := pow_le_pow_left₀ (by linarith) hmw _
      _ = Real.exp (((P.L₃ * P.S : ℕ) : ℝ) * H) := (Real.exp_nat_mul _ _).symm
      _ = _ := by rw [cL₃S]; ring_nf
  have hνr : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  set X := tripleScale ν 9 H ℓ W with hXdef
  set Y : ℝ := (ν : ℝ) ^ 8 * H * ℓ * W with hYdef
  have hX : X = (ν : ℝ) * Y := siegel_tripleScale_nine_eq ν H ℓ W
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hXY : 2 * Y ≤ X := by rw [hX]; nlinarith
  have nF₁ : (0 : ℝ) ≤ (2 * (P.L₁ : ℝ) * B) ^ P.T := by positivity
  have nF₂ : (0 : ℝ) ≤ (2 * (P.L₂ : ℝ) * B) ^ P.T := by positivity
  rw [cL₁S, cL₂S]
  calc (tripleSeedDenominator P N Dw : ℝ) *
        ((P.T.factorial : ℝ) * Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1))) *
        (2 * (P.L₁ : ℝ) * B) ^ P.T * (2 * (P.L₂ : ℝ) * B) ^ P.T *
        Real.exp (hU * Y) * Real.exp (hU * Y) * mw ^ (P.L₃ * P.S)
      ≤ Real.exp (7 * X + 3 * Y) * Real.exp (10 * Y + 36 * d * X) * Real.exp (10 * Y) *
        Real.exp (10 * Y) * Real.exp (hU * Y) * Real.exp (hU * Y) * Real.exp Y := by
        apply mul_le_mul _ hmwpow (pow_nonneg (by linarith) _) (by positivity)
        apply mul_le_mul _ le_rfl (by positivity) (by positivity)
        apply mul_le_mul _ le_rfl (by positivity) (by positivity)
        apply mul_le_mul _ hF₂ nF₂ (by positivity)
        apply mul_le_mul _ hF₁ nF₁ (by positivity)
        exact mul_le_mul hDen hTF (by positivity) (by positivity)
    _ = Real.exp ((7 + 36 * d) * X + (34 + 2 * hU) * Y) := by
        simp only [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((24 + 36 * (d : ℝ) + hU) * X) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_nonneg hU0 (show 0 ≤ X - 2 * Y by linarith)
        have h2 : (0 : ℝ) ≤ 17 * (X - 2 * Y) := by linarith
        nlinarith

/-- The column count costs at most `exp((12 d + 7) X)`. -/
theorem tripleSeed_columns_le_exp (d ν H ℓ W : ℕ) (hν : 2 ≤ ν) (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ)
    (hW : 1 ≤ W) :
    (tripleSeedColumns (tripleParameters d ν H ℓ W) : ℝ) ≤
      Real.exp ((12 * (d : ℝ) + 7) * tripleScale ν 9 H ℓ W) := by
  have hνr : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set X := tripleScale ν 9 H ℓ W with hXdef
  have hX : X = (ν : ℝ) ^ 9 * H * ℓ * W := by rw [hXdef]; rfl
  have hX1 : 1 ≤ X := by
    rw [hX]
    have : (1 : ℝ) ≤ (ν : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have h1 : (1 : ℝ) ≤ (ν : ℝ) ^ 9 * H := one_le_mul_of_one_le_of_one_le this (by linarith)
    have h2 : (1 : ℝ) ≤ (ν : ℝ) ^ 9 * H * ℓ := one_le_mul_of_one_le_of_one_le h1 hℓr
    exact one_le_mul_of_one_le_of_one_le h2 hWr
  -- each parameter is a sub-monomial of `X`
  have sub : ∀ x a : ℝ, 0 ≤ x → 1 ≤ a → X = x * a → x ≤ X := by
    intro x a hx ha he
    rw [he]; exact le_mul_of_one_le_right hx ha
  have one_le : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun a b ha hb =>
    one_le_mul_of_one_le_of_one_le ha hb
  have hν1 : (1 : ℝ) ≤ ν := by linarith
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hR : (ν : ℝ) * W ≤ X :=
    sub _ ((ν : ℝ) ^ 8 * H * ℓ) (by positivity)
      (one_le _ _ (one_le _ _ (one_le_pow₀ hν1) hH1) hℓr) (by rw [hX]; ring)
  have hM : (ν : ℝ) ^ 7 * H ≤ X :=
    sub _ ((ν : ℝ) ^ 2 * ℓ * W) (by positivity)
      (one_le _ _ (one_le _ _ (one_le_pow₀ hν1) hℓr) hWr) (by rw [hX]; ring)
  have hL : (ν : ℝ) ^ 6 * H * ℓ ≤ X :=
    sub _ ((ν : ℝ) ^ 3 * W) (by positivity) (one_le _ _ (one_le_pow₀ hν1) hWr)
      (by rw [hX]; ring)
  have hL₃ : (ν : ℝ) ^ 6 * ℓ ≤ X :=
    sub _ ((ν : ℝ) ^ 3 * H * W) (by positivity)
      (one_le _ _ (one_le _ _ (one_le_pow₀ hν1) hH1) hWr) (by rw [hX]; ring)
  have hcast : (tripleSeedColumns (tripleParameters d ν H ℓ W) : ℝ) =
      ((ν : ℝ) * W) * (12 * d * (ν : ℝ) ^ 7 * H) *
        (((ν : ℝ) ^ 6 * H * ℓ + 1) * ((ν : ℝ) ^ 6 * H * ℓ + 1) * ((ν : ℝ) ^ 6 * ℓ + 1)) := by
    simp [tripleSeedColumns, tripleParameters]
  rw [hcast]
  have e1 := le_exp_self ((ν : ℝ) * W)
  have e2 := le_exp_self (12 * d * (ν : ℝ) ^ 7 * H)
  have e3 := Real.add_one_le_exp ((ν : ℝ) ^ 6 * H * ℓ)
  have e4 := Real.add_one_le_exp ((ν : ℝ) ^ 6 * ℓ)
  calc ((ν : ℝ) * W) * (12 * d * (ν : ℝ) ^ 7 * H) *
        (((ν : ℝ) ^ 6 * H * ℓ + 1) * ((ν : ℝ) ^ 6 * H * ℓ + 1) * ((ν : ℝ) ^ 6 * ℓ + 1))
      ≤ Real.exp ((ν : ℝ) * W) * Real.exp (12 * d * (ν : ℝ) ^ 7 * H) *
        (Real.exp ((ν : ℝ) ^ 6 * H * ℓ) * Real.exp ((ν : ℝ) ^ 6 * H * ℓ) *
          Real.exp ((ν : ℝ) ^ 6 * ℓ)) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul e1 e2 (by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul e3 e3 (by positivity) (by positivity)) e4
            (by positivity) (by positivity)
    _ = Real.exp ((ν : ℝ) * W + 12 * d * (ν : ℝ) ^ 7 * H + 2 * ((ν : ℝ) ^ 6 * H * ℓ) +
          (ν : ℝ) ^ 6 * ℓ) := by simp only [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((12 * (d : ℝ) + 7) * X) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ 12 * d by positivity)
        nlinarith

/-! ## The Siegel step -/

/-- **Siegel step** (CW §4, Step 1, for three logarithms): proof of `tripleAuxiliaryFunction`. -/
theorem tripleAuxiliaryFunction_holds : tripleAuxiliaryFunction := by
  intro b
  obtain ⟨Cb, hCb, hb⟩ := exists_integralBasis_coordinate_bound b
  let hU : ℝ := max 1 (max (NumberField.house b.u) (NumberField.house b.v))
  have hU0 : 0 ≤ hU := by dsimp [hU]; positivity
  have hUexp : hU ≤ Real.exp hU := le_exp_self hU
  have hu : NumberField.house b.u ≤ Real.exp hU :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hUexp
  have hv : NumberField.house b.v ≤ Real.exp hU :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hUexp
  have hlogCb : 0 ≤ Real.log Cb := Real.log_nonneg hCb
  refine ⟨31 + 48 * (b.degree : ℝ) + hU + Real.log Cb, by positivity, 2, le_rfl, ?_⟩
  intro ν hν w B H ℓ W hrange b₁ b₂ N hcoeff
  dsimp only
  set P := tripleParameters b.degree ν H ℓ W with hP
  obtain ⟨hw, hH, hB, hheight, hℓ, _hlogHℓ, hℓH, hW⟩ := hrange
  obtain ⟨hN1, hNB, hb₁, hb₂⟩ := hcoeff
  obtain ⟨Dw, hDw0, hDwle, hDwint⟩ := NumberField.exists_nat_le_mulHeight₁ w
  have hDw1 : 1 ≤ Dw := Nat.one_le_iff_ne_zero.mpr hDw0
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hb₁r : |(b₁ : ℝ)| ≤ B := by exact_mod_cast hb₁
  have hb₂r : |(b₂ : ℝ)| ≤ B := by exact_mod_cast hb₂
  have hmw : mulHeight₁ w ≤ Real.exp H := by
    rw [← Real.exp_log (mulHeight₁_pos w)]
    exact Real.exp_le_exp.mpr hheight
  have hW1 : 1 ≤ W := by
    have := (triple_log_budget hν hH hℓ hℓH hB hW).2.2.2
    exact_mod_cast this
  -- dimensions
  have hTpos : 0 < P.T := by
    show 0 < ν ^ 8 * H * ℓ
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (by omega)
  have hSpos : 0 < P.S := by
    show 0 < ν ^ 2 * W
    exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hrows : 0 < b.degree * P.T ^ 3 * P.S :=
    Nat.mul_pos (Nat.mul_pos b.degree_pos (pow_pos hTpos 3)) hSpos
  have hexact : P.R * P.M * (P.L₁ * P.L₂ * P.L₃) = 12 * (b.degree * P.T ^ 3 * P.S) := by
    simp only [hP, tripleParameters]; ring
  have hcols : 12 * (b.degree * P.T ^ 3 * P.S) ≤ tripleSeedColumns P := by
    rw [← hexact]
    unfold tripleSeedColumns
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
  have hsize : b.degree * P.T ^ 3 * P.S < tripleSeedColumns P := by omega
  obtain ⟨c, hs, hn, hc, hj⟩ := triple_integer_auxiliary_matrix_bound b w hw P b₁ b₂ N Dw hN1
    hDw1 hDwint hsize hrows
  refine ⟨c, hs, hn, ?_, hj⟩
  -- the Siegel bound
  set X := tripleScale ν 9 H ℓ W with hXdef
  have hX1 : 1 ≤ X := by
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
    have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW1
    rw [hXdef]; unfold tripleScale
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hνr) hHr) hℓr) hWr
  set Ee := Real.exp ((24 + 36 * (b.degree : ℝ) + hU) * X) with hEe
  have hentry : ∀ row col, NumberField.house (tripleSeedEntry b w P b₁ b₂ N Dw row col) ≤ Ee := by
    intro row col
    have hL₁ : P.L₃ ≤ P.L₁ := by
      show ν ^ 6 * ℓ ≤ ν ^ 6 * H * ℓ
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    have hL₁pos : 1 ≤ P.L₁ := by
      show 1 ≤ ν ^ 6 * H * ℓ
      exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (by omega)
    exact (tripleSeedEntry_house_le b w P b₁ b₂ N Dw B hU hN1 (by linarith) hb₁r hb₂r hL₁ hL₁
      hL₁pos hL₁pos hU0 hu hv row col).trans
      (tripleSeed_entry_bound_le_exp b.degree ν H ℓ W B N Dw hU (mulHeight₁ w) (by omega) hH hℓ
        hℓH hB hW hN1 hNB hDwle (one_le_mulHeight₁ w) hmw hU0)
  have hcoord := tripleSeed_coordinate_norm_le_of_house b w P b₁ b₂ N Dw hN1 hDwint Cb Ee
    (by linarith) (by positivity) hb hentry
  have hCbX : Cb ≤ Real.exp (Real.log Cb * X) := by
    calc Cb = Real.exp (Real.log Cb) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log Cb * X) := Real.exp_le_exp.mpr (le_mul_of_one_le_right hlogCb hX1)
  have hX0 : 0 ≤ X := by linarith
  have hA : 0 ≤ (24 + 36 * (b.degree : ℝ) + hU) := by positivity
  have hmax : max 1 ‖tripleSeedCoordinateMatrix b w P b₁ b₂ N Dw hN1 hDwint‖ ≤
      Real.exp ((Real.log Cb + 24 + 36 * (b.degree : ℝ) + hU) * X) := by
    apply max_le
    · exact Real.one_le_exp (mul_nonneg (by positivity) hX0)
    · calc _ ≤ Cb * Ee := hcoord
        _ ≤ Real.exp (Real.log Cb * X) * Ee := mul_le_mul_of_nonneg_right hCbX (by positivity)
        _ = _ := by rw [hEe, ← Real.exp_add]; ring_nf
  have hcolsX := tripleSeed_columns_le_exp b.degree ν H ℓ W (by omega) hH hℓ hW1
  have hm : (0 : ℝ) < ((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ) := by exact_mod_cast hrows
  have htwo : (2 : ℝ) * ((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ) ≤ (tripleSeedColumns P : ℝ) := by
    exact_mod_cast (show 2 * (b.degree * P.T ^ 3 * P.S) ≤ tripleSeedColumns P by omega)
  have hratio : ((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ) /
      ((tripleSeedColumns P : ℝ) - ((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ)) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hm1 : (1 : ℝ) ≤ ((b.degree * P.T ^ 3 * P.S : ℕ) : ℝ) := by exact_mod_cast hrows
  have hn1 : (1 : ℝ) ≤ (tripleSeedColumns P : ℝ) := by linarith
  have hbase : 1 ≤ (tripleSeedColumns P : ℝ) *
      max 1 ‖tripleSeedCoordinateMatrix b w P b₁ b₂ N Dw hN1 hDwint‖ :=
    one_le_mul_of_one_le_of_one_le hn1 (le_max_left _ _)
  have hsiegel : tripleSeedSiegelBound b w P b₁ b₂ N Dw hN1 hDwint ≤
      Real.exp ((31 + 48 * (b.degree : ℝ) + hU + Real.log Cb) * X) := by
    unfold tripleSeedSiegelBound
    calc _ ≤ (tripleSeedColumns P : ℝ) *
          max 1 ‖tripleSeedCoordinateMatrix b w P b₁ b₂ N Dw hN1 hDwint‖ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hratio
      _ ≤ Real.exp ((12 * (b.degree : ℝ) + 7) * X) *
          Real.exp ((Real.log Cb + 24 + 36 * (b.degree : ℝ) + hU) * X) :=
          mul_le_mul hcolsX hmax (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; ring_nf
  intro t i j l
  exact (hc t i j l).trans hsiegel

end GelfondSarnak.Baker
