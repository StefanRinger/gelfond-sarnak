import GelfondSarnak.Baker.Plan
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Final assembly of the Baker-type bound

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Proves `BakerGoldenAssemblyStatement`: the Baker
core for three logarithms, the Kummer reduction, the two-logarithm bound of `LambertDigits`, the
saturated pair for `(q, φ)` and the height bound for `γ = (x + yφ)/z` give
`BakerGoldenWeakStatement` with exponents `a = 2`, `b = 1`.

Write `P = log (M + 2)`, `Q = log (P + 2)` and `R = log (|h| + |j| + 2)`. With
`log φ = D log v`, `log q = A log u + E log v` the form is
`Λ = (jA) log u + (hD + jE) log v + log γ` and `h(γ) = O(P)`.
* Dependent case (`c log γ = a₁ log u + a₂ log v`): `c Λ` is a two-logarithm form with
  coefficients `O((P + 1)² e^R)`, so `|Λ| ≥ exp(−O(Q + R))`.
* Independent case (`log γ = a₁ log u + a₂ log v + N log w`, Kummer triple): the Baker core with
  `H = O(P)`, `B = O(P e^R)` gives `|Λ| ≥ exp(−O(H log H log (BH))) = exp(−O(P Q · Q R))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms Height

/-! ## Elementary inequalities -/

theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem one_le_log_add_two {P : ℝ} (hP : 1 ≤ P) : 1 ≤ Real.log (P + 2) :=
  one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))

/-- `log (G + 1) ≤ log (Cγ + 1) + log (P + 2)` when `0 ≤ G ≤ Cγ P` and `P ≥ 1`. -/
theorem log_succ_le_of_le_mul {G Cγ P : ℝ} (hG : 0 ≤ G) (hCγ : 0 ≤ Cγ) (hP : 1 ≤ P)
    (hGP : G ≤ Cγ * P) : Real.log (G + 1) ≤ Real.log (Cγ + 1) + Real.log (P + 2) := by
  have h1 : G + 1 ≤ (Cγ + 1) * P := by linarith
  calc Real.log (G + 1) ≤ Real.log ((Cγ + 1) * P) := Real.log_le_log (by linarith) h1
    _ = Real.log (Cγ + 1) + Real.log P := Real.log_mul (by linarith) (by linarith)
    _ ≤ Real.log (Cγ + 1) + Real.log (P + 2) := by
      have : Real.log P ≤ Real.log (P + 2) := Real.log_le_log (by linarith) (by linarith)
      linarith

theorem one_le_mul_sq_mul {P Q R : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 / 2 ≤ R) :
    1 ≤ 2 * (P * Q ^ 2 * R) := by
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hPQ : 1 ≤ P * Q ^ 2 := one_le_mul_of_one_le_of_one_le hP hQ2
  have : (1 : ℝ) * (1 / 2) ≤ P * Q ^ 2 * R := mul_le_mul hPQ hR (by norm_num) (by linarith)
  linarith

/-- Absorption of a constant into `P Q² R` for `P, Q ≥ 1`, `R ≥ 1/2`. -/
theorem absorb_const {P Q R k : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 / 2 ≤ R) (hk : 0 ≤ k) :
    k ≤ 2 * k * (P * Q ^ 2 * R) := by
  have h := one_le_mul_sq_mul hP hQ hR
  have : k * 1 ≤ k * (2 * (P * Q ^ 2 * R)) := mul_le_mul_of_nonneg_left h hk
  linarith

theorem absorb_Q {P Q R : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 / 2 ≤ R) :
    Q ≤ 2 * (P * Q ^ 2 * R) := by
  have hQQ : Q * 1 ≤ Q * Q := mul_le_mul_of_nonneg_left hQ (by linarith)
  have hQ2 : Q ^ 2 = Q * Q := sq Q
  have hPQ : 1 * Q ^ 2 ≤ P * Q ^ 2 := mul_le_mul_of_nonneg_right hP (sq_nonneg Q)
  have hPQ0 : 0 ≤ P * Q ^ 2 := mul_nonneg (by linarith) (sq_nonneg Q)
  have h2R : P * Q ^ 2 * 1 ≤ P * Q ^ 2 * (2 * R) :=
    mul_le_mul_of_nonneg_left (by linarith) hPQ0
  linarith

theorem absorb_R {P Q R : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 / 2 ≤ R) :
    R ≤ P * Q ^ 2 * R := by
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hPQ : 1 ≤ P * Q ^ 2 := one_le_mul_of_one_le_of_one_le hP hQ2
  exact le_mul_of_one_le_left (by linarith) hPQ

/-- Coefficient bounds for `c j A + a₁` and `c h D + c j E + a₂`. -/
theorem coeff_bounds {c j h A D E a₁ a₂ Y S Z : ℝ} (hc0 : 0 ≤ c) (hcY : c ≤ Y)
    (ha₁ : |a₁| ≤ Y) (ha₂ : |a₂| ≤ Y) (hj : |j| ≤ S) (hh : |h| ≤ S) (hS : 1 ≤ S)
    (hZ : Z = |A| + |D| + |E| + 1) :
    |c * j * A + a₁| ≤ Y * S * Z ∧ |c * h * D + c * j * E + a₂| ≤ Y * S * Z := by
  have hY0 : 0 ≤ Y := hc0.trans hcY
  have hYS : Y * 1 ≤ Y * S := mul_le_mul_of_nonneg_left hS hY0
  have hYS0 : 0 ≤ Y * S := mul_nonneg hY0 (by linarith)
  have key : ∀ t B : ℝ, |t| ≤ S → |c * t * B| ≤ Y * S * |B| := by
    intro t B ht
    rw [abs_mul, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcY ht (abs_nonneg _) hY0) (abs_nonneg _)
  have k1 := key j A hj
  have k2 := key h D hh
  have k3 := key j E hj
  have hA := mul_nonneg hYS0 (abs_nonneg A)
  have hD := mul_nonneg hYS0 (abs_nonneg D)
  have hE := mul_nonneg hYS0 (abs_nonneg E)
  rw [hZ]
  constructor
  · have := abs_add_le (c * j * A) a₁
    nlinarith
  · have h1 := abs_add_le (c * h * D + c * j * E) a₂
    have h2 := abs_add_le (c * h * D) (c * j * E)
    nlinarith

/-! ## The two cases -/

/-- Constant of the dependent case. -/
def depConst (cP CP K₁ CR Cγ : ℝ) : ℝ :=
  2 * (|Real.log cP| + CP * |Real.log K₁| + |Real.log CR| +
      (2 * CP + 2) * |Real.log (Cγ + 1)|) + 2 * (2 * CP + 2) + CP

theorem depConst_nonneg {cP CP K₁ CR Cγ : ℝ} (hCP : 0 ≤ CP) :
    0 ≤ depConst cP CP K₁ CR Cγ := by
  unfold depConst
  positivity

/-- Dependent case: `c Λ = m log u + n log v` and the two-logarithm bound of `LambertDigits`. -/
theorem dependent_case_bound {cP CP CR K₁ Cγ G P S R c X Λabs : ℝ}
    (hcP : 0 < cP) (hCP : 0 < CP) (hCR : 0 < CR) (hK₁ : 0 < K₁) (hCγ : 0 ≤ Cγ)
    (hG : 0 ≤ G) (hP : 1 ≤ P) (hS : 0 < S) (hRS : R = Real.log S) (hR : 1 / 2 ≤ R)
    (hGP : G ≤ Cγ * P) (hc1 : 1 ≤ c) (hc : c ≤ CR * (G + 1) ^ 2)
    (hX : X = K₁ * (G + 1) ^ 2 * S) (hmain : cP * X ^ (-CP) ≤ c * Λabs) :
    Real.exp (-(depConst cP CP K₁ CR Cγ * (P * Real.log (P + 2) ^ 2 * R))) ≤ Λabs := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Real.log (P + 2) := ⟨_, rfl⟩
  rw [← hQdef]
  have hQ : 1 ≤ Q := by rw [hQdef]; exact one_le_log_add_two hP
  have hG1 : 0 < G + 1 := by linarith
  have hXpos : 0 < X := by rw [hX]; positivity
  have hlogX : Real.log X = Real.log K₁ + 2 * Real.log (G + 1) + R := by
    rw [hX, hRS, Real.log_mul (by positivity) hS.ne', Real.log_mul hK₁.ne' (by positivity),
      Real.log_pow]
    push_cast
    ring
  have hlogG := log_succ_le_of_le_mul hG hCγ hP hGP
  rw [← hQdef] at hlogG
  have hcpos : 0 < c := by linarith
  have hlogc : Real.log c ≤ Real.log CR + 2 * Real.log (G + 1) := by
    calc Real.log c ≤ Real.log (CR * (G + 1) ^ 2) := Real.log_le_log hcpos hc
      _ = Real.log CR + 2 * Real.log (G + 1) := by
        rw [Real.log_mul hCR.ne' (by positivity), Real.log_pow]
        push_cast
        ring
  have hΛ : Real.exp (Real.log cP - CP * Real.log X - Real.log c) ≤ Λabs := by
    have e : Real.exp (Real.log cP - CP * Real.log X - Real.log c) = cP * X ^ (-CP) / c := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hcP, Real.exp_log hcpos,
        Real.rpow_def_of_pos hXpos, show Real.log X * -CP = -(CP * Real.log X) by ring,
        Real.exp_neg]
      ring
    rw [e, div_le_iff₀ hcpos]
    linarith
  refine le_trans (Real.exp_le_exp.mpr ?_) hΛ
  rw [hlogX]
  unfold depConst
  have h1 : -|Real.log cP| ≤ Real.log cP := neg_abs_le _
  have h2 : CP * Real.log K₁ ≤ CP * |Real.log K₁| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hCP.le
  have h3 : Real.log CR ≤ |Real.log CR| := le_abs_self _
  have h4 : Real.log (Cγ + 1) ≤ |Real.log (Cγ + 1)| := le_abs_self _
  have hL : (2 * CP + 2) * Real.log (G + 1) ≤ (2 * CP + 2) * (|Real.log (Cγ + 1)| + Q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hk₀ : 0 ≤ |Real.log cP| + CP * |Real.log K₁| + |Real.log CR| +
      (2 * CP + 2) * |Real.log (Cγ + 1)| := by positivity
  have hA := absorb_const hP hQ hR hk₀
  have hB := mul_le_mul_of_nonneg_left (absorb_Q hP hQ hR)
    (show (0 : ℝ) ≤ 2 * CP + 2 by linarith)
  have hC := mul_le_mul_of_nonneg_left (absorb_R hP hQ hR) hCP.le
  linarith

/-- Constant of the independent case. -/
def indConst (CT Cγ CR K₂ : ℝ) : ℝ :=
  CT * (Cγ + CR + 3) * (Real.log (Cγ + CR + 3) + 1) *
    (2 * (Real.log 2 + Real.log K₂ + Real.log (Cγ + 1) + Real.log (Cγ + CR + 3) + 2) + 1)

/-- Independent case: the exponent of the Baker core is `O(P Q² R)`. -/
theorem independent_case_bound {CT Cγ CR K₂ G P S R : ℝ} {Hn Bn : ℕ}
    (hCT : 0 < CT) (hCγ : 0 ≤ Cγ) (hCR : 0 ≤ CR) (hK₂ : 1 ≤ K₂) (hG : 0 ≤ G) (hP : 1 ≤ P)
    (hS : 0 < S) (hRS : R = Real.log S) (hR : 1 / 2 ≤ R) (hGP : G ≤ Cγ * P)
    (hHn2 : 2 ≤ Hn) (hHn : (Hn : ℝ) ≤ G + CR + 3)
    (hBn2 : 2 ≤ Bn) (hBn : (Bn : ℝ) ≤ 2 * (K₂ * (G + 1) * S)) :
    CT * Hn * Real.log Hn * Real.log ((Bn : ℝ) * Hn) ≤
      indConst CT Cγ CR K₂ * (P * Real.log (P + 2) ^ 2 * R) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Real.log (P + 2) := ⟨_, rfl⟩
  have hQ : 1 ≤ Q := by rw [hQdef]; exact one_le_log_add_two hP
  obtain ⟨K₃, hK₃⟩ : ∃ K, K = Cγ + CR + 3 := ⟨_, rfl⟩
  have hK₃3 : 3 ≤ K₃ := by rw [hK₃]; linarith
  obtain ⟨k₁, hk₁⟩ : ∃ k, k = Real.log 2 + Real.log K₂ + Real.log (Cγ + 1) + Real.log K₃ :=
    ⟨_, rfl⟩
  rw [indConst, ← hQdef, ← hK₃, ← hk₁]
  have hHnpos : (0 : ℝ) < Hn := by exact_mod_cast (show 0 < Hn by omega)
  have hBnpos : (0 : ℝ) < Bn := by exact_mod_cast (show 0 < Bn by omega)
  have hHn1 : (1 : ℝ) ≤ Hn := by exact_mod_cast (show 1 ≤ Hn by omega)
  have hBn1 : (1 : ℝ) ≤ Bn := by exact_mod_cast (show 1 ≤ Bn by omega)
  have hHnK : (Hn : ℝ) ≤ K₃ * P := by
    have : (CR + 3) * 1 ≤ (CR + 3) * P := mul_le_mul_of_nonneg_left hP (by linarith)
    rw [hK₃]
    linarith
  have hlogK₃ : 0 ≤ Real.log K₃ := Real.log_nonneg (by linarith)
  have hlogP : Real.log P ≤ Q := by
    rw [hQdef]; exact Real.log_le_log (by linarith) (by linarith)
  have hlogHn' : Real.log Hn ≤ Real.log K₃ + Q := by
    calc Real.log Hn ≤ Real.log (K₃ * P) := Real.log_le_log hHnpos hHnK
      _ = Real.log K₃ + Real.log P := Real.log_mul (by linarith) (by linarith)
      _ ≤ Real.log K₃ + Q := by linarith
  have hlogHn : Real.log Hn ≤ (Real.log K₃ + 1) * Q := by
    have : Real.log K₃ * 1 ≤ Real.log K₃ * Q := mul_le_mul_of_nonneg_left hQ hlogK₃
    linarith
  have hlogG := log_succ_le_of_le_mul hG hCγ hP hGP
  rw [← hQdef] at hlogG
  have hlogBn : Real.log Bn ≤ Real.log 2 + Real.log K₂ + Real.log (Cγ + 1) + Q + R := by
    have hpos : 0 < K₂ * (G + 1) * S := mul_pos (mul_pos (by linarith) (by linarith)) hS
    calc Real.log Bn ≤ Real.log (2 * (K₂ * (G + 1) * S)) := Real.log_le_log hBnpos hBn
      _ = Real.log 2 + Real.log K₂ + Real.log (G + 1) + R := by
        rw [hRS, Real.log_mul two_ne_zero hpos.ne', Real.log_mul (by positivity) hS.ne',
          Real.log_mul (by linarith) (by linarith)]
        ring
      _ ≤ _ := by linarith
  have hk₁0 : 0 ≤ k₁ := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log K₂ := Real.log_nonneg hK₂
    have : 0 ≤ Real.log (Cγ + 1) := Real.log_nonneg (by linarith)
    rw [hk₁]
    linarith
  have hQR : 1 / 2 ≤ Q * R := by
    have : (1 : ℝ) * (1 / 2) ≤ Q * R := mul_le_mul hQ hR (by norm_num) (by linarith)
    linarith
  have hRQ : R ≤ Q * R := le_mul_of_one_le_left (by linarith) hQ
  have hQ2 : Q ≤ 2 * (Q * R) := by
    have : Q * 1 ≤ Q * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hk1QR : k₁ ≤ 2 * k₁ * (Q * R) := by
    have : k₁ * 1 ≤ k₁ * (2 * (Q * R)) := mul_le_mul_of_nonneg_left (by linarith) hk₁0
    linarith
  have hlogBH : Real.log ((Bn : ℝ) * Hn) ≤ (2 * (k₁ + 2) + 1) * (Q * R) := by
    rw [Real.log_mul hBnpos.ne' hHnpos.ne']
    have : Real.log Bn + Real.log Hn ≤ k₁ + 2 * Q + R := by rw [hk₁]; linarith
    linarith
  have hlogBH0 : 0 ≤ Real.log ((Bn : ℝ) * Hn) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hBn1 hHn1)
  have hlogHn0 : 0 ≤ Real.log Hn := Real.log_nonneg hHn1
  have n1 : 0 ≤ CT * (K₃ * P) := mul_nonneg hCT.le (mul_nonneg (by linarith) (by linarith))
  have n2 : 0 ≤ CT * (K₃ * P) * ((Real.log K₃ + 1) * Q) :=
    mul_nonneg n1 (mul_nonneg (by linarith) (by linarith))
  calc CT * Hn * Real.log Hn * Real.log ((Bn : ℝ) * Hn)
      ≤ CT * (K₃ * P) * ((Real.log K₃ + 1) * Q) * ((2 * (k₁ + 2) + 1) * (Q * R)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hHnK hCT.le) hlogHn hlogHn0 n1)
          hlogBH hlogBH0 n2
    _ = CT * K₃ * (Real.log K₃ + 1) * (2 * (k₁ + 2) + 1) * (P * Q ^ 2 * R) := by ring

/-! ## The two cases in the saturated basis -/

/-- Dependent case of the assembly: `c log γ = a₁ log u + a₂ log v`. -/
theorem assembly_dependent {bp : BakerPair} {A D c : ℕ} {E h j a₁ a₂ : ℤ}
    {CR Cγ CP cP K₁ Z G P S R Λ Lγ : ℝ}
    (hcP : 0 < cP) (hCP : 0 < CP) (hCR : 0 < CR) (hCγ : 0 < Cγ)
    (hP2 : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      cP * (max (max |(m : ℝ)| |(n : ℝ)|) 2) ^ (-CP) ≤
        |(m : ℝ) * Real.log (bp.u : ℝ) + (n : ℝ) * Real.log (bp.v : ℝ)|)
    (hZ : Z = |(A : ℝ)| + |(D : ℝ)| + |(E : ℝ)| + 1) (hZ1 : 1 ≤ Z)
    (hK₁ : K₁ = (CR + 1) * Z + 2) (hK₁2 : 2 ≤ K₁)
    (hG0 : 0 ≤ G) (hP1 : 1 ≤ P) (hS2 : 2 ≤ S) (hhS : |(h : ℝ)| ≤ S) (hjS : |(j : ℝ)| ≤ S)
    (hRdef : R = Real.log S) (hR2 : 1 / 2 ≤ R) (hGle : G ≤ Cγ * P) (hΛ : Λ ≠ 0)
    (hΛdef : Λ = (h : ℝ) * ((D : ℝ) * Real.log (bp.v : ℝ)) +
      (j : ℝ) * ((A : ℝ) * Real.log (bp.u : ℝ) + (E : ℝ) * Real.log (bp.v : ℝ)) + Lγ)
    (hc1 : 1 ≤ c) (hcle : (c : ℝ) ≤ CR * (G + 1) ^ 2)
    (ha₁ : |(a₁ : ℝ)| ≤ CR * (G + 1) ^ 2) (ha₂ : |(a₂ : ℝ)| ≤ CR * (G + 1) ^ 2)
    (hrel : (c : ℝ) * Lγ = (a₁ : ℝ) * Real.log (bp.u : ℝ) + (a₂ : ℝ) * Real.log (bp.v : ℝ)) :
    Real.exp (-(depConst cP CP K₁ CR Cγ * (P * Real.log (P + 2) ^ 2 * R))) ≤ |Λ| := by
  have hG1 : 1 ≤ G + 1 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (c : ℤ) * j * (A : ℤ) + a₁ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (c : ℤ) * h * (D : ℤ) + (c : ℤ) * j * E + a₂ := ⟨_, rfl⟩
  have hm' : (m : ℝ) = (c : ℝ) * j * (A : ℝ) + a₁ := by rw [hm]; push_cast; ring
  have hn' : (n : ℝ) = (c : ℝ) * h * (D : ℝ) + (c : ℝ) * j * (E : ℝ) + a₂ := by
    rw [hn]; push_cast; ring
  have hcΛ : (c : ℝ) * Λ = (m : ℝ) * Real.log (bp.u : ℝ) + (n : ℝ) * Real.log (bp.v : ℝ) := by
    rw [hΛdef, hm', hn']
    linear_combination hrel
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hmn : (m, n) ≠ (0, 0) := by
    intro h0
    simp only [Prod.mk.injEq] at h0
    obtain ⟨hm0, hn0⟩ := h0
    apply hΛ
    have : (c : ℝ) * Λ = 0 := by rw [hcΛ, hm0, hn0]; simp
    exact (mul_eq_zero.mp this).resolve_left hcpos.ne'
  have hpair := hP2 m n hmn
  rw [← hcΛ, abs_mul, abs_of_pos hcpos] at hpair
  have hc0 : (0 : ℝ) ≤ c := hcpos.le
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨hmb, hnb⟩ := coeff_bounds hc0 hcle ha₁ ha₂ hjS hhS hS1 hZ
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = K₁ * (G + 1) ^ 2 * S := ⟨_, rfl⟩
  have hYX : CR * (G + 1) ^ 2 * S * Z ≤ X := by
    have e : X = CR * (G + 1) ^ 2 * S * Z + (Z + 2) * (G + 1) ^ 2 * S := by
      rw [hX, hK₁]; ring
    have : 0 ≤ (Z + 2) * (G + 1) ^ 2 * S :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    linarith
  have h2X : 2 ≤ X := by
    have h1 : 1 ≤ (G + 1) ^ 2 := one_le_pow₀ hG1
    have h2 : 1 ≤ (G + 1) ^ 2 * S := one_le_mul_of_one_le_of_one_le h1 hS1
    have h3 : K₁ * 1 ≤ K₁ * ((G + 1) ^ 2 * S) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : X = K₁ * ((G + 1) ^ 2 * S) := by rw [hX]; ring
    linarith
  have hmX : |(m : ℝ)| ≤ X := by rw [hm']; linarith
  have hnX : |(n : ℝ)| ≤ X := by rw [hn']; linarith
  have hmax : max (max |(m : ℝ)| |(n : ℝ)|) 2 ≤ X := max_le (max_le hmX hnX) h2X
  have hmaxpos : 0 < max (max |(m : ℝ)| |(n : ℝ)|) 2 :=
    lt_of_lt_of_le two_pos (le_max_right _ _)
  have hmono : X ^ (-CP) ≤ (max (max |(m : ℝ)| |(n : ℝ)|) 2) ^ (-CP) :=
    Real.rpow_le_rpow_of_nonpos hmaxpos hmax (by linarith)
  have hmain : cP * X ^ (-CP) ≤ (c : ℝ) * |Λ| :=
    (mul_le_mul_of_nonneg_left hmono hcP.le).trans hpair
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  exact dependent_case_bound hcP hCP hCR (by linarith) hCγ.le hG0 hP1 (by linarith) hRdef hR2
    hGle hc1' hcle hX hmain

/-- Independent case of the assembly: `log γ = a₁ log u + a₂ log v + N log w`. -/
theorem assembly_independent {bp : BakerPair} {A D N : ℕ} {E h j a₁ a₂ : ℤ} {w : bp.K}
    {CR Cγ CT K₁ Z G P S R Λ Lγ : ℝ}
    (hCT : 0 < CT) (hCR : 0 < CR) (hCγ : 0 < Cγ)
    (hTri : ∀ (w : bp.K) (H B : ℕ), 0 < (w : ℝ) → 2 ≤ H → 2 ≤ B → logHeight₁ w ≤ H →
      KummerTriple bp w →
      ∀ (b₁ b₂ : ℤ) (N : ℕ), 1 ≤ N → |b₁| ≤ B → |b₂| ≤ B → N ≤ B →
        Real.exp (-(CT * H * Real.log H * Real.log ((B : ℝ) * H))) ≤
          |tripleLinearForm bp w b₁ b₂ N|)
    (hZ : Z = |(A : ℝ)| + |(D : ℝ)| + |(E : ℝ)| + 1) (hZ1 : 1 ≤ Z)
    (hK₁ : K₁ = (CR + 1) * Z + 2) (hK₁2 : 2 ≤ K₁)
    (hG0 : 0 ≤ G) (hP1 : 1 ≤ P) (hS2 : 2 ≤ S) (hhS : |(h : ℝ)| ≤ S) (hjS : |(j : ℝ)| ≤ S)
    (hRdef : R = Real.log S) (hR2 : 1 / 2 ≤ R) (hGle : G ≤ Cγ * P)
    (hΛdef : Λ = (h : ℝ) * ((D : ℝ) * Real.log (bp.v : ℝ)) +
      (j : ℝ) * ((A : ℝ) * Real.log (bp.u : ℝ) + (E : ℝ) * Real.log (bp.v : ℝ)) + Lγ)
    (hw : 0 < (w : ℝ)) (hN1 : 1 ≤ N) (hNle : (N : ℝ) ≤ CR * (G + 1))
    (ha₁ : |(a₁ : ℝ)| ≤ CR * (G + 1)) (ha₂ : |(a₂ : ℝ)| ≤ CR * (G + 1))
    (hwh : logHeight₁ w ≤ G + CR) (hKum : KummerTriple bp w)
    (hrel : Lγ = (a₁ : ℝ) * Real.log (bp.u : ℝ) + (a₂ : ℝ) * Real.log (bp.v : ℝ) +
      (N : ℝ) * Real.log (w : ℝ)) :
    Real.exp (-(indConst CT Cγ CR K₁ * (P * Real.log (P + 2) ^ 2 * R))) ≤ |Λ| := by
  have hG1 : 1 ≤ G + 1 := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℤ, b = j * (A : ℤ) + a₁ := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℤ, b = h * (D : ℤ) + j * E + a₂ := ⟨_, rfl⟩
  have hb₁' : (b₁ : ℝ) = 1 * (j : ℝ) * (A : ℝ) + a₁ := by rw [hb₁]; push_cast; ring
  have hb₂' : (b₂ : ℝ) = 1 * (h : ℝ) * (D : ℝ) + 1 * (j : ℝ) * (E : ℝ) + a₂ := by
    rw [hb₂]; push_cast; ring
  have hΛeq : Λ = tripleLinearForm bp w b₁ b₂ N := by
    rw [hΛdef, hrel, tripleLinearForm, hb₁', hb₂']
    ring
  have hY'1 : 1 ≤ (CR + 1) * (G + 1) := one_le_mul_of_one_le_of_one_le (by linarith) hG1
  have hCRY : CR * (G + 1) ≤ (CR + 1) * (G + 1) := by
    have : 0 ≤ G + 1 := by linarith
    nlinarith
  have ha₁' : |(a₁ : ℝ)| ≤ (CR + 1) * (G + 1) := le_trans ha₁ hCRY
  have ha₂' : |(a₂ : ℝ)| ≤ (CR + 1) * (G + 1) := le_trans ha₂ hCRY
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨hb₁b, hb₂b⟩ := coeff_bounds h01 hY'1 ha₁' ha₂' hjS hhS hS1 hZ
  obtain ⟨X', hX'⟩ : ∃ X : ℝ, X = K₁ * (G + 1) * S := ⟨_, rfl⟩
  have hYSZ : (CR + 1) * (G + 1) * S * Z ≤ X' := by
    have e : X' = (CR + 1) * (G + 1) * S * Z + 2 * (G + 1) * S := by rw [hX', hK₁]; ring
    have : 0 ≤ 2 * (G + 1) * S := mul_nonneg (by linarith) (by linarith)
    linarith
  have hNX : (N : ℝ) ≤ X' := by
    have hSZ : 1 ≤ S * Z := one_le_mul_of_one_le_of_one_le hS1 hZ1
    have h1 : (CR + 1) * (G + 1) * 1 ≤ (CR + 1) * (G + 1) * (S * Z) :=
      mul_le_mul_of_nonneg_left hSZ (by linarith)
    have e : (CR + 1) * (G + 1) * (S * Z) = (CR + 1) * (G + 1) * S * Z := by ring
    linarith
  have hX'2 : 2 ≤ X' := by
    have h1 : 1 ≤ (G + 1) * S := one_le_mul_of_one_le_of_one_le hG1 hS1
    have h2 : K₁ * 1 ≤ K₁ * ((G + 1) * S) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have e : X' = K₁ * ((G + 1) * S) := by rw [hX']; ring
    linarith
  obtain ⟨Bn, hBn⟩ : ∃ B : ℕ, B = ⌈X'⌉₊ := ⟨_, rfl⟩
  have hBnge : X' ≤ Bn := by rw [hBn]; exact Nat.le_ceil _
  have hBnle : (Bn : ℝ) ≤ 2 * X' := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X' by linarith)
    rw [hBn]; linarith
  have hBn2 : 2 ≤ Bn := by exact_mod_cast hX'2.trans hBnge
  obtain ⟨Hn, hHn⟩ : ∃ H : ℕ, H = ⌈G + CR⌉₊ + 2 := ⟨_, rfl⟩
  have hHn2 : 2 ≤ Hn := by omega
  have hHnle : (Hn : ℝ) ≤ G + CR + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ G + CR by linarith)
    rw [hHn]; push_cast; linarith
  have hwH : logHeight₁ w ≤ (Hn : ℝ) := by
    have := Nat.le_ceil (G + CR)
    rw [hHn]; push_cast; linarith
  have hb₁B : |b₁| ≤ (Bn : ℤ) := by
    have : |(b₁ : ℝ)| ≤ (Bn : ℝ) := by rw [hb₁']; linarith
    exact_mod_cast this
  have hb₂B : |b₂| ≤ (Bn : ℤ) := by
    have : |(b₂ : ℝ)| ≤ (Bn : ℝ) := by rw [hb₂']; linarith
    exact_mod_cast this
  have hNB : N ≤ Bn := by exact_mod_cast hNX.trans hBnge
  have hmain := hTri w Hn Bn hw hHn2 hBn2 hwH hKum b₁ b₂ N hN1 hb₁B hb₂B hNB
  rw [← hΛeq] at hmain
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) hmain
  have hBn' : (Bn : ℝ) ≤ 2 * (K₁ * (G + 1) * S) := by rw [← hX']; exact hBnle
  exact independent_case_bound hCT hCγ.le hCR.le (by linarith) hG0 hP1 (by linarith) hRdef hR2
    hGle hHn2 hHnle hBn2 hBn'

/-! ## Assembly -/

/-- **Final assembly** of the Baker-type bound for the paper, Lemma `cllt:sparse`. -/
theorem bakerGoldenAssembly : BakerGoldenAssemblyStatement := by
  intro hT hRed hPair hGold hHt q hq
  obtain ⟨bp, A, D, E, hφK, hlogq, hlogφ⟩ := hGold q hq
  obtain ⟨Cγ, hCγ, hγH⟩ := hHt bp.K hφK
  obtain ⟨CR, hCR, hKR⟩ := hRed bp
  obtain ⟨CT, hCT, hTri⟩ := hT bp
  obtain ⟨CP, cP, hCP, hcP, hP2⟩ := hPair bp
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = |(A : ℝ)| + |(D : ℝ)| + |(E : ℝ)| + 1 := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by
    rw [hZ]; linarith [abs_nonneg (A : ℝ), abs_nonneg (D : ℝ), abs_nonneg (E : ℝ)]
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = (CR + 1) * Z + 2 := ⟨_, rfl⟩
  have hK₁2 : 2 ≤ K₁ := by
    have : 0 ≤ (CR + 1) * Z := mul_nonneg (by linarith) (by linarith)
    rw [hK₁]; linarith
  have hdep0 : 0 ≤ depConst cP CP K₁ CR Cγ := depConst_nonneg hCP.le
  refine ⟨max (depConst cP CP K₁ CR Cγ) (indConst CT Cγ CR K₁) + 1, 2, 1,
    by linarith [le_max_left (depConst cP CP K₁ CR Cγ) (indConst CT Cγ CR K₁)], ?_⟩
  intro h j x y z M hz hγpos hx hy hzM hΛ
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (h : ℝ) * Real.log LocalLaws.mixedPhi +
      (j : ℝ) * Real.log (q : ℝ) +
      Real.log (((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ)) := ⟨_, rfl⟩
  rw [← hΛdef] at hΛ ⊢
  have hmem : ((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ) ∈ bp.K :=
    bp.K.div_mem (bp.K.add_mem (bp.K.intCast_mem x) (bp.K.mul_mem (bp.K.intCast_mem y) hφK))
      (bp.K.intCast_mem z)
  obtain ⟨γ, hγdef⟩ : ∃ γ : bp.K,
      (γ : ℝ) = ((x : ℝ) + (y : ℝ) * LocalLaws.mixedPhi) / (z : ℝ) := ⟨⟨_, hmem⟩, rfl⟩
  have hγpos' : 0 < (γ : ℝ) := by rw [hγdef]; exact hγpos
  rw [← hγdef, hlogφ, hlogq] at hΛdef
  have hGle : logHeight₁ γ ≤ Cγ * Real.log (M + 2) := hγH x y z M γ hz hγdef hx hy hzM
  have hG0 : 0 ≤ logHeight₁ γ := zero_le_logHeight₁ γ
  have hRγ := hKR γ hγpos'
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = logHeight₁ γ := ⟨_, rfl⟩
  rw [← hGdef] at hGle hG0 hRγ
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    linarith
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = Real.log (M + 2) := ⟨_, rfl⟩
  rw [← hPdef] at hGle ⊢
  have hP1 : 1 ≤ P := by
    rw [hPdef]; exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = |(h : ℝ)| + |(j : ℝ)| + 2 := ⟨_, rfl⟩
  have hS2 : 2 ≤ S := by rw [hSdef]; linarith [abs_nonneg (h : ℝ), abs_nonneg (j : ℝ)]
  have hhS : |(h : ℝ)| ≤ S := by rw [hSdef]; linarith [abs_nonneg (j : ℝ)]
  have hjS : |(j : ℝ)| ≤ S := by rw [hSdef]; linarith [abs_nonneg (h : ℝ)]
  rw [← hSdef]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.log S := ⟨_, rfl⟩
  rw [← hRdef]
  have hR2 : 1 / 2 ≤ R := by
    rw [hRdef]; exact half_le_log_two.trans (Real.log_le_log (by norm_num) hS2)
  have hPQR : 0 ≤ P * Real.log (P + 2) ^ 2 * R :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have hfinal : ∀ E₀ : ℝ, E₀ ≤ max (depConst cP CP K₁ CR Cγ) (indConst CT Cγ CR K₁) + 1 →
      Real.exp (-(E₀ * (P * Real.log (P + 2) ^ 2 * R))) ≤ |Λ| →
      Real.exp (-((max (depConst cP CP K₁ CR Cγ) (indConst CT Cγ CR K₁) + 1) * P *
        Real.log (P + 2) ^ 2 * R ^ 1)) ≤ |Λ| := by
    intro E₀ hE₀ hb
    refine le_trans (Real.exp_le_exp.mpr ?_) hb
    have := mul_le_mul_of_nonneg_right hE₀ hPQR
    rw [pow_one]
    linarith
  rcases hRγ with ⟨c, a₁, a₂, hc1, hcle, ha₁, ha₂, hrel⟩ |
      ⟨w, N, a₁, a₂, hw, hN1, hNle, ha₁, ha₂, hwh, hKum, hrel⟩
  · exact hfinal (depConst cP CP K₁ CR Cγ)
      (by linarith [le_max_left (depConst cP CP K₁ CR Cγ) (indConst CT Cγ CR K₁)])
      (assembly_dependent hcP hCP hCR hCγ hP2 hZ hZ1 hK₁ hK₁2 hG0 hP1 hS2 hhS hjS hRdef hR2
        hGle hΛ hΛdef hc1 hcle ha₁ ha₂ hrel)
  · exact hfinal (indConst CT Cγ CR K₁)
      (by linarith [le_max_right (depConst cP CP K₁ CR Cγ) (indConst CT Cγ CR K₁)])
      (assembly_independent hCT hCR hCγ hTri hZ hZ1 hK₁ hK₁2 hG0 hP1 hS2 hhS hjS hRdef hR2
        hGle hΛdef hw hN1 hNle ha₁ ha₂ hwh hKum hrel)

end GelfondSarnak.Baker
