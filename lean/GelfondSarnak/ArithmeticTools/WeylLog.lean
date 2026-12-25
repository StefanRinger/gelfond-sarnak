import GelfondSarnak.ArithmeticTools.WeylDiff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `a:classical-weyl-log`

Paper: Lemma `a:classical-weyl-log` (`appendices/tools.tex`), "Weyl's inequality with a
logarithmic loss".

The proof follows the paper. "The assertion is trivial if `r = 1` or `r > X^g`"; it is also
trivial for intervals of length at most one. Otherwise the differencing inequality
(`weyl_differencing_divisor_bound`, `WeylDiff.lean`) and the divisor-weighted rational product
grid (`GRH.polynomial_product_grid_normalized`: "Since `V_X² ≤ X V_X`, Cauchy--Schwarz, the
divisor moment bound, and Lemma `a:classical-rational-sum`") give, with `λ = log(2X)`,
`|S|^{2^g} ≤ B_g λ^{(g-1)²} L^{2^g} (1/r + 1/L + r/L^g)` on an interval of length `L`. The right
side increases with `L ≤ X`; "taking the `p`th root proves the assertion".

The constants: `C_g = (g-1)²` and `K = weylLogConstant (g-1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators
open GelfondSarnak.GRH Polynomial

/-- The constant `B_g`, `g = k + 1`, of `a:classical-weyl-log` before the root is taken. -/
def weylLogConstant (k : ℕ) : ℝ :=
  max 1 (2 * signedIterationConstant k ^ 2 *
    (((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 +
      48 * (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) * ((k : ℝ) + 1) ^ (k ^ 2 - 1) * ((k : ℝ) + 2)))

theorem one_le_weylLogConstant (k : ℕ) : 1 ≤ weylLogConstant k := le_max_left _ _

/-- `log(2X) ≥ 1` for `X ≥ 2`. -/
theorem one_le_log_two_mul {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.log (2 * X) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  norm_num at h
  linarith

/-- Paper: `a:classical-weyl-log`. The bound `L^{2^g}(1/r + 1/L + r/L^g)` increases with the
length `L`. -/
theorem weyl_scale_mono (g : ℕ) {L X r : ℝ} (hL : 0 < L) (hLX : L ≤ X) (hr : 0 ≤ r) :
    L ^ (2 ^ g) * (1 / r + 1 / L + r / L ^ g) ≤ X ^ (2 ^ g) * (1 / r + 1 / X + r / X ^ g) := by
  have hX : 0 < X := lt_of_lt_of_le hL hLX
  have hg : g ≤ 2 ^ g := (Nat.lt_two_pow_self (n := g)).le
  have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have hexpand (Y : ℝ) (hY : 0 < Y) :
      Y ^ (2 ^ g) * (1 / r + 1 / Y + r / Y ^ g) =
        Y ^ (2 ^ g) * (1 / r) + Y ^ (2 ^ g - 1) + r * Y ^ (2 ^ g - g) := by
    rw [pow_sub₀ Y hY.ne' h1, pow_sub₀ Y hY.ne' hg, pow_one]
    ring
  rw [hexpand L hL, hexpand X hX]
  have hr' : 0 ≤ 1 / r := by positivity
  have hA := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hLX (2 ^ g)) hr'
  have hB := pow_le_pow_left₀ hL.le hLX (2 ^ g - 1)
  have hC := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLX (2 ^ g - g)) hr
  linarith

/-- The reduced fraction `a/r` as a rational number with denominator `r`. -/
theorem weyl_reduced_fraction (a : ℤ) (r : ℕ) (hr : 1 ≤ r) (hgcd : Int.gcd a (r : ℤ) = 1) :
    ((a : ℚ) / (r : ℚ)).den = r ∧
      ((((a : ℚ) / (r : ℚ) : ℚ)) : ℝ) = (a : ℝ) / (r : ℝ) := by
  refine ⟨?_, by push_cast; rfl⟩
  have h := Rat.den_div_eq_of_coprime (a := a) (b := (r : ℤ)) (by omega) hgcd
  rw [Int.cast_natCast] at h
  exact_mod_cast h

/-- Paper: `a:classical-weyl-log`, the main case `r ≥ 2`, `r ≤ X^g`, length `L ≥ 2`
(`g = k + 1`): `|S|^{2^g} ≤ B_g λ^{k²} X^{2^g} (1/r + 1/X + r/X^g)`, `λ = log(2X)`. -/
theorem weyl_log_main (k : ℕ) (hk : 1 ≤ k) {X : ℝ} (hX : 2 ≤ X) (f : Polynomial ℝ)
    (hf : f.natDegree ≤ k + 1) (a : ℤ) (r : ℕ) (hr : 2 ≤ r) (hgcd : Int.gcd a (r : ℤ) = 1)
    (happ : |f.coeff (k + 1) - (a : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2)
    (hrX : (r : ℝ) ≤ X ^ (k + 1)) (start : ℤ) (length : ℕ) (hlength : 2 ≤ length)
    (hlengthX : (length : ℝ) ≤ X) :
    ‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ ^ (2 ^ (k + 1)) ≤
      weylLogConstant k * Real.log (2 * X) ^ (k ^ 2) * X ^ (2 ^ (k + 1)) *
        (1 / (r : ℝ) + 1 / X + (r : ℝ) / X ^ (k + 1)) := by
  set S := ‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ with hS
  set L : ℝ := (length : ℝ) with hLdef
  set lam := Real.log (2 * X) with hlam
  set C := signedIterationConstant k with hCdef
  have hL2 : (2 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hlength
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hXpos : 0 < X := by linarith
  have hlam1 : 1 ≤ lam := one_le_log_two_mul hX
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hC : 0 < C := signedIterationConstant_pos k
  have hfact1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the differencing inequality
  have hdiff := weyl_differencing_divisor_bound start length (by omega) k f hf
  -- the rational approximation
  obtain ⟨hden, hcast⟩ := weyl_reduced_fraction a r (by omega) hgcd
  set q : ℚ := (a : ℚ) / (r : ℚ) with hq
  have hqden : 2 ≤ q.den := by rw [hden]; exact hr
  have happ' : |f.coeff (k + 1) - (q : ℝ)| ≤ 1 / (q.den : ℝ) ^ 2 := by
    rw [hcast, hden]; exact happ
  have hrange : 2 ≤ length ^ k := by
    calc 2 ≤ length := hlength
      _ = length ^ 1 := (pow_one _).symm
      _ ≤ length ^ k := Nat.pow_le_pow_right (by omega) hk
  have hgrid := polynomial_product_grid_normalized q hqden (f.coeff (k + 1)) happ'
    ((k + 1).factorial) (length ^ k) k (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    hrange hk L hL
  rw [hden] at hgrid
  -- identify the two forms of the grid sum
  set G : ℝ := (∑ product ∈ Finset.Icc 1 (length ^ k),
      (Arithmetic.divisorCount k product : ℝ) *
        linearMinorKernel L ((((k + 1).factorial : ℝ) * f.coeff (k + 1)) * (product : ℝ))) /
      (((length ^ k : ℕ) : ℝ) * L) with hG
  have hGeq : G = (∑ index ∈ Finset.Icc 1 (length ^ k),
      (Arithmetic.divisorCount k index : ℝ) *
        linearMinorKernel L (f.coeff (k + 1) * (((k + 1).factorial * index : ℕ) : ℝ))) /
      (((length ^ k : ℕ) : ℝ) * L) := by
    rw [hG]
    congr 1
    apply Finset.sum_congr rfl
    intro index _
    congr 2
    push_cast
    ring
  rw [← hGeq] at hgrid
  have hG0 : 0 ≤ G := by
    rw [hG]
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg _)
      (linearMinorKernel_nonneg hL.le _))
  -- the logarithmic factors
  set T : ℝ := 1 / (r : ℝ) + 1 / L + (r : ℝ) / L ^ (k + 1) with hT
  have hT0 : 0 ≤ T := by positivity
  have hLlog : Real.log L ≤ lam := Real.log_le_log hL (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogRange : Real.log (((length ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log L := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlogr : Real.log (r : ℝ) ≤ ((k : ℝ) + 1) * lam := by
    have h1 : Real.log (r : ℝ) ≤ Real.log (X ^ (k + 1)) := Real.log_le_log hrpos hrX
    rw [Real.log_pow] at h1
    have h2 : Real.log X ≤ lam := Real.log_le_log hXpos (by linarith)
    have h3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    linarith
  have hlog0 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by linarith)
  have hfirst : 1 + Real.log (((length ^ k : ℕ) : ℝ)) ≤ ((k : ℝ) + 1) * lam := by
    rw [hlogRange]
    have h4 := mul_le_mul_of_nonneg_left hLlog (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
    linarith
  have hsecond : 1 + Real.log (r : ℝ) ≤ ((k : ℝ) + 2) * lam := by linarith
  have hLambda : (1 + Real.log (((length ^ k : ℕ) : ℝ))) ^ (k ^ 2 - 1) * (1 + Real.log (r : ℝ)) ≤
      ((k : ℝ) + 1) ^ (k ^ 2 - 1) * ((k : ℝ) + 2) * lam ^ (k ^ 2) := by
    have hp := pow_le_pow_left₀ (by rw [hlogRange]; positivity) hfirst (k ^ 2 - 1)
    have hk2 : k ^ 2 = (k ^ 2 - 1) + 1 := by
      have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    calc (1 + Real.log (((length ^ k : ℕ) : ℝ))) ^ (k ^ 2 - 1) * (1 + Real.log (r : ℝ))
        ≤ (((k : ℝ) + 1) * lam) ^ (k ^ 2 - 1) * (((k : ℝ) + 2) * lam) :=
          mul_le_mul hp hsecond (by positivity) (by positivity)
      _ = ((k : ℝ) + 1) ^ (k ^ 2 - 1) * ((k : ℝ) + 2) * lam ^ ((k ^ 2 - 1) + 1) := by
          rw [mul_pow, pow_succ]; ring
      _ = _ := by rw [← hk2]
  -- the bracket of the product grid
  have hbracket : ((k + 1).factorial : ℝ) / (r : ℝ) + ((k + 1).factorial : ℝ) / L +
      (((length ^ k : ℕ) : ℝ))⁻¹ + (r : ℝ) / (((length ^ k : ℕ) : ℝ) * L) ≤
      2 * ((k + 1).factorial : ℝ) * T := by
    have hLk : ((length ^ k : ℕ) : ℝ) = L ^ k := by rw [Nat.cast_pow]
    rw [hLk]
    have hLkL : L ^ k * L = L ^ (k + 1) := (pow_succ L k).symm
    rw [hLkL]
    have hinv : (L ^ k)⁻¹ ≤ 1 / L := by
      rw [one_div]
      apply inv_anti₀ hL
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ k := pow_le_pow_right₀ hL1 hk
    have hinvL : 0 ≤ 1 / L := by positivity
    have hrL : 0 ≤ (r : ℝ) / L ^ (k + 1) := by positivity
    have hrr : 0 ≤ 1 / (r : ℝ) := by positivity
    rw [hT]
    have e1 : ((k + 1).factorial : ℝ) / (r : ℝ) = ((k + 1).factorial : ℝ) * (1 / (r : ℝ)) := by
      ring
    have e2 : ((k + 1).factorial : ℝ) / L = ((k + 1).factorial : ℝ) * (1 / L) := by ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_left hinvL (by linarith : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) - 1),
      mul_le_mul_of_nonneg_left hrL (by linarith : (0 : ℝ) ≤ 2 * ((k + 1).factorial : ℝ) - 1),
      mul_le_mul_of_nonneg_left hrr (by linarith : (0 : ℝ) ≤ ((k + 1).factorial : ℝ))]
  have hlogs0 : 0 ≤ (1 + Real.log (((length ^ k : ℕ) : ℝ))) ^ (k ^ 2 - 1) *
      (1 + Real.log (r : ℝ)) := by
    rw [hlogRange]; positivity
  have hbr0 : 0 ≤ ((k + 1).factorial : ℝ) / (r : ℝ) + ((k + 1).factorial : ℝ) / L +
      (((length ^ k : ℕ) : ℝ))⁻¹ + (r : ℝ) / (((length ^ k : ℕ) : ℝ) * L) := by positivity
  have hG2 : G ^ 2 ≤ 48 * ((k + 1).factorial : ℝ) * (((k : ℝ) + 1) ^ (k ^ 2 - 1) *
      ((k : ℝ) + 2) * lam ^ (k ^ 2)) * T := by
    refine hgrid.trans ?_
    have h1 := mul_le_mul hLambda hbracket hbr0 (by positivity)
    calc 24 * (1 + Real.log (((length ^ k : ℕ) : ℝ))) ^ (k ^ 2 - 1) * (1 + Real.log (r : ℝ)) *
          (((k + 1).factorial : ℝ) / (r : ℝ) + ((k + 1).factorial : ℝ) / L +
            (((length ^ k : ℕ) : ℝ))⁻¹ + (r : ℝ) / (((length ^ k : ℕ) : ℝ) * L))
        = 24 * ((1 + Real.log (((length ^ k : ℕ) : ℝ))) ^ (k ^ 2 - 1) * (1 + Real.log (r : ℝ)) *
          (((k + 1).factorial : ℝ) / (r : ℝ) + ((k + 1).factorial : ℝ) / L +
            (((length ^ k : ℕ) : ℝ))⁻¹ + (r : ℝ) / (((length ^ k : ℕ) : ℝ) * L))) := by ring
      _ ≤ 24 * ((((k : ℝ) + 1) ^ (k ^ 2 - 1) * ((k : ℝ) + 2) * lam ^ (k ^ 2)) *
          (2 * ((k + 1).factorial : ℝ) * T)) := by linarith
      _ = _ := by ring
  -- the zero-difference term
  set a1 : ℝ := (2 : ℝ) ^ (k - 1) * (k : ℝ) / L with ha1
  have ha10 : 0 ≤ a1 := by positivity
  have hTL : 1 / L ≤ T := by
    rw [hT]
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    have : 0 ≤ (r : ℝ) / L ^ (k + 1) := by positivity
    linarith
  have ha1sq : a1 ^ 2 ≤ ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * T := by
    rw [ha1, div_pow]
    have hL2' : 1 / L ^ 2 ≤ 1 / L := by
      apply one_div_le_one_div_of_le hL
      rw [sq]
      exact le_mul_of_one_le_left hL.le hL1
    calc ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 / L ^ 2
        = ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * (1 / L ^ 2) := by ring
      _ ≤ ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * T :=
          mul_le_mul_of_nonneg_left (hL2'.trans hTL) (sq_nonneg _)
  -- combine
  set A : ℝ := (S / L) ^ (2 ^ k) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAle : A ≤ C * (a1 + (2 : ℝ) ^ k * G) := by
    simpa only [hA, hS, hLdef, ha1, hG, hCdef] using hdiff
  have hAsq : A ^ 2 ≤ 2 * C ^ 2 * (a1 ^ 2 + (4 : ℝ) ^ k * G ^ 2) := by
    have h1 := pow_le_pow_left₀ hA0 hAle 2
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [h4]
    refine h1.trans ?_
    rw [mul_pow]
    have hsq : (a1 + (2 : ℝ) ^ k * G) ^ 2 ≤ 2 * (a1 ^ 2 + ((2 : ℝ) ^ k) ^ 2 * G ^ 2) := by
      have h0 := sq_nonneg (a1 - (2 : ℝ) ^ k * G)
      have he : 2 * (a1 ^ 2 + ((2 : ℝ) ^ k) ^ 2 * G ^ 2) - (a1 + (2 : ℝ) ^ k * G) ^ 2 =
          (a1 - (2 : ℝ) ^ k * G) ^ 2 := by ring
      linarith
    calc C ^ 2 * (a1 + (2 : ℝ) ^ k * G) ^ 2
        ≤ C ^ 2 * (2 * (a1 ^ 2 + ((2 : ℝ) ^ k) ^ 2 * G ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
      _ = _ := by ring
  set P : ℝ := ((k : ℝ) + 1) ^ (k ^ 2 - 1) * ((k : ℝ) + 2) with hP
  have hP0 : 0 ≤ P := by positivity
  have hlamk : 1 ≤ lam ^ (k ^ 2) := one_le_pow₀ hlam1
  have hAsq' : A ^ 2 ≤ weylLogConstant k * lam ^ (k ^ 2) * T := by
    refine hAsq.trans ?_
    have hfirstT : a1 ^ 2 ≤ ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * lam ^ (k ^ 2) * T := by
      refine ha1sq.trans ?_
      have h0 : 0 ≤ ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * T := by positivity
      calc ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * T
          ≤ lam ^ (k ^ 2) * (((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * T) :=
            le_mul_of_one_le_left h0 hlamk
        _ = _ := by ring
    have hsecondT : (4 : ℝ) ^ k * G ^ 2 ≤
        (4 : ℝ) ^ k * (48 * ((k + 1).factorial : ℝ) * P * lam ^ (k ^ 2) * T) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc G ^ 2 ≤ 48 * ((k + 1).factorial : ℝ) * (P * lam ^ (k ^ 2)) * T := hG2
        _ = _ := by ring
    have hsum : a1 ^ 2 + (4 : ℝ) ^ k * G ^ 2 ≤
        (((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 +
          48 * (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) * P) * (lam ^ (k ^ 2) * T) := by
      calc a1 ^ 2 + (4 : ℝ) ^ k * G ^ 2
          ≤ ((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 * lam ^ (k ^ 2) * T +
            (4 : ℝ) ^ k * (48 * ((k + 1).factorial : ℝ) * P * lam ^ (k ^ 2) * T) :=
            add_le_add hfirstT hsecondT
        _ = _ := by ring
    have hB : 2 * C ^ 2 * (((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 +
        48 * (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) * P) ≤ weylLogConstant k := by
      unfold weylLogConstant
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [hP, hCdef]
      ring
    have hlt : 0 ≤ lam ^ (k ^ 2) * T := by positivity
    calc 2 * C ^ 2 * (a1 ^ 2 + (4 : ℝ) ^ k * G ^ 2)
        ≤ 2 * C ^ 2 * ((((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 +
          48 * (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) * P) * (lam ^ (k ^ 2) * T)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * C ^ 2 * (((2 : ℝ) ^ (k - 1) * (k : ℝ)) ^ 2 +
          48 * (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) * P)) * (lam ^ (k ^ 2) * T) := by ring
      _ ≤ weylLogConstant k * (lam ^ (k ^ 2) * T) := mul_le_mul_of_nonneg_right hB hlt
      _ = _ := by ring
  -- undo the normalization and pass from `L` to `X`
  have hpow : S ^ (2 ^ (k + 1)) = L ^ (2 ^ (k + 1)) * A ^ 2 := by
    rw [hA, ← pow_mul, ← pow_succ, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hmono := weyl_scale_mono (k + 1) hL hlengthX (Nat.cast_nonneg r)
  rw [hpow]
  have hK0 : 0 ≤ weylLogConstant k * lam ^ (k ^ 2) := by
    have := one_le_weylLogConstant k; positivity
  calc L ^ (2 ^ (k + 1)) * A ^ 2 ≤ L ^ (2 ^ (k + 1)) * (weylLogConstant k * lam ^ (k ^ 2) * T) :=
        mul_le_mul_of_nonneg_left hAsq' (by positivity)
    _ = weylLogConstant k * lam ^ (k ^ 2) * (L ^ (2 ^ (k + 1)) * T) := by ring
    _ ≤ weylLogConstant k * lam ^ (k ^ 2) *
        (X ^ (2 ^ (k + 1)) * (1 / (r : ℝ) + 1 / X + (r : ℝ) / X ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left (by rw [hT]; exact hmono) hK0
    _ = _ := by ring

/-- Paper: Lemma `a:classical-weyl-log` (`appendices/tools.tex`), "Weyl's inequality with a
logarithmic loss": for fixed `g ≥ 2`, `X ≥ 2`, a real polynomial `f` of degree `≤ g` and
`(a,r) = 1` with `|α − a/r| ≤ r^{-2}` (`α = coeff g`), on every interval of at most `X`
consecutive integers
`|∑_n e(f(n))| ≤ K X log^{C_g}(2X) (r^{-1} + X^{-1} + r X^{-g})^{2^{-g}}`,
with `C_g = (g-1)²` and `K = weylLogConstant (g-1)` depending only on `g`. -/
theorem classicalWeylLogStatement_holds : ClassicalWeylLogStatement := by
  intro g hg
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  refine ⟨weylLogConstant k, k ^ 2, lt_of_lt_of_le one_pos (one_le_weylLogConstant k), ?_⟩
  intro X hX f hf a r hr hgcd happ start length hlength
  set S := ‖intervalSum start length (fun n => e (f.eval (n : ℝ)))‖ with hS
  set lam := Real.log (2 * X) with hlam
  set T := 1 / (r : ℝ) + 1 / X + (r : ℝ) / X ^ (k + 1) with hT
  set K := weylLogConstant k with hK
  set N := 2 ^ (k + 1) with hNdef
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlam1 : 1 ≤ lam := one_le_log_two_mul hX
  have hK1 : 1 ≤ K := one_le_weylLogConstant k
  have hT0 : 0 ≤ T := by positivity
  have hS0 : 0 ≤ S := norm_nonneg _
  have htriv : S ≤ length := norm_intervalSum_le start length _ (fun n => (norm_e _).le)
  have hlamk : 1 ≤ lam ^ (k ^ 2) := one_le_pow₀ hlam1
  have hN : N ≠ 0 := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hKl : 1 ≤ K * lam ^ (k ^ 2) := one_le_mul_of_one_le_of_one_le hK1 hlamk
  have hXN : 0 ≤ X ^ N := by positivity
  have hpow : S ^ N ≤ K * lam ^ (k ^ 2) * X ^ N * T := by
    have hgen : 1 ≤ T → S ^ N ≤ K * lam ^ (k ^ 2) * X ^ N * T := by
      intro hT1
      have hSX : S ≤ X := htriv.trans hlength
      have h1 : S ^ N ≤ X ^ N := pow_le_pow_left₀ hS0 hSX _
      calc S ^ N ≤ X ^ N := h1
        _ = 1 * X ^ N * 1 := by ring
        _ ≤ (K * lam ^ (k ^ 2)) * X ^ N * T := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hKl hXN) hT1 zero_le_one
          positivity
    have hrr : 0 ≤ 1 / (r : ℝ) := by positivity
    have hrX0 : 0 ≤ (r : ℝ) / X ^ (k + 1) := by positivity
    have hXX0 : 0 ≤ 1 / X := by positivity
    rcases Nat.lt_or_ge length 2 with hlen | hlen
    · have hS1 : S ≤ 1 := htriv.trans (by exact_mod_cast (by omega : length ≤ 1))
      have h1 : S ^ N ≤ 1 := pow_le_one₀ hS0 hS1
      have hT' : 1 / X ≤ T := by rw [hT]; linarith
      have hXN1 : X ^ N * (1 / X) = X ^ (N - 1) := by
        rw [pow_sub₀ X hXpos.ne' hN1, pow_one]
        ring
      have h3 : 1 ≤ X ^ (N - 1) := one_le_pow₀ hX1
      calc S ^ N ≤ 1 := h1
        _ ≤ X ^ (N - 1) := h3
        _ = X ^ N * (1 / X) := hXN1.symm
        _ ≤ X ^ N * T := mul_le_mul_of_nonneg_left hT' hXN
        _ ≤ (K * lam ^ (k ^ 2)) * (X ^ N * T) :=
          le_mul_of_one_le_left (mul_nonneg hXN hT0) hKl
        _ = _ := by ring
    · rcases Nat.lt_or_ge r 2 with hr2 | hr2
      · apply hgen
        have hr1 : (r : ℝ) = 1 := by exact_mod_cast (by omega : r = 1)
        rw [hT, hr1]
        have : 0 ≤ (1 : ℝ) / X ^ (k + 1) := by positivity
        linarith
      · by_cases hrX : (r : ℝ) ≤ X ^ (k + 1)
        · exact weyl_log_main k hk hX f hf a r hr2 hgcd happ hrX start length hlen hlength
        · apply hgen
          have hrX' : X ^ (k + 1) < (r : ℝ) := lt_of_not_ge hrX
          have h1 : 1 ≤ (r : ℝ) / X ^ (k + 1) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          rw [hT]
          linarith
  -- the `2^g`-th root
  have hexp : (1 / (2 : ℝ) ^ (k + 1)) = ((N : ℕ) : ℝ)⁻¹ := by
    rw [hNdef]
    push_cast
    ring
  rw [hexp]
  have hroot : (T ^ ((N : ℝ)⁻¹)) ^ N = T := Real.rpow_inv_natCast_pow hT0 hN
  have hY0 : 0 ≤ K * X * lam ^ (k ^ 2) * T ^ ((N : ℝ)⁻¹) := by
    have : 0 ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_nonneg hT0 _
    positivity
  apply (pow_le_pow_iff_left₀ hS0 hY0 hN).mp
  have hYN : (K * X * lam ^ (k ^ 2) * T ^ ((N : ℝ)⁻¹)) ^ N =
      K ^ N * (lam ^ (k ^ 2)) ^ N * X ^ N * T := by
    rw [mul_pow, mul_pow, mul_pow, hroot]
    ring
  rw [hYN]
  refine hpow.trans ?_
  have hKN : K ≤ K ^ N := le_self_pow₀ hK1 hN
  have hlN : lam ^ (k ^ 2) ≤ (lam ^ (k ^ 2)) ^ N := le_self_pow₀ hlamk hN
  have hXT : 0 ≤ X ^ N * T := mul_nonneg hXN hT0
  calc K * lam ^ (k ^ 2) * X ^ N * T = (K * lam ^ (k ^ 2)) * (X ^ N * T) := by ring
    _ ≤ (K ^ N * (lam ^ (k ^ 2)) ^ N) * (X ^ N * T) := by
      apply mul_le_mul_of_nonneg_right _ hXT
      exact mul_le_mul hKN hlN (by positivity) (by positivity)
    _ = _ := by ring

end GelfondSarnak.ArithmeticTools
