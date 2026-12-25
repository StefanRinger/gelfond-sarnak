import GelfondSarnak.PisotNumeration.CCharBox

/-!
# Numerical comparisons of the scales

Paper, proof of Theorem `c:pisot-character`: `Q = β^W`, `W = ⌊ε log_β N⌋`, `N = Y^{ζ_g}`, so
that a saving `Q^{-c_4 Θ}` is a saving `Y^{-ζ_g ε c_4 Θ}`, and `Y ≥ X^{b/2}` in both box types.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem cchar_Q_ge_one (hβ : 1 < β) (ε N : ℝ) : 1 ≤ csampQ β ε N :=
  one_le_pow₀ hβ.le

omit [Fact (IsIntegral ℤ β)] in
/-- `Q^{-a} ≤ β^a N^{-εa}` for `N ≥ 1`, `a ≥ 0`. -/
theorem cchar_Q_rpow_le (hβ : 1 < β) {ε N a : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ a) :
    csampQ β ε N ^ (-a) ≤ β ^ a * N ^ (-(ε * a)) := by
  have hβ0 : 0 < β := by linarith
  have hN0 : 0 < N := by linarith
  set L := Real.logb β N with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg hβ hN
  set W := csampW β ε N with hW
  have hWge : ε * L - 1 ≤ (W : ℝ) := by
    have := Nat.lt_floor_add_one (ε * L)
    rw [hW, csampW]; linarith
  have hQ : csampQ β ε N = β ^ (W : ℝ) := by rw [csampQ, Real.rpow_natCast]
  rw [hQ, ← Real.rpow_mul hβ0.le]
  have hNL : N = β ^ L := (Real.rpow_logb hβ0 hβ.ne' hN0).symm
  have h1 : β ^ ((W : ℝ) * -a) ≤ β ^ ((ε * L - 1) * -a) :=
    Real.rpow_le_rpow_of_exponent_le hβ.le (by nlinarith)
  refine h1.trans (le_of_eq ?_)
  rw [hNL, ← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]
  congr 1; ring

/-- Monotonicity in the exponent for a base `≥ 1`. -/
theorem cchar_rpow_neg_mono {Q a a' : ℝ} (hQ : 1 ≤ Q) (h : a ≤ a') : Q ^ (-a') ≤ Q ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- `Y ≥ Z^r`, `s ≥ 0` give `Y^{-s} ≤ Z^{-rs}`. -/
theorem cchar_rpow_scale {Y Z r s : ℝ} (hZ : 0 < Z) (hY : Z ^ r ≤ Y) (hs : 0 ≤ s) :
    Y ^ (-s) ≤ Z ^ (-(r * s)) := by
  have h1 : Y ^ (-s) ≤ (Z ^ r) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hZ r) hY (by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [← Real.rpow_mul hZ.le]; congr 1; ring

/-- `(Y^ζ)^{-a} = Y^{-ζ a}`. -/
theorem cchar_rpow_rpow {Y ζ a : ℝ} (hY : 0 ≤ Y) : (Y ^ ζ) ^ (-a) = Y ^ (-(ζ * a)) := by
  rw [← Real.rpow_mul hY]; congr 1; ring

theorem cchar_distZ_sq_le (x : ℝ) : distZ x ^ 2 ≤ 1 / 4 := by
  have h0 : 0 ≤ distZ x := abs_nonneg _
  have h1 : distZ x ≤ 1 / 2 := abs_sub_round x
  nlinarith

theorem cchar_distZ_sq_nonneg (x : ℝ) : 0 ≤ distZ x ^ 2 := sq_nonneg _

/-- A positive lower bound for finitely many positive numbers: `1/(x + ∑ 1/a_j) ≤ a_j`. -/
theorem cchar_inv_sum_le {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (j : Fin n) : 1 / (x + ∑ i, 1 / a i) ≤ a j := by
  have hs : 1 / a j ≤ ∑ i, 1 / a i :=
    Finset.single_le_sum (f := fun i => 1 / a i) (fun i _ => (one_div_pos.mpr (ha i)).le)
      (Finset.mem_univ j)
  have hpos : 0 < x + ∑ i, 1 / a i := by
    have : 0 ≤ ∑ i, 1 / a i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (ha i)).le
    linarith
  rw [div_le_iff₀ hpos]
  calc (1 : ℝ) = a j * (1 / a j) := by field_simp [(ha j).ne']
    _ ≤ a j * (x + ∑ i, 1 / a i) := mul_le_mul_of_nonneg_left (by linarith) (ha j).le

theorem cchar_inv_sum_pos {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x) :
    0 < 1 / (x + ∑ i, 1 / a i) := by
  have : 0 ≤ ∑ i, 1 / a i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (ha i)).le
  positivity

theorem cchar_inv_sum_le_inv {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x) :
    1 / (x + ∑ i, 1 / a i) ≤ 1 / x := by
  have : 0 ≤ ∑ i, 1 / a i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (ha i)).le
  exact one_div_le_one_div_of_le hx (by linarith)

/-- An upper bound for finitely many reals. -/
theorem cchar_le_abs_sum {n : ℕ} (a : Fin n → ℝ) (j : Fin n) : a j ≤ ∑ i, |a i| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ j))

theorem cchar_abs_sum_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ ∑ i, |a i| :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

omit [Fact (IsIntegral ℤ β)] in
/-- One box: the local saving `C_j Q^{-c_4 Θ}` at `N = Y^ζ` is at most `C β^{c} Y^{-sΘ}`. -/
theorem cchar_box_convert (hβ : 1 < β) {ε Y ζ Cj c₄ cl Θ s Cl : ℝ} (hY : 1 ≤ Y)
    (hN : 1 ≤ Y ^ ζ) (hcl : 0 < cl) (hclc : cl ≤ c₄) (hCj : Cj ≤ Cl) (hCl : 0 ≤ Cl)
    (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ 1 / 4) (hs0 : 0 ≤ s) (hs : s ≤ ζ * ε * cl) :
    Cj * csampQ β ε (Y ^ ζ) ^ (-(c₄ * Θ)) ≤ Cl * β ^ cl * Y ^ (-(s * Θ)) := by
  have hβ0 : 0 < β := by linarith
  have hQ := cchar_Q_ge_one hβ ε (Y ^ ζ)
  have hQ0 : 0 ≤ csampQ β ε (Y ^ ζ) ^ (-(c₄ * Θ)) := Real.rpow_nonneg (by linarith) _
  have h1 : Cj * csampQ β ε (Y ^ ζ) ^ (-(c₄ * Θ)) ≤ Cl * csampQ β ε (Y ^ ζ) ^ (-(c₄ * Θ)) :=
    mul_le_mul_of_nonneg_right hCj hQ0
  have h2 : csampQ β ε (Y ^ ζ) ^ (-(c₄ * Θ)) ≤ csampQ β ε (Y ^ ζ) ^ (-(cl * Θ)) :=
    cchar_rpow_neg_mono hQ (mul_le_mul_of_nonneg_right hclc hΘ0)
  have h3 := cchar_Q_rpow_le hβ (ε := ε) hN (mul_nonneg hcl.le hΘ0)
  have h4 : β ^ (cl * Θ) ≤ β ^ cl :=
    Real.rpow_le_rpow_of_exponent_le hβ.le (by nlinarith)
  have h5 : (Y ^ ζ) ^ (-(ε * (cl * Θ))) ≤ Y ^ (-(s * Θ)) := by
    rw [cchar_rpow_rpow (by linarith)]
    exact cchar_rpow_neg_mono hY (by nlinarith)
  have h6 : 0 ≤ (Y ^ ζ) ^ (-(ε * (cl * Θ))) := Real.rpow_nonneg (by linarith) _
  have h7 : 0 ≤ β ^ cl := Real.rpow_nonneg hβ0.le _
  calc Cj * csampQ β ε (Y ^ ζ) ^ (-(c₄ * Θ)) ≤ Cl * csampQ β ε (Y ^ ζ) ^ (-(cl * Θ)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hCl)
    _ ≤ Cl * (β ^ (cl * Θ) * (Y ^ ζ) ^ (-(ε * (cl * Θ)))) := mul_le_mul_of_nonneg_left h3 hCl
    _ ≤ Cl * (β ^ cl * Y ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 h6 h7) hCl
    _ = Cl * β ^ cl * Y ^ (-(s * Θ)) := by ring

/-- The error term: `Y^{-c} ≤ Y^{-sΘ}` when `sΘ ≤ s/4 ≤ c`. -/
theorem cchar_err_convert {Y cerr s Θ : ℝ} (hY : 1 ≤ Y) (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ 1 / 4)
    (hs0 : 0 ≤ s) (hs : s ≤ 4 * cerr) : Y ^ (-cerr) ≤ Y ^ (-(s * Θ)) :=
  cchar_rpow_neg_mono hY (by nlinarith)

end GelfondSarnak.PisotNumeration
