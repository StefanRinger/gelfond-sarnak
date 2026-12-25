import GelfondSarnak.Foundation.CharactersCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moment bounds and characteristic function for the i.i.d. uniform digit model

Elementary, self-contained estimates for the independent uniform model
`W* = ∑_{j ∈ J} ξ_j` with `ξ_j` uniform on `{-μ_q, ..., q - 1 - μ_q}`, where
`μ_q = (q - 1) / 2` and `v_q = (q² - 1) / 12`:

- exact first, second, and third centered digit moments;
- `cosh u ≤ exp (u² / 2)` and the sub-Gaussian MGF bound for `W*`;
- the even-moment bound `E[(W*)^{2r}] / (2r)! ≤ (e q² m / (2r))^r`;
- the imaginary-argument exponential Taylor remainder `≤ |θ|^K / K!`;
- uniform comparison between `φ_0(t)^m` and `exp (-2 π² v_q t² L)`.

These implement the model side of the paper `b:local-limit-near-zero`
(`appendices/integer-laws.tex`) without needing heavy measure theory.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open scoped BigOperators Interval
open Complex

noncomputable section

/-- Mean `(q - 1) / 2` of a uniform base-`q` digit. -/
def muQ (q : ℕ) : ℝ := ((q : ℝ) - 1) / 2

/-- Variance `(q² - 1) / 12` of a uniform base-`q` digit. -/
def varQ (q : ℕ) : ℝ := ((q : ℝ) ^ 2 - 1) / 12

/-- Centered base-`q` digit value `b - μ_q`. -/
def centeredDigit (q : ℕ) (b : Fin q) : ℝ := (b.val : ℝ) - muQ q

/-- Real expectation of a function of `m` i.i.d. uniform base-`q` digits. -/
def modelExpectR (q m : ℕ) (f : (Fin m → Fin q) → ℝ) : ℝ :=
  ((q : ℝ) ^ m)⁻¹ * ∑ d : Fin m → Fin q, f d

/-- Complex expectation of a function of `m` i.i.d. uniform base-`q` digits. -/
def modelExpect (q m : ℕ) (f : (Fin m → Fin q) → ℂ) : ℂ :=
  (((q : ℝ) ^ m)⁻¹ : ℂ) * ∑ d : Fin m → Fin q, f d

/-- Sum of `m` centered digits. -/
def modelSum (q m : ℕ) (d : Fin m → Fin q) : ℝ :=
  ∑ i : Fin m, centeredDigit q (d i)

/-- Characteristic function of a single centered uniform base-`q` digit. -/
def charZero (q : ℕ) (t : ℝ) : ℂ :=
  (((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑ b : Fin q, e (t * centeredDigit q b)

theorem muQ_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ muQ q := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold muQ; linarith

theorem varQ_pos {q : ℕ} (hq : 2 ≤ q) : 0 < varQ q := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold varQ; nlinarith

theorem varQ_le_sq (q : ℕ) : varQ q ≤ (q : ℝ) ^ 2 / 12 := by
  unfold varQ; linarith

theorem abs_centeredDigit_le (q : ℕ) (b : Fin q) : |centeredDigit q b| ≤ (q : ℝ) := by
  have hb : (b.val : ℝ) < (q : ℝ) := by exact_mod_cast b.isLt
  have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by have := b.isLt; omega)
  unfold centeredDigit muQ
  rw [abs_le]
  constructor <;> linarith

theorem centeredDigit_rev (q : ℕ) (b : Fin q) :
    centeredDigit q b.rev = -centeredDigit q b := by
  have hrev : (b.rev.val : ℝ) = (q : ℝ) - 1 - (b.val : ℝ) := by
    have : b.rev.val = q - (b.val + 1) := rfl
    have hlt : b.val + 1 ≤ q := b.isLt
    rw [this, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]
    ring
  unfold centeredDigit muQ
  rw [hrev]
  ring

theorem sum_centeredDigit_odd (q k : ℕ) :
    (∑ b : Fin q, centeredDigit q b ^ (2 * k + 1)) = 0 := by
  have h : (∑ b : Fin q, centeredDigit q b ^ (2 * k + 1)) =
      -(∑ b : Fin q, centeredDigit q b ^ (2 * k + 1)) := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Fin.revPerm_apply, centeredDigit_rev, Odd.neg_pow ⟨k, rfl⟩]
  linarith

theorem sum_centeredDigit_one (q : ℕ) :
    (∑ b : Fin q, centeredDigit q b) = 0 := by
  simpa using sum_centeredDigit_odd q 0

theorem sum_centeredDigit_three (q : ℕ) :
    (∑ b : Fin q, centeredDigit q b ^ 3) = 0 := by
  simpa using sum_centeredDigit_odd q 1

private theorem sum_range_nat_linear (q : ℕ) :
    (∑ b ∈ Finset.range q, (b : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private theorem sum_range_nat_sq (q : ℕ) :
    (∑ b ∈ Finset.range q, (b : ℝ) ^ 2) = (q : ℝ) * ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) / 6 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

theorem sum_centeredDigit_sq (q : ℕ) :
    (∑ b : Fin q, centeredDigit q b ^ 2) = (q : ℝ) * varQ q := by
  unfold centeredDigit
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => ((b : ℝ) - muQ q) ^ 2)]
  have hexp : ∑ b ∈ Finset.range q, ((b : ℝ) - muQ q) ^ 2 =
      (∑ b ∈ Finset.range q, (b : ℝ) ^ 2) -
      2 * muQ q * (∑ b ∈ Finset.range q, (b : ℝ)) +
      (q : ℝ) * muQ q ^ 2 := by
    have : ∀ b : ℕ, ((b : ℝ) - muQ q) ^ 2 = (b : ℝ) ^ 2 - 2 * muQ q * (b : ℝ) + muQ q ^ 2 :=
      fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexp, sum_range_nat_sq, sum_range_nat_linear]
  unfold muQ varQ
  ring

/-- Elementary inequality `(exp u + exp (-u)) / 2 ≤ exp (u² / 2)` for all real `u`. -/
theorem cosh_le_exp_half_sq (u : ℝ) : (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  let c : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2
  let s : ℝ → ℝ := fun t => (Real.exp t - Real.exp (-t)) / 2
  have hc_deriv (t : ℝ) : HasDerivAt c (s t) t := by
    have h1 := Real.hasDerivAt_exp t
    have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert (h1.add h2).div_const 2 using 1
    dsimp [s]; ring
  have hs_deriv (t : ℝ) : HasDerivAt s (c t) t := by
    have h1 := Real.hasDerivAt_exp t
    have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert (h1.sub h2).div_const 2 using 1
    dsimp [c]; ring
  have hs_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s t := by
    dsimp [s]
    have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ x → c x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    let h : ℝ → ℝ := fun t => s t - t * c t
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (-t * s t) t := by
      intro t
      have h1 := hs_deriv t
      have h2 : HasDerivAt (fun r : ℝ => r * c r) (1 * c t + t * s t) t :=
        (hasDerivAt_id t).mul (hc_deriv t)
      have h3 : HasDerivAt (fun r : ℝ => s r - r * c r) (c t - (1 * c t + t * s t)) t :=
        h1.sub h2
      convert h3 using 1
      ring
    have hh_anti : AntitoneOn h (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh_deriv t).deriv]
          have ht0 : 0 ≤ t := interior_subset ht
          nlinarith [hs_nonneg ht0])
    have hh_le : ∀ t : ℝ, 0 ≤ t → h t ≤ 0 := fun t ht => by
      have := hh_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      simpa [h, s, c] using this
    let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * c t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-(t ^ 2 / 2)) * h t) t := by
      intro t
      have hd1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-t) t :=
        (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
      have hd := ((Real.hasDerivAt_exp (-(t ^ 2 / 2))).comp t hd1).mul (hc_deriv t)
      exact hd.congr_deriv (by dsimp [h]; ring)
    have hg_anti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg_deriv t).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hh_le t (interior_subset ht)))
    have hgle : g x ≤ g 0 := hg_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    have hg0 : g 0 = 1 := by simp [g, c]
    rw [hg0] at hgle
    have := mul_le_mul_of_nonneg_left hgle (Real.exp_pos (x ^ 2 / 2)).le
    simpa [g, ← mul_assoc, ← Real.exp_add] using this
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (by linarith)
    simpa [c, neg_sq, add_comm] using h

/-- Single-digit MGF bound `q⁻¹ ∑ exp(z ξ) ≤ exp(q² z² / 2)`. -/
theorem digit_mgf_le {q : ℕ} (hq : 2 ≤ q) (z : ℝ) :
    (q : ℝ)⁻¹ * ∑ b : Fin q, Real.exp (z * centeredDigit q b) ≤
      Real.exp ((q : ℝ) ^ 2 * z ^ 2 / 2) := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsym : ∑ b : Fin q, Real.exp (z * centeredDigit q b) =
      ∑ b : Fin q, (Real.exp (z * centeredDigit q b) + Real.exp (-(z * centeredDigit q b))) / 2 := by
    have hneg : ∑ b : Fin q, Real.exp (z * centeredDigit q b) =
        ∑ b : Fin q, Real.exp (-(z * centeredDigit q b)) := by
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
      apply Finset.sum_congr rfl; intro b _
      simp only [Fin.revPerm_apply, centeredDigit_rev, mul_neg]
    have hsum : 2 * ∑ b : Fin q, Real.exp (z * centeredDigit q b) =
        ∑ b : Fin q, (Real.exp (z * centeredDigit q b) + Real.exp (-(z * centeredDigit q b))) := by
      rw [Finset.sum_add_distrib, ← hneg]; ring
    rw [← Finset.sum_div]; linarith
  rw [hsym]
  calc (q : ℝ)⁻¹ * ∑ b : Fin q, (Real.exp (z * centeredDigit q b) + Real.exp (-(z * centeredDigit q b))) / 2
      ≤ (q : ℝ)⁻¹ * ∑ _b : Fin q, Real.exp ((q : ℝ) ^ 2 * z ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro b _
        refine (cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
        have habs := abs_centeredDigit_le q b
        have hsq : centeredDigit q b ^ 2 ≤ (q : ℝ) ^ 2 := by
          rw [← sq_abs (centeredDigit q b)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        nlinarith [sq_nonneg z]
    _ = Real.exp ((q : ℝ) ^ 2 * z ^ 2 / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hqPos.ne']

/-- Factorized MGF bound for the sum `W*` of `m` independent centered digits. -/
theorem modelSum_mgf_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (z : ℝ) :
    modelExpectR q m (fun d => Real.exp (z * modelSum q m d)) ≤
      Real.exp ((q : ℝ) ^ 2 * z ^ 2 * (m : ℝ) / 2) := by
  have hprod : ∑ d : Fin m → Fin q, Real.exp (z * modelSum q m d) =
      (∑ b : Fin q, Real.exp (z * centeredDigit q b)) ^ m := by
    have heq : ∀ d : Fin m → Fin q,
        Real.exp (z * modelSum q m d) = ∏ i : Fin m, Real.exp (z * centeredDigit q (d i)) := by
      intro d; unfold modelSum; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [heq]
    have h := (Fintype.prod_sum (fun (_ : Fin m) (b : Fin q) =>
      Real.exp (z * centeredDigit q b))).symm
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  unfold modelExpectR
  rw [hprod, ← inv_pow, ← mul_pow]
  calc ((q : ℝ)⁻¹ * ∑ b : Fin q, Real.exp (z * centeredDigit q b)) ^ m
      ≤ (Real.exp ((q : ℝ) ^ 2 * z ^ 2 / 2)) ^ m := by
        apply pow_le_pow_left₀
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        · exact digit_mgf_le hq z
    _ = Real.exp ((q : ℝ) ^ 2 * z ^ 2 * (m : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Sub-Gaussian even-moment bound for the model sum `W*`:
`E[(W*)^{2r}] / (2r)! ≤ (e q² m / (2r))^r`. -/
theorem modelSum_even_moment_le {q : ℕ} (hq : 2 ≤ q) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    modelExpectR q m (fun d => (modelSum q m d) ^ (2 * r)) / ((2 * r).factorial : ℝ) ≤
      2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ) / (2 * (r : ℝ))) ^ r := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let z : ℝ := Real.sqrt (2 * (r : ℝ) / ((q : ℝ) ^ 2 * (m : ℝ)))
  have hzPos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hzSq : z ^ 2 = 2 * (r : ℝ) / ((q : ℝ) ^ 2 * (m : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hpt (x : ℝ) :
      x ^ (2 * r) / ((2 * r).factorial : ℝ) ≤
        (z ^ (2 * r))⁻¹ * (Real.exp (z * x) + Real.exp (-z * x)) := by
    have hzx : (z * |x|) ^ (2 * r) / ((2 * r).factorial : ℝ) ≤ Real.exp (z * |x|) := by
      have hnonneg : 0 ≤ z * |x| := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hnonneg (2 * r + 1)
      have hterm := Finset.single_le_sum
        (fun k _ => div_nonneg (pow_nonneg hnonneg k) (Nat.cast_nonneg k.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self (2 * r)))
      exact hterm.trans hsum
    have hpow : (z * |x|) ^ (2 * r) = z ^ (2 * r) * x ^ (2 * r) := by
      rw [mul_pow, Even.pow_abs ⟨r, by omega⟩]
    have hsym : Real.exp (z * |x|) ≤ Real.exp (z * x) + Real.exp (-z * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-z * x)]
      · rw [abs_of_nonpos hx, show z * -x = -z * x by ring]; linarith [Real.exp_pos (z * x)]
    have heven := hzx.trans hsym
    have hz2rPos : 0 < z ^ (2 * r) := pow_pos hzPos _
    rw [hpow] at heven
    have := mul_le_mul_of_nonneg_left heven (inv_nonneg.mpr hz2rPos.le)
    convert this using 1
    field_simp [hz2rPos.ne']
  have havg_sym : modelExpectR q m (fun d => Real.exp (-z * modelSum q m d)) =
      modelExpectR q m (fun d => Real.exp (z * modelSum q m d)) := by
    unfold modelExpectR
    congr 1
    let flip : (Fin m → Fin q) ≃ (Fin m → Fin q) :=
      Equiv.piCongrRight (fun _ => Fin.revPerm)
    conv_lhs => rw [← Equiv.sum_comp flip]
    apply Finset.sum_congr rfl; intro d _
    congr 1
    unfold modelSum
    have : ∑ i : Fin m, centeredDigit q (flip d i) = -∑ i : Fin m, centeredDigit q (d i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      exact centeredDigit_rev q (d i)
    rw [this]; ring
  calc modelExpectR q m (fun d => (modelSum q m d) ^ (2 * r)) / ((2 * r).factorial : ℝ)
      = modelExpectR q m (fun d => (modelSum q m d) ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
        unfold modelExpectR; rw [mul_div_assoc, Finset.sum_div]
    _ ≤ modelExpectR q m (fun d =>
          (z ^ (2 * r))⁻¹ * (Real.exp (z * modelSum q m d) + Real.exp (-z * modelSum q m d))) := by
        unfold modelExpectR
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro d _
        exact hpt (modelSum q m d)
    _ = 2 * (z ^ (2 * r))⁻¹ * modelExpectR q m (fun d => Real.exp (z * modelSum q m d)) := by
        have hlin : modelExpectR q m (fun d =>
              (z ^ (2 * r))⁻¹ * (Real.exp (z * modelSum q m d) + Real.exp (-z * modelSum q m d))) =
            (z ^ (2 * r))⁻¹ * (modelExpectR q m (fun d => Real.exp (z * modelSum q m d)) +
              modelExpectR q m (fun d => Real.exp (-z * modelSum q m d))) := by
          unfold modelExpectR
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          ring
        rw [hlin, havg_sym]; ring
    _ ≤ 2 * (z ^ (2 * r))⁻¹ * Real.exp ((q : ℝ) ^ 2 * z ^ 2 * (m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (modelSum_mgf_le hq m z) (by positivity)
    _ = 2 * (Real.exp 1 * (q : ℝ) ^ 2 * (m : ℝ) / (2 * (r : ℝ))) ^ r := by
        have hexpArg : (q : ℝ) ^ 2 * z ^ 2 * (m : ℝ) / 2 = (r : ℝ) := by
          rw [hzSq]; field_simp [hqPos.ne', hmPos.ne']
        have hzInv : (z ^ (2 * r))⁻¹ = ((q : ℝ) ^ 2 * (m : ℝ) / (2 * (r : ℝ))) ^ r := by
          rw [pow_mul, hzSq, ← inv_pow, inv_div]
        rw [hexpArg, hzInv, show Real.exp (r : ℝ) = Real.exp 1 ^ r by
          rw [← Real.exp_nat_mul]; simp, mul_assoc, ← mul_pow]
        congr 2; ring

/-- Elementary Taylor remainder for `exp (i θ)` on the real line:
`‖exp (i θ) - ∑_{k=0}^{K-1} (i θ)^k / k!‖ ≤ |θ|^K / K!`. -/
theorem norm_cexp_I_sub_taylor (θ : ℝ) :
    ∀ K : ℕ, ‖Complex.exp ((θ : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range K, (((θ : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)‖ ≤
      |θ| ^ K / (K.factorial : ℝ)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Complex.norm_exp_ofReal_mul_I, le_rfl]
  | K + 1 => by
    let R : ℕ → ℝ → ℂ := fun n s =>
      Complex.exp ((s : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range n, (((s : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)
    have hderiv (s : ℝ) : HasDerivAt (R (K + 1)) (Complex.I * R K s) s := by
      have he : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
        exact (Complex.hasDerivAt_exp _).comp s h1
      have hsum : HasDerivAt
          (fun x : ℝ => ∑ k ∈ Finset.range (K + 1), (((x : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))
          (∑ k ∈ Finset.range K, Complex.I * ((((s : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))) s := by
        have hterm (k : ℕ) : HasDerivAt
            (fun x : ℝ => (((x : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))
            (if k = 0 then 0 else Complex.I * ((((s : ℂ) * Complex.I) ^ (k - 1)) / ((k - 1).factorial : ℂ))) s := by
          cases k with
          | zero =>
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ite_true]
            exact hasDerivAt_const s 1
          | succ m =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I s := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
            have h2 := ((hasDerivAt_pow (m + 1) ((s : ℂ) * Complex.I)).comp s h1).div_const ((m + 1).factorial : ℂ)
            exact h2.congr_deriv (by
              simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
              have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
              have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
              field_simp [hm1, hmf])
        have hs := HasDerivAt.fun_sum (u := Finset.range (K + 1)) (fun k _ => hterm k)
        convert hs using 1
        rw [Finset.sum_range_succ']
        simp
      have hd := he.sub hsum
      convert hd using 1
      dsimp [R]
      rw [mul_sub, Finset.mul_sum]
      ring
    have hcont : Continuous (fun s : ℝ => Complex.I * R K s) := by
      dsimp [R]; fun_prop
    have hftc : R (K + 1) θ - R (K + 1) 0 = ∫ s in (0 : ℝ)..θ, Complex.I * R K s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hcont.intervalIntegrable 0 θ)).symm
    have hR0 : R (K + 1) 0 = 0 := by
      simp [R, Finset.sum_range_succ']
    rw [hR0, sub_zero] at hftc
    change ‖R (K + 1) θ‖ ≤ _
    rw [hftc]
    have hbound : ∀ s : ℝ, ‖Complex.I * R K s‖ ≤ |s| ^ K / (K.factorial : ℝ) := by
      intro s
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_cexp_I_sub_taylor s K
    have hint_bound (u : ℝ) (_hu : 0 ≤ u) :
        (∫ s in (0 : ℝ)..u, s ^ K / (K.factorial : ℝ)) = u ^ (K + 1) / ((K + 1).factorial : ℝ) := by
      have hd (s : ℝ) : HasDerivAt (fun x : ℝ => x ^ (K + 1) / ((K + 1).factorial : ℝ))
          (s ^ K / (K.factorial : ℝ)) s := by
        convert (hasDerivAt_pow (K + 1) s).div_const ((K + 1).factorial : ℝ) using 1
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (((continuous_pow K).div_const _).intervalIntegrable 0 u)
      simpa [zero_pow (Nat.succ_ne_zero K)] using h
    rcases le_total 0 θ with hθ | hθ
    · calc ‖∫ s in (0 : ℝ)..θ, Complex.I * R K s‖
          ≤ ∫ s in (0 : ℝ)..θ, ‖Complex.I * R K s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hθ
        _ ≤ ∫ s in (0 : ℝ)..θ, s ^ K / (K.factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hθ
              (hcont.norm.intervalIntegrable 0 θ)
              (((continuous_pow K).div_const _).intervalIntegrable 0 θ)
            intro s hs
            simpa [abs_of_nonneg hs.1] using hbound s
        _ = θ ^ (K + 1) / ((K + 1).factorial : ℝ) := hint_bound θ hθ
        _ = |θ| ^ (K + 1) / ((K + 1).factorial : ℝ) := by rw [abs_of_nonneg hθ]
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ s in θ..(0 : ℝ), Complex.I * R K s‖
          ≤ ∫ s in θ..(0 : ℝ), ‖Complex.I * R K s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hθ
        _ ≤ ∫ s in θ..(0 : ℝ), (-s) ^ K / (K.factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hθ
              (hcont.norm.intervalIntegrable θ 0)
              ((((continuous_neg).pow K).div_const _).intervalIntegrable θ 0)
            intro s hs
            simpa [abs_of_nonpos hs.2] using hbound s
        _ = ∫ s in (0 : ℝ)..(-θ), s ^ K / (K.factorial : ℝ) := by
            have := intervalIntegral.integral_comp_neg (fun s : ℝ => s ^ K / (K.factorial : ℝ))
              (a := θ) (b := 0)
            simpa using this
        _ = (-θ) ^ (K + 1) / ((K + 1).factorial : ℝ) := hint_bound (-θ) (by linarith)
        _ = |θ| ^ (K + 1) / ((K + 1).factorial : ℝ) := by rw [abs_of_nonpos hθ]

theorem norm_charZero_le_one {q : ℕ} (hq : 2 ≤ q) (t : ℝ) : ‖charZero q t‖ ≤ 1 := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold charZero
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (q : ℝ)⁻¹ * ‖∑ b : Fin q, e (t * centeredDigit q b)‖
      ≤ (q : ℝ)⁻¹ * ∑ b : Fin q, ‖e (t * centeredDigit q b)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = 1 := by simp [hqPos.ne']

theorem modelExpect_char (q m : ℕ) (t : ℝ) :
    modelExpect q m (fun d => e (t * modelSum q m d)) = charZero q t ^ m := by
  have heq : ∀ d : Fin m → Fin q,
      e (t * modelSum q m d) = ∏ i : Fin m, e (t * centeredDigit q (d i)) := by
    intro d
    unfold modelSum
    rw [Finset.mul_sum, e_eq_exp, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [e_eq_exp]
  unfold modelExpect charZero
  simp_rw [heq]
  have h := (Fintype.prod_sum (fun (_ : Fin m) (b : Fin q) =>
    e (t * centeredDigit q b))).symm
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, mul_pow, ← inv_pow]
  push_cast
  rfl

private theorem abs_exp_neg_sub_one_sub_le (u : ℝ) (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have h1 : 0 ≤ Real.exp (-u) - (1 - u) := by linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonneg h1]
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - (Real.exp (-x) - (1 - x))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x + Real.exp (-x) - 1) x := by
    intro x
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact (hpow.sub (hexp.sub hlin)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        rw [(hg_deriv x).deriv]
        linarith [Real.add_one_le_exp (-x)])
  have h0 : g 0 ≤ g u := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp [g] at h0
  linarith

/-- Uniform quartic approximation of `charZero q t` by `exp (-2 π² v_q t²)`. -/
theorem norm_charZero_sub_gaussian_le {q : ℕ} (hq : 2 ≤ q) (t : ℝ) :
    ‖charZero q t - Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let poly : ℝ → ℂ := fun x =>
    ∑ k ∈ Finset.range 4, (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)
  have havg_poly : (((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑ b : Fin q, poly (centeredDigit q b) =
      ((1 - 2 * Real.pi ^ 2 * varQ q * t ^ 2 : ℝ) : ℂ) := by
    have hterm (b : Fin q) : poly (centeredDigit q b) =
        1 + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I * (centeredDigit q b : ℂ) -
        ((2 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ) * ((centeredDigit q b : ℂ) ^ 2) -
        (((4 / 3 * Real.pi ^ 3 * t ^ 3 : ℝ) : ℂ) * Complex.I) * ((centeredDigit q b : ℂ) ^ 3) := by
      simp only [poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      rw [show (2 : ℕ).factorial = 2 by rfl, show (3 : ℕ).factorial = 6 by rfl]
      push_cast
      ring_nf
      rw [hI2, hI3]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have h1 : (∑ b : Fin q, (centeredDigit q b : ℂ)) = 0 := by
      rw [← Complex.ofReal_sum, sum_centeredDigit_one, Complex.ofReal_zero]
    have h2 : (∑ b : Fin q, (centeredDigit q b : ℂ) ^ 2) = (((q : ℝ) * varQ q : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_sum, sum_centeredDigit_sq]
    have h3 : (∑ b : Fin q, (centeredDigit q b : ℂ) ^ 3) = 0 := by
      simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_sum, sum_centeredDigit_three, Complex.ofReal_zero]
    rw [h1, h2, h3]
    push_cast
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqPos.ne'
    field_simp [hqC]
    ring
  have hdiff1 : ‖charZero q t - ((1 - 2 * Real.pi ^ 2 * varQ q * t ^ 2 : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 / 24 := by
    rw [← havg_poly]
    unfold charZero
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    calc (q : ℝ)⁻¹ * ‖∑ b : Fin q, (e (t * centeredDigit q b) - poly (centeredDigit q b))‖
        ≤ (q : ℝ)⁻¹ * ∑ b : Fin q, ‖e (t * centeredDigit q b) - poly (centeredDigit q b)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (q : ℝ)⁻¹ * ∑ _b : Fin q, ((2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 / 24) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro b _
          have ht := norm_cexp_I_sub_taylor (2 * Real.pi * t * centeredDigit q b) 4
          have heq : Complex.exp (((2 * Real.pi * t * centeredDigit q b : ℝ) : ℂ) * Complex.I) =
              e (t * centeredDigit q b) := by
            rw [e_eq_exp]; congr 1; push_cast; ring
          rw [heq] at ht
          refine ht.trans ?_
          rw [show (4 : ℕ).factorial = 24 by rfl, Nat.cast_ofNat]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          have hbound : |2 * Real.pi * t * centeredDigit q b| ≤ 2 * Real.pi * (q : ℝ) * |t| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos Real.pi_pos]
            calc 2 * Real.pi * |t| * |centeredDigit q b|
                = 2 * Real.pi * |t| * |centeredDigit q b| := rfl
              _ ≤ 2 * Real.pi * |t| * (q : ℝ) :=
                  mul_le_mul_of_nonneg_left (abs_centeredDigit_le q b) (by positivity)
              _ = 2 * Real.pi * (q : ℝ) * |t| := by ring
          calc |2 * Real.pi * t * centeredDigit q b| ^ 4
              ≤ (2 * Real.pi * (q : ℝ) * |t|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hbound 4
            _ = (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 := by
                rw [mul_pow, show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
      _ = (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 / 24 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hqPos.ne']
  have hdiff2 : ‖((1 - 2 * Real.pi ^ 2 * varQ q * t ^ 2 : ℝ) : ℂ) -
        Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 / 8 := by
    let u := 2 * Real.pi ^ 2 * varQ q * t ^ 2
    have hv : 0 ≤ varQ q := (varQ_pos hq).le
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hnorm : ‖((1 - u : ℝ) : ℂ) - Complex.exp ((-u : ℝ) : ℂ)‖ = |Real.exp (-u) - (1 - u)| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm]
    refine (abs_exp_neg_sub_one_sub_le u hu).trans ?_
    have hule : u ≤ (2 * Real.pi * (q : ℝ)) ^ 2 * t ^ 2 / 2 := by
      dsimp [u]
      have h1 : varQ q ≤ (q : ℝ) ^ 2 / 12 := varQ_le_sq q
      have h2 : 2 * Real.pi ^ 2 * t ^ 2 * varQ q ≤ 2 * Real.pi ^ 2 * t ^ 2 * ((q : ℝ) ^ 2 / 12) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 2 * Real.pi ^ 2 * t ^ 2 * ((q : ℝ) ^ 2 / 12) ≤ (2 * Real.pi * (q : ℝ)) ^ 2 * t ^ 2 / 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (q : ℝ))) (sq_nonneg t)]
      linarith
    have husq : u ^ 2 ≤ ((2 * Real.pi * (q : ℝ)) ^ 2 * t ^ 2 / 2) ^ 2 :=
      pow_le_pow_left₀ hu hule 2
    linarith
  calc ‖charZero q t - Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2) : ℝ) : ℂ)‖
      ≤ ‖charZero q t - ((1 - 2 * Real.pi ^ 2 * varQ q * t ^ 2 : ℝ) : ℂ)‖ +
        ‖((1 - 2 * Real.pi ^ 2 * varQ q * t ^ 2 : ℝ) : ℂ) -
          Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2) : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 / 24 + (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 / 8 :=
        add_le_add hdiff1 hdiff2
    _ ≤ (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 := by
        have : 0 ≤ (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 := by positivity
        linarith

private theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ m : ℕ, ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * ‖a - b‖
  | 0 => by simp
  | m + 1 => by
    have heq : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [heq]
    calc ‖a * (a ^ m - b ^ m) + (a - b) * b ^ m‖
        ≤ ‖a‖ * ‖a ^ m - b ^ m‖ + ‖a - b‖ * ‖b‖ ^ m := by
          simpa [norm_mul, norm_pow] using norm_add_le (a * (a ^ m - b ^ m)) ((a - b) * b ^ m)
      _ ≤ 1 * ((m : ℝ) * ‖a - b‖) + ‖a - b‖ * 1 := by
          apply add_le_add
          · exact mul_le_mul ha (norm_pow_sub_pow_le ha hb m) (norm_nonneg _) zero_le_one
          · exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- Comparison between the model characteristic function `φ_0(t)^m` and the
target Gaussian `exp (-2 π² v_q t² L)`. -/
theorem norm_charZero_pow_sub_gaussian_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    ‖charZero q t ^ m - Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)‖ ≤
      (m : ℝ) * (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 +
        2 * Real.pi ^ 2 * varQ q * t ^ 2 * |(m : ℝ) - L| := by
  let u := 2 * Real.pi ^ 2 * varQ q * t ^ 2
  have hv : 0 < varQ q := varQ_pos hq
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let g1 : ℂ := Complex.exp ((-u : ℝ) : ℂ)
  have hg1_norm : ‖g1‖ ≤ 1 := by
    rw [show g1 = ((Real.exp (-u) : ℝ) : ℂ) from (Complex.ofReal_exp _).symm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hg1_pow : g1 ^ m = Complex.exp ((-(u * (m : ℝ)) : ℝ) : ℂ) := by
    dsimp [g1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : ‖charZero q t ^ m - g1 ^ m‖ ≤ (m : ℝ) * (2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4 := by
    calc ‖charZero q t ^ m - g1 ^ m‖
        ≤ (m : ℝ) * ‖charZero q t - g1‖ := norm_pow_sub_pow_le (norm_charZero_le_one hq t) hg1_norm m
      _ ≤ (m : ℝ) * ((2 * Real.pi * (q : ℝ)) ^ 4 * t ^ 4) :=
          mul_le_mul_of_nonneg_left (norm_charZero_sub_gaussian_le hq t) (Nat.cast_nonneg m)
      _ = _ := by ring
  have h2 : ‖g1 ^ m - Complex.exp ((-(u * L) : ℝ) : ℂ)‖ ≤ u * |(m : ℝ) - L| := by
    rw [hg1_pow, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hlip (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
      have hsub : 0 ≤ Real.exp (-x) - Real.exp (-y) := by
        linarith [Real.exp_le_exp.mpr (show -y ≤ -x by linarith)]
      rw [abs_of_nonneg hsub]
      have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac]
      calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
          ≤ 1 * (y - x) := by
            apply mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
              (by linarith [Real.add_one_le_exp (-(y - x))])
              (by linarith [Real.exp_le_one_iff.mpr (show -(y - x) ≤ 0 by linarith)])
              zero_le_one
        _ = y - x := one_mul _
    rcases le_total (m : ℝ) L with h | h
    · calc |Real.exp (-(u * (m : ℝ))) - Real.exp (-(u * L))|
          ≤ u * L - u * (m : ℝ) := hlip _ _ (by positivity) (mul_le_mul_of_nonneg_left h hu)
        _ = u * |(m : ℝ) - L| := by rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_sub_comm]
      calc |Real.exp (-(u * L)) - Real.exp (-(u * (m : ℝ)))|
          ≤ u * (m : ℝ) - u * L := hlip _ _ (by positivity) (mul_le_mul_of_nonneg_left h hu)
        _ = u * |(m : ℝ) - L| := by rw [abs_of_nonneg (by linarith)]; ring
  calc ‖charZero q t ^ m - Complex.exp ((-(u * L) : ℝ) : ℂ)‖
      ≤ ‖charZero q t ^ m - g1 ^ m‖ + ‖g1 ^ m - Complex.exp ((-(u * L) : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h1 h2

end

end GelfondSarnak.LocalLimit
