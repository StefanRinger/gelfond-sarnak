module

public import GelfondSarnak.Differencing.Interval

@[expose] public section

/-!
# One step of interval van der Corput

Every draw law is retained exactly. The error is `6 B / L`; it comes
from the two explicit interval translations and squaring a unit bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators ComplexConjugate

/-- Paper: a:vd. Positive draw in the interval `[1,B]`. -/
def drawStep {B : ℕ} (p : Fin B) : ℤ := (p.val : ℤ) + 1

/-- Paper: a:vd. Difference of a draw and its independent copy. -/
def drawDifference {B : ℕ} (p : Fin B × Fin B) : ℤ := drawStep p.1 - drawStep p.2

/-- Paper: a:vd. One multiplicative finite difference. -/
def multiplicativeDifference (V : ℤ → ℂ) (b : ℤ) (y : ℤ) : ℂ :=
  V y * conj (V (y + b))

/-- Paper: a:vd. Every multiplicative difference remains bounded by one. -/
theorem norm_multiplicativeDifference_le (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ ≤ 1) (b y : ℤ) :
    ‖multiplicativeDifference V b y‖ ≤ 1 := by
  simpa only [multiplicativeDifference, norm_mul, Complex.norm_conj, mul_one] using
    mul_le_mul (hV y) (hV (y + b)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

/-- Paper: a:vd. Average of the shifted values under the original draw law. -/
def shiftedMean {B : ℕ} (p : FiniteLaw (Fin B)) (V : ℤ → ℂ) (y : ℤ) : ℂ :=
  p.complex fun t => V (y + drawStep t)

/-- Paper: a:vd. A shifted draw average is still bounded by one. -/
theorem norm_shiftedMean_le {B : ℕ} (p : FiniteLaw (Fin B)) (V : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) (y : ℤ) : ‖shiftedMean p V y‖ ≤ 1 :=
  p.norm_complex_le_const _ 1 (fun t => hV _)

/-- Paper: a:vd. Replacing an interval mean by its shifted draw average has explicit endpoint cost.
-/
theorem norm_intervalMean_shiftedMean_sub_le {B : ℕ} (p : FiniteLaw (Fin B))
    (A : ℤ) (L : ℕ) (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalMean A L (shiftedMean p V) - intervalMean A L V‖ ≤ 2 * B / L := by
  have heq : intervalMean A L (shiftedMean p V) - intervalMean A L V =
      p.complex (fun t => intervalMean (A + drawStep t) L V - intervalMean A L V) := by
    change intervalMean A L (fun y => p.complex (fun t => V (y + drawStep t))) -
      intervalMean A L V = _
    rw [intervalMean_complex, ← p.complex_const (intervalMean A L V),
      ← p.complex_sub]
    apply congrArg p.complex
    funext t
    rw [intervalMean_shift]
    simp only [p.complex_const]
  rw [heq]
  apply p.norm_complex_le_const
  intro t
  have ht : (t.val + 1 : ℝ) ≤ B := by exact_mod_cast t.isLt
  have h := norm_intervalMean_shift_nat_le A L (t.val + 1) V hV
  simp only [Nat.cast_add, Nat.cast_one, drawStep] at h ⊢
  exact h.trans (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg L))

/-- Paper: a:vd. Squaring bounded nonnegative values only doubles an additive error. -/
theorem sq_le_sq_add_two_error {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hε : 0 ≤ ε) (hxy : x ≤ y + ε) :
    x ^ 2 ≤ y ^ 2 + 2 * ε := by
  have h₁ := mul_nonneg (by linarith : 0 ≤ y + ε - x) (add_nonneg hx hy)
  have h₂ := mul_nonneg hε (by linarith : 0 ≤ 2 - x - y)
  nlinarith

/-- Paper: a:vd. Expansion of the shifted square before translating the interval. -/
theorem shiftedMean_mul_conj {B : ℕ} (p : FiniteLaw (Fin B)) (V : ℤ → ℂ) (y : ℤ) :
    shiftedMean p V y * conj (shiftedMean p V y) =
      (p.prod p).complex (fun t => V (y + drawStep t.2) * conj (V (y + drawStep t.1))) := by
  rw [show (fun t : Fin B × Fin B => V (y + drawStep t.2) * conj (V (y + drawStep t.1))) =
      (fun t => conj (V (y + drawStep t.1)) * V (y + drawStep t.2)) by funext t; ring,
    p.prod_complex_mul p (fun t => conj (V (y + drawStep t))) (fun t => V (y + drawStep t)),
    p.complex_conj]
  exact mul_comm _ _

/-- Paper: a:vd. The expanded correlation has exactly the draw difference as its increment. -/
theorem shifted_pair_eq_difference {B : ℕ} (t : Fin B × Fin B) (V : ℤ → ℂ) (y : ℤ) :
    V (y + drawStep t.2) * conj (V (y + drawStep t.1)) =
      multiplicativeDifference V (drawDifference t) (y + drawStep t.2) := by
  unfold multiplicativeDifference drawDifference
  congr 2
  ring

/-- Paper: a:vd. Translating every expanded pair costs at most `2B/L`, under any draw law. -/
theorem norm_pairCorrelation_translation_le {B : ℕ} (p : FiniteLaw (Fin B))
    (A : ℤ) (L : ℕ) (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖(p.prod p).complex (fun t => intervalMean A L
        (fun y => V (y + drawStep t.2) * conj (V (y + drawStep t.1)))) -
      (p.prod p).complex (fun t => intervalMean A L (multiplicativeDifference V (drawDifference t)))‖
      ≤ 2 * B / L := by
  rw [← FiniteLaw.complex_sub]
  apply (p.prod p).norm_complex_le_const
  intro t
  simp_rw [shifted_pair_eq_difference, intervalMean_shift]
  have ht : (t.2.val + 1 : ℝ) ≤ B := by exact_mod_cast t.2.isLt
  have h := norm_intervalMean_shift_nat_le A L (t.2.val + 1)
    (multiplicativeDifference V (drawDifference t))
    (norm_multiplicativeDifference_le V hV _)
  simp only [Nat.cast_add, Nat.cast_one, drawStep] at h ⊢
  exact h.trans (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg L))

/-- Paper: a:vd. One interval van-der-Corput step with arbitrary draw law and explicit constant six.
-/
theorem interval_vanDerCorput_one {B : ℕ} (p : FiniteLaw (Fin B))
    (A : ℤ) {L : ℕ} (hL : 0 < L) (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalMean A L V‖ ^ 2 ≤
      (p.prod p).real (fun t => (intervalMean A L (multiplicativeDifference V (drawDifference t))).re)
        + 6 * B / L := by
  let W := shiftedMean p V
  have hW : ∀ y, ‖W y‖ ≤ 1 := norm_shiftedMean_le p V hV
  have hclose := norm_intervalMean_shiftedMean_sub_le p A L V hV
  have hnorm : ‖intervalMean A L V‖ ≤ ‖intervalMean A L W‖ + 2 * B / L := by
    have h := norm_le_norm_add_norm_sub (intervalMean A L W) (intervalMean A L V)
    change ‖intervalMean A L W - intervalMean A L V‖ ≤ 2 * B / L at hclose
    exact h.trans (add_le_add le_rfl hclose)
  have hsq := sq_le_sq_add_two_error (norm_nonneg (intervalMean A L V))
    (norm_nonneg (intervalMean A L W)) (norm_intervalMean_le A L V hV)
    (norm_intervalMean_le A L W hW) (by positivity : 0 ≤ 2 * (B : ℝ) / L) hnorm
  have hcs := norm_intervalMean_sq_le A hL W
  have hexpand : intervalMean A L (fun y => W y * conj (W y)) =
      (p.prod p).complex (fun t => intervalMean A L
        (fun y => V (y + drawStep t.2) * conj (V (y + drawStep t.1)))) := by
    simp only [W, shiftedMean_mul_conj]
    exact intervalMean_complex (p.prod p) A L _
  rw [hexpand] at hcs
  have hpair := norm_pairCorrelation_translation_le p A L V hV
  have hre := Complex.re_le_norm
    ((p.prod p).complex (fun t => intervalMean A L
      (fun y => V (y + drawStep t.2) * conj (V (y + drawStep t.1)))) -
      (p.prod p).complex (fun t => intervalMean A L (multiplicativeDifference V (drawDifference t))))
  rw [Complex.sub_re] at hre
  simp only [FiniteLaw.complex_re] at hre hcs
  have herr : 6 * (B : ℝ) / L = 2 * (2 * B / L) + 2 * B / L := by ring
  rw [herr]
  linarith

end GelfondSarnak
