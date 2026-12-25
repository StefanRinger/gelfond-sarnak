module

public import GelfondSarnak.Local.TaylorPropagation

@[expose] public section

/-! # The finite descending-order induction behind the affine window form -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Polynomial Parameters

/-- High-order Taylor coefficients lie within a common distance of the integers. -/
def HigherReturns (s k : ℕ) (delta : ℝ) (P : ℝ[X]) : Prop :=
  ∀ i, k ≤ i → i ≤ s → circleNorm (P.coeff i) ≤ delta

/-- Paper: `b:sp-aff`, one fresh coefficient return and the inherited higher orders give all orders
at the next child. -/
theorem higherReturns_child {s k : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ s)
    (R : ℤ) (l : ℕ) {L U fresh inherited : ℝ}
    (hL : 1 ≤ L) (hU : 1 ≤ U) (hl : (l : ℝ) ≤ L) (hR : |(R : ℝ)| ≤ U)
    (hfresh : 0 ≤ fresh) (hinherited : 0 ≤ inherited)
    (hcurrent : circleNorm (P.coeff k * (l : ℝ) ^ k) ≤ fresh)
    (hhigher : HigherReturns s (k + 1) inherited P) :
    HigherReturns s k
      (fresh + ((s : ℝ) + 1) * (2 : ℝ) ^ s * L ^ s * U ^ s * inherited) (childTaylor P R l) := by
  intro i hki his
  let C := (2 : ℝ) ^ s * L ^ s * U ^ s * inherited
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hfactor : L ^ s * inherited ≤ C := by
    have htwo : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have hUpow : (1 : ℝ) ≤ U ^ s := one_le_pow₀ hU
    have hh := mul_le_mul htwo hUpow (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ L ^ s * inherited by positivity)
    dsimp only [C]
    nlinarith
  have hdiag : circleNorm (P.coeff i * (l : ℝ) ^ i) ≤ fresh + C := by
    by_cases hieq : i = k
    · subst i
      exact hcurrent.trans (le_add_of_nonneg_right hC)
    · have hhi := hhigher i (by omega) his
      have hnorm := circleNorm_nat_mul_le (l ^ i) (P.coeff i)
      have hlpow : (l : ℝ) ^ i ≤ L ^ s :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hl _).trans (pow_le_pow_right₀ hL his)
      have hh := hnorm.trans (mul_le_mul (by exact_mod_cast hlpow) hhi (circleNorm_nonneg _) (by positivity))
      have hh' : circleNorm (P.coeff i * (l : ℝ) ^ i) ≤ L ^ s * inherited := by
        simpa only [Nat.cast_pow, mul_comm (P.coeff i)] using hh
      exact hh'.trans (hfactor.trans (le_add_of_nonneg_left hfresh))
  have hh := childTaylor_return_bound P hP his R l hL hU hl hR hinherited hdiag
    (fun r hir hrs => hhigher r (by omega) hrs)
  dsimp only [C] at hh
  convert hh using 1
  ring

/-- Paper: `b:sp-aff`, a smaller explicit error budget preserves the high-order return statement. -/
theorem HigherReturns.mono {s k : ℕ} {a b : ℝ} {P : ℝ[X]}
    (h : HigherReturns s k a P) (hab : a ≤ b) : HigherReturns s k b P :=
  fun i hki his => (h i hki his).trans hab

/-- Paper: `b:sp-aff`, every finite descending-order chain terminates with all nonlinear
coefficients controlled. -/
theorem higherReturns_descending {s : ℕ} (hs : 2 ≤ s) (P : ℕ → ℝ[X]) (delta : ℕ → ℝ)
    (hroot : HigherReturns s s (delta 0) (P 0))
    (hstep : ∀ j, j < s - 2 →
      HigherReturns s (s - j) (delta j) (P j) →
      HigherReturns s (s - (j + 1)) (delta (j + 1)) (P (j + 1))) :
    HigherReturns s 2 (delta (s - 2)) (P (s - 2)) := by
  have hall : ∀ j, j ≤ s - 2 → HigherReturns s (s - j) (delta j) (P j) := by
    intro j hj
    induction j with
    | zero => simpa only [Nat.sub_zero] using hroot
    | succ j ih => exact hstep j (by omega) (ih (by omega))
  simpa only [Nat.sub_sub_self hs] using hall (s - 2) le_rfl

end GelfondSarnak.Local
