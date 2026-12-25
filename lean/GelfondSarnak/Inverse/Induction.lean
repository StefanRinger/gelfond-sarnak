module

public import GelfondSarnak.Inverse.BaseCases
public import GelfondSarnak.Inverse.Leading

@[expose] public section

/-! # The complete induction for simultaneous coefficient approximation -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open Polynomial

/-- Paper: a:weyl-inverse. The leading-coefficient multiplier and the previous-degree estimate close
one full degree step. -/
theorem inverseEstimate_succ {d : ℕ} (hd : 1 ≤ d) (hprevious : InverseEstimate d) :
    InverseEstimate (d + 1) := by
  intro T Y eta hT hY heta hetaUpper P hP A hdense hA hnear
  rw [inverseExponent_succ] at hY hetaUpper ⊢
  let Cexp := inverseExponent d
  have hC : 100 ≤ Cexp := inverseExponent_ge d
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := (pow_pos hT0 _).trans_le hY
  obtain ⟨Q, hQ1, hQBound, hQtop⟩ :=
    inverse_leading_coefficient hd hprevious T Y eta hT hY heta hetaUpper P hP A hdense hA hnear
  let R : ℝ[X] := C (Q : ℝ) * polynomialTruncation P (d + 1)
  let etaR := eta * T ^ (60 * Cexp)
  have hRdegree : R.natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (natDegree_polynomialTruncation_le P hP)
  have hYprev : T ^ inverseExponent d ≤ Y :=
    (pow_le_pow_right₀ hT1 (by omega)).trans hY
  have hetaR : 0 ≤ etaR := by dsimp [etaR]; positivity
  have hetaRUpper : etaR ≤ (T ^ inverseExponent d)⁻¹ :=
    scaled_noise_budget hT1 hetaUpper (by dsimp [Cexp]; omega)
  have hRnear (n : ℤ) (hn : n ∈ A) : circleNorm (R.eval (n : ℝ)) ≤ etaR :=
    scaled_truncation_near P (d + 1) Cexp Q T Y eta hT (by omega) hY0 heta
      hQBound hQtop (degree_factors_le_budget hT d).2 n (hA n hn) (hnear n hn)
  obtain ⟨q0, hq01, hq0Bound, hq0Coeff⟩ := hprevious T Y etaR hT hYprev hetaR hetaRUpper
    R hRdegree A hdense hA hRnear
  let q := q0 * Q
  have hq1 : 1 ≤ q := Nat.mul_pos hq01 hQ1
  have hqBound : (q : ℝ) ≤ T ^ (100 * inverseExponent d) := by
    have hp := mul_le_mul hq0Bound hQBound (Nat.cast_nonneg Q) (by positivity : 0 ≤ T ^ inverseExponent d)
    have hb : T ^ inverseExponent d * T ^ (56 * inverseExponent d) ≤ T ^ (100 * inverseExponent d) :=
      power_budget_mul hT1 (by omega)
    simpa only [q, Nat.cast_mul] using hp.trans hb
  refine ⟨q, hq1, hqBound, ?_⟩
  intro i hi
  have hbudget61 : eta * T ^ (61 * Cexp) ≤ eta * T ^ (100 * inverseExponent d) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by dsimp [Cexp]; omega)) heta
  have hbudget56 : eta * T ^ (56 * Cexp) ≤ eta * T ^ (100 * inverseExponent d) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by dsimp [Cexp]; omega)) heta
  have hqPhase : (q : ℝ) * P.coeff i = (q0 : ℝ) * ((Q : ℝ) * P.coeff i) := by
    dsimp [q]
    push_cast
    ring
  rw [hqPhase]
  by_cases hitop : i = d + 1
  · subst i
    have hfirst := (circleNorm_nat_mul_le q0 ((Q : ℝ) * P.coeff (d + 1))).trans
      (mul_le_mul_of_nonneg_left hQtop (Nat.cast_nonneg q0))
    have hscale := mul_le_mul_of_nonneg_right hq0Bound
      (by positivity : 0 ≤ eta * T ^ (55 * inverseExponent d) / Y ^ (d + 1))
    have he : T ^ inverseExponent d * (eta * T ^ (55 * inverseExponent d) / Y ^ (d + 1)) =
        eta * T ^ (56 * Cexp) / Y ^ (d + 1) := by
      dsimp [Cexp]
      have hp : T ^ inverseExponent d * T ^ (55 * inverseExponent d) = T ^ (56 * inverseExponent d) := by
        rw [← pow_add]
        congr 1
        omega
      field_simp
      nlinarith [hp]
    exact (hfirst.trans hscale).trans (by rw [he]; exact div_le_div_of_nonneg_right hbudget56 (by positivity))
  · have hid : i ≤ d := by omega
    have hc := hq0Coeff i hid
    have hcoeff : R.coeff i = (Q : ℝ) * P.coeff i := by
      dsimp [R]
      rw [coeff_C_mul, coeff_polynomialTruncation_lt P (by omega)]
    rw [hcoeff] at hc
    have he : etaR * T ^ inverseExponent d = eta * T ^ (61 * Cexp) := by
      dsimp [etaR, Cexp]
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    rw [he] at hc
    exact hc.trans (div_le_div_of_nonneg_right hbudget61 (by positivity))

/-- Paper: a:weyl-inverse. The simultaneous inverse estimate holds in every degree with the
prescribed exponent. -/
theorem inverseEstimate_all (d : ℕ) : InverseEstimate d := by
  induction d with
  | zero => exact inverseEstimate_zero
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      exact inverseEstimate_one
    · exact inverseEstimate_succ (by omega) ih

/-- Paper: a:weyl-inverse. Full simultaneous approximation of every coefficient from a dense set of
nearly integral polynomial values. -/
theorem simultaneous_inverse (d : ℕ) (delta Y eta : ℝ)
    (hdelta : 0 < delta) (hdeltaSmall : delta ≤ 1 / 8)
    (hY : (delta ^ inverseExponent d)⁻¹ ≤ Y)
    (heta : 0 ≤ eta) (hetaUpper : eta ≤ delta ^ inverseExponent d)
    (P : ℝ[X]) (hP : P.natDegree ≤ d) (A : Finset ℤ)
    (hdense : delta * Y ≤ A.card)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ A, circleNorm (P.eval (n : ℝ)) ≤ eta) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (delta ^ inverseExponent d)⁻¹ ∧
      ∀ i ≤ d, circleNorm ((q : ℝ) * P.coeff i) ≤
        eta * (delta ^ inverseExponent d)⁻¹ / Y ^ i := by
  have hT : 8 ≤ delta⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hdelta).2
    linarith
  have hY' : (delta⁻¹) ^ inverseExponent d ≤ Y := by simpa only [inv_pow] using hY
  have heta' : eta ≤ ((delta⁻¹) ^ inverseExponent d)⁻¹ := by
    simpa only [inv_pow, inv_inv] using hetaUpper
  have hdense' : Y / delta⁻¹ ≤ A.card := by simpa [div_inv_eq_mul, mul_comm] using hdense
  have h := inverseEstimate_all d (delta⁻¹) Y eta hT hY' heta heta' P hP A hdense' hA hnear
  simpa only [inv_pow] using h

end GelfondSarnak
