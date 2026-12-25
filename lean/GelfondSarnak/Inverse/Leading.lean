module

public import GelfondSarnak.Inverse.Statement
public import GelfondSarnak.Inverse.Linear
public import GelfondSarnak.Inverse.Polynomial
public import GelfondSarnak.Inverse.Pigeonhole

@[expose] public section

/-! # The leading coefficient step of the inverse induction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open Polynomial

/-- Paper: a:weyl-inverse. The previous-degree estimate yields the prescribed leading-coefficient
multiplier. -/
theorem inverse_leading_coefficient {d : ℕ} (hd : 1 ≤ d) (hprevious : InverseEstimate d)
    (T Y eta : ℝ) (hT : 8 ≤ T) (hY : T ^ (100 * inverseExponent d) ≤ Y)
    (heta : 0 ≤ eta) (hetaUpper : eta ≤ (T ^ (100 * inverseExponent d))⁻¹)
    (P : ℝ[X]) (hP : P.natDegree ≤ d + 1) (A : Finset ℤ) (hdense : Y / T ≤ A.card)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ A, circleNorm (P.eval (n : ℝ)) ≤ eta) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ T ^ (56 * inverseExponent d) ∧
      circleNorm ((Q : ℝ) * P.coeff (d + 1)) ≤
        eta * T ^ (55 * inverseExponent d) / Y ^ (d + 1) := by
  classical
  let Cexp := inverseExponent d
  have hC : 100 ≤ Cexp := inverseExponent_ge d
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hY1 : 1 ≤ Y := (one_le_pow₀ hT1).trans hY
  have hY0 : 0 < Y := by linarith
  have hY10 : T ^ 10 ≤ Y := (pow_le_pow_right₀ hT1 (by dsimp [Cexp] at hC; omega)).trans hY
  have hthree : 3 * T ≤ Y := by
    have hh := linear_inverse_numerics T Y 0 hT hY10 (by norm_num) (by positivity)
    have hfour := hh.2.2.2.2.2.1
    linarith
  let H := (positiveDifferences A).filter (fun h => Y / T ^ 4 ≤ (differenceFiber A h).card)
  have hHcard : Y / T ^ 4 ≤ (H.card : ℝ) := many_popular_differences A T Y hT hthree hdense hA
  have hHne : H.Nonempty := Finset.card_pos.1 (by
    have hp : (0 : ℝ) < H.card := (by positivity : 0 < Y / T ^ 4).trans_le hHcard
    exact_mod_cast hp)
  have hHbounds (h : ℤ) (hh : h ∈ H) : 0 < h ∧ (h : ℝ) ≤ 2 * Y :=
    positiveDifference_bounds A Y hA (Finset.mem_filter.1 hh).1
  have hT4 : 8 ≤ T ^ 4 := eight_le_scale_pow hT (by norm_num)
  have hYprev : (T ^ 4) ^ inverseExponent d ≤ Y := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hT1 (by omega)).trans hY
  have hCtwo : (2 : ℝ) ≤ T ^ Cexp := by
    have hh := eight_le_scale_pow hT (by omega : 1 ≤ Cexp)
    linarith
  have hetaPrev : 2 * eta ≤ ((T ^ 4) ^ inverseExponent d)⁻¹ := by
    have hscale := scaled_noise_budget hT1 hetaUpper (b := Cexp) (c := 4 * Cexp) (by dsimp [Cexp]; omega)
    have htwo : 2 * eta ≤ eta * T ^ Cexp := by
      nlinarith [mul_le_mul_of_nonneg_left hCtwo heta]
    simpa only [← pow_mul, Cexp] using htwo.trans hscale
  have herrorJoin : 2 * eta * T ^ (4 * Cexp) ≤ eta * T ^ (5 * Cexp) := by
    have hh := mul_le_mul_of_nonneg_left hCtwo (by positivity : 0 ≤ eta * T ^ (4 * Cexp))
    have he : eta * T ^ (4 * Cexp) * T ^ Cexp = eta * T ^ (5 * Cexp) := by
      rw [mul_assoc, ← pow_add, show 4 * Cexp + Cexp = 5 * Cexp by omega]
    rw [he] at hh
    nlinarith
  have hforall : ∀ h : ℤ, ∃ q : ℕ, h ∈ H →
      1 ≤ q ∧ (q : ℝ) ≤ T ^ (4 * Cexp) ∧
        circleNorm ((q : ℝ) * (d + 1 : ℕ) * P.coeff (d + 1) * h) ≤
          eta * T ^ (5 * Cexp) / Y ^ d := by
    intro h
    by_cases hh : h ∈ H
    · have hDiffDeg := natDegree_polynomialDifference_le P h hP
      have hDiffDense := (Finset.mem_filter.1 hh).2
      obtain ⟨q, hq1, hqBound, hqCoeffs⟩ := hprevious (T ^ 4) Y (2 * eta) hT4 hYprev
        (by positivity) hetaPrev (polynomialDifference h P) hDiffDeg (differenceFiber A h) hDiffDense
        (fun n hn => hA n (Finset.mem_filter.1 hn).1)
        (fun n hn => polynomialDifference_near P A eta hnear h n hn)
      have hc := hqCoeffs d le_rfl
      rw [coeff_polynomialDifference_top P h hP] at hc
      have he : (q : ℝ) * (-((d + 1 : ℕ) : ℝ) * h * P.coeff (d + 1)) =
          -((q : ℝ) * (d + 1 : ℕ) * P.coeff (d + 1) * h) := by ring
      rw [he, circleNorm_neg] at hc
      refine ⟨q, fun _ => ⟨hq1, ?_, ?_⟩⟩
      · simpa only [← pow_mul, Cexp] using hqBound
      · have hb := div_le_div_of_nonneg_right herrorJoin (by positivity : 0 ≤ Y ^ d)
        rw [← pow_mul] at hc
        exact hc.trans hb
    · exact ⟨1, fun h => (hh h).elim⟩
  choose q hq using hforall
  have hQbudget : 1 ≤ T ^ (4 * Cexp) := one_le_pow₀ hT1
  have hmass : T ^ (4 * Cexp) * (Y / T ^ (5 * Cexp)) ≤ (H.card : ℝ) :=
    (common_fiber_density_budget hT1 hY0.le (by omega : 4 ≤ Cexp)).trans hHcard
  obtain ⟨q0, hq01, hq0Bound, hq0Fiber⟩ := exists_common_bounded_value H hHne q
    (T ^ (4 * Cexp)) (Y / T ^ (5 * Cexp)) hQbudget (by positivity)
    (fun h hh => ⟨(hq h hh).1, (hq h hh).2.1⟩) hmass
  let H0 := H.filter (fun h => q h = q0)
  let eps := eta * T ^ (5 * Cexp) / Y ^ d
  have hS : 8 ≤ T ^ (5 * Cexp) := eight_le_scale_pow hT (by omega)
  have hS10 : (T ^ (5 * Cexp)) ^ 10 = T ^ (50 * Cexp) := by rw [← pow_mul]; congr 1 <;> omega
  have hYlinear : (T ^ (5 * Cexp)) ^ 10 ≤ Y := by
    rw [hS10]
    exact (pow_le_pow_right₀ hT1 (by dsimp [Cexp]; omega)).trans hY
  have heps0 : 0 ≤ eps := by dsimp [eps]; positivity
  have hepsDrop : eps ≤ eta * T ^ (5 * Cexp) := by
    apply (div_le_iff₀ (pow_pos hY0 d)).2
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hY1)
  have hepsUpper : eps ≤ ((T ^ (5 * Cexp)) ^ 10)⁻¹ := by
    rw [hS10]
    exact hepsDrop.trans (scaled_noise_budget hT1 hetaUpper (by dsimp [Cexp]; omega))
  obtain ⟨r, hr1, hrBound, hrSlope, hrConst⟩ := linear_inverse_budget H0 (T ^ (5 * Cexp)) Y eps
    ((q0 : ℝ) * (d + 1 : ℕ) * P.coeff (d + 1)) 0 hS hYlinear heps0 hepsUpper hq0Fiber
    (fun h hh => by
      have hb := hHbounds h (Finset.mem_filter.1 hh).1
      exact ⟨by exact_mod_cast hb.1.le, hb.2⟩)
    (fun h hh => by
      obtain ⟨hhH, hqeq⟩ := Finset.mem_filter.1 hh
      have hhq := (hq h hhH).2.2
      rw [hqeq] at hhq
      simpa only [add_zero] using hhq)
  rw [hS10] at hrBound hrSlope
  let Q := r * q0 * (d + 1)
  have hQ1 : 1 ≤ Q := by dsimp [Q]; exact Nat.mul_pos (Nat.mul_pos hr1 hq01) (by omega)
  have hdegree := (degree_factors_le_budget hT d).1
  have hQ55 : (Q : ℝ) ≤ T ^ (55 * Cexp) := by
    have hp := mul_le_mul hrBound hq0Bound (Nat.cast_nonneg q0) (by positivity : 0 ≤ T ^ (50 * Cexp))
    have hp' := mul_le_mul hp hdegree (Nat.cast_nonneg (d + 1)) (by positivity : 0 ≤ T ^ (50 * Cexp) * T ^ (4 * Cexp))
    have he : T ^ (50 * Cexp) * T ^ (4 * Cexp) * T ^ Cexp = T ^ (55 * Cexp) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    dsimp [Cexp] at hp' he ⊢
    simpa only [Q, Nat.cast_mul, he] using hp'
  have hQphase : (Q : ℝ) * P.coeff (d + 1) =
      (r : ℝ) * ((q0 : ℝ) * (d + 1 : ℕ) * P.coeff (d + 1)) := by dsimp [Q]; push_cast; ring
  refine ⟨Q, hQ1, hQ55.trans (pow_le_pow_right₀ hT1 (by omega)), ?_⟩
  rw [hQphase]
  calc
    circleNorm ((r : ℝ) * ((q0 : ℝ) * (d + 1 : ℕ) * P.coeff (d + 1))) ≤
        eps * T ^ (50 * Cexp) / Y := hrSlope
    _ = eta * T ^ (55 * Cexp) / Y ^ (d + 1) := by
      dsimp [eps]
      rw [pow_succ]
      have he : T ^ (5 * Cexp) * T ^ (50 * Cexp) = T ^ (55 * Cexp) := by
        rw [← pow_add]
        congr 1
        omega
      field_simp
      nlinarith [he]

end GelfondSarnak
