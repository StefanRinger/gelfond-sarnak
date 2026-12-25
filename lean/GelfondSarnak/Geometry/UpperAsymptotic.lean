module

public import GelfondSarnak.Geometry.UpperBudgets

@[expose] public section

/-! # The uniform power-saving exceptional count for moderate monomial phases -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:mb-upper. The Fejér cutoff produces exactly a fifth-power loss in the test exponent. -/
theorem upper_arc_error_bound {N nu : ℝ} (hN : 1 ≤ N) (hnu : 0 ≤ nu)
    (hsmall : 5 * nu ≤ 1 / 2) {F : ℕ}
    (hFhalf : N ^ (10 * nu) / 2 ≤ (F : ℝ)) (hFupper : (F : ℝ) ≤ N ^ (10 * nu)) :
    2 * N ^ (-(1 / 2 : ℝ)) + 2 / Real.sqrt F + (F : ℝ) * N ^ (-20 * nu) ≤
      7 * N ^ (-5 * nu) := by
  have hNpos := zero_lt_one.trans_le hN
  have hfirst : 2 * N ^ (-(1 / 2 : ℝ)) ≤ 2 * N ^ (-5 * nu) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by norm_num)
  have hUpos : 0 < N ^ (5 * nu) := Real.rpow_pos_of_pos hNpos _
  have hU2 : (N ^ (5 * nu)) ^ 2 = N ^ (10 * nu) := by
    rw [Parameters.rpow_nat_power hNpos.le]
    congr 1
    norm_num
    ring
  have hsqrt0 : 0 ≤ Real.sqrt F := Real.sqrt_nonneg _
  have hsqrtSq := Real.sq_sqrt (show (0 : ℝ) ≤ F by positivity)
  have hsqrtlower : N ^ (5 * nu) / 2 ≤ Real.sqrt F := by nlinarith
  have hsecond : 2 / Real.sqrt F ≤ 4 * N ^ (-5 * nu) := by
    calc
      _ ≤ 2 / (N ^ (5 * nu) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtlower
      _ = 4 * N ^ (-5 * nu) := by
        rw [show -5 * nu = -(5 * nu) by ring, Real.rpow_neg hNpos.le]
        ring
  have hthird : (F : ℝ) * N ^ (-20 * nu) ≤ N ^ (-5 * nu) := by
    calc
      _ ≤ N ^ (10 * nu) * N ^ (-20 * nu) :=
        mul_le_mul_of_nonneg_right hFupper (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-10 * nu) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  linarith

/-- Paper: b:mb-upper. Every moderate monomial has at most `7 N^(-5ν)` bad mass, uniformly in its
coefficient, its constant term, and the interval origin. -/
theorem eventual_moderate_monomial_count {s : ℕ} (hs : 2 ≤ s) {rho nu C K : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hsmall : 5 * nu ≤ 1 / 2)
    (hfirst : 20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < rho / 10)
    (hsecond : 20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < K - rho / 10)
    (hthird : 20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < K - 2 * C)
    (hmultiplier : 10 * nu + (s - 1 : ℕ) * rho / 10 - (s : ℝ) * rho / 2 < 0) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ K ≤ L → N ^ (-2 * C) ≤ |a| → |a| ≤ N ^ (-((s : ℝ) * rho / 2)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + (p.val : ℤ) : ℤ) : ℝ)) ^ s + c) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) / L ≤
          7 * N ^ (-5 * nu) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_floor_rpow_bounds (by positivity : 0 < rho / 10),
    Parameters.eventually_floor_rpow_bounds (by positivity : 0 < 10 * nu),
    eventual_upper_weyl_error s hrho hfirst hsecond hthird,
    eventual_upper_multiplier_budget s hmultiplier]
      with N hN hB hF herror hbudget
  intro L A a c hL hlower hupper
  have hNpos := zero_lt_one.trans_le hN
  have hLpos : 0 < L := by
    have h := (Real.rpow_pos_of_pos hNpos K).trans_le hL
    exact_mod_cast h
  have h := monomial_small_arc_count (delta := N ^ (-(1 / 2 : ℝ))) hs hB.1 hLpos hF.1 A c
    (Real.rpow_pos_of_pos hNpos (-2 * C)) (Real.rpow_nonneg hNpos.le (-20 * nu))
    (Real.rpow_nonneg hNpos.le (-(1 / 2 : ℝ))) hlower hupper hbudget (herror L hL)
  exact h.trans (upper_arc_error_bound hN hnu.le hsmall hF.2.1 hF.2.2)

end GelfondSarnak.TestGeometry
