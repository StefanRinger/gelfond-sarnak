module

public import GelfondSarnak.Geometry.ModulusSize
public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # Exact residue sizes in the multibase polynomial slope tests

The small and large cases use the actual prime-power return modulus. The
large case retains the greatest common divisor appearing in the paper.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.Transfer

open Filter TestGeometry Parameters

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The fourth-power grid restriction makes every
nearby marginal a small-residue test. -/
theorem polynomial_scalar_exponent_budget {s : ℕ} (hs : 2 ≤ s)
    {lambda separation epsilon : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (heps : epsilon ≤ testOmega s lambda separation ^ 4) :
    9 * epsilon + testAlpha s lambda < testRho s lambda / 2 ∧
      3 * testAlpha s lambda < testRho s lambda / 2 ∧
      4 * testAlpha s lambda < testRho s lambda := by
  obtain ⟨ho, honu, hnua, hor, ho1⟩ := testOmega_bounds hs hlambda hlambda1 hsep
  have hnu := (testNu_bounds hs hlambda hsep).2.1
  have ha := testAlpha_bounds hs hlambda hlambda1
  have hr := testRho_pos hs hlambda
  have hpow : testOmega s lambda separation ^ 4 ≤ testOmega s lambda separation := by
    have hsquare : testOmega s lambda separation ^ 2 ≤ testOmega s lambda separation := by nlinarith
    have hfour := mul_self_le_mul_self (sq_nonneg (testOmega s lambda separation)) hsquare
    nlinarith
  have he : epsilon ≤ testAlpha s lambda / 100 := heps.trans (hpow.trans (honu.trans hnu))
  constructor
  · linarith
  constructor <;> linarith

/-- Paper: b:mb-slopeleading. Every small residue has the stated power saving after division by the
literal rounded prime scale. -/
theorem eventually_small_polynomial_residue {p : ℕ} (hp : 2 ≤ p)
    {rho alpha : ℝ} (hrho : 0 < rho) (hgap : 3 * alpha < rho / 2) :
    ∀ᶠ N : ℝ in atTop, ∀ Delta : ℕ, (Delta : ℝ) ≤ N ^ (rho / 2) →
      (Delta : ℝ) / (p ^ primeScaleHeight p N rho : ℕ) ≤ N ^ (-3 * alpha) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le (p : ℝ) (show -(rho / 2) < -3 * alpha by linarith)]
    with N hN hpow
  intro Delta hDelta
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hppos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hRpos : (0 : ℝ) < (p ^ primeScaleHeight p N rho : ℕ) := by positivity
  have hR := (primeScale_bounds hp hN hrho.le).1
  calc
    (Delta : ℝ) / (p ^ primeScaleHeight p N rho : ℕ) ≤
        N ^ (rho / 2) / (N ^ rho / p) :=
      div_le_div₀ (by positivity) hDelta (by positivity) hR
    _ = (p : ℝ) * N ^ (-(rho / 2)) := by
      calc
        N ^ (rho / 2) / (N ^ rho / p) = (p : ℝ) * (N ^ (rho / 2) / N ^ rho) := by field_simp
        _ = _ := by
          rw [← Real.rpow_sub hNpos]
          congr 2
          ring
    _ ≤ _ := hpow

/-- Paper: b:mb-slopeleading. The rounded return modulus itself retains four alpha powers. -/
theorem eventually_primeScale_four_alpha {p : ℕ} (hp : 2 ≤ p)
    {rho alpha : ℝ} (hrho : 0 ≤ rho) (hgap : 4 * alpha < rho) :
    ∀ᶠ N : ℝ in atTop,
      N ^ (4 * alpha) ≤ (p ^ primeScaleHeight p N rho : ℕ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le (p : ℝ) hgap] with N hN hpow
  have hppos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h : N ^ (4 * alpha) ≤ N ^ rho / p :=
    (le_div_iff₀ hppos).mpr (by simpa only [mul_comm] using hpow)
  exact h.trans (primeScale_bounds hp hN hrho).1

/-- Paper: b:mb-slopeleading. The prime part of every power of the selected base is exactly the
corresponding real prime-proportion power. -/
theorem prime_part_power_eq_rpow {q p : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (k : ℕ) :
    ((p ^ (q ^ k).factorization p : ℕ) : ℝ) =
      ((q ^ k : ℕ) : ℝ) ^ primeProportion q p := by
  have hqpos : (0 : ℝ) < (q ^ k : ℕ) := by exact_mod_cast pow_pos (by omega : 0 < q) k
  have hppos : (0 : ℝ) < (p ^ (q ^ k).factorization p : ℕ) := by exact_mod_cast pow_pos hp.pos _
  apply Real.log_injOn_pos hppos (Real.rpow_pos_of_pos hqpos _)
  rw [Real.log_rpow hqpos]
  simpa only [Nat.cast_pow, Real.log_pow, mul_comm] using
    (log_power_mul_primeProportion hq k p).symm

/-- Paper: b:mb-slopeleading. A large selected-base residue contains strictly more than four alpha
powers in its distinguished prime part. -/
theorem large_polynomial_residue_prime_part {q p s : ℕ} (hq : 2 ≤ q)
    (hp : p.Prime) (hpdvd : p ∣ q) {N : ℝ} (hN : 0 < N) (k : ℕ)
    (hlarge : N ^ (testRho s (primeProportion q p) / 2) < (q ^ k : ℕ)) :
    N ^ (4 * testAlpha s (primeProportion q p)) <
      (p ^ (q ^ k).factorization p : ℕ) := by
  have hlambda := primeProportion_pos hq hp hpdvd
  rw [prime_part_power_eq_rpow hq hp]
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg hN.le _) hlarge hlambda
  rw [← Real.rpow_mul hN.le] at h
  convert h using 1
  congr 1
  unfold testAlpha
  ring

/-- Paper: b:mb-slopeleading. If both a prime-power modulus and the prime part of a residue exceed a
real scale, so does their exact gcd. -/
theorem prime_power_gcd_lower {p r Delta : ℕ} (hp : p.Prime) (hDelta : 0 < Delta)
    {scale : ℝ} (hR : scale ≤ (p ^ r : ℕ))
    (hpart : scale ≤ (p ^ Delta.factorization p : ℕ)) :
    scale ≤ (Nat.gcd (p ^ r) Delta : ℝ) := by
  by_cases hr : r ≤ Delta.factorization p
  · have hdvd := (hp.pow_dvd_iff_le_factorization hDelta.ne').mpr hr
    simpa only [Nat.gcd_eq_left hdvd] using hR
  · have hdvdR : p ^ Delta.factorization p ∣ p ^ r := pow_dvd_pow p (by omega)
    have hdvdDelta := (hp.pow_dvd_iff_le_factorization hDelta.ne').mpr (le_refl _)
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left Delta (pow_pos hp.pos _))
      (Nat.dvd_gcd hdvdR hdvdDelta)
    exact hpart.trans (by exact_mod_cast hle)

/-- Paper: b:mb-slopeleading. The gcd multiplier cancels the return modulus exactly, with no
rounding loss. -/
theorem gcd_multiplier_ratio {R Delta Deltastar : ℕ} (hR : 0 < R) :
    ((R / Nat.gcd R Delta : ℕ) : ℝ) * Deltastar / R =
      (Deltastar : ℝ) / Nat.gcd R Delta := by
  have hg : (0 : ℝ) < Nat.gcd R Delta := by exact_mod_cast Nat.gcd_pos_of_pos_left Delta hR
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [Nat.cast_div (Nat.gcd_dvd_left R Delta) hg.ne']
  field_simp

/-- Paper: b:mb-slopeleading. The exact gcd multiplier leaves at most `Q N^(-3 alpha)` of the target
residue. -/
theorem large_polynomial_residue_bound {R Delta Deltastar : ℕ} (hR : 0 < R)
    {N Q alpha : ℝ} (hN : 0 < N) (hQ : 0 ≤ Q)
    (hstar : (Deltastar : ℝ) ≤ Q * N ^ alpha)
    (hgcd : N ^ (4 * alpha) ≤ (Nat.gcd R Delta : ℝ)) :
    ((R / Nat.gcd R Delta : ℕ) : ℝ) * Deltastar / R ≤ Q * N ^ (-3 * alpha) := by
  rw [gcd_multiplier_ratio hR]
  calc
    (Deltastar : ℝ) / Nat.gcd R Delta ≤ Q * N ^ alpha / N ^ (4 * alpha) :=
      div_le_div₀ (by positivity) hstar (by positivity) hgcd
    _ = Q * N ^ (-3 * alpha) := by
      rw [mul_div_assoc, ← Real.rpow_sub hN]
      congr 2
      ring

/-- Paper: b:mb-slopeleading. Nearby selected-base marginal tests are always in the small case. -/
theorem marginal_polynomial_residue_small {N Q alpha rho epsilon : ℝ}
    (hN : 1 < N) (hQ : 0 ≤ Q) (hQsize : Q ≤ N ^ epsilon)
    (hgap : 9 * epsilon + alpha < rho / 2) {Delta Deltastar : ℕ}
    (hstar : (Deltastar : ℝ) ≤ Q * N ^ alpha)
    (hnear : (Delta : ℝ) ≤ Q ^ (8 : ℕ) * Deltastar) :
    (Delta : ℝ) < N ^ (rho / 2) := by
  have hNpos := zero_lt_one.trans hN
  calc
    (Delta : ℝ) ≤ Q ^ (8 : ℕ) * Deltastar := hnear
    _ ≤ Q ^ (8 : ℕ) * (Q * N ^ alpha) := mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = Q ^ (9 : ℕ) * N ^ alpha := by ring
    _ ≤ (N ^ epsilon) ^ (9 : ℕ) * N ^ alpha :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ hQsize _) (by positivity)
    _ = N ^ (9 * epsilon + alpha) := by
      rw [rpow_nat_power hNpos.le, ← Real.rpow_add hNpos]
      norm_num
      congr 1
      ring
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hN hgap

/-- Paper: b:mb-residue. The integral complement of the rational residue is bounded by the common
modulus itself. -/
theorem polynomial_integral_complement {D T R Delta M : ℕ} (hT : 0 < T) (hR : 0 < R)
    (hD : D ≤ M) (hDelta : Delta ≤ M)
    (hresidue : circleNorm ((D : ℝ) / T - (Delta : ℝ) / R) = 0) :
    ∃ c : ℤ, (D : ℝ) / T = c + (Delta : ℝ) / R ∧ |(c : ℝ)| ≤ M := by
  obtain ⟨c, hc⟩ := (circleNorm_eq_zero_iff _).mp hresidue
  have hDreal : (D : ℝ) / T ≤ M :=
    (div_le_self (by positivity) (by exact_mod_cast hT)).trans (by exact_mod_cast hD)
  have hdreal : (Delta : ℝ) / R ≤ M :=
    (div_le_self (by positivity) (by exact_mod_cast hR)).trans (by exact_mod_cast hDelta)
  refine ⟨c, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    nlinarith [div_nonneg (show (0 : ℝ) ≤ D by positivity) (show (0 : ℝ) ≤ T by positivity),
      div_nonneg (show (0 : ℝ) ≤ Delta by positivity) (show (0 : ℝ) ≤ R by positivity)]

end GelfondSarnak.Transfer
