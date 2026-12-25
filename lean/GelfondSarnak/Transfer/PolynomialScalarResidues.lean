module

public import GelfondSarnak.Transfer.PolynomialScalarGeometry
public import GelfondSarnak.Transfer.PolynomialGridChoice

@[expose] public section

/-! # The three scalar-residue cases on the actual rounded lower grids -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter TestGeometry Parameters Targets

/-- Paper: b:mb-residue. The literal selected or foreign lower residue. -/
def polynomialBottomResidue {ι : Type*} (M : ι → ℕ) (star a : ι) (T : ℕ) : ℕ :=
  if a = star then M star / T else 0

/-- Paper: b:mb-residue. The exact common-modulus construction supplies bounded integral complements
for every lower window. -/
theorem polynomial_bottom_integral_complement {ι : Type*} [Fintype ι]
    (M : ι → ℕ) (hM : ∀ a, 0 < M a) (star a : ι) {L R T : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hT : 0 < T) (hRM : R ∣ M star)
    (hTM : T ∣ M a) (hmod : Nat.ModEq R (L * (bottomLCM M / M star)) 1)
    (hforeign : ∀ a, a ≠ star → M a ∣ (L * bottomLCM M) / R) :
    ∃ c : ℤ,
      (((L * bottomLCM M) / R : ℕ) : ℝ) / T =
        c + (polynomialBottomResidue M star a T : ℝ) / R ∧
      |(c : ℝ)| ≤ (L * bottomLCM M : ℕ) := by
  have hM0 : 0 < L * bottomLCM M := Nat.mul_pos hL (bottomLCM_pos M hM)
  have hDelta : polynomialBottomResidue M star a T ≤ L * bottomLCM M := by
    unfold polynomialBottomResidue
    split_ifs
    · exact (Nat.div_le_self _ _).trans
        (Nat.le_of_dvd hM0 ((bottom_dvd_lcm M star).trans (dvd_mul_left _ _)))
    · omega
  apply polynomial_integral_complement hT hR (Nat.div_le_self _ _) hDelta
  by_cases ha : a = star
  · subst a
    simpa only [polynomialBottomResidue, ite_true] using
      selected_lcm_step_residue M hM star hR hL hT hRM hTM hmod
  · simp only [polynomialBottomResidue, if_neg ha, Nat.cast_zero, zero_div, sub_zero]
    exact foreign_step_residue hT hTM (hforeign a ha)

/-- Paper: b:mb-slopeleading. Natural nearby heights give the exact `Q^8` residue comparison,
including the endpoint heights. -/
theorem polynomial_nearby_residue_bound {Q H hstar h : ℕ} (hQ : 1 ≤ Q)
    (hstarLe : hstar ≤ H) (hh : h ≤ H) (hnear : hstar ≤ h + 8) :
    Q ^ H / Q ^ h ≤ Q ^ 8 * (Q ^ H / Q ^ hstar) := by
  rw [Nat.pow_div hh (by omega), Nat.pow_div hstarLe (by omega), ← pow_add]
  exact Nat.pow_le_pow_right hQ (by omega)

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. One threshold controls the actual target residue
and every small, large, or marginal lower-window residue on the original rounded selected-base grid.
-/
theorem eventually_polynomial_selected_residue_cases {q p s : ℕ} (hq : 2 ≤ q)
    (hp : p.Prime) (hpdvd : p ∣ q) (hs : 2 ≤ s)
    {epsilon separation beta : ℝ} (hsep : 0 < separation) (hbeta : 0 ≤ beta)
    (heps : epsilon ≤ testOmega s (primeProportion q p) separation ^ 4) :
    ∀ᶠ N : ℝ in atTop, ∀ k : ℕ, 0 < k →
      ((q ^ k : ℕ) : ℝ) ≤ N ^ epsilon →
      let Q := q ^ k
      let rho := testRho s (primeProportion q p)
      let alpha := testAlpha s (primeProportion q p)
      let R := p ^ primeScaleHeight p N rho
      let H := ceilingHeight Q N (beta + alpha)
      let hstar := selectedHeight Q N alpha beta
      let Deltastar := Q ^ H / Q ^ hstar
      (Deltastar : ℝ) / R ≤ N ^ (-3 * alpha) ∧
      ∀ h : ℕ, h ≤ H →
        let Delta := Q ^ H / Q ^ h
        ((Delta : ℝ) ≤ N ^ (rho / 2) → (Delta : ℝ) / R ≤ N ^ (-3 * alpha)) ∧
        (N ^ (rho / 2) < (Delta : ℝ) →
          ((R / Nat.gcd R Delta : ℕ) : ℝ) * Deltastar / R ≤ (Q : ℝ) * N ^ (-3 * alpha)) ∧
        (hstar ≤ h + 8 → (Delta : ℝ) < N ^ (rho / 2)) := by
  let lambda := primeProportion q p
  let rho := testRho s lambda
  let alpha := testAlpha s lambda
  have hlambda : 0 < lambda := primeProportion_pos hq hp hpdvd
  have hlambda1 : lambda ≤ 1 := (primeProportion_bounds hq p).2
  have hrho : 0 < rho := testRho_pos hs hlambda
  have ha := testAlpha_bounds hs hlambda hlambda1
  obtain ⟨hmarginal, hsmall, hlarge⟩ := polynomial_scalar_exponent_budget hs hlambda hlambda1 hsep heps
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_small_polynomial_residue hp.two_le hrho hsmall,
    eventually_primeScale_four_alpha hp.two_le hrho.le hlarge] with N hN hsmallN hlargeN
  intro k hk hQsize
  dsimp only
  let Q := q ^ k
  let R := p ^ primeScaleHeight p N rho
  let H := ceilingHeight Q N (beta + alpha)
  let hstar := selectedHeight Q N alpha beta
  let Deltastar := Q ^ H / Q ^ hstar
  have hQ : 2 ≤ Q := hq.trans (Nat.le_self_pow hk.ne' q)
  have hQpos : 0 < Q := by omega
  have hQreal : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hR : 0 < R := pow_pos hp.pos _
  have hstarLe : hstar ≤ H := Nat.sub_le _ _
  have hstarBound : (Deltastar : ℝ) ≤ (Q : ℝ) * N ^ alpha :=
    (selected_modulus_ratio_bounds hQ hN.le ha.1.le hbeta).2
  have hmarginalN (h : ℕ) (hh : h ≤ H) (hnear : hstar ≤ h + 8) :
      ((Q ^ H / Q ^ h : ℕ) : ℝ) < N ^ (rho / 2) := by
    apply marginal_polynomial_residue_small hN hQreal hQsize hmarginal hstarBound
    exact_mod_cast polynomial_nearby_residue_bound (by omega : 1 ≤ Q) hstarLe hh hnear
  refine ⟨hsmallN Deltastar (hmarginalN hstar hstarLe (by omega)).le, ?_⟩
  intro h hh
  refine ⟨hsmallN _, ?_, hmarginalN h hh⟩
  intro hlargeDelta
  have hDeltaEq : Q ^ H / Q ^ h = q ^ (k * (H - h)) := by
    rw [Nat.pow_div hh hQpos]
    exact (pow_mul q k (H - h)).symm
  have hDeltaPos : 0 < Q ^ H / Q ^ h := by rw [hDeltaEq]; exact pow_pos (by omega) _
  have hpart : N ^ (4 * alpha) < (p ^ (Q ^ H / Q ^ h).factorization p : ℕ) := by
    rw [hDeltaEq]
    apply large_polynomial_residue_prime_part hq hp hpdvd (zero_lt_one.trans hN)
    change N ^ (rho / 2) < ((Q ^ H / Q ^ h : ℕ) : ℝ) at hlargeDelta
    rw [hDeltaEq] at hlargeDelta
    exact hlargeDelta
  have hgcd := prime_power_gcd_lower hp hDeltaPos hlargeN hpart.le
  exact large_polynomial_residue_bound hR (zero_lt_one.trans hN) hQreal hstarBound hgcd

/-- Paper: b:mb-slopeleading. A foreign residue is always small and its rational part is identically
zero. -/
theorem polynomial_foreign_residue_small {ι : Type*} (M : ι → ℕ) (star a : ι)
    (ha : a ≠ star) (T R : ℕ) {N rho alpha : ℝ} (hN : 0 ≤ N) :
    (polynomialBottomResidue M star a T : ℝ) ≤ N ^ (rho / 2) ∧
      (polynomialBottomResidue M star a T : ℝ) / R ≤ N ^ (-3 * alpha) := by
  simp only [polynomialBottomResidue, if_neg ha, Nat.cast_zero, zero_div]
  exact ⟨Real.rpow_nonneg hN _, Real.rpow_nonneg hN _⟩

end GelfondSarnak.Transfer
