module

public import GelfondSarnak.Transfer.PolynomialScalarResidues

@[expose] public section

/-! # Scalar geometry on the literal polynomial-transfer radices -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter TestGeometry Parameters Targets

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The three scalar cases hold simultaneously on
every actual lower radix, with the original selected target height. -/
theorem eventually_polynomial_actual_residue_cases {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon separation beta : ℝ} (hepsilon : 0 < epsilon)
    (hsep : 0 < separation) (hbeta : 0 ≤ beta)
    (heps : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) separation ^ 4)
    (hheight : fixed.heightScale fixed.reference.2.1 = beta +
      testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) :
    ∀ᶠ N : ℝ in atTop,
      let star := fixed.reference.2.1
      let Q := localRadix fixed epsilon N
      let rho := testRho shape.degree (primeProportion (shape.base star) p)
      let alpha := testAlpha shape.degree (primeProportion (shape.base star) p)
      let R := p ^ primeScaleHeight p N rho
      let M := polynomialBottomModuli fixed epsilon N
      let hstar := selectedHeight Q N alpha beta
      let Deltastar := M star / Q ^ hstar
      (Deltastar : ℝ) / R ≤ N ^ (-3 * alpha) ∧
      ∀ a h, h ≤ ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) →
        let Delta := polynomialBottomResidue M star a (localBaseRadix fixed epsilon N a ^ h)
        ((Delta : ℝ) ≤ N ^ (rho / 2) → (Delta : ℝ) / R ≤ N ^ (-3 * alpha)) ∧
        (N ^ (rho / 2) < (Delta : ℝ) →
          ((R / Nat.gcd R Delta : ℕ) : ℝ) * Deltastar / R ≤ (Q : ℝ) * N ^ (-3 * alpha)) ∧
        (hstar ≤ h + 8 → (Delta : ℝ) < N ^ (rho / 2)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_polynomial_selected_residue_cases (shape.base_ge_two _) hp hpdvd hs hsep hbeta heps]
    with N hN hgrid hcases
  let star := fixed.reference.2.1
  let q := shape.base star
  let k := actualRadixExponents shape.base star N epsilon star
  have hk : 0 < k := (hgrid star).2.2.2
  have hQeq : localRadix fixed epsilon N = q ^ k := by
    rw [← polynomialGrid_selected_radix fixed epsilon N, polynomialGrid_radix]
  have hQsize : ((q ^ k : ℕ) : ℝ) ≤ N ^ epsilon := (hgrid star).2.1
  have hh := hcases k hk hQsize
  dsimp only [star, q] at hQeq hQsize
  have hM : polynomialBottomModuli fixed epsilon N star =
      (q ^ k) ^ ceilingHeight (q ^ k) N
        (beta + testAlpha shape.degree (primeProportion q p)) := by
    dsimp only [polynomialBottomModuli, star, q]
    rw [hheight, polynomialGrid_selected_radix, hQeq]
  dsimp only [star, q] at hM
  dsimp only at hh ⊢
  refine ⟨?_, ?_⟩
  · simpa only [hQeq, hM] using hh.1
  · intro a h hbound
    by_cases ha : a = star
    · change a = fixed.reference.2.1 at ha
      subst a
      have hb : h ≤ ceilingHeight (q ^ k) N
          (beta + testAlpha shape.degree (primeProportion q p)) := by
        simpa only [hheight, polynomialGrid_selected_radix, hQeq] using hbound
      simpa only [polynomialBottomResidue, ite_true, hM, polynomialGrid_selected_radix, hQeq]
        using hh.2 h hb
    · change a ≠ fixed.reference.2.1 at ha
      have hzero : polynomialBottomResidue (polynomialBottomModuli fixed epsilon N)
          fixed.reference.2.1 a (localBaseRadix fixed epsilon N a ^ h) = 0 := by
        simp only [polynomialBottomResidue, if_neg ha]
      simp only [hzero, Nat.cast_zero, zero_div]
      refine ⟨fun _ => Real.rpow_nonneg (zero_lt_one.trans hN).le _, ?_, ?_⟩
      · intro hfalse
        exact False.elim (not_lt_of_ge (Real.rpow_nonneg (zero_lt_one.trans hN).le _) hfalse)
      · intro _
        exact Real.rpow_pos_of_pos (zero_lt_one.trans hN) _

/-- Paper: b:mb-residue. The literal radix data and their selected common inverse supply
every exact bounded integral complement. -/
theorem eventually_polynomial_actual_integral_complements {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon separation beta : ℝ} (hepsilon : 0 < epsilon)
    (hsep : 0 < separation) (hbeta : (1 / 10 : ℝ) ≤ beta)
    (heps : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) separation ^ 4)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop,
      let R := p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed epsilon N
      ∀ L : ℕ, 0 < L → Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 →
      (∀ a, a ≠ fixed.reference.2.1 → M a ∣ (L * bottomLCM M) / R) →
      ∀ a h, h ≤ ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a) →
      ∃ c : ℤ,
        (((L * bottomLCM M) / R : ℕ) : ℝ) / (localBaseRadix fixed epsilon N a ^ h : ℕ) =
          c + (polynomialBottomResidue M fixed.reference.2.1 a
            (localBaseRadix fixed epsilon N a ^ h) : ℝ) / R ∧
        |(c : ℝ)| ≤ (L * bottomLCM M : ℕ) := by
  let star := fixed.reference.2.1
  let lambda := primeProportion (shape.base star) p
  have hlambda : 0 < lambda := primeProportion_pos (shape.base_ge_two _) hp hpdvd
  have hlambda1 : lambda ≤ 1 := (primeProportion_bounds (shape.base_ge_two star) p).2
  have hrho := testRho_pos hs hlambda
  have ha := testAlpha_bounds hs hlambda hlambda1
  obtain ⟨hbudget, hsquare⟩ := common_prime_gap_budget hs hlambda hlambda1 hsep heps
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two star hepsilon]
    with N hN hgrid
  let k := actualRadixExponents shape.base star N epsilon
  let M := polynomialBottomModuli fixed epsilon N
  let r := primeScaleHeight p N (testRho shape.degree lambda)
  have hMpos (a) : 0 < M a := by
    apply pow_pos
    rw [polynomialGrid_radix]
    exact pow_pos (by have := shape.base_ge_two a; omega) _
  have hMeq := polynomialBottomModuli_eq fixed epsilon N _ _ beta hheight
  have hgap := rounded_modulus_prime_gaps shape.base k shape.base_ge_two
    (fun a => (hgrid a).2.2.2) star shape.degree hp hN hrho.le ha.1.le hbeta
    (fun a => (hgrid a).2.1) hbudget hsquare
  have hfactor : 2 * r ≤ (M star).factorization p := by
    simpa only [M, hMeq] using hgap.2.1
  have hRM : p ^ r ∣ M star :=
    (hp.pow_dvd_iff_le_factorization (hMpos star).ne').mpr (by omega)
  dsimp only
  intro L hL hmod hforeign a h hbound
  apply polynomial_bottom_integral_complement M hMpos star a hL (pow_pos hp.pos _)
    (pow_pos (by rw [polynomialGrid_radix]; exact pow_pos (by have := shape.base_ge_two a; omega) _) _)
    hRM (pow_dvd_pow _ hbound) hmod hforeign

end GelfondSarnak.Transfer
