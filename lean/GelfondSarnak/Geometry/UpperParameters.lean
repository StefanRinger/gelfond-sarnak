module

public import GelfondSarnak.Geometry.UpperAsymptotic
public import GelfondSarnak.Geometry.Parameters

@[expose] public section

/-! # The prescribed geometry parameters discharge every upper-test Fourier budget -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:mb-parameters. The degree constant is at least one. -/
theorem degreeConstant_ge_one {s : ℕ} (hs : 2 ≤ s) : 1 ≤ degreeConstant s := by
  have hsreal : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hsreal
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  unfold degreeConstant
  nlinarith

/-- Paper: b:mb-parameters. The common-modulus exponent has a margin independent of the number of
bases. -/
theorem modulusConstant_lower (t : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    10 * (degreeConstant s + 2) ≤ modulusConstant t s := by
  have hC := degreeConstant_ge_one hs
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  unfold modulusConstant
  nlinarith

/-- Paper: b:mb-upper. The simultaneous test exponent leaves much more than the required Weyl power.
-/
theorem testNu_weyl_margin {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hsep : 0 < separation) :
    20 * testNu s lambda separation * ((2 ^ (s - 1) : ℕ) : ℝ) < testRho s lambda / 10 := by
  obtain ⟨hnu0, hnua, hnusep, hnurho⟩ := testNu_bounds hs hlambda hsep
  have hmul := (le_div_iff₀ (by positivity : 0 < (10000 : ℝ) * 2 ^ s)).mp hnurho
  have hp : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hp] at hmul
  have hrho := testRho_pos hs hlambda
  push_cast
  nlinarith only [hmul, hrho]

/-- Paper: b:mb-upper. Every explicit exponent margin used in the upper-test count follows from the
fixed formulas. -/
theorem upper_parameter_budgets (t : ℕ) {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    let rho := testRho s lambda
    let nu := testNu s lambda separation
    let C := degreeConstant s
    let K := 5000 * modulusConstant t s
    5 * nu ≤ 1 / 2 ∧
      20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < rho / 10 ∧
      20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < K - rho / 10 ∧
      20 * nu * ((2 ^ (s - 1) : ℕ) : ℝ) < K - 2 * C ∧
      10 * nu + (s - 1 : ℕ) * rho / 10 - (s : ℝ) * rho / 2 < 0 := by
  dsimp only
  have hrho := testRho_pos hs hlambda
  have hrhosmall := testRho_small hs hlambda hlambda1
  obtain ⟨ha0, ha⟩ := testAlpha_bounds hs hlambda hlambda1
  obtain ⟨hn0, hna, hns, hnr⟩ := testNu_bounds hs hlambda hsep
  have hfirst := testNu_weyl_margin hs hlambda hsep
  have hC := degreeConstant_ge_one hs
  have hK := modulusConstant_lower t hs
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨by nlinarith, hfirst, by nlinarith, by nlinarith, ?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  nlinarith

/-- Paper: b:mb-upper. The paper's exact degree, frequency, and prime scales give the stated
per-test power saving. -/
theorem eventual_typeII_moderate_count (t : ℕ) {s : ℕ} (hs : 2 ≤ s)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (L : ℕ) (A : ℤ) (a c : ℝ),
      N ^ (5000 * modulusConstant t s) ≤ L →
      N ^ (-2 * degreeConstant s) ≤ |a| →
      |a| ≤ N ^ (-((s : ℝ) * testRho s lambda / 2)) →
      ((Finset.univ.filter (fun p : Fin L =>
        circleNorm (a * (((A + (p.val : ℤ) : ℤ) : ℝ)) ^ s + c) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) / L ≤
          7 * N ^ (-5 * testNu s lambda separation) := by
  obtain ⟨hsmall, hfirst, hsecond, hthird, hmultiplier⟩ := upper_parameter_budgets t hs hlambda hlambda1 hsep
  exact eventual_moderate_monomial_count hs (testRho_pos hs hlambda)
    (testNu_bounds hs hlambda hsep).1 hsmall hfirst hsecond hthird hmultiplier

end GelfondSarnak.TestGeometry
