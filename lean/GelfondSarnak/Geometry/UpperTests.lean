module

public import GelfondSarnak.Geometry.UpperGeometry

@[expose] public section

/-! # The actual Type-I and Type-II upper mixed tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:mb-upper. The selected and foreign modulus scales are separated by a fixed numerical
margin. -/
theorem minimum_modulus_exponent_budget {s : ℕ} (hs : 2 ≤ s) {lambda beta epsilon : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hb : (1 / 10 : ℝ) ≤ beta)
    (heps : epsilon ≤ 1 / 1000) :
    2 * (s : ℝ) * testRho s lambda ≤ beta - epsilon ∧
      2 * (s : ℝ) * testRho s lambda ≤ beta + testAlpha s lambda := by
  have hrho := testRho_pos hs hlambda
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  have heq := testRho_identity hs lambda
  constructor <;> nlinarith

section FixedBases

variable {ι : Type*} [Fintype ι]
variable (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
variable (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
variable {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star)
variable {A : ℝ} (hA : 0 < A)

include hq hindep hs hp hpdvd hA

/-- Paper: b:mb-upper. The Type-I root tests are proved for every actual upper modulus and every
admissible multiplier coefficient, with one common threshold. -/
theorem eventual_typeI_upper_tests :
    ∀ᶠ N : ℝ in atTop, ∀ (k : ι → ℕ) (epsilon : ℝ),
      (∀ i, 0 < k i) → epsilon ≤ 1 / 1000 →
      (∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) →
      ∀ (i : ι) (h : ℕ) (coefficient : ℝ) (u v : ℤ),
      ceilingHeight (q i ^ k i) N
        (bottomExponent star s (testRho s (primeProportion (q star) p))
          (testAlpha s (primeProportion (q star) p)) (1 / 10) i) ≤ h →
      A ≤ coefficient → coefficient ≤ N ^ (testAlpha s (primeProportion (q star) p) / 1000) →
      v ≠ 0 → |(u : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      |(v : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm
        (coefficient * ((p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)) : ℕ) : ℝ) ^ s *
          ((u : ℝ) / ((q i ^ k i) ^ h : ℕ) +
            (v : ℝ) / selectedTargetModulus (q star) (k star) N
              (testAlpha s (primeProportion (q star) p)) (1 / 10))) := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hsep := baseSeparation_pos q hq star hindep
  have hrho := testRho_pos hs hlambda
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_typeI_scaled_root_test hs hlambda hlambda1 hsep
      (show (0 : ℝ) < p by exact_mod_cast hp.pos) hA] with N hN hroot
  intro k epsilon hk heps hgrid i h coefficient u v hh hcoefficientLow hcoefficientHigh hv hu hvbound
  let T := selectedTargetModulus (q star) (k star) N (testAlpha s (primeProportion (q star) p)) (1 / 10)
  have hP : 0 < (q i ^ k i) ^ h := pow_pos (pow_pos (by have := hq i; omega) _) _
  have hT : 0 < T := selectedTargetModulus_pos (hq star) _ _ _ _
  obtain ⟨hminimum, hselected⟩ := minimum_modulus_exponent_budget hs hlambda hlambda1
    (show (1 / 10 : ℝ) ≤ 1 / 10 from le_rfl) heps
  have hTmin : N ^ (2 * (s : ℝ) * testRho s (primeProportion (q star) p)) ≤ (T : ℝ) :=
    selectedTargetModulus_minimum (hq star) (hk star) hN.le halpha.le (by norm_num) (hgrid star) hminimum
  have hPmin : N ^ (2 * (s : ℝ) * testRho s (primeProportion (q star) p)) ≤ ((q i ^ k i) ^ h : ℕ) :=
    (bottomModuli_minimum q k hq hk star s hN.le hrho.le hselected i).trans
      (by exact_mod_cast bottomModuli_le_upper q k hq star s N _ _ (1 / 10) i hh)
  have hTupper : (T : ℝ) ≤ N ^ (101 / 1000 : ℝ) :=
    (selectedTargetModulus_upper (hq star) (hk star) hN.le halpha.le (by norm_num) (hgrid star)).trans
      (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  have hR := primeScale_bounds hp.two_le hN.le hrho.le
  have hne := upper_numerator_ne_zero q k hq hk star hindep hs hp hpdvd hN
    (show (1 / 10 : ℝ) ≤ 1 / 10 from le_rfl) heps hgrid i hh hv hu hvbound
  exact hroot _ _ _ coefficient u v hP hT hcoefficientLow hcoefficientHigh hR.1 hR.2
    hTupper hPmin hTmin hv hu hvbound hne

/-- Paper: b:mb-moderatecoefficient. The actual Type-II upper coefficient belongs to the moderate
range before any choice of interval origin. -/
theorem eventual_typeII_upper_coefficients :
    ∀ᶠ N : ℝ in atTop, ∀ (k : ι → ℕ) (epsilon : ℝ),
      (∀ i, 0 < k i) → epsilon ≤ 1 / 1000 →
      epsilon ≤ testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4 →
      (∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) →
      A ≤ N ^ (testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4) →
      ∀ (i : ι) (h : ℕ) (u v : ℤ),
      ceilingHeight (q i ^ k i) N
        (bottomExponent star s (testRho s (primeProportion (q star) p))
          (testAlpha s (primeProportion (q star) p)) (degreeConstant s) i) ≤ h →
      v ≠ 0 → |(u : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      |(v : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      let a := A * ((p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)) : ℕ) : ℝ) ^ s *
        ((u : ℝ) / ((q i ^ k i) ^ h : ℕ) +
          (v : ℝ) / selectedTargetModulus (q star) (k star) N
            (testAlpha s (primeProportion (q star) p)) (degreeConstant s))
      N ^ (-2 * degreeConstant s) ≤ |a| ∧ |a| ≤ N ^ (-((s : ℝ) * testRho s (primeProportion (q star) p) / 2)) := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hsep := baseSeparation_pos q hq star hindep
  have hrho := testRho_pos hs hlambda
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  have hC : (1 / 10 : ℝ) ≤ degreeConstant s := (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hs)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_typeII_scaled_coefficients hs hlambda hlambda1 hsep
      (show (0 : ℝ) < p by exact_mod_cast hp.pos) hA] with N hN hcoeff
  intro k epsilon hk heps hepsomega hgrid hAscale i h u v hh hv hu hvbound
  dsimp only
  let T := selectedTargetModulus (q star) (k star) N (testAlpha s (primeProportion (q star) p)) (degreeConstant s)
  have hP : 0 < (q i ^ k i) ^ h := pow_pos (pow_pos (by have := hq i; omega) _) _
  have hT : 0 < T := selectedTargetModulus_pos (hq star) _ _ _ _
  obtain ⟨hminimum, hselected⟩ := minimum_modulus_exponent_budget hs hlambda hlambda1 hC heps
  have hTmin : N ^ (2 * (s : ℝ) * testRho s (primeProportion (q star) p)) ≤ (T : ℝ) :=
    selectedTargetModulus_minimum (hq star) (hk star) hN.le halpha.le (by linarith) (hgrid star) hminimum
  have hPmin : N ^ (2 * (s : ℝ) * testRho s (primeProportion (q star) p)) ≤ ((q i ^ k i) ^ h : ℕ) :=
    (bottomModuli_minimum q k hq hk star s hN.le hrho.le hselected i).trans
      (by exact_mod_cast bottomModuli_le_upper q k hq star s N _ _ (degreeConstant s) i hh)
  have hepsnu := hepsomega.trans (testOmega_four_le_testNu hs hlambda hlambda1 hsep)
  have hTupper : (T : ℝ) ≤ N ^ (degreeConstant s + testNu s (primeProportion (q star) p) (baseSeparation q star)) :=
    (selectedTargetModulus_upper (hq star) (hk star) hN.le halpha.le (by linarith) (hgrid star)).trans
      (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  have hR := primeScale_bounds hp.two_le hN.le hrho.le
  have hne := upper_numerator_ne_zero q k hq hk star hindep hs hp hpdvd hN hC heps hgrid i hh hv hu hvbound
  exact hcoeff _ _ _ u v hP hT hAscale hR.1 hR.2 hTupper hPmin hTmin hv hu hvbound hne

end FixedBases

end GelfondSarnak.TestGeometry
