module

public import GelfondSarnak.Geometry.ScaleGeometry
public import GelfondSarnak.Geometry.Residues

@[expose] public section

/-! # The common lower modulus remains below the prescribed polynomial scale -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open scoped BigOperators

/-- Paper: b:mb-commonmodulus. A uniform height budget controls every rounded lower modulus. -/
theorem bottomModuli_size {ι : Type*} (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hk : ∀ i, 0 < k i) (star : ι) (s : ℕ) {N rho alpha beta epsilon C : ℝ}
    (hN : 1 ≤ N) (hrho : 0 ≤ rho) (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hb : 0 ≤ beta) (hbC : beta ≤ C) (hC : 0 ≤ C)
    (hforeign : 2 * (s : ℝ) * rho ≤ 1) (heps : epsilon ≤ 1)
    (hQsize : ∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) (i : ι) :
    (bottomModuli q k star s N rho alpha beta i : ℝ) ≤ N ^ (C + 2) := by
  classical
  have hQ : 2 ≤ q i ^ k i := (hq i).trans (Nat.le_self_pow (hk i).ne' (q i))
  have hheight : 0 ≤ bottomExponent star s rho alpha beta i ∧
      bottomExponent star s rho alpha beta i ≤ C + 1 := by
    unfold bottomExponent
    split_ifs
    · constructor <;> linarith
    · exact ⟨by positivity, hforeign.trans (by linarith)⟩
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  calc
    (bottomModuli q k star s N rho alpha beta i : ℝ) ≤
        (q i ^ k i : ℕ) * N ^ (bottomExponent star s rho alpha beta i) :=
      (ceiling_modulus_bounds hQ hN hheight.1).2
    _ ≤ N ^ epsilon * N ^ (C + 1) :=
      mul_le_mul (hQsize i)
        (Real.rpow_le_rpow_of_exponent_le hN hheight.2)
        (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
    _ = N ^ (epsilon + (C + 1)) := (Real.rpow_add hNpos _ _).symm
    _ ≤ N ^ (C + 2) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Paper: b:mb-commonmodulus. The elementary product bound leaves a wide margin in the stated
exponent. -/
theorem common_modulus_rpow_bound {ι : Type*} [Fintype ι]
    (M : ι → ℕ) (hM : ∀ i, 0 < M i) {N C : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hsize : ∀ i, (M i : ℝ) ≤ N ^ (C + 2)) {L R : ℕ}
    (hLR : L ≤ R) (hR : (R : ℝ) ≤ N) :
    ((L * bottomLCM M : ℕ) : ℝ) ≤ N ^ (10 * ((Fintype.card ι : ℝ) + 1) * (C + 2)) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hprod : (∏ i, (M i : ℝ)) ≤ ∏ _i : ι, N ^ (C + 2) :=
    Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hsize i)
  have hsizeNat := common_modulus_size M hM hLR
  have hsizeReal : ((L * bottomLCM M : ℕ) : ℝ) ≤ (R : ℝ) * ∏ i, (M i : ℝ) := by
    exact_mod_cast hsizeNat
  calc
    ((L * bottomLCM M : ℕ) : ℝ) ≤ (R : ℝ) * ∏ i, (M i : ℝ) := hsizeReal
    _ ≤ N * ∏ _i : ι, N ^ (C + 2) :=
      mul_le_mul hR hprod (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hNpos.le
    _ = N ^ (1 + (C + 2) * (Fintype.card ι : ℝ)) := by
      simp only [Finset.prod_const, Finset.card_univ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, Real.rpow_add hNpos]
      simp only [Real.rpow_one]
    _ ≤ N ^ (10 * ((Fintype.card ι : ℝ) + 1) * (C + 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN
        (by nlinarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) by positivity])

/-- Paper: b:mb-parameters. The degree constant is positive. -/
theorem degreeConstant_pos {s : ℕ} (hs : 2 ≤ s) : 0 < degreeConstant s := by
  unfold degreeConstant
  positivity

/-- Paper: b:mb-commonmodulus. The actual chosen scales satisfy `M₀ ≤ N^C₁`. -/
theorem scaled_common_modulus_size {ι : Type*} [Fintype ι]
    (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (hk : ∀ i, 0 < k i) (star : ι)
    {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star)
    {N beta epsilon separation : ℝ} (hN : 1 ≤ N) (hb : 0 ≤ beta)
    (hbC : beta ≤ degreeConstant s) (hsep : 0 < separation)
    (heps : epsilon ≤ testOmega s (primeProportion (q star) p) separation ^ 4)
    (hQsize : ∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon)
    {L : ℕ} (hL : L ≤ p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p))) :
    ((L * bottomLCM (bottomModuli q k star s N (testRho s (primeProportion (q star) p))
      (testAlpha s (primeProportion (q star) p)) beta) : ℕ) : ℝ) ≤
        N ^ modulusConstant (Fintype.card ι) s := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hrho := testRho_pos hs hlambda
  have hrhosmall := testRho_small hs hlambda hlambda1
  obtain ⟨halpha0, halpha⟩ := testAlpha_bounds hs hlambda hlambda1
  obtain ⟨homega0, homeganu, hnua, homegarho, homega1⟩ :=
    testOmega_bounds hs hlambda hlambda1 hsep
  have hpow : testOmega s (primeProportion (q star) p) separation ^ 4 ≤ 1 :=
    pow_le_one₀ homega0.le homega1
  have heps1 : epsilon ≤ 1 := heps.trans hpow
  have halpha1 : testAlpha s (primeProportion (q star) p) ≤ 1 := by nlinarith
  have hidentity := testRho_identity hs (primeProportion (q star) p)
  have hforeign : 2 * (s : ℝ) * testRho s (primeProportion (q star) p) ≤ 1 := by nlinarith
  have hR : ((p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)) : ℕ) : ℝ) ≤ N := by
    apply (primeScale_bounds hp.two_le hN hrho.le).2.trans
    have h := Real.rpow_le_rpow_of_exponent_le hN (show testRho s (primeProportion (q star) p) ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h
  exact common_modulus_rpow_bound _ (bottomModuli_pos q k hq star s N _ _ beta) hN
    (degreeConstant_pos hs).le
    (bottomModuli_size q k hq hk star s hN hrho.le halpha0.le halpha1 hb hbC
      (degreeConstant_pos hs).le hforeign heps1 hQsize) hL hR

end GelfondSarnak.TestGeometry
