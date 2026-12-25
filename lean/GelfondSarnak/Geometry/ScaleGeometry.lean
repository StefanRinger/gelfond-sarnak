module

public import GelfondSarnak.Geometry.PrimeScale
public import GelfondSarnak.Geometry.Parameters
public import GelfondSarnak.Geometry.CommonModulus

@[expose] public section

/-! # The fixed scales supply the required prime-exponent geometry -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-commonmodulus. The selected and foreign lower-height exponents. -/
def bottomExponent {ι : Type*} (star : ι) (s : ℕ) (rho alpha beta : ℝ) (i : ι) : ℝ := by
  classical
  exact if i = star then beta + alpha else 2 * (s : ℝ) * rho

/-- Paper: b:mb-commonmodulus. The actual rounded lower moduli in all bases. -/
def bottomModuli {ι : Type*} (q k : ι → ℕ) (star : ι) (s : ℕ)
    (N rho alpha beta : ℝ) (i : ι) : ℕ :=
  (q i ^ k i) ^ ceilingHeight (q i ^ k i) N (bottomExponent star s rho alpha beta i)

/-- Paper: b:mb-commonmodulus. The rounded lower moduli are positive. -/
theorem bottomModuli_pos {ι : Type*} (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (star : ι) (s : ℕ) (N rho alpha beta : ℝ) (i : ι) :
    0 < bottomModuli q k star s N rho alpha beta i := by
  unfold bottomModuli
  exact pow_pos (pow_pos (by have := hq i; omega) _) _

/-- Paper: b:mb-targetrange, b:mb-nonzero. The logarithmic target-height lower bound includes the
exact grid rounding loss. -/
theorem selected_target_log_lower {Q : ℕ} (hQ : 2 ≤ Q) {N alpha beta epsilon : ℝ}
    (hN : 1 < N) (ha : 0 ≤ alpha) (hb : (1 / 10 : ℝ) ≤ beta)
    (heps : epsilon ≤ 1 / 1000) (hQsize : (Q : ℝ) ≤ N ^ epsilon) :
    (99 / 1000 : ℝ) * Real.log N ≤
      Real.log ((Q ^ selectedHeight Q N alpha beta : ℕ) : ℝ) := by
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hscale := (selected_modulus_bounds (beta := beta) hQ hN.le ha (by linarith)).1
  have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hNpos beta) hQpos) hscale
  rw [Real.log_div (Real.rpow_pos_of_pos hNpos beta).ne' hQpos.ne', Real.log_rpow hNpos] at hlog
  have hgrid := Real.log_le_log hQpos hQsize
  rw [Real.log_rpow hNpos] at hgrid
  nlinarith

/-- Paper: b:mb-commonmodulus. Numerical logarithmic margins imply the exact natural prime-exponent
inequalities, with no asymptotic or divisibility hypothesis. -/
theorem rounded_modulus_prime_gaps {ι : Type*} [Fintype ι]
    (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (hk : ∀ i, 0 < k i)
    (star : ι) (s : ℕ) {p : ℕ} (hp : p.Prime)
    {N rho alpha beta epsilon : ℝ} (hN : 1 ≤ N) (hrho : 0 ≤ rho) (ha : 0 ≤ alpha)
    (hb : (1 / 10 : ℝ) ≤ beta)
    (hQsize : ∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon)
    (hbudget : epsilon + 2 * (s : ℝ) * rho + 3 * rho ≤ primeProportion (q star) p / 10)
    (hsquare : 2 * rho ≤ primeProportion (q star) p / 10) :
    let M := bottomModuli q k star s N rho alpha beta
    let r := primeScaleHeight p N rho
    (∀ i, (M i).factorization p ≤ (M star).factorization p) ∧
      2 * r ≤ (M star).factorization p ∧
      ∀ i, i ≠ star → r + (M i).factorization p ≤ (M star).factorization p := by
  classical
  dsimp only
  let M := bottomModuli q k star s N rho alpha beta
  let r := primeScaleHeight p N rho
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlambda : 0 ≤ primeProportion (q star) p := (primeProportion_bounds (hq star) p).1
  have hstar : primeProportion (q star) p / 10 * Real.log N ≤
      ((M star).factorization p : ℝ) * Real.log p := by
    have h := rounded_prime_part_lower (hq star) (hk star) hN (by linarith : 0 ≤ beta + alpha) p
    have heq : M star = (q star ^ k star) ^ ceilingHeight (q star ^ k star) N (beta + alpha) := by
      simp [M, bottomModuli, bottomExponent]
    rw [← heq] at h
    have hsmall : primeProportion (q star) p / 10 * Real.log N ≤
        (beta + alpha) * Real.log N * primeProportion (q star) p := by
      have h := mul_le_mul_of_nonneg_right (show (1 / 10 : ℝ) ≤ beta + alpha by linarith)
        (mul_nonneg hlogN hlambda)
      nlinarith only [h]
    exact hsmall.trans h
  have hr : (r : ℝ) * Real.log p ≤ rho * Real.log N :=
    primeScale_log_upper hp.two_le hN hrho
  have hforeign (i : ι) (hi : i ≠ star) :
      ((M i).factorization p : ℝ) * Real.log p ≤
        (epsilon + 2 * (s : ℝ) * rho) * Real.log N := by
    have hQ : 2 ≤ q i ^ k i := (hq i).trans (Nat.le_self_pow (hk i).ne' (q i))
    have h := rounded_prime_part_upper hQ hp hN (by positivity : 0 ≤ 2 * (s : ℝ) * rho)
    have heq : M i = (q i ^ k i) ^ ceilingHeight (q i ^ k i) N (2 * (s : ℝ) * rho) := by
      simp [M, bottomModuli, bottomExponent, hi]
    rw [← heq] at h
    have hgrid := Real.log_le_log (by positivity : (0 : ℝ) < (q i ^ k i : ℕ)) (hQsize i)
    rw [Real.log_rpow hNpos] at hgrid
    linarith
  have hgap (i : ι) (hi : i ≠ star) : r + (M i).factorization p ≤ (M star).factorization p := by
    have hfore := hforeign i hi
    have hbudget' := mul_le_mul_of_nonneg_right hbudget hlogN
    have hreal : ((r : ℝ) + (M i).factorization p) * Real.log p ≤
        ((M star).factorization p : ℝ) * Real.log p := by nlinarith
    have hnat : (r : ℝ) + (M i).factorization p ≤ ((M star).factorization p : ℝ) :=
      le_of_mul_le_mul_right hreal hlogp
    exact_mod_cast hnat
  refine ⟨?_, ?_, hgap⟩
  · intro i
    by_cases hi : i = star
    · subst i
      exact le_rfl
    · exact (Nat.le_add_left _ _).trans (hgap i hi)
  · have hsquare' := mul_le_mul_of_nonneg_right hsquare hlogN
    have hreal : 2 * (r : ℝ) * Real.log p ≤ ((M star).factorization p : ℝ) * Real.log p := by
      nlinarith
    have hnat := le_of_mul_le_mul_right hreal hlogp
    exact_mod_cast hnat

/-- Paper: b:mb-commonmodulus. The paper's explicit parameter formulas discharge all prime-exponent
hypotheses of the common-modulus construction. -/
theorem exists_scaled_common_modulus {ι : Type*} [Fintype ι]
    (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (hk : ∀ i, 0 < k i)
    (star : ι) {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star)
    {N beta epsilon separation : ℝ} (hN : 1 ≤ N) (hb : (1 / 10 : ℝ) ≤ beta)
    (hsep : 0 < separation)
    (heps : epsilon ≤ testOmega s (primeProportion (q star) p) separation ^ 4)
    (hQsize : ∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) :
    let lambda := primeProportion (q star) p
    let rho := testRho s lambda
    let M := bottomModuli q k star s N rho (testAlpha s lambda) beta
    let R := p ^ primeScaleHeight p N rho
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ R ∧ Nat.ModEq R (L * (bottomLCM M / M star)) 1 ∧
      (∀ i, M i ∣ L * bottomLCM M) ∧ R ∣ (L * bottomLCM M) / R ∧
      L * bottomLCM M ∣ ((L * bottomLCM M) / R) ^ 2 ∧
      (∀ i, i ≠ star → M i ∣ (L * bottomLCM M) / R) := by
  dsimp only
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hrho := testRho_pos hs hlambda
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  obtain ⟨hbudget, hsquare⟩ := common_prime_gap_budget hs hlambda hlambda1 hsep heps
  obtain ⟨hmax, hsq, hgap⟩ := rounded_modulus_prime_gaps q k hq hk star s hp hN hrho.le halpha.le
    hb hQsize hbudget hsquare
  exact exists_prepared_common_modulus _ (bottomModuli_pos q k hq star s N _ _ beta) star hp hmax hsq hgap

end GelfondSarnak.TestGeometry
