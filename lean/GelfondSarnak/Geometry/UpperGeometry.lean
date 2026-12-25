module

public import GelfondSarnak.Geometry.ScaleGeometry
public import GelfondSarnak.Geometry.Nonzero
public import GelfondSarnak.Geometry.CoefficientAsymptotic

@[expose] public section

/-! # Concrete upper moduli satisfy every algebraic input of the mixed tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-targetrange. The selected target modulus on its actual radix grid. -/
def selectedTargetModulus (q k : ℕ) (N alpha beta : ℝ) : ℕ :=
  (q ^ k) ^ selectedHeight (q ^ k) N alpha beta

/-- Paper: b:mb-targetrange. -/
theorem selectedTargetModulus_pos {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (N alpha beta : ℝ) :
    0 < selectedTargetModulus q k N alpha beta := by
  unfold selectedTargetModulus
  exact pow_pos (pow_pos (by omega) _) _

/-- Paper: b:mb-upper. Every upper modulus is at least its lower cutoff. -/
theorem bottomModuli_le_upper {ι : Type*} (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (star : ι) (s : ℕ) (N rho alpha beta : ℝ) (i : ι) {h : ℕ}
    (hh : ceilingHeight (q i ^ k i) N (bottomExponent star s rho alpha beta i) ≤ h) :
    bottomModuli q k star s N rho alpha beta i ≤ (q i ^ k i) ^ h := by
  unfold bottomModuli
  have hbase : 1 ≤ q i ^ k i := one_le_pow₀ (show 1 ≤ q i by have := hq i; omega)
  exact pow_le_pow_right₀ hbase hh

/-- Paper: b:mb-upper. Every bottom modulus, and hence every upper modulus, exceeds the common
foreign-base scale. -/
theorem bottomModuli_minimum {ι : Type*} (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hk : ∀ i, 0 < k i) (star : ι) (s : ℕ) {N rho alpha beta : ℝ}
    (hN : 1 ≤ N) (hrho : 0 ≤ rho) (hselected : 2 * (s : ℝ) * rho ≤ beta + alpha) (i : ι) :
    N ^ (2 * (s : ℝ) * rho) ≤ (bottomModuli q k star s N rho alpha beta i : ℝ) := by
  classical
  have hQ : 2 ≤ q i ^ k i := (hq i).trans (Nat.le_self_pow (hk i).ne' (q i))
  have hheight : 2 * (s : ℝ) * rho ≤ bottomExponent star s rho alpha beta i := by
    unfold bottomExponent
    split_ifs
    · exact hselected
    · exact le_rfl
  exact (Real.rpow_le_rpow_of_exponent_le hN hheight).trans
    (ceiling_modulus_bounds hQ hN ((by positivity : 0 ≤ 2 * (s : ℝ) * rho).trans hheight)).1

/-- Paper: b:mb-targetrange. An explicit grid-size bound controls the selected target without an
implicit rounding constant. -/
theorem selectedTargetModulus_upper {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k)
    {N alpha beta epsilon : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hgrid : ((q ^ k : ℕ) : ℝ) ≤ N ^ epsilon) :
    (selectedTargetModulus q k N alpha beta : ℝ) ≤ N ^ (beta + epsilon) := by
  have hQ : 2 ≤ q ^ k := hq.trans (Nat.le_self_pow hk.ne' q)
  have hNpos := zero_lt_one.trans_le hN
  calc
    _ ≤ (q ^ k : ℕ) * N ^ beta := (selected_modulus_bounds hQ hN ha hb).2
    _ ≤ N ^ epsilon * N ^ beta := mul_le_mul_of_nonneg_right hgrid (Real.rpow_nonneg hNpos.le _)
    _ = _ := by rw [← Real.rpow_add hNpos, add_comm]

/-- Paper: b:mb-upper. The selected target is also above the common minimum-modulus scale. -/
theorem selectedTargetModulus_minimum {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k)
    {N alpha beta epsilon minimum : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hgrid : ((q ^ k : ℕ) : ℝ) ≤ N ^ epsilon) (hminimum : minimum ≤ beta - epsilon) :
    N ^ minimum ≤ (selectedTargetModulus q k N alpha beta : ℝ) := by
  have hQ : 2 ≤ q ^ k := hq.trans (Nat.le_self_pow hk.ne' q)
  have hNpos := zero_lt_one.trans_le hN
  calc
    N ^ minimum ≤ N ^ (beta - epsilon) := Real.rpow_le_rpow_of_exponent_le hN hminimum
    _ = N ^ beta / N ^ epsilon := Real.rpow_sub hNpos _ _
    _ ≤ N ^ beta / (q ^ k : ℕ) := div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _)
      (by positivity) hgrid
    _ ≤ _ := (selected_modulus_bounds hQ hN ha hb).1

/-- Paper: b:mb-nonzero. The selected modulus ratio is read as a real quotient with no truncation.
-/
theorem selectedTargetModulus_ratio_lower {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k)
    {N alpha beta : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) :
    N ^ alpha ≤ (((q ^ k) ^ ceilingHeight (q ^ k) N (beta + alpha) : ℕ) : ℝ) /
      selectedTargetModulus q k N alpha beta := by
  have hQ : 2 ≤ q ^ k := hq.trans (Nat.le_self_pow hk.ne' q)
  have hT := selectedTargetModulus_pos hq k N alpha beta
  have hdiv : selectedTargetModulus q k N alpha beta ∣ (q ^ k) ^ ceilingHeight (q ^ k) N (beta + alpha) :=
    pow_dvd_pow _ (Nat.sub_le _ _)
  have h := (selected_modulus_ratio_bounds hQ hN ha hb).1
  change N ^ alpha ≤ (( (q ^ k) ^ ceilingHeight (q ^ k) N (beta + alpha) /
    selectedTargetModulus q k N alpha beta : ℕ) : ℝ) at h
  rwa [Nat.cast_div hdiv (by exact_mod_cast hT.ne')] at h

/-- Paper: b:mb-nonzero. Every actual upper mixed test has a nonzero integer numerator under the
fixed grid and parameter choices. -/
theorem upper_numerator_ne_zero {ι : Type*} [Fintype ι]
    (q k : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (hk : ∀ i, 0 < k i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star)
    {N beta epsilon : ℝ} (hN : 1 < N) (hb : (1 / 10 : ℝ) ≤ beta)
    (heps : epsilon ≤ 1 / 1000) (hgrid : ∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon)
    (i : ι) {h : ℕ}
    (hh : ceilingHeight (q i ^ k i) N
      (bottomExponent star s (testRho s (primeProportion (q star) p))
        (testAlpha s (primeProportion (q star) p)) beta i) ≤ h)
    {u v : ℤ} (hv : v ≠ 0)
    (hu : |(u : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star))
    (hvbound : |(v : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star)) :
    u * (selectedTargetModulus (q star) (k star) N (testAlpha s (primeProportion (q star) p)) beta : ℤ) +
      v * (((q i ^ k i) ^ h : ℕ) : ℤ) ≠ 0 := by
  classical
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hsep := baseSeparation_pos q hq star hindep
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  have hnu := testNu_bounds hs hlambda hsep
  have hT := selectedTargetModulus_pos (hq star) (k star) N (testAlpha s (primeProportion (q star) p)) beta
  by_cases hi : i = star
  · subst i
    apply selected_upper_numerator_ne_zero (pow_pos (pow_pos (by have := hq star; omega) _) _) hT
      (bottomModuli_le_upper q k hq star s N _ _ beta star hh) hN
      (testOmega_bounds hs hlambda hlambda1 hsep).2.2.1 ?_ hv hu
    simpa only [bottomModuli, bottomExponent, ite_true] using
      selectedTargetModulus_ratio_lower (hq star) (hk star) hN.le halpha.le (by linarith : 0 ≤ beta)
  · have hQstar : 2 ≤ q star ^ k star := (hq star).trans (Nat.le_self_pow (hk star).ne' (q star))
    have ht := selected_target_log_lower hQstar hN halpha.le hb heps (hgrid star)
    have h := foreign_upper_numerator_ne_zero q hq star hindep i hi (k i * h)
      (k star * selectedHeight (q star ^ k star) N (testAlpha s (primeProportion (q star) p)) beta)
      hN hnu.1.le hnu.2.2.1 (by simpa only [pow_mul] using ht) hv hu hvbound
    simpa only [pow_mul, selectedTargetModulus] using h

end GelfondSarnak.TestGeometry
