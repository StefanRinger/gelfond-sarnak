import GelfondSarnak.Power.PrimeGeometry
import GelfondSarnak.Geometry.Separation

/-! # Fixed target height and exact noncancellation for power inputs -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:mb-powerseparation. The finite base-family distance includes
the fixed entry one, so it also covers a family with no foreign representative. -/
def powerBaseSeparation {ι : Type*} [Fintype ι] (q : ι → ℕ) (star : ι) : ℝ := by
  classical
  exact ⨅ i : ι, if i = star then (1 : ℝ) else primeL1Separation (q i) (q star)

/-- Paper: b:mb-powerseparation. Independence of every foreign base gives
a positive common logarithmic prime-proportion distance. -/
theorem powerBaseSeparation_pos {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star)) :
    0 < powerBaseSeparation q star := by
  classical
  letI : Nonempty ι := ⟨star⟩
  let f : ι → ℝ := fun i => if i = star then 1 else primeL1Separation (q i) (q star)
  have hf (i : ι) : 0 < f i := by
    by_cases hi : i = star
    · simp [f, hi]
    · simpa only [f, if_neg hi] using
        primeL1Separation_pos (hq i) (hq star) (hindep i hi)
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image f ⟨star, Finset.mem_univ _⟩
  have hbelow : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  have heq : powerBaseSeparation q star = f i := by
    change (⨅ j, f j) = f i
    exact le_antisymm (ciInf_le hbelow i)
      (le_ciInf (fun j => hmin j (Finset.mem_univ _)))
  rw [heq]
  exact hf i

/-- Paper: b:mb-powerseparation. The common distance is bounded by every
actual foreign-base distance. -/
theorem powerBaseSeparation_le {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (star i : ι) (hi : i ≠ star) :
    powerBaseSeparation q star ≤ primeL1Separation (q i) (q star) := by
  classical
  have h := ciInf_le ((Set.finite_range (fun j : ι =>
    if j = star then (1 : ℝ) else primeL1Separation (q j) (q star))).bddBelow) i
  simpa only [powerBaseSeparation, if_neg hi] using h

/-- Paper: b:mb-powerseparation. The target-height exponent is exactly
the prescribed ceiling of one hundred divided by the common distance, plus twenty. -/
def powerTargetHeight (separation : ℝ) : ℕ := ⌈100 / separation⌉₊ + 20

/-- Paper: b:mb-powerseparation. The prescribed target height leaves
more than the twenty-four units used by the logarithmic relation obstruction. -/
theorem powerTargetHeight_margin {separation : ℝ} (hsep : 0 < separation) :
    24 < (powerTargetHeight separation : ℝ) * separation := by
  have hceil : (100 : ℝ) ≤ (⌈100 / separation⌉₊ : ℝ) * separation :=
    (div_le_iff₀ hsep).mp (Nat.le_ceil (100 / separation))
  simp only [powerTargetHeight, Nat.cast_add, Nat.cast_ofNat]
  nlinarith

/-- Paper: b:mb-powerseparation. At the digit scale `r ^ v`, the actual
target height excludes every mixed integer numerator in the full eighth-power range. -/
theorem power_mixed_numerator_ne_zero {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (a v D : ℕ) (hv : 0 < v) {separation : ℝ} (hsep : 0 < separation)
    (hsepLe : separation ≤ primeL1Separation q r)
    (hD : 24 < (D : ℝ) * separation) {k l : ℤ} (hl : l ≠ 0)
    (hk : |(k : ℝ)| ≤ ((r ^ v : ℕ) : ℝ) ^ (8 : ℕ))
    (hlB : |(l : ℝ)| ≤ ((r ^ v : ℕ) : ℝ) ^ (8 : ℕ)) :
    k * (((r ^ v) ^ D : ℕ) : ℤ) + l * ((q ^ a : ℕ) : ℤ) ≠ 0 := by
  intro hrel
  have hQ : (0 : ℝ) < (r ^ v : ℕ) := by
    exact_mod_cast pow_pos (by omega : 0 < r) v
  have hlogQ : 0 < Real.log ((r ^ v : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_pos (by exact_mod_cast hv)
      (Real.log_pos (by exact_mod_cast hr))
  have hlogT : Real.log ((r ^ (v * D) : ℕ) : ℝ) =
      (D : ℝ) * Real.log ((r ^ v : ℕ) : ℝ) := by
    rw [pow_mul, Nat.cast_pow, Real.log_pow]
  have hlogB : Real.log (((r ^ v : ℕ) : ℝ) ^ (8 : ℕ)) =
      8 * Real.log ((r ^ v : ℕ) : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hbound := mixed_relation_l1_obstruction hq hr a (v * D) hl
    (pow_pos hQ 8) hk hlB (by simpa only [pow_mul] using hrel)
  rw [hlogT, hlogB] at hbound
  have hlower := mul_le_mul_of_nonneg_left hsepLe
    (mul_nonneg (Nat.cast_nonneg D) hlogQ.le)
  have hstrict := mul_lt_mul_of_pos_right hD hlogQ
  nlinarith

/-- Paper: b:mb-powerseparation. Every foreign representative satisfies
the exact rational noncancellation test, with the common prescribed target height
and the original full eighth-power frequency range. -/
theorem foreign_power_mixed_nonzero {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    (i : ι) (hi : i ≠ star) (a v : ℕ) (hv : 0 < v)
    {k l : ℤ} (hl : l ≠ 0)
    (hk : |(k : ℝ)| ≤ ((q star ^ v : ℕ) : ℝ) ^ (8 : ℕ))
    (hlB : |(l : ℝ)| ≤ ((q star ^ v : ℕ) : ℝ) ^ (8 : ℕ)) :
    (k : ℝ) / ((q i ^ a : ℕ) : ℝ) +
      (l : ℝ) / (((q star ^ v) ^
        powerTargetHeight (powerBaseSeparation q star) : ℕ) : ℝ) ≠ 0 := by
  have hsep := powerBaseSeparation_pos q hq star hindep
  have hnonzero := power_mixed_numerator_ne_zero (hq i) (hq star) a v
    (powerTargetHeight (powerBaseSeparation q star)) hv hsep
    (powerBaseSeparation_le q star i hi) (powerTargetHeight_margin hsep) hl hk hlB
  have hP : (((q i) ^ a : ℕ) : ℝ) ≠ 0 := by
    have hqi := hq i
    exact_mod_cast pow_ne_zero a (by omega : q i ≠ 0)
  have hT : (((q star ^ v) ^
      powerTargetHeight (powerBaseSeparation q star) : ℕ) : ℝ) ≠ 0 := by
    have hqs := hq star
    exact_mod_cast pow_ne_zero (powerTargetHeight (powerBaseSeparation q star))
      (pow_ne_zero v (by omega : q star ≠ 0))
  intro hzero
  apply hnonzero
  field_simp [hP, hT] at hzero
  have hzero' :
      ((k * (((q star ^ v) ^ powerTargetHeight (powerBaseSeparation q star) : ℕ) : ℤ) +
          l * ((q i ^ a : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast at hzero ⊢
    linarith
  exact Int.cast_eq_zero.mp hzero'

end GelfondSarnak.PowerTransfer
