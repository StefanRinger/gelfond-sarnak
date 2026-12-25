module

public import GelfondSarnak.Foundation.CombinedWeights
public import GelfondSarnak.Foundation.Defect

@[expose] public section

/-!
# Quantitative preservation of the defect under merging bases

The proof uses the exact divisor identity, the circle triangle inequality,
and induction on the positive exponent. The constant is explicit and is
independent of all frequencies.
-/

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace GelfondSarnak

/-- Paper: b:mb-class. The circle triangle inequality for finite sums. -/
theorem circleNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    circleNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, circleNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (circleNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

/-- Paper: b:mb-class. An elementary geometric identity used in divisor induction. -/
theorem one_add_sum_two_pow (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Paper: b:mb-class. Inverting a finite triangular divisor sum quantitatively. -/
theorem circleNorm_divisor_term_le (S : Finset ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hS : ∀ h ∈ S, 0 < h)
    (hsums : ∀ h ∈ S, circleNorm (∑ k ∈ S with k ∣ h, a k) ≤ B) :
    ∀ h ∈ S, circleNorm (a h) ≤ (2 : ℝ) ^ h * B := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh
    let T := S.filter fun k => k ∣ h
    have hhT : h ∈ T := Finset.mem_filter.mpr ⟨hh, dvd_rfl⟩
    have hpos : 0 < h := hS h hh
    have hsmall : ∀ k ∈ T.erase h, k < h ∧ k ∈ S := by
      intro k hk
      obtain ⟨hne, hkT⟩ := Finset.mem_erase.mp hk
      obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hkT
      exact ⟨lt_of_le_of_ne (Nat.le_of_dvd hpos hkh) hne, hkS⟩
    have hsub : T.erase h ⊆ Finset.range h := by
      intro k hk
      exact Finset.mem_range.mpr (hsmall k hk).1
    have htri : circleNorm (a h) ≤ B + ∑ k ∈ T.erase h, circleNorm (a k) := by
      have hid : a h = (∑ k ∈ T, a k) - ∑ k ∈ T.erase h, a k := by
        rw [← Finset.sum_erase_add _ _ hhT]
        ring
      rw [hid]
      exact (circleNorm_sub_le _ _).trans
        (add_le_add (hsums h hh) (circleNorm_sum_le _ _))
    calc
      circleNorm (a h) ≤ B + ∑ k ∈ T.erase h, circleNorm (a k) := htri
      _ ≤ B + ∑ k ∈ T.erase h, (2 : ℝ) ^ k * B := by
        gcongr with k hk
        exact ih k (hsmall k hk).1 (hsmall k hk).2
      _ ≤ B + ∑ k ∈ Finset.range h, (2 : ℝ) ^ k * B := by
        apply add_le_add (le_refl B)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro k _ _; positivity)
      _ = (2 : ℝ) ^ h * B := by
        rw [← Finset.sum_mul]
        nlinarith only [congrArg (fun x : ℝ => x * B) (one_add_sum_two_pow h)]

/-- Paper: b:mb-class. The combined weight already satisfies the endpoint convention. -/
theorem extendedWeight_combinedWeight {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) (v : ℕ) :
    extendedWeight (u ^ L) (combinedWeight u L θ) v = combinedWeight u L θ v := by
  unfold extendedWeight
  split_ifs with hv
  · subst v
    exact (combinedWeight_at_radix hu hL θ).symm
  · rfl

/-- Paper: b:mb-class. The combined weight is close to its linear part on every digit. -/
theorem combinedWeight_sub_linear_le {u L v : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) (hv : v ≤ u ^ L) :
    circleNorm (combinedWeight u L θ v - (v : ℝ) * combinedWeight u L θ 1) ≤
      (v : ℝ) * digitDefect (u ^ L) (combinedWeight u L θ) := by
  have hq : 2 ≤ u ^ L := hu.trans (Nat.le_pow hL)
  simpa only [extendedWeight_combinedWeight hu hL] using
    circleNorm_extendedWeight_sub_mul_le hq (combinedWeight u L θ)
      (combinedWeight_zero u L θ) v hv

/-- Paper: b:mb-divisoridentity. Every divisor sum has a uniform defect bound. -/
theorem combined_divisor_sum_bound {u L h : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) (hh : 0 < h) (hhL : h ≤ L) :
    circleNorm (∑ k ∈ L.divisors with k ∣ h, (1 - (u : ℝ) ^ k) * θ k) ≤
      2 * (u : ℝ) ^ L * digitDefect (u ^ L) (combinedWeight u L θ) := by
  let w := combinedWeight u L θ
  let D := digitDefect (u ^ L) w
  have hpow : (u : ℝ) ^ h = (u : ℝ) * (u : ℝ) ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hpower : u ^ h ≤ u ^ L := Nat.pow_le_pow_right (by omega) hhL
  have hprevious : u ^ (h - 1) ≤ u ^ L :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfirst := combinedWeight_sub_linear_le hu hL θ hpower
  have hsecond := combinedWeight_sub_linear_le hu hL θ hprevious
  rw [← combinedWeight_divisor_identity hu hh θ]
  change circleNorm (w (u ^ h) - (u : ℝ) * w (u ^ (h - 1))) ≤
    2 * (u : ℝ) ^ L * D
  have heq : w (u ^ h) - (u : ℝ) * w (u ^ (h - 1)) =
      (w (u ^ h) - (u : ℝ) ^ h * w 1) -
        (u : ℝ) * (w (u ^ (h - 1)) - (u : ℝ) ^ (h - 1) * w 1) := by
    rw [hpow]
    ring
  rw [heq]
  calc
    circleNorm ((w (u ^ h) - (u : ℝ) ^ h * w 1) -
        (u : ℝ) * (w (u ^ (h - 1)) - (u : ℝ) ^ (h - 1) * w 1)) ≤
        circleNorm (w (u ^ h) - (u : ℝ) ^ h * w 1) +
          circleNorm ((u : ℝ) * (w (u ^ (h - 1)) - (u : ℝ) ^ (h - 1) * w 1)) :=
      circleNorm_sub_le _ _
    _ ≤ (u : ℝ) ^ h * D + (u : ℝ) * ((u : ℝ) ^ (h - 1) * D) := by
      apply add_le_add
      · simpa only [Nat.cast_pow] using hfirst
      · exact (circleNorm_nat_mul_le u _).trans
          (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_pow] using hsecond)
            (Nat.cast_nonneg u))
    _ = 2 * (u : ℝ) ^ h * D := by rw [hpow]; ring
    _ ≤ 2 * (u : ℝ) ^ L * D := by
      apply mul_le_mul_of_nonneg_right _ (digitDefect_nonneg _ _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact_mod_cast hpower

/-- Paper: b:mb-blockidentity. An explicit frequency-independent merging constant. -/
def mergingConstant (u L : ℕ) : ℝ := (2 : ℝ) ^ (L + 1) * (u : ℝ) ^ L

/-- Paper: b:mb-blockidentity. The original defects are bounded by the combined defect. -/
theorem original_defect_le_combined {u L k : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) (hk : k ∈ L.divisors) :
    circleNorm (((u : ℝ) ^ k - 1) * θ k) ≤
      mergingConstant u L * digitDefect (u ^ L) (combinedWeight u L θ) := by
  let D := digitDefect (u ^ L) (combinedWeight u L θ)
  have hD : 0 ≤ D := digitDefect_nonneg _ _
  have hB : 0 ≤ 2 * (u : ℝ) ^ L * D := by positivity
  have hbound := circleNorm_divisor_term_le L.divisors
    (fun j => (1 - (u : ℝ) ^ j) * θ j) (2 * (u : ℝ) ^ L * D) hB
    (fun j hj => Nat.pos_of_mem_divisors hj)
    (fun j hj => combined_divisor_sum_bound hu hL θ
      (Nat.pos_of_mem_divisors hj) (Nat.le_of_dvd hL (Nat.mem_divisors.mp hj).1)) k hk
  have hkL : k ≤ L := Nat.le_of_dvd hL (Nat.mem_divisors.mp hk).1
  have htwopow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hkL
  have hsign : ((u : ℝ) ^ k - 1) * θ k = -((1 - (u : ℝ) ^ k) * θ k) := by ring
  rw [hsign, circleNorm_neg]
  calc
    circleNorm ((1 - (u : ℝ) ^ k) * θ k) ≤
        (2 : ℝ) ^ k * (2 * (u : ℝ) ^ L * D) := hbound
    _ ≤ (2 : ℝ) ^ L * (2 * (u : ℝ) ^ L * D) := mul_le_mul_of_nonneg_right htwopow hB
    _ = mergingConstant u L * D := by unfold mergingConstant; rw [pow_succ]; ring

/-- Paper: b:mb-class. The common linear slope is the sum of the frequencies. -/
theorem combinedWeight_one {u L : ℕ} (hu : 2 ≤ u) (θ : ℕ → ℝ) :
    combinedWeight u L θ 1 = ∑ k ∈ L.divisors, θ k := by
  unfold combinedWeight
  apply Finset.sum_congr rfl
  intro k hk
  have hbase : 2 ≤ u ^ k := hu.trans (Nat.le_pow (Nat.pos_of_mem_divisors hk))
  rw [digitSum_of_lt (u ^ k) 1 (by omega)]
  simp

/-- Paper: b:mb-class. If all original modes are inactive, the combined character is linear. -/
theorem combined_character_linear_of_inactive {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ)
    (hinactive : ∀ k ∈ L.divisors, circleNorm (((u : ℝ) ^ k - 1) * θ k) = 0)
    (n : ℕ) :
    digitCharacter (u ^ L) (combinedWeight u L θ) n =
      e (combinedWeight u L θ 1 * (n : ℝ)) := by
  rw [← combined_digitCharacter hu hL]
  calc
    (∏ k ∈ L.divisors, e (θ k * (digitSum (u ^ k) n : ℝ))) =
        ∏ k ∈ L.divisors, e (θ k * (n : ℝ)) := by
      apply Finset.prod_congr rfl
      intro k hk
      apply scalar_character_linear_of_inactive (hu.trans (Nat.le_pow (Nat.pos_of_mem_divisors hk)))
      simpa only [Nat.cast_pow] using hinactive k hk
    _ = e (∑ k ∈ L.divisors, θ k * (n : ℝ)) := (e_sum _ _).symm
    _ = e (combinedWeight u L θ 1 * (n : ℝ)) := by
      rw [combinedWeight_one hu, Finset.sum_mul]

/-- Paper: b:mb-class. Merging creates no spurious activity and loses no active mode. -/
theorem combined_digitDefect_zero_iff {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) :
    digitDefect (u ^ L) (combinedWeight u L θ) = 0 ↔
      ∀ k ∈ L.divisors, circleNorm (((u : ℝ) ^ k - 1) * θ k) = 0 := by
  constructor
  · intro h k hk
    have hbound := original_defect_le_combined hu hL θ hk
    rw [h, mul_zero] at hbound
    exact le_antisymm hbound (circleNorm_nonneg _)
  · intro h
    exact digitDefect_zero_of_linear_character (hu.trans (Nat.le_pow hL))
      (combinedWeight u L θ) (combinedWeight_zero u L θ)
      (combined_character_linear_of_inactive hu hL θ h)

/-- Paper: b:mb-class. The combined weight is active exactly when an original mode is active. -/
theorem combined_carryDefect_pos_iff {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) :
    0 < carryDefect (u ^ L) (combinedWeight u L θ) ↔
      ∃ k ∈ L.divisors, 0 < circleNorm (((u : ℝ) ^ k - 1) * θ k) := by
  have hc := carryDefect_nonneg (u ^ L) (combinedWeight u L θ)
  rw [lt_iff_le_and_ne]
  simp only [hc, true_and, ne_eq, eq_comm (a := (0 : ℝ)), carryDefect_eq_zero_iff,
    combined_digitDefect_zero_iff hu hL]
  push_neg
  constructor
  · rintro ⟨k, hk, hne⟩
    exact ⟨k, hk, lt_of_le_of_ne (circleNorm_nonneg _) hne.symm⟩
  · rintro ⟨k, hk, hpos⟩
    exact ⟨k, hk, ne_of_gt hpos⟩

end GelfondSarnak
