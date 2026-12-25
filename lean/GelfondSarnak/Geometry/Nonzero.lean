module

public import GelfondSarnak.Geometry.Separation
public import GelfondSarnak.Geometry.RelationBounds

@[expose] public section

/-! # Exact noncancellation of upper mixed frequencies -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-nonzero. Two close heights and two close prime parts cannot hide a fixed proportion
gap. -/
theorem proportion_gap_obstruction {x y u v gap error : ℝ}
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hu1 : u ≤ 1) (herror : 0 ≤ error)
    (hgap : gap ≤ |u - v|) (hheight : |x - y| ≤ error)
    (hparts : |x * u - y * v| ≤ error) : y * gap ≤ 2 * error := by
  have hidentity : y * (u - v) = (x * u - y * v) - (x - y) * u := by ring
  have htri : |(x * u - y * v) - (x - y) * u| ≤
      |x * u - y * v| + |(x - y) * u| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (x * u - y * v) 0 ((x - y) * u)
  rw [← hidentity, abs_mul, abs_of_nonneg hy, abs_mul, abs_of_nonneg hu] at htri
  have hsmall : |x - y| * u ≤ error :=
    (mul_le_mul_of_nonneg_right hheight hu).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu1 herror)
  have hbelow := mul_le_mul_of_nonneg_left hgap hy
  linarith

/-- Paper: b:mb-nonzero. A prime-proportion gap excludes all small mixed rational relations. -/
theorem mixed_numerator_ne_zero_of_prime_separation {q r : ℕ}
    (hq : 2 ≤ q) (hr : 2 ≤ r) (a b : ℕ) {N nu gap targetHeight : ℝ}
    (hN : 1 < N) (hnu : 0 ≤ nu) (hgap : 0 < gap)
    (htarget : targetHeight * Real.log N ≤ Real.log ((r ^ b : ℕ) : ℝ))
    (hbudget : 2 * nu < targetHeight * gap)
    {p : ℕ} (hp : p.Prime) (hsep : gap ≤ |primeProportion q p - primeProportion r p|)
    {k l : ℤ} (hl : l ≠ 0) (hkB : |(k : ℝ)| ≤ N ^ nu) (hlB : |(l : ℝ)| ≤ N ^ nu) :
    k * ((r ^ b : ℕ) : ℤ) + l * ((q ^ a : ℕ) : ℤ) ≠ 0 := by
  intro hrel
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hP : 0 < q ^ a := pow_pos (by omega) _
  have hT : 0 < r ^ b := pow_pos (by omega) _
  obtain ⟨hheight, hparts⟩ := mixed_relation_log_bounds hP hT hl
    (Real.rpow_pos_of_pos hNpos nu) hkB hlB hrel
  rw [Real.log_rpow hNpos] at hheight
  have hprime := hparts p hp
  rw [Real.log_rpow hNpos, ← log_power_mul_primeProportion hq,
    ← log_power_mul_primeProportion hr] at hprime
  have hy : 0 ≤ Real.log ((r ^ b : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hT)
  obtain ⟨hu, hu1⟩ := primeProportion_bounds hq p
  have hbound := proportion_gap_obstruction hy hu hu1 (mul_nonneg hnu hlogN.le)
    hsep hheight hprime
  have hlower := mul_le_mul_of_nonneg_right htarget hgap.le
  have hstrict := mul_lt_mul_of_pos_right hbudget hlogN
  nlinarith

/-- Paper: b:mb-nonzero. The paper's fixed `0.099` target height and `Lambda_0 / 1000` frequency
scale suffice for every foreign base. -/
theorem foreign_upper_numerator_ne_zero {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    (i : ι) (hi : i ≠ star) (a b : ℕ) {N nu : ℝ} (hN : 1 < N)
    (hnu0 : 0 ≤ nu) (hnu : nu ≤ baseSeparation q star / 1000)
    (htarget : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (((q star) ^ b : ℕ) : ℝ))
    {k l : ℤ} (hl : l ≠ 0) (hkB : |(k : ℝ)| ≤ N ^ nu) (hlB : |(l : ℝ)| ≤ N ^ nu) :
    k * (((q star) ^ b : ℕ) : ℤ) + l * (((q i) ^ a : ℕ) : ℤ) ≠ 0 := by
  have hsep0 := baseSeparation_pos q hq star hindep
  obtain ⟨p, hp, hsep⟩ := exists_prime_baseSeparation q hq star i hi (hindep i hi)
  apply mixed_numerator_ne_zero_of_prime_separation (hq i) (hq star) a b hN hnu0 hsep0
    htarget (by nlinarith) hp hsep hl hkB hlB

/-- Paper: b:mb-nonzero. The selected-base argument uses precisely the target modulus ratio. -/
theorem selected_upper_numerator_ne_zero {M P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    (hMP : M ≤ P) {N nu alpha : ℝ} (hN : 1 < N) (hnu : nu < alpha)
    (hratio : N ^ alpha ≤ (M : ℝ) / T)
    {k l : ℤ} (hl : l ≠ 0) (hkB : |(k : ℝ)| ≤ N ^ nu) :
    k * (T : ℤ) + l * (P : ℤ) ≠ 0 := by
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hlt : N ^ nu < (M : ℝ) / T :=
    (Real.rpow_lt_rpow_of_exponent_lt hN hnu).trans_le hratio
  have hdominance : N ^ nu * (T : ℝ) < (P : ℝ) :=
    ((lt_div_iff₀ hTreal).mp hlt).trans_le (by exact_mod_cast hMP)
  exact mixed_numerator_ne_zero_of_dominance hP hT hl hkB hdominance

end GelfondSarnak.TestGeometry
