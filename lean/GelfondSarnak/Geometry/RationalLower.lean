module

public import GelfondSarnak.Geometry.RelationBounds

@[expose] public section

/-! # A uniform lower bound for nonzero mixed rational frequencies -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-rationallower. The integer numerator supplies an exact denominator bound. -/
theorem mixed_rational_denominator_bound {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    (k l : ℤ) (hne : k * (T : ℤ) + l * (P : ℤ) ≠ 0) :
    1 ≤ |(k : ℝ) / P + (l : ℝ) / T| * ((P : ℝ) * T) := by
  have hPreal : (0 : ℝ) < P := by exact_mod_cast hP
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hnum : (1 : ℝ) ≤ |(k : ℝ) * T + (l : ℝ) * P| := by
    have h := Int.natAbs_pos.mpr hne
    have h' : (1 : ℝ) ≤ ((k * (T : ℤ) + l * (P : ℤ)).natAbs : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h'
  have heq : ((k : ℝ) / P + (l : ℝ) / T) * ((P : ℝ) * T) =
      (k : ℝ) * T + (l : ℝ) * P := by field_simp
  rw [← heq, abs_mul, abs_of_pos (mul_pos hPreal hTreal)] at hnum
  exact hnum

/-- Paper: b:mb-rationallower. This bound is uniform in the upper modulus, even when it is
arbitrarily large. -/
theorem mixed_rational_lower {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    {k l : ℤ} (hl : l ≠ 0) {B : ℝ} (hB : 1 ≤ B)
    (hkB : |(k : ℝ)| ≤ B) (hne : k * (T : ℤ) + l * (P : ℤ) ≠ 0) :
    1 / (2 * B * (T : ℝ) ^ 2) ≤ |(k : ℝ) / P + (l : ℝ) / T| := by
  have hPreal : (0 : ℝ) < P := by exact_mod_cast hP
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hdenpos : 0 < 2 * B * (T : ℝ) ^ 2 := by positivity
  apply (div_le_iff₀ hdenpos).mpr
  have hA := abs_nonneg ((k : ℝ) / P + (l : ℝ) / T)
  by_cases hlarge : (P : ℝ) ≤ 2 * B * T
  · have hnum := mixed_rational_denominator_bound hP hT k l hne
    have hden : (P : ℝ) * T ≤ 2 * B * (T : ℝ) ^ 2 := by nlinarith
    exact hnum.trans (mul_le_mul_of_nonneg_left hden hA)
  · have hlarge' : 2 * B * T < (P : ℝ) := lt_of_not_ge hlarge
    have hlone : (1 : ℝ) ≤ |(l : ℝ)| := by
      have h : (1 : ℝ) ≤ (l.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hl
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h
    have htri : |(k : ℝ) / P + (l : ℝ) / T - (k : ℝ) / P| ≤
        |(k : ℝ) / P + (l : ℝ) / T| + |(k : ℝ) / P| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((k : ℝ) / P + (l : ℝ) / T) 0 ((k : ℝ) / P)
    have hsub : (k : ℝ) / P + (l : ℝ) / T - (k : ℝ) / P = (l : ℝ) / T := by ring
    rw [hsub, abs_div, abs_of_pos hTreal, abs_div, abs_of_pos hPreal] at htri
    have hleft : 1 / (T : ℝ) ≤ |(l : ℝ)| / T :=
      div_le_div_of_nonneg_right hlone hTreal.le
    have hright : |(k : ℝ)| / P ≤ B / P :=
      div_le_div_of_nonneg_right hkB hPreal.le
    have hhalf : B / (P : ℝ) < 1 / (2 * (T : ℝ)) := by
      apply (div_lt_div_iff₀ hPreal (by positivity : 0 < 2 * (T : ℝ))).mpr
      nlinarith
    have hidentity : 1 / (T : ℝ) = 2 * (1 / (2 * (T : ℝ))) := by field_simp
    have hAlower : 1 / (2 * (T : ℝ)) ≤ |(k : ℝ) / P + (l : ℝ) / T| := by linarith
    have hscaled : 1 ≤ |(k : ℝ) / P + (l : ℝ) / T| * (2 * (T : ℝ)) :=
      (div_le_iff₀ (by positivity : 0 < 2 * (T : ℝ))).mp hAlower
    have hden : 2 * (T : ℝ) ≤ 2 * B * (T : ℝ) ^ 2 := by nlinarith
    exact hscaled.trans (mul_le_mul_of_nonneg_left hden hA)

end GelfondSarnak.TestGeometry
