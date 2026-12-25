module

public import GelfondSarnak.Geometry.PrimeProportions

@[expose] public section

/-! # What an exact rational relation forces on prime proportions -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-nonzero. A vanishing mixed numerator gives an equality of positive absolute
products. -/
theorem mixed_relation_abs_products {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    {k l : ℤ} (hl : l ≠ 0) (hrel : k * (T : ℤ) + l * (P : ℤ) = 0) :
    k ≠ 0 ∧ k.natAbs * T = l.natAbs * P := by
  have hk : k ≠ 0 := by
    intro hk
    simp only [hk, zero_mul, zero_add] at hrel
    exact (mul_ne_zero hl (by exact_mod_cast hP.ne')) hrel
  have he : k * (T : ℤ) = -(l * (P : ℤ)) := by omega
  have habs := congrArg Int.natAbs he
  exact ⟨hk, by simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] using habs⟩

/-- Paper: b:mb-nonzero. A small numerator and denominator force both logarithmic and prime-part
differences to be small. -/
theorem mixed_relation_log_bounds {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    {k l : ℤ} (hl : l ≠ 0) {B : ℝ} (hB : 0 < B)
    (hkB : |(k : ℝ)| ≤ B) (hlB : |(l : ℝ)| ≤ B)
    (hrel : k * (T : ℤ) + l * (P : ℤ) = 0) :
    |Real.log (P : ℝ) - Real.log (T : ℝ)| ≤ Real.log B ∧
      ∀ p : ℕ, p.Prime →
        |(P.factorization p : ℝ) * Real.log p -
          (T.factorization p : ℝ) * Real.log p| ≤ Real.log B := by
  obtain ⟨hk, heq⟩ := mixed_relation_abs_products hP hT hl hrel
  have hk0 : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hl0 : 0 < l.natAbs := Int.natAbs_pos.mpr hl
  have hkreal : 0 < (k.natAbs : ℝ) := by exact_mod_cast hk0
  have hlreal : 0 < (l.natAbs : ℝ) := by exact_mod_cast hl0
  have hPreal : 0 < (P : ℝ) := by exact_mod_cast hP
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hkB' : (k.natAbs : ℝ) ≤ B := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hkB
  have hlB' : (l.natAbs : ℝ) ≤ B := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hlB
  have hklog : 0 ≤ Real.log (k.natAbs : ℝ) := Real.log_nonneg (by exact_mod_cast hk0)
  have hllog : 0 ≤ Real.log (l.natAbs : ℝ) := Real.log_nonneg (by exact_mod_cast hl0)
  have hklogB := Real.log_le_log hkreal hkB'
  have hllogB := Real.log_le_log hlreal hlB'
  constructor
  · have hlog := congrArg (fun n : ℕ => Real.log (n : ℝ)) heq
    simp only [Nat.cast_mul, Real.log_mul hkreal.ne' hTreal.ne',
      Real.log_mul hlreal.ne' hPreal.ne'] at hlog
    rw [abs_le]
    constructor <;> linarith
  · intro p hp
    have hplog : 0 ≤ Real.log (p : ℝ) := (Real.log_pos (by exact_mod_cast hp.one_lt)).le
    have hkprime0 : 0 ≤ (k.natAbs.factorization p : ℝ) * Real.log p := by positivity
    have hlprime0 : 0 ≤ (l.natAbs.factorization p : ℝ) * Real.log p := by positivity
    have hkprime := (factorization_log_le hk0 hp).trans hklogB
    have hlprime := (factorization_log_le hl0 hp).trans hllogB
    have hfactor := congrArg (fun n : ℕ => (n.factorization p : ℝ)) heq
    simp only [Nat.factorization_mul hk0.ne' hT.ne', Nat.factorization_mul hl0.ne' hP.ne',
      Finsupp.add_apply, Nat.cast_add] at hfactor
    have hweighted := congrArg (fun x : ℝ => x * Real.log p) hfactor
    rw [abs_le]
    constructor <;> nlinarith

/-- Paper: b:mb-nonzero. In the selected base, a large ratio of upper to target modulus excludes
cancellation immediately. -/
theorem mixed_numerator_ne_zero_of_dominance {P T : ℕ} (hP : 0 < P) (hT : 0 < T)
    {k l : ℤ} (hl : l ≠ 0) {B : ℝ} (hkB : |(k : ℝ)| ≤ B)
    (hdominance : B * T < P) : k * (T : ℤ) + l * (P : ℤ) ≠ 0 := by
  intro hrel
  obtain ⟨hk, heq⟩ := mixed_relation_abs_products hP hT hl hrel
  have hlone : (1 : ℝ) ≤ l.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hl
  have hkB' : (k.natAbs : ℝ) ≤ B := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hkB
  have heq' : (k.natAbs : ℝ) * T = (l.natAbs : ℝ) * P := by exact_mod_cast heq
  nlinarith

end GelfondSarnak.TestGeometry
