module

public import GelfondSarnak.Differencing.FiniteLaw

@[expose] public section

/-!
# Exact interval endpoints and translation errors

Intervals consist of `A, ..., A + L - 1`. No cyclic replacement is made:
the two endpoint strips are kept explicitly before taking their norms.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators ComplexConjugate

/-- Paper: a:vd. Sum on an interval of exactly `L` integers. -/
def intervalSum (A : ℤ) (L : ℕ) (V : ℤ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range L, V (A + (n : ℤ))

/-- Paper: a:vd. Normalized interval average. -/
def intervalMean (A : ℤ) (L : ℕ) (V : ℤ → ℂ) : ℂ :=
  (L : ℂ)⁻¹ * intervalSum A L V

/-- Paper: a:vd. Adjacent integer intervals concatenate exactly. -/
theorem intervalSum_add_length (A : ℤ) (L K : ℕ) (V : ℤ → ℂ) :
    intervalSum A (L + K) V = intervalSum A L V + intervalSum (A + L) K V := by
  simp [intervalSum, Finset.sum_range_add, add_assoc]

/-- Paper: a:vd. Translation changes precisely two endpoint strips. -/
theorem intervalSum_shift_balance (A : ℤ) (L p : ℕ) (V : ℤ → ℂ) :
    intervalSum (A + p) L V - intervalSum A L V =
      intervalSum (A + L) p V - intervalSum A p V := by
  have h₁ := intervalSum_add_length A L p V
  have h₂ := intervalSum_add_length A p L V
  rw [Nat.add_comm p L] at h₂
  linear_combination h₁ - h₂

/-- Paper: a:vd. Bounded values give the exact interval-length norm bound. -/
theorem norm_intervalSum_le (A : ℤ) (L : ℕ) (V : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) : ‖intervalSum A L V‖ ≤ L := by
  calc
    ‖intervalSum A L V‖ ≤ ∑ n ∈ Finset.range L, ‖V (A + n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun n hn => hV _
    _ = L := by simp

/-- Paper: a:vd. Interval means retain the unit bound, including the empty interval. -/
theorem norm_intervalMean_le (A : ℤ) (L : ℕ) (V : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) : ‖intervalMean A L V‖ ≤ 1 := by
  by_cases hL : L = 0
  · simp [intervalMean, hL]
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [intervalMean, norm_mul]
  simp only [norm_inv, Complex.norm_natCast]
  calc
    (L : ℝ)⁻¹ * ‖intervalSum A L V‖ ≤ (L : ℝ)⁻¹ * L :=
      mul_le_mul_of_nonneg_left (norm_intervalSum_le A L V hV) (inv_nonneg.2 hLr.le)
    _ = 1 := inv_mul_cancel₀ hLr.ne'

/-- Paper: a:vd. The endpoint error for a positive shift is at most twice its length. -/
theorem norm_intervalSum_shift_nat_le (A : ℤ) (L p : ℕ) (V : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalSum (A + p) L V - intervalSum A L V‖ ≤ 2 * p := by
  rw [intervalSum_shift_balance]
  calc
    ‖intervalSum (A + L) p V - intervalSum A p V‖ ≤
      ‖intervalSum (A + L) p V‖ + ‖intervalSum A p V‖ := norm_sub_le _ _
    _ ≤ (p : ℝ) + p := add_le_add (norm_intervalSum_le _ _ _ hV) (norm_intervalSum_le _ _ _ hV)
    _ = 2 * p := by ring

/-- Paper: a:vd. Explicit normalized endpoint error for a positive shift. -/
theorem norm_intervalMean_shift_nat_le (A : ℤ) (L p : ℕ) (V : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalMean (A + p) L V - intervalMean A L V‖ ≤ 2 * p / L := by
  simp only [intervalMean, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (L : ℝ)⁻¹ * ‖intervalSum (A + p) L V - intervalSum A L V‖ ≤ (L : ℝ)⁻¹ * (2 * p) :=
      mul_le_mul_of_nonneg_left (norm_intervalSum_shift_nat_le A L p V hV)
        (inv_nonneg.2 (Nat.cast_nonneg L))
    _ = _ := by ring

/-- Paper: a:vd. Explicit normalized endpoint error for every signed shift. -/
theorem norm_intervalMean_shift_le (A : ℤ) (L : ℕ) (b : ℤ) (V : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalMean (A + b) L V - intervalMean A L V‖ ≤ 2 * b.natAbs / L := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg b
  · simpa using norm_intervalMean_shift_nat_le A L p V hV
  · have h := norm_intervalMean_shift_nat_le (A - p) L p V hV
    rw [norm_sub_rev] at h
    simpa [sub_eq_add_neg] using h

/-- Paper: a:vd. Shifting the function is the same as shifting the exact interval. -/
theorem intervalMean_shift (A : ℤ) (L : ℕ) (b : ℤ) (V : ℤ → ℂ) :
    intervalMean A L (fun y => V (y + b)) = intervalMean (A + b) L V := by
  unfold intervalMean intervalSum
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only
  congr 1
  ring

/-- Paper: a:vd. Interval averaging commutes with an arbitrary finite law. -/
theorem intervalMean_complex {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (A : ℤ) (L : ℕ) (V : ι → ℤ → ℂ) :
    intervalMean A L (fun y => p.complex (fun i => V i y)) =
      p.complex (fun i => intervalMean A L (V i)) := by
  simp only [intervalMean, intervalSum, FiniteLaw.complex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Paper: a:vd. Interval means are uniform finite expectations. -/
theorem intervalMean_eq_uniform (A : ℤ) {L : ℕ} (hL : 0 < L) (V : ℤ → ℂ) :
    letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    intervalMean A L V = (FiniteLaw.uniform (Fin L)).complex (fun n => V (A + n.val)) := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  rw [FiniteLaw.uniform_complex]
  simp only [Fintype.card_fin, intervalMean, intervalSum]
  rw [← Finset.sum_range (fun n : ℕ => V (A + (n : ℤ)))]

/-- Paper: a:vd. Cauchy--Schwarz on the original integer interval. -/
theorem norm_intervalMean_sq_le (A : ℤ) {L : ℕ} (hL : 0 < L) (V : ℤ → ℂ) :
    ‖intervalMean A L V‖ ^ 2 ≤
      (intervalMean A L (fun y => V y * conj (V y))).re := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  rw [intervalMean_eq_uniform A hL V, intervalMean_eq_uniform A hL,
    FiniteLaw.complex_re]
  have hnorm (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
    simpa [Complex.mul_re, Complex.normSq_apply] using Complex.normSq_eq_norm_sq z
  simp_rw [hnorm]
  exact (FiniteLaw.uniform (Fin L)).norm_complex_sq_le _

end GelfondSarnak
