module

public import GelfondSarnak.Recurrence.IntegerCharacters

@[expose] public section

/-! # Eliminating one coordinate in simultaneous recurrence

A short approximate integer relation lowers the dimension. The estimates
below retain all coefficients and errors explicitly; no asymptotic choice
of parameters is hidden in the algebraic step.
-/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. Isolate one coordinate in an approximate
integer relation after multiplication by any integer. -/
theorem integer_relation_coordinate_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (α : ι → ℝ) (i₀ : ι) (b : ℤ) :
    circleNorm ((a i₀ : ℝ) * (b : ℝ) * α i₀) ≤
      (b.natAbs : ℝ) * circleNorm (∑ i, (a i : ℝ) * α i) +
        ∑ i ∈ (univ : Finset ι).erase i₀,
          ((a i).natAbs : ℝ) * circleNorm ((b : ℝ) * α i) := by
  have hsum := Finset.sum_erase_add (univ : Finset ι)
    (fun i => (a i : ℝ) * α i) (Finset.mem_univ i₀)
  have heq : (a i₀ : ℝ) * (b : ℝ) * α i₀ =
      (b : ℝ) * (∑ i, (a i : ℝ) * α i) -
        ∑ i ∈ (univ : Finset ι).erase i₀, (a i : ℝ) * ((b : ℝ) * α i) := by
    calc
      _ = (b : ℝ) * ((∑ i, (a i : ℝ) * α i) -
          ∑ i ∈ (univ : Finset ι).erase i₀, (a i : ℝ) * α i) := by
        rw [← hsum]
        ring
      _ = _ := by
        rw [mul_sub]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [heq]
  exact (circleNorm_sub_le _ _).trans
    (add_le_add (circleNorm_int_mul_le _ _)
      ((circleNorm_sum_le _ _).trans (Finset.sum_le_sum
        (fun i _ => circleNorm_int_mul_le (a i) ((b : ℝ) * α i)))))

/-- Paper: a:weyl-inverse. Substitute explicit upper bounds in the
coordinate-elimination inequality. -/
theorem integer_relation_coordinate_bound_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (α : ι → ℝ) (i₀ : ι) (b : ℤ) (δ ε : ℝ)
    (hrelation : circleNorm (∑ i, (a i : ℝ) * α i) ≤ δ)
    (hother : ∀ i, i ≠ i₀ → circleNorm ((b : ℝ) * α i) ≤ ε) :
    circleNorm ((a i₀ : ℝ) * (b : ℝ) * α i₀) ≤
      (b.natAbs : ℝ) * δ +
        (∑ i ∈ (univ : Finset ι).erase i₀, ((a i).natAbs : ℝ)) * ε := by
  apply (integer_relation_coordinate_bound a α i₀ b).trans
  rw [Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hrelation (Nat.cast_nonneg _))
    (Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hother i (Finset.ne_of_mem_erase hi)) (Nat.cast_nonneg _)))

/-- Paper: a:weyl-inverse. The positive integer substitution has the
same error as its signed counterpart. -/
theorem circleNorm_positive_substitution (a : ℤ) (t k : ℕ) (x : ℝ) :
    circleNorm (x * ((a.natAbs * t : ℕ) : ℝ) ^ k) =
      circleNorm ((a : ℝ) ^ k * (t : ℝ) ^ k * x) := by
  rw [Nat.cast_mul, mul_pow]
  rw [show x * ((a.natAbs : ℝ) ^ k * (t : ℝ) ^ k) =
    (a.natAbs : ℝ) ^ k * ((t : ℝ) ^ k * x) by ring]
  rw [circleNorm_natAbs_pow_mul]
  congr 1
  ring

/-- Paper: a:weyl-inverse. All remaining coordinates gain only one
factor of the selected relation coefficient. -/
theorem other_coordinate_substitution_bound (a : ℤ) (t k : ℕ) (hk : 1 ≤ k)
    (x ε : ℝ) (hx : circleNorm ((a : ℝ) ^ (k - 1) * (t : ℝ) ^ k * x) ≤ ε) :
    circleNorm (x * ((a.natAbs * t : ℕ) : ℝ) ^ k) ≤ (a.natAbs : ℝ) * ε := by
  rw [circleNorm_positive_substitution]
  have hpow : (a : ℝ) ^ k = (a : ℝ) * (a : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hpow, mul_assoc, mul_assoc]
  exact (circleNorm_int_mul_le a _).trans
    (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hx) (Nat.cast_nonneg _))

/-- Paper: a:weyl-inverse. The selected coordinate is controlled by the
approximate relation and the lower-dimensional return errors. -/
theorem selected_coordinate_substitution_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (α : ι → ℝ) (i₀ : ι) (t k : ℕ) (hk : 1 ≤ k) (δ ε : ℝ)
    (hrelation : circleNorm (∑ i, (a i : ℝ) * α i) ≤ δ)
    (hother : ∀ i, i ≠ i₀ →
      circleNorm ((a i₀ : ℝ) ^ (k - 1) * (t : ℝ) ^ k * α i) ≤ ε) :
    circleNorm (α i₀ * (((a i₀).natAbs * t : ℕ) : ℝ) ^ k) ≤
      (((a i₀).natAbs : ℝ) ^ (k - 1) * (t : ℝ) ^ k) * δ +
        (∑ i ∈ (univ : Finset ι).erase i₀, ((a i).natAbs : ℝ)) * ε := by
  let b : ℤ := a i₀ ^ (k - 1) * (t : ℤ) ^ k
  have hb : (b : ℝ) = (a i₀ : ℝ) ^ (k - 1) * (t : ℝ) ^ k := by
    simp only [b, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hbabs : (b.natAbs : ℝ) = ((a i₀).natAbs : ℝ) ^ (k - 1) * (t : ℝ) ^ k := by
    simp only [b, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_pow]
  have hbound := integer_relation_coordinate_bound_of_le a α i₀ b δ ε hrelation
    (by simpa only [hb] using hother)
  rw [circleNorm_positive_substitution]
  have hpow : (a i₀ : ℝ) ^ k = (a i₀ : ℝ) * (a i₀ : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  simpa only [hb, hbabs, hpow, mul_assoc] using hbound

end GelfondSarnak.Recurrence
