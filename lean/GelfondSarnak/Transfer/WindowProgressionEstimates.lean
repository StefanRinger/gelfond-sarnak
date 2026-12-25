import GelfondSarnak.Targets.WindowTransfer
import GelfondSarnak.Arithmetic.ProgressionTransfer

/-! # Progression restrictions preserve the genuine window Type-I/II estimates

The finite Fourier expansion is applied to the original multiplicative
argument of each summand. Its coefficient norm mass is one, including
for Type II with arbitrary column coefficients. No progression modulus
enters either the constant or the column squared norm.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: a:weight-transfer, b:thm-window-transfer. A single
original residue mask has the same normalized Fourier expansion as the
existing progression sum. -/
theorem progression_mask_eq_fourier (f : ℕ → ℂ) (d : ℕ) [NeZero d]
    (a : ZMod d) (n : ℕ) :
    (if (n : ZMod d) = a then f n else 0) =
      (d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (-(k * a)) *
        (f n * e (((k.val : ℝ) / (d : ℝ)) * (n : ℝ))) := by
  simpa only [Finset.sum_filter, Finset.sum_singleton] using
    progression_sum_eq_fourier ({n} : Finset ℕ) f d a

/-- Paper: a:weight-transfer, b:thm-window-transfer. A finite
weighted sum with any original argument map retains a linear-phase-uniform
bound under a residue mask; repeated multiplicative arguments are allowed. -/
theorem progression_mask_linear_sum_bound {ι : Type*} (indices : Finset ι)
    (argument : ι → ℕ) (coefficient : ι → ℂ) (f : ℕ → ℂ)
    {bound : ℝ} (_hbound : 0 ≤ bound)
    (hlinear : ∀ theta : ℝ,
      ‖∑ i ∈ indices, coefficient i * f (argument i) *
        e (theta * (argument i : ℝ))‖ ≤ bound)
    (d : ℕ) [NeZero d] (a : ZMod d) :
    ‖∑ i ∈ indices, coefficient i *
      (if (argument i : ZMod d) = a then f (argument i) else 0)‖ ≤ bound := by
  have hexpansion : (∑ i ∈ indices, coefficient i *
      (if (argument i : ZMod d) = a then f (argument i) else 0)) =
      (d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (-(k * a)) *
        ∑ i ∈ indices, coefficient i * f (argument i) *
          e (((k.val : ℝ) / (d : ℝ)) * (argument i : ℝ)) := by
    simp_rw [progression_mask_eq_fourier]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpansion, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (d : ℝ)⁻¹ * ∑ k : ZMod d,
        ‖ZMod.stdAddChar (-(k * a)) *
          ∑ i ∈ indices, coefficient i * f (argument i) *
            e (((k.val : ℝ) / (d : ℝ)) * (argument i : ℝ))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (d : ℝ)⁻¹ * ∑ _k : ZMod d, bound := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      simpa only [ZMod.stdAddChar_apply, Circle.norm_coe, one_mul] using
        hlinear ((k.val : ℝ) / (d : ℝ))
    _ = bound := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
      field_simp

/-- Paper: a:weight-transfer, b:thm-window-transfer. Uniform
linear-phase Type I gives exactly the same Type-I parameters after an
arbitrary progression restriction. -/
theorem typeIEstimate_progression_mask {X U E C : ℝ} (f : ℕ → ℂ)
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hlinear : ∀ theta : ℝ,
      TypeIEstimate X U E C (fun n => f n * e (theta * (n : ℝ))))
    (d : ℕ) [NeZero d] (a : ZMod d) :
    TypeIEstimate X U E C (fun n => if (n : ZMod d) = a then f n else 0) := by
  intro interval m hm hmUpper
  have h := progression_mask_linear_sum_bound (Finset.Icc 1 ⌊2 * X⌋₊)
    (fun n => m * n) (fun n => if m * n ∈ interval.indices then (1 : ℂ) else 0) f
    (by positivity : 0 ≤ C * (X / (m : ℝ)) * E) ?_ d a
  · simpa only [typeISum, ite_mul, one_mul, zero_mul] using h
  · intro theta
    simpa only [typeISum, ite_mul, one_mul, zero_mul] using
      hlinear theta interval m hm hmUpper

/-- Paper: a:l2-bilinear, b:thm-window-transfer. Progression
Fourier averaging preserves the genuine Type-II norm, including arbitrary
column coefficients through their unchanged actual squared norm. -/
theorem typeIIEstimate_progression_mask {X U E C : ℝ} (f : ℕ → ℂ)
    (hE : 0 ≤ E)
    (hlinear : ∀ theta : ℝ,
      TypeIIEstimate X U E C (fun n => f n * e (theta * (n : ℝ))))
    (d : ℕ) [NeZero d] (a : ZMod d) :
    TypeIIEstimate X U E C (fun n => if (n : ZMod d) = a then f n else 0) := by
  intro interval M Y hM hY hMU hYU hXY hYX row column hrow
  have h := progression_mask_linear_sum_bound
    ((Finset.Ico M (2 * M)) ×ˢ (Finset.Ico Y (2 * Y)))
    (fun pair => pair.1 * pair.2)
    (fun pair => (row pair.1 * column pair.2) *
      (if pair.1 * pair.2 ∈ interval.indices then (1 : ℂ) else 0)) f
    (by positivity : 0 ≤ Real.sqrt C * (M : ℝ) * Real.sqrt (Y : ℝ) * E *
      Real.sqrt (∑ n ∈ Finset.Ico Y (2 * Y), ‖column n‖ ^ 2)) ?_ d a
  · have heq :
        typeIISum (fun n => if (n : ZMod d) = a then f n else 0) interval M Y row column =
          ∑ pair ∈ Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y),
            (row pair.1 * column pair.2 *
              (if pair.1 * pair.2 ∈ interval.indices then (1 : ℂ) else 0)) *
            (if ((pair.1 * pair.2 : ℕ) : ZMod d) = a then f (pair.1 * pair.2) else 0) := by
      rw [typeIISum, Finset.sum_product]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro n _
      split_ifs <;> ring
    rw [heq]
    simpa only [mul_assoc] using h
  · intro theta
    have hθ := hlinear theta interval M Y hM hY hMU hYU hXY hYX row column hrow
    have heqθ :
        (∑ pair ∈ Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y),
          (row pair.1 * column pair.2 *
            (if pair.1 * pair.2 ∈ interval.indices then (1 : ℂ) else 0)) *
            f (pair.1 * pair.2) * e (theta * ((pair.1 * pair.2 : ℕ) : ℝ))) =
          typeIISum (fun n => f n * e (theta * (n : ℝ))) interval M Y row column := by
      rw [typeIISum, Finset.sum_product]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro n _
      split_ifs <;> ring
    rw [heqθ]
    simpa only [mul_assoc] using hθ

/-- Paper: b:thm-window-transfer. The exact dyadic zero extension
keeps the original pointwise unit bound before progression restriction. -/
theorem norm_windowTwistedSequence_le_one (X : ℝ) (sequence : ℝ → ℕ → ℂ)
    (twist : Polynomial ℝ)
    (hbounded : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖sequence X n‖ ≤ 1)
    (n : ℕ) : ‖windowTwistedSequence X sequence twist n‖ ≤ 1 := by
  unfold windowTwistedSequence
  split_ifs with hn
  · simpa only [norm_mul, norm_e, mul_one] using hbounded n hn.1 hn.2
  · simp

/-- Paper: b:thm-window-transfer. An arbitrary progression mask
keeps the same original pointwise unit bound. -/
theorem norm_windowProgressionSequence_le_one (X : ℝ) (sequence : ℝ → ℕ → ℂ)
    (twist : Polynomial ℝ)
    (hbounded : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖sequence X n‖ ≤ 1)
    (d : ℕ) (a : ZMod d) (n : ℕ) :
    ‖windowProgressionSequence X sequence twist d a n‖ ≤ 1 := by
  unfold windowProgressionSequence
  split_ifs
  · exact norm_windowTwistedSequence_le_one X sequence twist hbounded n
  · simp

end GelfondSarnak.Transfer
