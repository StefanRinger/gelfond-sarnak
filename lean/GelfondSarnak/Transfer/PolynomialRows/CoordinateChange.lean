module

public import GelfondSarnak.Transfer.PolynomialRows.TaylorChange

@[expose] public section

/-! All Taylor terms of one genuine polynomial constraint are supplied by higher surviving
constraints. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-move.
The two families of genuine cleared coordinate prefactors obey the same
binomial shift bound, with only the stated first-coordinate `R₀` loss. -/
theorem ConstraintReturns.prefactor_shift {κ : Type*} (order : κ → ℕ) (linear d M : ℕ)
    (value radius : κ → ℝ) (returns : ConstraintReturns order linear d M value radius)
    (R₀ : ℕ) (hR₀ : 1 ≤ R₀) (hM : 1 ≤ M) (hMD : M ∣ d ^ 2)
    (hrelation : linear * M = R₀ * d)
    (a : κ) (k l : ℕ) (hk : 1 ≤ k) (horder : k + l ≤ order a)
    (x t : ℤ) {V : ℝ} (hV : 0 ≤ V) (hx : |(x : ℝ)| ≤ V) (ht : |(t : ℝ)| ≤ V) :
    circleNorm ((constraintPrefactor linear d M k : ℝ) * ((x : ℝ) + (d : ℝ) * t) ^ l * value a) ≤
      ((l : ℝ) + 1) * (2 : ℝ) ^ l * V ^ l * ((R₀ : ℝ) * radius a) := by
  rw [constraintPrefactor_cast hM hMD hk]
  split_ifs with hk1
  · exact returns.linear_shift order linear d M value radius R₀ hR₀ hM hrelation a l (by omega) x t hV hx ht
  · have hh := returns.higher_shift order linear d M value radius a k l (by omega) horder x t hV hx ht
    have hradius : 0 ≤ radius a := (circleNorm_nonneg _).trans (returns.1 a)
    have hR : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
    apply hh.trans
    exact mul_le_mul_of_nonneg_left (by nlinarith : radius a ≤ (R₀ : ℝ) * radius a) (by positivity)

/-- Higher original assigned order means a smaller original radius. -/
theorem assigned_radius_mono (degree : ℕ) {j k : ℕ} (hjk : j ≤ k)
    {N : ℝ} (hN : 1 ≤ N) :
    N ^ (-((weightH degree * k : ℕ) : ℝ)) ≤ N ^ (-((weightH degree * j : ℕ) : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  apply neg_le_neg
  exact_mod_cast Nat.mul_le_mul_left (weightH degree) hjk

/-- The explicit return loss for one positive Taylor order. -/
def shiftReturnDelta (degree : ℕ) (N V : ℝ) (R₀ rowOrder l : ℕ) : ℝ :=
  ((l : ℝ) + 1) * (2 : ℝ) ^ l * V ^ l *
    ((R₀ : ℝ) * N ^ (-((weightH degree * (rowOrder + l) : ℕ) : ℝ)))

/-- Paper: b:sp-move.
The actual cleared constraint coordinate changes by the sum of its
triangular higher-row return losses and its original coefficient errors.
Every return used here belongs to the original support at the base point. -/
theorem constraint_coordinate_change_estimate {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
    (degree denominator : ℕ) (hdenominator : 1 ≤ denominator) (v : κ)
    (hdegree : (rows v).natDegree ≤ degree)
    (model : (i : Fin degree) → DerivativeExpansion rows order active degree denominator v (i.val + 1))
    (linear d M R₀ k : ℕ) (hk : 1 ≤ k) (hkOrder : k ≤ order v)
    (hR₀ : 1 ≤ R₀) (hM : 1 ≤ M)
    (hlinear : constraintDenominator degree denominator ∣ linear)
    (hsquare : M * constraintDenominator degree denominator ∣ d ^ 2)
    (hrelation : linear * M = R₀ * d) (n x t : ℤ)
    {N V C E W P : ℝ} (hN : 1 ≤ N) (hV : 0 ≤ V)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hW : 1 ≤ W) (hP : 0 ≤ P)
    (hprefactor : (constraintPrefactor linear d M k : ℝ) ≤ P)
    (hx : |(x : ℝ)| ≤ V) (ht : |(t : ℝ)| ≤ V)
    (hw : |((x + (d : ℤ) * t : ℤ) : ℝ)| ≤ W)
    (hcoefficient : ∀ i a, |((model i).coefficient a : ℝ)| ≤ C)
    (herror : ∀ i, |(model i).error.eval (n : ℝ)| ≤ E)
    (returns : ConstraintReturns (fun a : active => order a) linear d M
      (fun a : active => (normalizedRow rows order denominator a).eval (n : ℝ))
      (fun a : active => N ^ (-((weightH degree * order a : ℕ) : ℝ)))) :
    circleNorm ((constraintPrefactor linear d M k : ℝ) *
      ((normalizedRow rows order denominator v).eval ((n : ℝ) + (x + (d : ℤ) * t : ℤ)) -
        (normalizedRow rows order denominator v).eval (n : ℝ))) ≤
      (Fintype.card κ : ℝ) * C *
        (∑ i ∈ Finset.range degree, shiftReturnDelta degree N V R₀ (order v) (i + 1)) +
        (degree : ℝ) * P * W ^ degree * E := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  apply normalized_row_change_bound rows order active degree denominator hdenominator v hdegree model
    (constraintPrefactor_dvd hlinear hsquare hk) n (x + (d : ℤ) * t)
    (shiftReturnDelta degree N V R₀ (order v)) hC hE hW hP
    (fun i hi => by unfold shiftReturnDelta; positivity) hprefactor hw hcoefficient herror
  intro i a ha horder
  have hMdiv : M ∣ d ^ 2 := (dvd_mul_right M _).trans hsquare
  have hh := returns.prefactor_shift (fun a : active => order a) linear d M _ _
    R₀ hR₀ hM hMdiv hrelation ⟨a, ha⟩ k (i.val + 1) hk (by change k + (i.val + 1) ≤ order a; omega) x t hV hx ht
  have hradius := assigned_radius_mono degree horder hN
  have hbound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hradius (Nat.cast_nonneg R₀))
    (by positivity : 0 ≤ (((i.val + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (i.val + 1) * V ^ (i.val + 1))
  apply le_trans ?_ hbound
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh

end
end GelfondSarnak.Transfer.PolynomialRows
