module

public import GelfondSarnak.Transfer.PolynomialData

@[expose] public section

/-! # The finite original polynomial data and their unchanged local slopes -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Polynomial PolynomialRows Targets Parameters

/-- The actual finite polynomial data retain the original nonnegative
mass, every original center, and every original integer step. -/
def polynomialLocalData (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    {count : ℕ} (mass : Fin count → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (center : Fin count → ℤ) (step : Fin count → ℕ) (hstep : ∀ i, 1 ≤ step i)
    (returnModulus : ℕ) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree) : LocalData shape count where
  mass := mass
  mass_nonneg := hmass
  datum i := polynomialLocalDatum shape P hP multiplier hmultiplier position (center i : ℝ)
    (step i) returnModulus (hstep i) hreturn twist htwist

/-- The exact derivative slopes at the original outer sample. -/
def polynomialLocalSlopes (shape : LocalShape) (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    {count : ℕ} (center : Fin count → ℤ) (step : Fin count → ℕ) (N : ℝ) :
    LocalSlopes shape count N :=
  fun i x label => (step i : ℝ) *
    (scaledInputPolynomial P (multiplier label.1) (position label)).derivative.eval
      ((center i : ℝ) + (x.val : ℝ))

/-- Paper: b:sp-trans, b:sp-lowform. The local slopes are
precisely the derivatives of the actual translated input polynomials. -/
theorem polynomialLocalData_slope (shape : LocalShape) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (multiplier : Fin shape.groups → ℝ)
    (hmultiplier : ∀ i, multiplier i ≠ 0) (position : LocalLabel shape → ℝ)
    {count : ℕ} (mass : Fin count → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (center : Fin count → ℤ) (step : Fin count → ℕ) (hstep : ∀ i, 1 ≤ step i)
    (returnModulus : ℕ) (hreturn : 1 ≤ returnModulus)
    (twist : ℝ[X]) (htwist : twist.natDegree ≤ shape.twistDegree)
    (N : ℝ) (i : Fin count) (x : Fin (localOuterLength N)) (label : LocalLabel shape) :
    polynomialLocalSlopes shape P multiplier position center step N i x label =
      (step i : ℝ) *
        (((polynomialLocalData shape P hP multiplier hmultiplier position mass hmass center step hstep
          returnModulus hreturn twist htwist).datum i).polynomial label).derivative.eval (x.val : ℝ) := by
  simp only [polynomialLocalSlopes, polynomialLocalData, polynomialLocalDatum, derivative_taylor_eval,
    add_comm (x.val : ℝ) (center i : ℝ)]

/-- Paper: b:sp-trans, b:sp-base. Polynomial transfer retains
only the reference label, so the original offset requirement is empty
for the actual data measure, without any additional distribution premise. -/
theorem singleton_retained_offset_tests {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) {count : ℕ} (data : LocalData shape count) :
    LocalOffsetTests grid data := by
  intro label hlabel hne
  rw [hretained, Finset.mem_singleton] at hlabel
  exact False.elim (hne hlabel)

/-- Paper: b:sp-lowform. The original retained slope identity
is exact for the singleton reference family, for every original sample. -/
theorem singleton_retained_slopes {shape : LocalShape} {fixed : LocalFixed shape}
    (hretained : fixed.retained = {fixed.reference}) {N : ℝ} {count : ℕ}
    (slopes : LocalSlopes shape count N) (i : Fin count) (x : Fin (localOuterLength N)) :
    ∀ label ∈ fixed.retained, slopes i x label = slopes i x fixed.reference := by
  intro label hlabel
  rw [hretained, Finset.mem_singleton] at hlabel
  rw [hlabel]

/-- Paper: b:sp-lowform. Every literal original outer sample
lies inside the full real input box required by the local affine form. -/
theorem localOuterSample_input_bound (N : ℝ) (x : Fin (localOuterLength N)) :
    |(x.val : ℝ)| ≤ 2 * N ^ (2 : ℕ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hx : (x.val : ℝ) ≤ localOuterLength N := by exact_mod_cast x.isLt.le
  have hL : (localOuterLength N : ℝ) ≤ N ^ (2 : ℕ) := by
    simpa only [localOuterLength, Int.floor_toNat] using Nat.floor_le (sq_nonneg N)
  nlinarith [sq_nonneg N]

end GelfondSarnak.Transfer
