module

public import GelfondSarnak.Transfer.OriginalIntervalMass

@[expose] public section

/-! # The exact real-endpoint mass feeds all original local tests -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Paper: b:sp-trans. The local hypotheses use the actual
original data mass directly. This accepts the sharper mass estimate
with the real endpoint correction, without imposing a factor-two
estimate on the outer mass alone. -/
theorem originalPairData_hypotheses_of_mass {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) {K U : ℕ}
    (outer : Fin K → ℝ) (houter : ∀ n, 0 ≤ outer n)
    (weight : Fin K → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin K → Fin U → LocalDatum shape)
    (slope : Fin K → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ)
    (hU : 0 < U)
    (hmass : (∑ i, (originalPairData outer houter weight hweight datum).mass i) ≤ fixed.massBound)
    (hroot : ∀ n u, 0 < outer n → 0 < weight n u →
      ((datum n u).returnModulus : ℝ) ≤ Real.rpow N (19 / 25 : ℝ) ∧
        LocalRootTests grid (datum n u))
    (haffine : LocalAffineForm grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope))
    (hslope : LocalSlopeTests grid (originalPairData outer houter weight hweight datum)
      (originalPairSlopes N slope)) :
    LocalHypotheses grid (originalPairData outer houter weight hweight datum) := by
  refine ⟨hmass, ?_, ⟨originalPairSlopes N slope, haffine, hslope⟩,
    singleton_retained_offset_tests grid hretained _⟩
  intro i hi
  have hp := originalPairData_positive outer houter weight hweight datum hU i hi
  exact hroot _ _ hp.1 hp.2

/-- Paper: b:sp-trans, b:sp-inner. The actual original interval
mass, with its integer endpoint correction and genuine mean bound,
satisfies all hypotheses of A once its original root, affine and slope
tests are supplied. The singleton offset requirement is proved empty. -/
theorem originalIntervalPairData_hypotheses {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) (hmassBound : 2 ≤ fixed.massBound)
    {L U : ℕ} {Y : ℝ} (hY : 3 ≤ Y) (hL : (L : ℝ) ≤ Y + 1) (bad : Finset ℕ)
    (weight : Fin L → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin L → Fin U → LocalDatum shape)
    (slope : Fin L → Fin U → Fin (localOuterLength N) → LocalLabel shape → ℝ)
    (hU : 0 < U)
    (hmean : ∀ n : Fin L, n.val ∉ bad → Drawing.weightMean (weight n) ≤ 4 / 3)
    (hroot : ∀ n u, n.val ∉ bad → 0 < weight n u →
      ((datum n u).returnModulus : ℝ) ≤ Real.rpow N (19 / 25 : ℝ) ∧
        LocalRootTests grid (datum n u))
    (haffine : LocalAffineForm grid
      (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg (by linarith : 0 ≤ Y) bad)
        weight hweight datum) (originalPairSlopes N slope))
    (hslope : LocalSlopeTests grid
      (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg (by linarith : 0 ≤ Y) bad)
        weight hweight datum) (originalPairSlopes N slope)) :
    LocalHypotheses grid
      (originalPairData (originalIntervalMass Y bad) (originalIntervalMass_nonneg (by linarith : 0 ≤ Y) bad)
        weight hweight datum) := by
  apply originalPairData_hypotheses_of_mass grid hretained (originalIntervalMass Y bad)
    (originalIntervalMass_nonneg (by linarith : 0 ≤ Y) bad) weight hweight datum slope hU
    ((originalIntervalPairData_mass_le_two hY hL bad weight hweight datum hmean).trans hmassBound)
    _ haffine hslope
  intro n u hn hu
  exact hroot n u ((originalIntervalMass_pos_iff (by linarith : 0 < Y) bad n).mp hn) hu

end GelfondSarnak.Transfer
