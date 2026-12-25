import GelfondSarnak.Transfer.PolynomialSignIntervals
import GelfondSarnak.Transfer.PolynomialPeriodicExtension
import GelfondSarnak.Differencing.Interval
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact sign-interval transfer for the original digital phase

The cuts use the actual arguments `P(multiplier(group) * n + position(label))`.
The original digital phase already contains their common zero extension.
Every retained piece is the canonical interval from `PolynomialSignIntervals`.
Its integer center, dyadic bounds, cardinality, and normalization are unchanged.
The periodic parameters may be chosen separately on each piece. The final
norm statements only sum supplied piece bounds; they assert no estimate B.
-/

set_option autoImplicit false

noncomputable section

open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Parameters

/-- The exact polynomial family at the original group/base/position labels. -/
def originalPolynomialSignFamily {shape : LocalShape} (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ) :
    LocalLabel shape → ℝ[X] :=
  fun label => originalAffinePolynomial P (multiplier label.1) (position label)

/-- The original root-cell indices, including harmless empty cells. -/
abbrev OriginalPolynomialSignIndex {shape : LocalShape} (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ) :=
  PolynomialSignIndex (originalPolynomialSignFamily P multiplier position)

/-- The unchanged least natural point of the original sign cell. -/
abbrev originalPolynomialSignStart {shape : LocalShape} (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (original : Finset ℕ) (index : OriginalPolynomialSignIndex P multiplier position) : ℕ :=
  polynomialSignIntervalStart (originalPolynomialSignFamily P multiplier position) original index

/-- The unchanged original cardinality of the sign cell. -/
abbrev originalPolynomialSignLength {shape : LocalShape} (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (original : Finset ℕ) (index : OriginalPolynomialSignIndex P multiplier position) : ℕ :=
  polynomialSignIntervalLength (originalPolynomialSignFamily P multiplier position) original index

private theorem integer_sign_center_eq_natural (start n : ℕ) :
    (((start : ℤ) + (n : ℤ) : ℤ) : ℝ) = ((start + n : ℕ) : ℝ) := by
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add]

private theorem natural_Ico_sum_eq_intervalSum (A : ℤ) (hA : 0 ≤ A)
    (L : ℕ) (value : ℤ → ℂ) :
    (∑ n ∈ Finset.Ico A.toNat (A.toNat + L), value (n : ℤ)) = intervalSum A L value := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, Nat.cast_add, Int.toNat_of_nonneg hA, intervalSum]

private theorem natural_Ico_ordConnected (A L : ℕ) :
    Set.OrdConnected ((Finset.Ico A (A + L) : Finset ℕ) : Set ℕ) := by
  simpa only [Finset.coe_Ico] using
    (Set.ordConnected_Ico : Set.OrdConnected (Set.Ico A (A + L)))

/-- Paper: b:glob-coefficient-uniformity. The exact original
argument family has at most `2 * card(LocalLabel) * degree + 1` cells,
uniformly in every lower coefficient, multiplier, and position. -/
theorem originalPolynomialSignIndex_card_le {shape : LocalShape} (P : ℝ[X])
    (hP : P.natDegree ≤ shape.degree)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ) :
    Fintype.card (OriginalPolynomialSignIndex P multiplier position) ≤
      2 * (Fintype.card (LocalLabel shape) * shape.degree) + 1 := by
  have hcard := originalAffinePolynomial_partition_card_le P
    (fun label : LocalLabel shape => multiplier label.1) position
  exact hcard.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (Fintype.card (LocalLabel shape)) hP)) 1)

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The actual digital sum, with its common zero
extension, is exactly the sum of its canonical nonnegative integer intervals. No new phase or
support condition is substituted for the original one. -/
theorem originalPolynomialPhase_sum_eq_signIntervals {shape : LocalShape}
    (P : ℝ[X]) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ)) :
    (∑ n ∈ original, originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) =
      ∑ index : OriginalPolynomialSignIndex P multiplier position,
        intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
          (originalPolynomialSignLength P multiplier position original index)
          (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) := by
  have hzero (n : ℕ) :
      (if ∀ label : LocalLabel shape,
          0 ≤ Int.floor (P.eval (multiplier label.1 * (n : ℝ) + position label)) then
        originalPolynomialPhase shape P weights multiplier position twist (n : ℝ) else 0) =
          originalPolynomialPhase shape P weights multiplier position twist (n : ℝ) := by
    unfold originalPolynomialPhase
    split_ifs <;> rfl
  have h := sum_zeroExtended_polynomial_eq_int_intervals
    (originalPolynomialSignFamily P multiplier position) original horiginal
    (fun n : ℤ => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))
  simpa only [originalPolynomialSignFamily, originalAffinePolynomial_eval,
    Int.cast_natCast, hzero, intervalSum, originalPolynomialSignStart,
    originalPolynomialSignLength] using h

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The same
decomposition uses the literal original `intervalSum A L`, including
empty intervals. Its natural centers are exactly `Ico A.toNat (A.toNat+L)`. -/
theorem originalPolynomialPhase_intervalSum_eq_signIntervals {shape : LocalShape}
    (P : ℝ[X]) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (A : ℤ) (hA : 0 ≤ A) (L : ℕ) :
    intervalSum A L
        (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) =
      ∑ index : OriginalPolynomialSignIndex P multiplier position,
        intervalSum (originalPolynomialSignStart P multiplier position
          (Finset.Ico A.toNat (A.toNat + L)) index : ℤ)
          (originalPolynomialSignLength P multiplier position
            (Finset.Ico A.toNat (A.toNat + L)) index)
          (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) := by
  have hsum := natural_Ico_sum_eq_intervalSum A hA L
    (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))
  have h := originalPolynomialPhase_sum_eq_signIntervals P weights multiplier position twist
    (Finset.Ico A.toNat (A.toNat + L)) (natural_Ico_ordConnected A.toNat L)
  calc
    _ = ∑ n ∈ Finset.Ico A.toNat (A.toNat + L),
        originalPolynomialPhase shape P weights multiplier position twist (n : ℝ) := by
      simpa only [Int.cast_natCast] using hsum.symm
    _ = _ := h

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. Every
canonical integer center retains the original dyadic bounds and all
nonnegative floor tests. Singleton root cells are included. -/
theorem originalPolynomialSignInterval_bounds {shape : LocalShape} (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (original : Finset ℕ) (horiginal : Set.OrdConnected (original : Set ℕ))
    {Y : ℝ} (hbound : ∀ n ∈ original, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (index : OriginalPolynomialSignIndex P multiplier position) {n : ℕ}
    (hn : n ∈ Finset.range (originalPolynomialSignLength P multiplier position original index)) :
    let center : ℤ := (originalPolynomialSignStart P multiplier position original index : ℤ) + n
    Y ≤ (center : ℝ) ∧ (center : ℝ) ≤ 2 * Y ∧
      ∀ label : LocalLabel shape,
        0 ≤ Int.floor (P.eval (multiplier label.1 * (center : ℝ) + position label)) := by
  have h := polynomialSignInterval_bounds (originalPolynomialSignFamily P multiplier position)
    original horiginal hbound index hn
  dsimp only
  rw [integer_sign_center_eq_natural]
  refine ⟨h.1, h.2.1, ?_⟩
  intro label
  apply Int.floor_nonneg.mpr
  simpa only [originalPolynomialSignFamily, originalAffinePolynomial_eval] using h.2.2 label

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. Every
canonical piece keeps the exact original endpoint allowance `L ≤ Y+1`. -/
theorem originalPolynomialSignInterval_length_le {shape : LocalShape} (P : ℝ[X])
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (original : Finset ℕ) (horiginal : Set.OrdConnected (original : Set ℕ))
    {Y : ℝ} (hY : 0 ≤ Y)
    (hbound : ∀ n ∈ original, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (index : OriginalPolynomialSignIndex P multiplier position) :
    (originalPolynomialSignLength P multiplier position original index : ℝ) ≤ Y + 1 :=
  polynomialSignInterval_length_le (originalPolynomialSignFamily P multiplier position)
    original horiginal hY hbound index

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. On one
actual sign interval, the periodic and original digital interval sums
are identical under the actual top-modulus bounds. The local parameters
are arbitrary here and may be chosen separately for every sign interval. -/
theorem periodicPolynomialPhase_signInterval_eq_original {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon N : ℝ) (P : ℝ[X])
    (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X])
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (original : Finset ℕ) (horiginal : Set.OrdConnected (original : Set ℕ))
    (index : OriginalPolynomialSignIndex P multiplier position)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hupper : ∀ n ∈ Finset.range (originalPolynomialSignLength P multiplier position original index),
      ∀ label : LocalLabel shape,
        Int.floor (P.eval (multiplier label.1 *
          (((originalPolynomialSignStart P multiplier position original index : ℤ) +
            (n : ℤ) : ℤ) : ℝ) + position label)) <
          (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^
            localUpperHeight fixed epsilon N label.2.1) :
    intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
        (originalPolynomialSignLength P multiplier position original index)
        (fun n => periodicPolynomialPhase fixed epsilon N P weights multiplier position twist (n : ℝ)) =
      intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
        (originalPolynomialSignLength P multiplier position original index)
        (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) := by
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro n hn
  apply periodicPolynomialPhase_eq_originalPhase fixed epsilon N P hP weights
    multiplier hmultiplier position twist htwist _ hQ hw
  · intro label
    have hmem := polynomialSignInterval_mem (originalPolynomialSignFamily P multiplier position)
      original horiginal index hn
    have hsign := (Finset.mem_filter.mp hmem).2.2 label
    apply Int.floor_nonneg.mpr
    rw [integer_sign_center_eq_natural]
    simpa only [originalPolynomialSignFamily, originalAffinePolynomial_eval] using hsign
  · exact hupper n hn

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The original
digital sum is exactly the sum of periodic pieces even when each piece
chooses its own local stage, scale, epsilon, and actual top moduli. -/
theorem originalPolynomialPhase_sum_eq_periodicSignIntervals {shape : LocalShape}
    (P : ℝ[X]) (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X])
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (original : Finset ℕ) (horiginal : Set.OrdConnected (original : Set ℕ))
    (fixed : OriginalPolynomialSignIndex P multiplier position → LocalFixed shape)
    (epsilon scale : OriginalPolynomialSignIndex P multiplier position → ℝ)
    (hQ : ∀ index a, 2 ≤ localBaseRadix (fixed index) (epsilon index) (scale index) a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hupper : ∀ index,
      ∀ n ∈ Finset.range (originalPolynomialSignLength P multiplier position original index),
      ∀ label : LocalLabel shape,
        Int.floor (P.eval (multiplier label.1 *
          (((originalPolynomialSignStart P multiplier position original index : ℤ) +
            (n : ℤ) : ℤ) : ℝ) + position label)) <
          (localBaseRadix (fixed index) (epsilon index) (scale index) label.2.1 : ℤ) ^
            localUpperHeight (fixed index) (epsilon index) (scale index) label.2.1) :
    (∑ n ∈ original, originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) =
      ∑ index : OriginalPolynomialSignIndex P multiplier position,
        intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
          (originalPolynomialSignLength P multiplier position original index)
          (fun n => periodicPolynomialPhase (fixed index) (epsilon index) (scale index)
            P weights multiplier position twist (n : ℝ)) := by
  rw [originalPolynomialPhase_sum_eq_signIntervals P weights multiplier position twist original horiginal]
  apply Finset.sum_congr rfl
  intro index _
  exact (periodicPolynomialPhase_signInterval_eq_original (fixed index) (epsilon index) (scale index)
    P hP weights multiplier hmultiplier position twist htwist original horiginal index
    (hQ index) hw (hupper index)).symm

/-- Paper: b:glob-coefficient-uniformity. Supplied uniform bounds
for the canonical original pieces sum with exactly the fixed degree and
label-count factor. Normalization remains by the original dyadic `Y`,
not by any individual piece length. This is only finite norm summation. -/
theorem norm_originalPolynomialPhase_sum_le_of_signIntervals {shape : LocalShape}
    (P : ℝ[X]) (hP : P.natDegree ≤ shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ)) (Y : ℝ) {bound : ℝ}
    (hbound : 0 ≤ bound)
    (hpiece : ∀ index : OriginalPolynomialSignIndex P multiplier position,
      ‖(Y : ℂ)⁻¹ *
        intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
          (originalPolynomialSignLength P multiplier position original index)
          (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))‖ ≤ bound) :
    ‖(Y : ℂ)⁻¹ *
      ∑ n ∈ original, originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)‖ ≤
        ((2 * (Fintype.card (LocalLabel shape) * shape.degree) + 1 : ℕ) : ℝ) * bound := by
  rw [originalPolynomialPhase_sum_eq_signIntervals P weights multiplier position twist original horiginal]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ index : OriginalPolynomialSignIndex P multiplier position,
        ‖(Y : ℂ)⁻¹ *
          intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
            (originalPolynomialSignLength P multiplier position original index)
            (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _index : OriginalPolynomialSignIndex P multiplier position, bound :=
      Finset.sum_le_sum (fun index _ => hpiece index)
    _ = (Fintype.card (OriginalPolynomialSignIndex P multiplier position) : ℝ) * bound := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast originalPolynomialSignIndex_card_le P hP multiplier position) hbound

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The fixed
piece-count factor applies directly to the original integer intervalSum,
with no replacement of its endpoints or its `1/Y` normalization. -/
theorem norm_originalPolynomialPhase_intervalSum_le_of_signIntervals {shape : LocalShape}
    (P : ℝ[X]) (hP : P.natDegree ≤ shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (position : LocalLabel shape → ℝ)
    (twist : ℝ[X]) (A : ℤ) (hA : 0 ≤ A) (L : ℕ) (Y : ℝ) {bound : ℝ}
    (hbound : 0 ≤ bound)
    (hpiece : ∀ index : OriginalPolynomialSignIndex P multiplier position,
      ‖(Y : ℂ)⁻¹ *
        intervalSum (originalPolynomialSignStart P multiplier position
          (Finset.Ico A.toNat (A.toNat + L)) index : ℤ)
          (originalPolynomialSignLength P multiplier position
            (Finset.Ico A.toNat (A.toNat + L)) index)
          (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))‖ ≤ bound) :
    ‖(Y : ℂ)⁻¹ * intervalSum A L
      (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))‖ ≤
        ((2 * (Fintype.card (LocalLabel shape) * shape.degree) + 1 : ℕ) : ℝ) * bound := by
  have h := norm_originalPolynomialPhase_sum_le_of_signIntervals P hP weights multiplier position twist
    (Finset.Ico A.toNat (A.toNat + L)) (natural_Ico_ordConnected A.toNat L) Y hbound hpiece
  have hsum := natural_Ico_sum_eq_intervalSum A hA L
    (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ))
  have hsum' :
      (∑ n ∈ Finset.Ico A.toNat (A.toNat + L),
        originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) =
      intervalSum A L
        (fun n => originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)) := by
    simpa only [Int.cast_natCast] using hsum
  rwa [hsum'] at h

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. A uniform
bound for periodic pieces, with independently chosen local parameters,
controls the unchanged zero-extended digital sum with exactly the fixed
piece-count factor. The periodic bounds remain explicit hypotheses. -/
theorem norm_originalPolynomialPhase_sum_le_of_periodicSignIntervals {shape : LocalShape}
    (P : ℝ[X]) (hP : P.natDegree = shape.degree) (weights : LocalWeights shape)
    (multiplier : Fin shape.groups → ℝ) (hmultiplier : ∀ i, multiplier i ≠ 0)
    (position : LocalLabel shape → ℝ) (twist : ℝ[X])
    (htwist : twist.natDegree ≤ shape.twistDegree)
    (original : Finset ℕ) (horiginal : Set.OrdConnected (original : Set ℕ))
    (fixed : OriginalPolynomialSignIndex P multiplier position → LocalFixed shape)
    (epsilon scale : OriginalPolynomialSignIndex P multiplier position → ℝ)
    (hQ : ∀ index a, 2 ≤ localBaseRadix (fixed index) (epsilon index) (scale index) a)
    (hw : ∀ a j, weights a j 0 = 0)
    (hupper : ∀ index,
      ∀ n ∈ Finset.range (originalPolynomialSignLength P multiplier position original index),
      ∀ label : LocalLabel shape,
        Int.floor (P.eval (multiplier label.1 *
          (((originalPolynomialSignStart P multiplier position original index : ℤ) +
            (n : ℤ) : ℤ) : ℝ) + position label)) <
          (localBaseRadix (fixed index) (epsilon index) (scale index) label.2.1 : ℤ) ^
            localUpperHeight (fixed index) (epsilon index) (scale index) label.2.1)
    (Y : ℝ) {bound : ℝ} (hbound : 0 ≤ bound)
    (hpiece : ∀ index : OriginalPolynomialSignIndex P multiplier position,
      ‖(Y : ℂ)⁻¹ *
        intervalSum (originalPolynomialSignStart P multiplier position original index : ℤ)
          (originalPolynomialSignLength P multiplier position original index)
          (fun n => periodicPolynomialPhase (fixed index) (epsilon index) (scale index)
            P weights multiplier position twist (n : ℝ))‖ ≤ bound) :
    ‖(Y : ℂ)⁻¹ *
      ∑ n ∈ original, originalPolynomialPhase shape P weights multiplier position twist (n : ℝ)‖ ≤
        ((2 * (Fintype.card (LocalLabel shape) * shape.degree) + 1 : ℕ) : ℝ) * bound := by
  apply norm_originalPolynomialPhase_sum_le_of_signIntervals P hP.le weights multiplier position twist
    original horiginal Y hbound
  intro index
  rw [← periodicPolynomialPhase_signInterval_eq_original (fixed index) (epsilon index) (scale index)
    P hP weights multiplier hmultiplier position twist htwist original horiginal index
    (hQ index) hw (hupper index)]
  exact hpiece index

end GelfondSarnak.Transfer
