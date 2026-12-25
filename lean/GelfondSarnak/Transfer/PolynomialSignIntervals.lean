import GelfondSarnak.Transfer.PolynomialSignPartition
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact natural intervals for the original polynomial sign cells

Every finite order-connected natural set is written as its least point
plus `range card`. Empty cells have length zero. Singleton cells have
length one, including cells consisting of a polynomial root. The change
of indices preserves the original sum and its original real bounds.
-/

set_option autoImplicit false

noncomputable section

open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.Transfer

/-- The least original point, with origin zero for the empty interval. -/
def naturalIntervalStart (points : Finset ℕ) : ℕ :=
  if h : points.Nonempty then points.min' h else 0

/-- Paper: b:glob-coefficient-uniformity. An empty cell has the
canonical origin zero and contributes a range of length zero. -/
@[simp] theorem naturalIntervalStart_empty :
    naturalIntervalStart ∅ = 0 := by
  simp [naturalIntervalStart]

/-- Paper: b:glob-coefficient-uniformity. A singleton original
cell keeps its point as origin and has exactly one summation index. -/
theorem naturalInterval_singleton (point : ℕ) :
    naturalIntervalStart {point} = point ∧ ({point} : Finset ℕ).card = 1 := by
  simp [naturalIntervalStart]

private theorem ordConnected_finset_eq_Icc (points : Finset ℕ)
    (hconnected : Set.OrdConnected (points : Set ℕ)) (hne : points.Nonempty) :
    points = Finset.Icc (points.min' hne) (points.max' hne) := by
  ext point
  constructor
  · intro hpoint
    exact Finset.mem_Icc.mpr ⟨points.min'_le point hpoint, points.le_max' point hpoint⟩
  · intro hpoint
    exact hconnected.out (points.min'_mem hne) (points.max'_mem hne)
      (Finset.mem_Icc.mp hpoint)

/-- Paper: b:glob-coefficient-uniformity. Every finite original
integer interval is exactly its least point plus a range of its original
cardinality. This includes the empty interval. -/
theorem ordConnected_finset_eq_shifted_range (points : Finset ℕ)
    (hconnected : Set.OrdConnected (points : Set ℕ)) :
    points = (Finset.range points.card).image (fun n => naturalIntervalStart points + n) := by
  by_cases hne : points.Nonempty
  · have hcard : points.card = points.max' hne + 1 - points.min' hne := by
      simpa only [Nat.card_Icc] using
        congrArg Finset.card (ordConnected_finset_eq_Icc points hconnected hne)
    have hstart : naturalIntervalStart points = points.min' hne := by
      simp only [naturalIntervalStart, dif_pos hne]
    have hminmax := points.min'_le_max' hne
    ext point
    constructor
    · intro hpoint
      have hmin := points.min'_le point hpoint
      have hmax := points.le_max' point hpoint
      refine Finset.mem_image.mpr ⟨point - naturalIntervalStart points, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        omega
      · omega
    · intro hpoint
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpoint
      have hnlt := Finset.mem_range.mp hn
      apply hconnected.out (points.min'_mem hne) (points.max'_mem hne)
      constructor <;> omega
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- Paper: b:glob-coefficient-uniformity. Every range index reads
back to an original point, with no endpoint discarded. -/
theorem ordConnected_finset_shifted_mem (points : Finset ℕ)
    (hconnected : Set.OrdConnected (points : Set ℕ))
    {n : ℕ} (hn : n ∈ Finset.range points.card) :
    naturalIntervalStart points + n ∈ points := by
  have hmem : naturalIntervalStart points + n ∈
      (Finset.range points.card).image (fun k => naturalIntervalStart points + k) :=
    Finset.mem_image.mpr ⟨n, hn, rfl⟩
  rwa [← ordConnected_finset_eq_shifted_range points hconnected] at hmem

/-- Paper: b:glob-coefficient-uniformity. The exact original sum
is preserved under the natural interval parametrization. -/
theorem sum_ordConnected_finset_eq_range {β : Type*} [AddCommMonoid β]
    (points : Finset ℕ) (hconnected : Set.OrdConnected (points : Set ℕ))
    (value : ℕ → β) :
    (∑ n ∈ points, value n) =
      ∑ n ∈ Finset.range points.card, value (naturalIntervalStart points + n) := by
  calc
    (∑ n ∈ points, value n) =
        ∑ n ∈ (Finset.range points.card).image
          (fun k => naturalIntervalStart points + k), value n :=
      congrArg (fun set : Finset ℕ => ∑ n ∈ set, value n)
        (ordConnected_finset_eq_shifted_range points hconnected)
    _ = _ := Finset.sum_image (fun _ _ _ _ heq => Nat.add_left_cancel heq)

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. Casting the
same original points to integers gives the literal integer center
`(A : ℤ) + n`, with exactly the same finite sum. -/
theorem sum_ordConnected_finset_eq_int_range {β : Type*} [AddCommMonoid β]
    (points : Finset ℕ) (hconnected : Set.OrdConnected (points : Set ℕ))
    (value : ℤ → β) :
    (∑ n ∈ points, value (n : ℤ)) =
      ∑ n ∈ Finset.range points.card,
        value ((naturalIntervalStart points : ℤ) + (n : ℤ)) := by
  simpa only [Nat.cast_add] using
    sum_ordConnected_finset_eq_range points hconnected (fun n => value (n : ℤ))

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. A finite
original interval inside the closed real dyadic bounds has the unchanged
endpoint allowance `card ≤ Y + 1`, including the empty and singleton cases. -/
theorem ordConnected_finset_card_le_dyadic (points : Finset ℕ)
    (hconnected : Set.OrdConnected (points : Set ℕ)) {Y : ℝ} (hY : 0 ≤ Y)
    (hbound : ∀ n ∈ points, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) :
    (points.card : ℝ) ≤ Y + 1 := by
  by_cases hne : points.Nonempty
  · have hcard : points.card = points.max' hne + 1 - points.min' hne := by
      simpa only [Nat.card_Icc] using
        congrArg Finset.card (ordConnected_finset_eq_Icc points hconnected hne)
    have hminmax := points.min'_le_max' hne
    have hlength : points.card + points.min' hne = points.max' hne + 1 := by omega
    have hlengthReal : (points.card : ℝ) + (points.min' hne : ℝ) =
        (points.max' hne : ℝ) + 1 := by exact_mod_cast hlength
    have hfirst := (hbound _ (points.min'_mem hne)).1
    have hlast := (hbound _ (points.max'_mem hne)).2
    linarith
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    linarith

/-- The unchanged least point of a polynomial sign cell. -/
def polynomialSignIntervalStart {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (index : PolynomialSignIndex polynomial) : ℕ :=
  naturalIntervalStart (polynomialNonnegativeCell polynomial original index)

/-- The original number of points in a polynomial sign cell. -/
def polynomialSignIntervalLength {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (index : PolynomialSignIndex polynomial) : ℕ :=
  (polynomialNonnegativeCell polynomial original index).card

/-- Paper: b:glob-coefficient-uniformity. Every actual sign cell
is exactly the natural interval used by the row-selection input. -/
theorem polynomialNonnegativeCell_eq_interval {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ))
    (index : PolynomialSignIndex polynomial) :
    polynomialNonnegativeCell polynomial original index =
      (Finset.range (polynomialSignIntervalLength polynomial original index)).image
        (fun n => polynomialSignIntervalStart polynomial original index + n) :=
  ordConnected_finset_eq_shifted_range _
    (polynomialNonnegativeCell_ordConnected polynomial original horiginal index)

/-- Paper: b:glob-coefficient-uniformity. Every index of the
represented cell still belongs to the original cell, including root points. -/
theorem polynomialSignInterval_mem {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ))
    (index : PolynomialSignIndex polynomial) {n : ℕ}
    (hn : n ∈ Finset.range (polynomialSignIntervalLength polynomial original index)) :
    polynomialSignIntervalStart polynomial original index + n ∈
      polynomialNonnegativeCell polynomial original index :=
  ordConnected_finset_shifted_mem _
    (polynomialNonnegativeCell_ordConnected polynomial original horiginal index) hn

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The new
interval centers retain the original dyadic bounds and all original
polynomial nonnegativity tests. -/
theorem polynomialSignInterval_bounds {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ)) {Y : ℝ}
    (hbound : ∀ n ∈ original, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (index : PolynomialSignIndex polynomial) {n : ℕ}
    (hn : n ∈ Finset.range (polynomialSignIntervalLength polynomial original index)) :
    Y ≤ ((polynomialSignIntervalStart polynomial original index + n : ℕ) : ℝ) ∧
      ((polynomialSignIntervalStart polynomial original index + n : ℕ) : ℝ) ≤ 2 * Y ∧
      ∀ label, 0 ≤ (polynomial label).eval
        ((polynomialSignIntervalStart polynomial original index + n : ℕ) : ℝ) := by
  have hmem := polynomialSignInterval_mem polynomial original horiginal index hn
  rcases Finset.mem_filter.mp hmem with ⟨horiginalPoint, _, hnonnegative⟩
  exact ⟨(hbound _ horiginalPoint).1, (hbound _ horiginalPoint).2, hnonnegative⟩

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The literal
length of every sign interval satisfies the original endpoint allowance. -/
theorem polynomialSignInterval_length_le {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ)) {Y : ℝ} (hY : 0 ≤ Y)
    (hbound : ∀ n ∈ original, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (index : PolynomialSignIndex polynomial) :
    (polynomialSignIntervalLength polynomial original index : ℝ) ≤ Y + 1 := by
  apply ordConnected_finset_card_le_dyadic _
    (polynomialNonnegativeCell_ordConnected polynomial original horiginal index) hY
  intro n hn
  exact hbound n (Finset.mem_filter.mp hn).1

/-- Paper: b:glob-coefficient-uniformity. The exact zero-extended
original sum is the sum over the actual natural sign intervals, each with
its original endpoints and cardinality. -/
theorem sum_zeroExtended_polynomial_eq_intervals {ι β : Type*}
    [Fintype ι] [AddCommMonoid β]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ)) (value : ℕ → β) :
    (∑ n ∈ original,
      if ∀ label, 0 ≤ Int.floor ((polynomial label).eval (n : ℝ)) then value n else 0) =
      ∑ index : PolynomialSignIndex polynomial,
        ∑ n ∈ Finset.range (polynomialSignIntervalLength polynomial original index),
          value (polynomialSignIntervalStart polynomial original index + n) := by
  rw [sum_zeroExtended_polynomial_eq]
  apply Finset.sum_congr rfl
  intro index _
  exact sum_ordConnected_finset_eq_range _
    (polynomialNonnegativeCell_ordConnected polynomial original horiginal index) value

/-- Paper: b:glob-coefficient-uniformity, b:sp-trans. The same exact
decomposition uses literal integer centers for the original translation
interface; all floors and the original zero extension remain unchanged. -/
theorem sum_zeroExtended_polynomial_eq_int_intervals {ι β : Type*}
    [Fintype ι] [AddCommMonoid β]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ)) (value : ℤ → β) :
    (∑ n ∈ original,
      if ∀ label, 0 ≤ Int.floor ((polynomial label).eval (n : ℝ))
      then value (n : ℤ) else 0) =
      ∑ index : PolynomialSignIndex polynomial,
        ∑ n ∈ Finset.range (polynomialSignIntervalLength polynomial original index),
          value ((polynomialSignIntervalStart polynomial original index : ℤ) + (n : ℤ)) := by
  simpa only [Nat.cast_add] using
    sum_zeroExtended_polynomial_eq_intervals polynomial original horiginal
      (fun n => value (n : ℤ))

end GelfondSarnak.Transfer
