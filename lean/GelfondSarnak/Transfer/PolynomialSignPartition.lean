import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Uniform sign partitions for the original polynomial inputs

The cut consists of all real roots of the original finite polynomial family.
Its rank uses both strict and weak cuts. Thus a real root has its own cell;
isolated nonnegative points are retained rather than discarded. Every cell
in an original integer interval is again an interval, and its sign vector
is constant. The number of cells is at most twice the sum of degrees plus
one, independently of every coefficient and root location.
-/

set_option autoImplicit false

noncomputable section

open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.Transfer

/-- The strict and weak root ranks distinguish every root from both adjacent
open cells. This definition also applies to an empty root cut. -/
def rootCellIndex (cut : Finset ℝ) (x : ℝ) : ℕ :=
  (cut.filter (fun root => root < x)).card +
    (cut.filter (fun root => root ≤ x)).card

/-- Paper: b:glob-coefficient-uniformity. The exact root cell index
has at most `2 * card cut + 1` possible values. -/
theorem rootCellIndex_le (cut : Finset ℝ) (x : ℝ) :
    rootCellIndex cut x ≤ 2 * cut.card := by
  have hstrict := Finset.card_filter_le cut (fun root => root < x)
  have hweak := Finset.card_filter_le cut (fun root => root ≤ x)
  unfold rootCellIndex
  omega

/-- Paper: b:glob-coefficient-uniformity. Root cells occur in their original order. -/
theorem rootCellIndex_monotone (cut : Finset ℝ) : Monotone (rootCellIndex cut) := by
  intro x y hxy
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro root hroot
    rcases Finset.mem_filter.mp hroot with ⟨hroot, hlt⟩
    exact Finset.mem_filter.mpr ⟨hroot, hlt.trans_le hxy⟩
  · apply Finset.card_le_card
    intro root hroot
    rcases Finset.mem_filter.mp hroot with ⟨hroot, hle⟩
    exact Finset.mem_filter.mpr ⟨hroot, hle.trans hxy⟩

private theorem root_cuts_eq_of_cell_eq {cut : Finset ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hcell : rootCellIndex cut x = rootCellIndex cut y) :
    cut.filter (fun root => root < x) = cut.filter (fun root => root < y) ∧
      cut.filter (fun root => root ≤ x) = cut.filter (fun root => root ≤ y) := by
  have hstrict : cut.filter (fun root => root < x) ⊆ cut.filter (fun root => root < y) := by
    intro root hroot
    rcases Finset.mem_filter.mp hroot with ⟨hroot, hlt⟩
    exact Finset.mem_filter.mpr ⟨hroot, hlt.trans_le hxy⟩
  have hweak : cut.filter (fun root => root ≤ x) ⊆ cut.filter (fun root => root ≤ y) := by
    intro root hroot
    rcases Finset.mem_filter.mp hroot with ⟨hroot, hle⟩
    exact Finset.mem_filter.mpr ⟨hroot, hle.trans hxy⟩
  have hs := Finset.card_le_card hstrict
  have hw := Finset.card_le_card hweak
  unfold rootCellIndex at hcell
  exact ⟨Finset.eq_of_subset_of_card_le hstrict (by omega),
    Finset.eq_of_subset_of_card_le hweak (by omega)⟩

/-- Paper: b:glob-coefficient-uniformity. Distinct points in one
cell enclose no root, including their two endpoints. -/
theorem rootCellIndex_no_root {cut : Finset ℝ} {x y : ℝ}
    (hxy : x < y) (hcell : rootCellIndex cut x = rootCellIndex cut y)
    {root : ℝ} (hroot : root ∈ cut) (hleft : x ≤ root) (hright : root ≤ y) : False := by
  obtain ⟨hstrict, hweak⟩ := root_cuts_eq_of_cell_eq hxy.le hcell
  by_cases hlt : root < y
  · have hmem : root ∈ cut.filter (fun root => root < y) :=
      Finset.mem_filter.mpr ⟨hroot, hlt⟩
    rw [← hstrict] at hmem
    exact (not_lt_of_ge hleft) (Finset.mem_filter.mp hmem).2
  · have heq : root = y := le_antisymm hright (le_of_not_gt hlt)
    subst root
    have hmem : y ∈ cut.filter (fun root => root ≤ y) :=
      Finset.mem_filter.mpr ⟨hroot, le_rfl⟩
    rw [← hweak] at hmem
    exact (not_le_of_gt hxy) (Finset.mem_filter.mp hmem).2

/-- Paper: b:glob-coefficient-uniformity. A root occupies its own
singleton cell. This is the endpoint convention needed to keep isolated
nonnegative arguments in the zero-extended digital sum. -/
theorem rootCellIndex_eq_at_root {cut : Finset ℝ} {root x : ℝ}
    (hroot : root ∈ cut) (hcell : rootCellIndex cut root = rootCellIndex cut x) :
    x = root := by
  rcases lt_trichotomy root x with hlt | heq | hgt
  · exact False.elim (rootCellIndex_no_root hlt hcell hroot le_rfl hlt.le)
  · exact heq.symm
  · exact False.elim (rootCellIndex_no_root hgt hcell.symm hroot hgt.le le_rfl)

private theorem polynomial_nonnegative_on_ordered_root_cell (polynomial : ℝ[X])
    {cut : Finset ℝ} (hroots : polynomial.roots.toFinset ⊆ cut) {x y : ℝ}
    (hxy : x ≤ y) (hcell : rootCellIndex cut x = rootCellIndex cut y) :
    0 ≤ polynomial.eval x ↔ 0 ≤ polynomial.eval y := by
  by_cases hzero : polynomial = 0
  · simp [hzero]
  rcases eq_or_lt_of_le hxy with heq | hlt
  · subst y
    rfl
  have hnozero : ∀ root ∈ Set.Icc x y, polynomial.eval root ≠ 0 := by
    intro root hroot heval
    have hmem : root ∈ polynomial.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hzero).mpr heval)
    exact rootCellIndex_no_root hlt hcell (hroots hmem) hroot.1 hroot.2
  constructor
  · intro hx
    by_contra hy
    have hy' : polynomial.eval y < 0 := lt_of_not_ge hy
    obtain ⟨root, hroot, heval⟩ :=
      intermediate_value_Icc' hxy polynomial.continuousOn ⟨hy'.le, hx⟩
    exact hnozero root hroot heval
  · intro hy
    by_contra hx
    have hx' : polynomial.eval x < 0 := lt_of_not_ge hx
    obtain ⟨root, hroot, heval⟩ :=
      intermediate_value_Icc hxy polynomial.continuousOn ⟨hx'.le, hy⟩
    exact hnozero root hroot heval

/-- Paper: b:glob-coefficient-uniformity. Nonnegativity is constant
on a root cell, for arbitrary real coefficients and in either point order. -/
theorem polynomial_nonnegative_on_root_cell (polynomial : ℝ[X])
    {cut : Finset ℝ} (hroots : polynomial.roots.toFinset ⊆ cut) {x y : ℝ}
    (hcell : rootCellIndex cut x = rootCellIndex cut y) :
    0 ≤ polynomial.eval x ↔ 0 ≤ polynomial.eval y := by
  rcases le_total x y with hxy | hyx
  · exact polynomial_nonnegative_on_ordered_root_cell polynomial hroots hxy hcell
  · exact (polynomial_nonnegative_on_ordered_root_cell polynomial hroots hyx hcell.symm).symm

/-- The union of the exact real root sets of the original finite family.
Identically zero polynomials contribute no cut and are nonnegative everywhere. -/
def polynomialRootCut {ι : Type*} [Fintype ι] (polynomial : ι → ℝ[X]) : Finset ℝ :=
  Finset.univ.biUnion (fun index => (polynomial index).roots.toFinset)

/-- Paper: b:glob-coefficient-uniformity. Every original root is in
the common cut, with no restriction on the other coefficients. -/
theorem polynomial_roots_subset_cut {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (index : ι) :
    (polynomial index).roots.toFinset ⊆ polynomialRootCut polynomial := by
  intro root hroot
  exact Finset.mem_biUnion.mpr ⟨index, Finset.mem_univ _, hroot⟩

/-- Paper: b:glob-coefficient-uniformity. The common root count is
bounded before all polynomial coefficients and root locations are chosen. -/
theorem polynomialRootCut_card_le {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) :
    (polynomialRootCut polynomial).card ≤ ∑ index, (polynomial index).natDegree := by
  calc
    (polynomialRootCut polynomial).card ≤
        ∑ index, (polynomial index).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ index, (polynomial index).natDegree := by
      apply Finset.sum_le_sum
      intro index _
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

/-- The finite root-cell index type; empty cells are harmless in sums. -/
abbrev PolynomialSignIndex {ι : Type*} [Fintype ι] (polynomial : ι → ℝ[X]) :=
  Fin (2 * (polynomialRootCut polynomial).card + 1)

/-- The exact nonnegative part of one original root cell in the given
integer set. Its order-connectedness is proved below, not assumed. -/
def polynomialNonnegativeCell {ι : Type*} [Fintype ι] (polynomial : ι → ℝ[X])
    (original : Finset ℕ) (index : PolynomialSignIndex polynomial) : Finset ℕ :=
  original.filter (fun n : ℕ =>
    rootCellIndex (polynomialRootCut polynomial) (n : ℝ) = index.val ∧
      ∀ label, 0 ≤ (polynomial label).eval (n : ℝ))

/-- Paper: b:glob-coefficient-uniformity. The number of original
nonnegative pieces has a coefficient-independent linear degree bound. -/
theorem polynomialSignIndex_card_le {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) :
    Fintype.card (PolynomialSignIndex polynomial) ≤
      2 * (∑ index, (polynomial index).natDegree) + 1 := by
  rw [Fintype.card_fin]
  have hroots := polynomialRootCut_card_le polynomial
  omega

/-- Paper: b:glob-coefficient-uniformity. Every original argument
with nonnegative digit inputs lies in exactly one of the explicit pieces. -/
theorem polynomialNonnegativeCell_union {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ) :
    Finset.univ.biUnion (polynomialNonnegativeCell polynomial original) =
      original.filter (fun n : ℕ => ∀ label, 0 ≤ (polynomial label).eval (n : ℝ)) := by
  ext n
  constructor
  · intro hn
    obtain ⟨index, _, hcell⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hcell).1, (Finset.mem_filter.mp hcell).2.2⟩
  · intro hn
    rcases Finset.mem_filter.mp hn with ⟨hn, hnonneg⟩
    let index : PolynomialSignIndex polynomial :=
      ⟨rootCellIndex (polynomialRootCut polynomial) (n : ℝ),
        by have := rootCellIndex_le (polynomialRootCut polynomial) (n : ℝ); omega⟩
    exact Finset.mem_biUnion.mpr ⟨index, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hn, rfl, hnonneg⟩⟩

/-- Paper: b:glob-coefficient-uniformity. Distinct root pieces are
disjoint even when the common nonnegativity set has singleton components. -/
theorem polynomialNonnegativeCell_disjoint {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    {first second : PolynomialSignIndex polynomial} (hne : first ≠ second) :
    Disjoint (polynomialNonnegativeCell polynomial original first)
      (polynomialNonnegativeCell polynomial original second) := by
  apply Finset.disjoint_left.mpr
  intro n hfirst hsecond
  apply hne
  apply Fin.ext
  exact (Finset.mem_filter.mp hfirst).2.1.symm.trans (Finset.mem_filter.mp hsecond).2.1

/-- Paper: b:glob-coefficient-uniformity. The exact zero-extended
sum splits into the disjoint original nonnegative cells. The test is made
on the integer floors before any conversion to natural digit arguments. -/
theorem sum_zeroExtended_polynomial_eq {ι β : Type*} [Fintype ι] [AddCommMonoid β]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ) (value : ℕ → β) :
    (∑ n ∈ original,
      if ∀ label, 0 ≤ Int.floor ((polynomial label).eval (n : ℝ)) then value n else 0) =
      ∑ index : PolynomialSignIndex polynomial,
        ∑ n ∈ polynomialNonnegativeCell polynomial original index, value n := by
  simp only [Int.floor_nonneg]
  rw [← Finset.sum_filter, ← polynomialNonnegativeCell_union polynomial original]
  apply Finset.sum_biUnion
  intro first _ second _ hne
  exact polynomialNonnegativeCell_disjoint polynomial original hne

/-- Paper: b:glob-coefficient-uniformity. Cutting an original
integer interval at the common real roots gives genuine integer intervals.
All original nonnegative singleton points are included. -/
theorem polynomialNonnegativeCell_ordConnected {ι : Type*} [Fintype ι]
    (polynomial : ι → ℝ[X]) (original : Finset ℕ)
    (horiginal : Set.OrdConnected (original : Set ℕ))
    (index : PolynomialSignIndex polynomial) :
    Set.OrdConnected (polynomialNonnegativeCell polynomial original index : Set ℕ) := by
  constructor
  intro first hfirst last hlast middle hmiddle
  rcases Finset.mem_filter.mp hfirst with ⟨hfirst, hfirstIndex, hfirstSign⟩
  rcases Finset.mem_filter.mp hlast with ⟨hlast, hlastIndex, _⟩
  have hleft : rootCellIndex (polynomialRootCut polynomial) (first : ℝ) ≤
      rootCellIndex (polynomialRootCut polynomial) (middle : ℝ) :=
    rootCellIndex_monotone _ (by exact_mod_cast hmiddle.1)
  have hright : rootCellIndex (polynomialRootCut polynomial) (middle : ℝ) ≤
      rootCellIndex (polynomialRootCut polynomial) (last : ℝ) :=
    rootCellIndex_monotone _ (by exact_mod_cast hmiddle.2)
  have hmiddleIndex : rootCellIndex (polynomialRootCut polynomial) (middle : ℝ) = index.val := by
    omega
  refine Finset.mem_filter.mpr ⟨horiginal.out hfirst hlast hmiddle, hmiddleIndex, ?_⟩
  intro label
  exact (polynomial_nonnegative_on_root_cell (polynomial label)
    (polynomial_roots_subset_cut polynomial label)
    (hfirstIndex.trans hmiddleIndex.symm)).mp (hfirstSign label)

/-- The literal original affine substitution, without changing any input
coefficient. The multiplier may even be zero in this elementary lemma. -/
def originalAffinePolynomial (polynomial : ℝ[X]) (multiplier position : ℝ) : ℝ[X] :=
  polynomial.comp (C multiplier * X + C position)

/-- Paper: b:glob-coefficient-uniformity. The cut is formed from
the actual original digit arguments `P(m*n+j)`, not a Taylor surrogate. -/
theorem originalAffinePolynomial_eval (polynomial : ℝ[X])
    (multiplier position n : ℝ) :
    (originalAffinePolynomial polynomial multiplier position).eval n =
      polynomial.eval (multiplier * n + position) := by
  simp only [originalAffinePolynomial, eval_comp, eval_add, eval_mul, eval_C, eval_X]

/-- Paper: b:glob-coefficient-uniformity. Original affine
substitution cannot increase the input degree. -/
theorem originalAffinePolynomial_natDegree_le (polynomial : ℝ[X])
    (multiplier position : ℝ) :
    (originalAffinePolynomial polynomial multiplier position).natDegree ≤ polynomial.natDegree := by
  have hlinear : (C multiplier * X + C position).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le
      (by simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le multiplier 1)
      (by simp)
  exact Polynomial.natDegree_comp_le.trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left polynomial.natDegree hlinear)

/-- Paper: b:glob-coefficient-uniformity. All one- or two-group
original arguments admit the explicit coefficient-uniform piece count.
The index type may be the original group/base/position label type. -/
theorem originalAffinePolynomial_partition_card_le {ι : Type*} [Fintype ι]
    (polynomial : ℝ[X]) (multiplier position : ι → ℝ) :
    Fintype.card (PolynomialSignIndex
      (fun label => originalAffinePolynomial polynomial (multiplier label) (position label))) ≤
      2 * (Fintype.card ι * polynomial.natDegree) + 1 := by
  apply (polynomialSignIndex_card_le _).trans
  have hsum : (∑ label : ι,
      (originalAffinePolynomial polynomial (multiplier label) (position label)).natDegree) ≤
      Fintype.card ι * polynomial.natDegree := by
    calc
      _ ≤ ∑ _label : ι, polynomial.natDegree :=
        Finset.sum_le_sum (fun label _ => originalAffinePolynomial_natDegree_le polynomial _ _)
      _ = _ := by simp
  omega

end GelfondSarnak.Transfer
