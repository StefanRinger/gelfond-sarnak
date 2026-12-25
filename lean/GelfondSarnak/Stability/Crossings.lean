module

public import GelfondSarnak.Carry.ResidueReadout
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Polynomial crossings of digit boundaries

A changing digit window forces a continuous polynomial to cross an
integer level after scaling. A nonconstant polynomial has at most its
degree many preimages of each level. Integer segments covering one
preimage are counted directly.
-/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Set Polynomial
open scoped BigOperators

private theorem integer_between_of_floor_lt {u v : ℝ} (h : ⌊u⌋ < ⌊v⌋) :
    ∃ k : ℤ, u < (k : ℝ) ∧ (k : ℝ) ≤ v := by
  refine ⟨⌊u⌋ + 1, ?_, ?_⟩
  · simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one u
  · have hk : ⌊u⌋ + 1 ≤ ⌊v⌋ := by omega
    have hkR : ((⌊u⌋ + 1 : ℤ) : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hk
    exact hkR.trans (Int.floor_le v)

/-- Paper: `a:grid-stability`, distinct floors force an integer level between the values. -/
theorem integer_between_of_floor_ne {u v : ℝ} (h : ⌊u⌋ ≠ ⌊v⌋) :
    ∃ k : ℤ, (k : ℝ) ∈ Set.uIcc u v := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨k, hu, hv⟩ := integer_between_of_floor_lt hlt
    exact ⟨k, (Set.Icc_subset_uIcc ⟨hu.le, hv⟩)⟩
  · obtain ⟨k, hv, hu⟩ := integer_between_of_floor_lt hgt
    exact ⟨k, by simpa only [Set.uIcc_comm] using Set.Icc_subset_uIcc ⟨hv.le, hu⟩⟩

/-- Paper: `a:grid-stability`, a window change implies a change of the scaled integer floor. -/
theorem scaled_floor_ne_of_windowReadout_ne {Q : ℕ} (hQ : 0 < Q) {u v : ℝ}
    (h : windowReadout Q u ≠ windowReadout Q v) : ⌊(Q : ℝ) * u⌋ ≠ ⌊(Q : ℝ) * v⌋ := by
  intro heq
  apply h
  rw [windowReadout_eq_floor_emod hQ, windowReadout_eq_floor_emod hQ, heq]

/-- Paper: `a:grid-stability`, a polynomial window change has a boundary preimage on the connecting
segment. -/
theorem polynomial_boundary_preimage {Q : ℕ} (hQ : 0 < Q) (P : ℝ[X]) {x y : ℝ}
    (hchange : windowReadout Q (P.eval x) ≠ windowReadout Q (P.eval y)) :
    ∃ t ∈ Set.uIcc x y, ∃ k : ℤ, (Q : ℝ) * P.eval t = k := by
  obtain ⟨k, hk⟩ := integer_between_of_floor_ne (scaled_floor_ne_of_windowReadout_ne hQ hchange)
  have hcont : Continuous (fun t : ℝ => (Q : ℝ) * P.eval t) := continuous_const.mul P.continuous
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont.continuousOn hk
  exact ⟨t, ht, k, hval⟩

/-- Paper: `a:grid-stability`, integer levels in a real interval are bounded by its length plus one.
-/
theorem card_integerLevels_le {A B : ℝ} (hAB : A ≤ B) :
    ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) ≤ B - A + 1 := by
  by_cases h : ⌈A⌉ ≤ ⌊B⌋
  · have hc := Int.card_Icc_of_le ⌈A⌉ ⌊B⌋ (h.trans (by omega : ⌊B⌋ ≤ ⌊B⌋ + 1))
    have hcR : ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
      exact_mod_cast hc
    rw [hcR]
    linarith [Int.floor_le B, Int.le_ceil A]
  · have he : Finset.Icc ⌈A⌉ ⌊B⌋ = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith

/-- Paper: `a:grid-stability`, the finite set of preimages of the relevant digit boundary levels. -/
def polynomialLevelRoots (P : ℝ[X]) (Q : ℕ) (levels : Finset ℤ) : Finset ℝ :=
  levels.biUnion fun k => (P - Polynomial.C ((k : ℝ) / Q)).roots.toFinset

/-- Paper: `a:grid-stability`, each boundary level has at most the polynomial degree many preimages.
-/
theorem card_polynomialLevelRoots_le (P : ℝ[X]) (Q : ℕ) (levels : Finset ℤ) :
    (polynomialLevelRoots P Q levels).card ≤ levels.card * P.natDegree := by
  apply Finset.card_biUnion_le_card_mul
  intro k _
  have hdeg : (P - Polynomial.C ((k : ℝ) / Q)).natDegree ≤ P.natDegree := by
    simpa only [Polynomial.natDegree_C, max_zero] using
      Polynomial.natDegree_sub_le P (Polynomial.C ((k : ℝ) / Q))
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)

/-- Paper: `a:grid-stability`, a nonconstant polynomial's boundary preimage belongs to the counted
root set. -/
theorem mem_polynomialLevelRoots {P : ℝ[X]} (hP : 0 < P.natDegree) {Q : ℕ}
    (hQ : 0 < Q) {levels : Finset ℤ} {k : ℤ} (hk : k ∈ levels) {t : ℝ}
    (hval : (Q : ℝ) * P.eval t = k) : t ∈ polynomialLevelRoots P Q levels := by
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hnot : P ≠ Polynomial.C ((k : ℝ) / Q) := by
    intro heq
    rw [heq, Polynomial.natDegree_C] at hP
    omega
  apply Finset.mem_biUnion.2
  refine ⟨k, hk, Multiset.mem_toFinset.2 ?_⟩
  apply Polynomial.mem_roots_sub_C'.2
  refine ⟨hnot, ?_⟩
  exact (eq_div_iff hQne).2 (by simpa only [mul_comm] using hval)

/-- Paper: `a:grid-stability`, integer segments that contain one real boundary preimage. -/
def integerSegmentCover (J : Finset ℤ) (b : ℤ) (t : ℝ) : Finset ℤ :=
  J.filter fun j => t ∈ Set.uIcc (j : ℝ) ((j + b : ℤ) : ℝ)

/-- Paper: `a:grid-stability`, one boundary preimage is covered by at most `2|b|+1` integer
segments. -/
theorem card_integerSegmentCover_le (J : Finset ℤ) (b : ℤ) (t : ℝ) :
    (integerSegmentCover J b t).card ≤ 2 * b.natAbs + 1 := by
  have hsub : integerSegmentCover J b t ⊆ Finset.Icc ⌈t - |(b : ℝ)|⌉ ⌊t + |(b : ℝ)|⌋ := by
    intro j hj
    have hseg := (Finset.mem_filter.1 hj).2
    have hd := Set.abs_sub_left_of_mem_uIcc hseg
    have hd' : |t - (j : ℝ)| ≤ |(b : ℝ)| := by
      simpa only [Int.cast_add, add_sub_cancel_left] using hd
    have hab := abs_le.1 hd'
    apply Finset.mem_Icc.2
    constructor
    · apply Int.ceil_le.2
      linarith
    · apply Int.le_floor.2
      linarith
  have hcard := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
  have hlen := card_integerLevels_le (A := t - |(b : ℝ)|) (B := t + |(b : ℝ)|) (by linarith [abs_nonneg (b : ℝ)])
  have hR : ((integerSegmentCover J b t).card : ℝ) ≤ 2 * |(b : ℝ)| + 1 := by
    nlinarith
  apply (Nat.cast_le (α := ℝ)).1
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_natAbs, Int.cast_abs] using hR

/-- Paper: `a:grid-stability`, the set of changing integer arguments. -/
def polynomialWindowChanges (Q : ℕ) (P : ℝ[X]) (b : ℤ) (J : Finset ℤ) : Finset ℤ :=
  J.filter fun j => windowReadout Q (P.eval (j : ℝ)) ≠ windowReadout Q (P.eval ((j + b : ℤ) : ℝ))

/-- Paper: `a:grid-stability`, the complete finite polynomial crossing estimate, including constant
polynomials. -/
theorem card_polynomialWindowChanges_le {Q : ℕ} (hQ : 0 < Q) (P : ℝ[X]) (b : ℤ)
    (J : Finset ℤ) {lo hi : ℝ} (hlohi : lo ≤ hi)
    (hbound : ∀ j ∈ J, ∀ t ∈ Set.uIcc (j : ℝ) ((j + b : ℤ) : ℝ),
      lo ≤ P.eval t ∧ P.eval t ≤ hi) :
    ((polynomialWindowChanges Q P b J).card : ℝ) ≤
      ((Q : ℝ) * (hi - lo) + 1) * P.natDegree * (2 * |(b : ℝ)| + 1) := by
  by_cases hP : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hP]
    simp [polynomialWindowChanges]
  have hPpos : 0 < P.natDegree := Nat.pos_of_ne_zero hP
  let levels := Finset.Icc ⌈(Q : ℝ) * lo⌉ ⌊(Q : ℝ) * hi⌋
  let roots := polynomialLevelRoots P Q levels
  have hQnonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hsub : polynomialWindowChanges Q P b J ⊆
      roots.biUnion (integerSegmentCover J b) := by
    intro j hj
    obtain ⟨hjJ, hjchange⟩ := Finset.mem_filter.1 hj
    obtain ⟨t, ht, k, hval⟩ := polynomial_boundary_preimage hQ P hjchange
    have hb := hbound j hjJ t ht
    have hk : k ∈ levels := by
      apply Finset.mem_Icc.2
      constructor
      · exact Int.ceil_le.2 (by nlinarith)
      · exact Int.le_floor.2 (by nlinarith)
    apply Finset.mem_biUnion.2
    exact ⟨t, mem_polynomialLevelRoots hPpos hQ hk hval, Finset.mem_filter.2 ⟨hjJ, ht⟩⟩
  have hcard : (polynomialWindowChanges Q P b J).card ≤
      levels.card * P.natDegree * (2 * b.natAbs + 1) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le_card_mul roots (integerSegmentCover J b) (2 * b.natAbs + 1)
        (fun t _ => card_integerSegmentCover_le J b t)).trans
        (Nat.mul_le_mul_right _ (card_polynomialLevelRoots_le P Q levels)))
  have hlevels : (levels.card : ℝ) ≤ (Q : ℝ) * (hi - lo) + 1 := by
    simpa only [mul_sub] using card_integerLevels_le (mul_le_mul_of_nonneg_left hlohi hQnonneg)
  have hcardR : ((polynomialWindowChanges Q P b J).card : ℝ) ≤
      (levels.card : ℝ) * P.natDegree * (2 * |(b : ℝ)| + 1) := by
    have hh := (Nat.cast_le (α := ℝ)).2 hcard
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_natAbs, Int.cast_abs] using hh
  exact hcardR.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlevels (Nat.cast_nonneg P.natDegree)) (by positivity))

end GelfondSarnak.Stability
