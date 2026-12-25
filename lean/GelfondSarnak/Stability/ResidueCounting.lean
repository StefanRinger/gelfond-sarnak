module

public import GelfondSarnak.Stability.ResiduePolynomials

@[expose] public section

/-! # Counting changes after the rational residue-class decomposition -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial
open scoped BigOperators

/-- Paper: `a:grid-stability`, the integer arguments of one rational residue class. -/
def residueIndices (L k r : ℕ) : Finset ℤ :=
  (Finset.Ico 0 (L : ℤ)).filter fun j => (k : ℤ) * j + r < L

/-- Paper: `a:grid-stability`, every original integer argument belongs to a counted residue class.
-/
theorem exists_residueIndex {L k : ℕ} (hk : 0 < k) {y : ℤ}
    (hy : y ∈ Finset.Ico 0 (L : ℤ)) :
    ∃ r ∈ Finset.range k, ∃ j ∈ residueIndices L k r, (k : ℤ) * j + r = y := by
  have hy0 := (Finset.mem_Ico.1 hy).1
  have hyL := (Finset.mem_Ico.1 hy).2
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  let r := (y % (k : ℤ)).toNat
  have hr : r < k := (Int.toNat_lt' hk).2 (Int.emod_lt_of_pos y hkZ)
  have hrcast : (r : ℤ) = y % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne')
  have heq : (k : ℤ) * (y / k) + r = y := by
    rw [hrcast]
    nlinarith [Int.emod_add_mul_ediv y (k : ℤ)]
  refine ⟨r, Finset.mem_range.2 hr, y / k, ?_, heq⟩
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_Ico.2 ⟨Int.ediv_nonneg hy0 hkZ.le,
    (Int.ediv_le_self (k : ℤ) hy0).trans_lt hyL⟩, ?_⟩
  simpa only [heq] using hyL

/-- Paper: `a:grid-stability`, all lifted residue segments remain in the required extended interval.
-/
theorem residue_segment_in_extended {L B k r : ℕ} {j b β : ℤ}
    (hj : j ∈ residueIndices L k r) (hb : |(b : ℝ)| ≤ B)
    (hstep : (k : ℤ) * β = b) {t : ℝ}
    (ht : t ∈ Set.uIcc (j : ℝ) ((j + β : ℤ) : ℝ)) :
    (k : ℝ) * t + r ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B) := by
  have hjdata := Finset.mem_filter.1 hj
  have hj0 : 0 ≤ j := (Finset.mem_Ico.1 hjdata.1).1
  have hy0 : (0 : ℝ) ≤ (k : ℝ) * j + r := by positivity
  have hyL : (k : ℝ) * j + r < (L : ℝ) := by exact_mod_cast hjdata.2
  have hdist : |t - (j : ℝ)| ≤ |(β : ℝ)| := by
    simpa only [Int.cast_add, add_sub_cancel_left] using Set.abs_sub_left_of_mem_uIcc ht
  have hstepR : (k : ℝ) * β = (b : ℝ) := by exact_mod_cast hstep
  have hnear : |(k : ℝ) * t + r - ((k : ℝ) * j + r)| ≤ (B : ℝ) := by
    have heq : (k : ℝ) * t + r - ((k : ℝ) * j + r) = (k : ℝ) * (t - j) := by ring
    rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    calc
      _ ≤ (k : ℝ) * |(β : ℝ)| := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg k)
      _ = |(b : ℝ)| := by
        rw [← hstepR]
        simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ B := hb
  have hab := abs_le.1 hnear
  constructor <;> linarith

/-- Paper: `a:grid-stability`, the exact window-change set is covered by its rational residue
classes. -/
theorem card_changes_le_sum_residues (Q L : ℕ) (c v : ℝ) (g : ℝ[X]) (α : ℚ)
    (b β : ℤ) (hstep : (α.den : ℤ) * β = b) :
    (polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card ≤
      ∑ r ∈ Finset.range α.den,
        (polynomialWindowChanges Q (residuePolynomial c v g α r) β
          (residueIndices L α.den r)).card := by
  let S (r : ℕ) := polynomialWindowChanges Q (residuePolynomial c v g α r) β
    (residueIndices L α.den r)
  have hsub : polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ)) ⊆
      (Finset.range α.den).biUnion (fun r => (S r).image (fun j => (α.den : ℤ) * j + r)) := by
    intro y hy
    obtain ⟨hyI, hyChange⟩ := Finset.mem_filter.1 hy
    obtain ⟨r, hr, j, hj, hjy⟩ := exists_residueIndex α.den_pos hyI
    have hjyR : (α.den : ℝ) * j + r = (y : ℝ) := by exact_mod_cast hjy
    have hnext : (α.den : ℤ) * (j + β) + r = y + b := by nlinarith
    have hnextR : (α.den : ℝ) * ((j + β : ℤ) : ℝ) + r = ((y + b : ℤ) : ℝ) := by
      exact_mod_cast hnext
    have hjS : j ∈ S r := by
      apply Finset.mem_filter.2
      refine ⟨hj, ?_⟩
      rw [windowReadout_residuePolynomial, windowReadout_residuePolynomial, hjyR, hnextR]
      exact hyChange
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨j, hjS, hjy⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le))

/-- Paper: `a:grid-stability`, a uniform residue-class estimate controls the full original interval.
-/
theorem card_changes_le_den_mul (Q L : ℕ) (c v : ℝ) (g : ℝ[X]) (α : ℚ)
    (b β : ℤ) (hstep : (α.den : ℤ) * β = b) (T : ℝ)
    (hT : ∀ r ∈ Finset.range α.den,
      ((polynomialWindowChanges Q (residuePolynomial c v g α r) β
        (residueIndices L α.den r)).card : ℝ) ≤ T) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
      (α.den : ℝ) * T := by
  have hsum : ((polynomialWindowChanges Q (perturbedAffine c v g) b
      (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
        ∑ r ∈ Finset.range α.den,
          ((polynomialWindowChanges Q (residuePolynomial c v g α r) β
            (residueIndices L α.den r)).card : ℝ) := by
    exact_mod_cast card_changes_le_sum_residues Q L c v g α b β hstep
  refine hsum.trans ((Finset.sum_le_sum hT).trans_eq ?_)
  simp

/-- Paper: `a:grid-stability`, the full small-denominator counting estimate before parameter
simplification. -/
theorem small_denominator_change_count {Q L B R s : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (hs : 1 ≤ s) (c v : ℝ) (g : ℝ[X]) (hgdeg : g.natDegree ≤ s) (α : ℚ)
    (b β : ℤ) (hstep : (α.den : ℤ) * β = b) (hb : |(b : ℝ)| ≤ B)
    (ε : ℝ) (hε : 0 ≤ ε)
    (happrox : |v - α| ≤ 1 / ((α.den : ℝ) * R))
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ ε) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
      (α.den : ℝ) * ((Q : ℝ) * (2 * (ε + ((L : ℝ) + B) / ((α.den : ℝ) * R))) + 1) *
        s * (2 * |(β : ℝ)| + 1) := by
  let M := ε + ((L : ℝ) + B) / ((α.den : ℝ) * R)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hQn : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hBnd : 0 ≤ (Q : ℝ) * (2 * M) + 1 := by positivity
  have hbnon : 0 ≤ 2 * |(β : ℝ)| + 1 := by positivity
  have hcount := card_changes_le_den_mul Q L c v g α b β hstep
    (((Q : ℝ) * (2 * M) + 1) * s * (2 * |(β : ℝ)| + 1))
  have hres : ∀ r ∈ Finset.range α.den,
      ((polynomialWindowChanges Q (residuePolynomial c v g α r) β
        (residueIndices L α.den r)).card : ℝ) ≤
          ((Q : ℝ) * (2 * M) + 1) * s * (2 * |(β : ℝ)| + 1) := by
    intro r _
    let center := c + (α : ℝ) * r
    have hbound : ∀ j ∈ residueIndices L α.den r,
        ∀ t ∈ Set.uIcc (j : ℝ) ((j + β : ℤ) : ℝ),
          center - M ≤ (residuePolynomial c v g α r).eval t ∧
          (residuePolynomial c v g α r).eval t ≤ center + M := by
      intro j hj t ht
      have hh := residuePolynomial_abs_sub_center_le hR c v g α r ε happrox hg t
        (residue_segment_in_extended hj hb hstep ht)
      have hab := abs_le.1 hh
      constructor <;> linarith
    have hc := card_polynomialWindowChanges_le hQ (residuePolynomial c v g α r) β
      (residueIndices L α.den r) (show center - M ≤ center + M by linarith) hbound
    have hid : center + M - (center - M) = 2 * M := by ring
    rw [hid] at hc
    have hdeg : ((residuePolynomial c v g α r).natDegree : ℝ) ≤ s := by
      exact_mod_cast residuePolynomial_natDegree_le hs c v g hgdeg α r
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdeg hBnd) hbnon)
  have hh := hcount hres
  simpa only [mul_assoc] using hh

end GelfondSarnak.Stability
