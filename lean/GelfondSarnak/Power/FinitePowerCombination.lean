import GelfondSarnak.Power.PowerJet
import GelfondSarnak.Transfer.PolynomialSignPartition

/-!
# Exact polynomialization of finite combinations of nonintegral powers

These are the actual consecutive exponents occurring in the power-row tests. The coefficients and
the common shift remain arbitrary. Multiplication by a strictly positive real power exposes a
polynomial of bounded degree, so the root-cell partition can be applied without assuming a sign
partition or introducing additional positions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Polynomial Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. Finite sums of verified derivative chains
remain verified chains on the same original interval. -/
theorem derivativeChainOn_finset_sum {ι : Type*} (indices : Finset ι)
    (F : ι → ℕ → ℝ → ℝ) {r : ℕ} {a b : ℝ}
    (hF : ∀ index ∈ indices, DerivativeChainOn (F index) r a b) :
    DerivativeChainOn (fun k x => ∑ index ∈ indices, F index k x) r a b := by
  revert hF
  induction indices using Finset.induction_on with
  | empty =>
      intro hF
      constructor
      · intro k hk
        simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc a b))
      · intro k hk x hx
        simpa using (hasDerivAt_const x (0 : ℝ))
  | @insert index indices hindex ih =>
      intro hF
      have hfirst := hF index (Finset.mem_insert_self _ _)
      have hrest := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      constructor
      · intro k hk
        have hceq : (fun x => ∑ j ∈ insert index indices, F j k x) =
            fun x => F index k x + ∑ j ∈ indices, F j k x := by
          funext x
          exact Finset.sum_insert hindex
        rw [hceq]
        exact (hfirst.continuous k hk).add (hrest.continuous k hk)
      · intro k hk x hx
        have hdeq : (fun y => ∑ j ∈ insert index indices, F j k y) =
            fun y => F index k y + ∑ j ∈ indices, F j k y := by
          funext y
          exact Finset.sum_insert hindex
        rw [hdeq, Finset.sum_insert hindex]
        exact (hfirst.derivative k hk x hx).add (hrest.derivative k hk x hx)

/-- The true derivative jet of `sum_i amplitude_i * (x+shift)^(c-i-1)`.
The finite index set is exactly the supplied coefficient family. -/
def finitePowerJet {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (shift : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ index : Fin s,
    powerJet (c - (index.val + 1 : ℕ)) (amplitude index) shift k x

/-- Paper: b:sp-analytic. The zeroth finite jet is the original
finite power combination, including the original common shift. -/
theorem finitePowerJet_zero {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (shift x : ℝ) :
    finitePowerJet c amplitude shift 0 x =
      ∑ index : Fin s, amplitude index * (x + shift) ^ (c - (index.val + 1 : ℕ)) := by
  simp only [finitePowerJet, powerJet_zero]

/-- Paper: b:sp-analytic. Every order of the finite power jet is
the actual derivative of the preceding order on the positive domain. -/
theorem finitePowerJet_chain {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (shift : ℝ) (r : ℕ) {a b : ℝ} (hpositive : 0 < a + shift) :
    DerivativeChainOn (finitePowerJet c amplitude shift) r a b := by
  apply derivativeChainOn_finset_sum Finset.univ
  intro index _
  exact powerJet_chain (c - (index.val + 1 : ℕ)) (amplitude index) shift r hpositive

/-- The exact polynomial exposed by multiplying the `k`th derivative
by `(x+shift)^(k+s-c)`. Its coefficients retain the original amplitudes. -/
def finitePowerPolynomial {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) : ℝ[X] :=
  ∑ index : Fin s, monomial (s - 1 - index.val)
    (amplitude index * fallingCoefficient (c - (index.val + 1 : ℕ)) k)

/-- Paper: b:sp-analytic. The exposed degree bound is independent
of every amplitude and every derivative order. -/
theorem finitePowerPolynomial_natDegree {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) :
    (finitePowerPolynomial c amplitude k).natDegree ≤ s - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
  intro index _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)

/-- Paper: b:sp-analytic. Polynomialization is an exact identity
on the original positive domain, not an asymptotic approximation. -/
theorem finitePowerJet_polynomialization {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (shift : ℝ) (k : ℕ) {x : ℝ}
    (hx : 0 < x + shift) :
    (x + shift) ^ ((k : ℝ) + s - c) * finitePowerJet c amplitude shift k x =
      (finitePowerPolynomial c amplitude k).eval (x + shift) := by
  unfold finitePowerJet finitePowerPolynomial
  rw [Finset.mul_sum, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro index _
  have hi : index.val + 1 ≤ s := by omega
  have he : (k : ℝ) + s - c + (c - (index.val + 1 : ℕ) - k) =
      ((s - 1 - index.val : ℕ) : ℝ) := by
    have hnat : s - 1 - index.val = s - (index.val + 1) := by omega
    rw [hnat, Nat.cast_sub hi]
    ring
  simp only [powerJet, Polynomial.eval_monomial]
  calc
    _ = (amplitude index * fallingCoefficient (c - (index.val + 1 : ℕ)) k) *
        ((x + shift) ^ ((k : ℝ) + s - c) *
          (x + shift) ^ (c - (index.val + 1 : ℕ) - k)) := by ring
    _ = _ := by rw [← Real.rpow_add hx, he, Real.rpow_natCast]

/-- Paper: b:sp-analytic. Distinct supplied coefficients occupy
distinct polynomial monomials; no cancellation is hidden by the reversal. -/
theorem finitePowerPolynomial_coeff {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (index : Fin s) :
    (finitePowerPolynomial c amplitude k).coeff (s - 1 - index.val) =
      amplitude index * fallingCoefficient (c - (index.val + 1 : ℕ)) k := by
  unfold finitePowerPolynomial
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single index]
  · simp
  · intro other _ hother
    have hdegree : s - 1 - other.val ≠ s - 1 - index.val := by
      intro heq
      apply hother
      apply Fin.ext
      have hfirst := index.isLt
      have hsecond := other.isLt
      omega
    simp [Polynomial.coeff_monomial, hdegree]
  · simp

/-- Paper: b:sp-analytic. Subtracting an integer from a
nonintegral exponent preserves nonintegrality. -/
theorem nonintegral_sub_nat {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (j : ℕ) :
    c - j ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  apply hc
  refine ⟨z + (j : ℤ), ?_⟩
  push_cast
  linarith

/-- Paper: b:sp-analytic. A nonzero actual coefficient prevents
the polynomialized derivative from vanishing identically at any order. -/
theorem finitePowerPolynomial_ne_zero {s : ℕ} {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (amplitude : Fin s → ℝ)
    (hamplitude : ∃ index, amplitude index ≠ 0) (k : ℕ) :
    finitePowerPolynomial c amplitude k ≠ 0 := by
  obtain ⟨index, hindex⟩ := hamplitude
  intro hzero
  have hcoeff := finitePowerPolynomial_coeff c amplitude k index
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero hindex (fallingCoefficient_ne_zero
    (nonintegral_sub_nat hc (index.val + 1)) k)) hcoeff.symm

/-- Paper: b:sp-analytic. The positive normalizing factor
preserves the exact sign of every derivative. -/
theorem finitePowerPolynomial_nonnegative_iff {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (shift : ℝ) (k : ℕ) {x : ℝ}
    (hx : 0 < x + shift) :
    0 ≤ (finitePowerPolynomial c amplitude k).eval (x + shift) ↔
      0 ≤ finitePowerJet c amplitude shift k x := by
  rw [← finitePowerJet_polynomialization c amplitude shift k hx]
  have hpositive := Real.rpow_pos_of_pos hx ((k : ℝ) + s - c)
  constructor
  · intro h
    by_contra hnegative
    have hnegative' : finitePowerJet c amplitude shift k x < 0 := lt_of_not_ge hnegative
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hpositive hnegative')
  · exact mul_nonneg hpositive.le

/-- Paper: b:sp-analytic. Positive zeros of an actual nonzero
power combination are exactly the roots of the exposed polynomial. -/
theorem finitePowerJet_zero_iff_mem_roots {s : ℕ} {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (amplitude : Fin s → ℝ)
    (hamplitude : ∃ index, amplitude index ≠ 0) (shift : ℝ) (k : ℕ)
    {x : ℝ} (hx : 0 < x + shift) :
    finitePowerJet c amplitude shift k x = 0 ↔
      x + shift ∈ (finitePowerPolynomial c amplitude k).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    (finitePowerPolynomial_ne_zero hc amplitude hamplitude k)]
  change finitePowerJet c amplitude shift k x = 0 ↔
    (finitePowerPolynomial c amplitude k).eval (x + shift) = 0
  rw [← finitePowerJet_polynomialization c amplitude shift k hx]
  simp only [mul_eq_zero, (Real.rpow_pos_of_pos hx ((k : ℝ) + s - c)).ne',
    false_or]

/-- Paper: b:sp-analytic. The number of possible derivative
zeros is bounded before the actual amplitudes are chosen. -/
theorem finitePowerPolynomial_roots_card {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) :
    (finitePowerPolynomial c amplitude k).roots.toFinset.card ≤ s - 1 := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (finitePowerPolynomial_natDegree c amplitude k))

/-- Paper: b:sp-analytic. Every derivative has a constant
nonnegativity test on each original positive root cell. -/
theorem finitePowerJet_nonnegative_on_root_cell {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (shift : ℝ) (k : ℕ) {x y : ℝ}
    (hx : 0 < x + shift) (hy : 0 < y + shift)
    (hcell : Transfer.rootCellIndex (finitePowerPolynomial c amplitude k).roots.toFinset
        (x + shift) =
      Transfer.rootCellIndex (finitePowerPolynomial c amplitude k).roots.toFinset
        (y + shift)) :
    0 ≤ finitePowerJet c amplitude shift k x ↔
      0 ≤ finitePowerJet c amplitude shift k y := by
  rw [← finitePowerPolynomial_nonnegative_iff c amplitude shift k hx,
    ← finitePowerPolynomial_nonnegative_iff c amplitude shift k hy]
  exact Transfer.polynomial_nonnegative_on_root_cell _ (fun _ h => h) hcell

/-- The actual common root cut for the first finitely many derivative
orders, including order zero. Zero coefficients do not add artificial roots. -/
def finitePowerRootCut {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (order : ℕ) : Finset ℝ :=
  Transfer.polynomialRootCut
    (fun k : Fin (order + 1) => finitePowerPolynomial c amplitude k.val)

/-- Paper: b:sp-analytic. The complete derivative root cut has
a coefficient-independent cardinality bound. -/
theorem finitePowerRootCut_card_le {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (order : ℕ) :
    (finitePowerRootCut c amplitude order).card ≤ (order + 1) * (s - 1) := by
  calc
    _ ≤ ∑ k : Fin (order + 1),
        (finitePowerPolynomial c amplitude k.val).natDegree :=
      Transfer.polynomialRootCut_card_le _
    _ ≤ ∑ _ : Fin (order + 1), (s - 1) := by
      apply Finset.sum_le_sum
      intro k _
      exact finitePowerPolynomial_natDegree c amplitude k.val
    _ = _ := by simp

/-- Paper: b:sp-analytic. The same coefficient-independent cut simultaneously fixes the
signs of all derivatives in question. -/
theorem finitePowerJet_nonnegative_on_common_root_cell {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (shift : ℝ) (order k : ℕ) (hk : k ≤ order)
    {x y : ℝ} (hx : 0 < x + shift) (hy : 0 < y + shift)
    (hcell : Transfer.rootCellIndex (finitePowerRootCut c amplitude order) (x + shift) =
      Transfer.rootCellIndex (finitePowerRootCut c amplitude order) (y + shift)) :
    0 ≤ finitePowerJet c amplitude shift k x ↔
      0 ≤ finitePowerJet c amplitude shift k y := by
  rw [← finitePowerPolynomial_nonnegative_iff c amplitude shift k hx,
    ← finitePowerPolynomial_nonnegative_iff c amplitude shift k hy]
  apply Transfer.polynomial_nonnegative_on_root_cell _ ?_ hcell
  exact Transfer.polynomial_roots_subset_cut
    (fun j : Fin (order + 1) => finitePowerPolynomial c amplitude j.val)
    ⟨k, by omega⟩

/-- Paper: b:sp-analytic. On every interval in one common root cell, the derivative is
monotone in one of the two directions. The next derivative supplies the sign; monotonicity
is not assumed. -/
theorem finitePowerJet_monotone_or_antitone_on_root_cell {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (shift : ℝ) (k : ℕ) {a b : ℝ}
    (hpositive : 0 < a + shift)
    (hcell : ∀ x ∈ Icc a b,
      Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) (x + shift) =
        Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) (a + shift)) :
    MonotoneOn (finitePowerJet c amplitude shift k) (Icc a b) ∨
      AntitoneOn (finitePowerJet c amplitude shift k) (Icc a b) := by
  have hchain := finitePowerJet_chain c amplitude shift (k + 1) (a := a) (b := b) hpositive
  have hsign (x : ℝ) (hx : x ∈ Icc a b) :
      0 ≤ finitePowerJet c amplitude shift (k + 1) a ↔
        0 ≤ finitePowerJet c amplitude shift (k + 1) x := by
    exact finitePowerJet_nonnegative_on_common_root_cell c amplitude shift
      (k + 1) (k + 1) le_rfl hpositive (by linarith [hx.1]) (hcell x hx).symm
  by_cases hderivative : 0 ≤ finitePowerJet c amplitude shift (k + 1) a
  · left
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hchain.continuous k (by omega))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hchain.derivative k (by omega) x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hchain.derivative k (by omega) x hx).deriv]
      exact (hsign x ⟨hx.1.le, hx.2.le⟩).mp hderivative
  · right
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hchain.continuous k (by omega))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hchain.derivative k (by omega) x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hchain.derivative k (by omega) x hx).deriv]
      exact (lt_of_not_ge (fun h => hderivative
        ((hsign x ⟨hx.1.le, hx.2.le⟩).mpr h))).le

end GelfondSarnak.PowerTransfer
