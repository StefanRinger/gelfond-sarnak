import GelfondSarnak.Targets.FiniteFourier
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Finite Fourier kernels for the inactive modes of arbitrary output moduli. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- The characters killed by multiplication with the digit congruence modulus. -/
abbrev InactiveSubgroup (m a : ℕ) [NeZero m] : AddSubgroup (ZMod m) :=
  (nsmulAddMonoidHom (α := ZMod m) a).ker

@[simp] theorem mem_inactiveSubgroup (m a : ℕ) [NeZero m] (k : ZMod m) :
    k ∈ InactiveSubgroup m a ↔ (a : ZMod m) * k = 0 := by
  change a • k = 0 ↔ (a : ZMod m) * k = 0
  simp only [nsmul_eq_mul]

/-- The exact number of inactive scalar modes is the gcd. -/
theorem inactiveSubgroup_card (m a : ℕ) [NeZero m] :
    Fintype.card (InactiveSubgroup m a) = m.gcd a := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) a

/-- A useful form of Bezout's identity inside the residue ring. -/
theorem gcd_cast_eq_multiple (m a : ℕ) [NeZero m] :
    (m.gcd a : ZMod m) = (a : ZMod m) * (m.gcdB a : ZMod m) := by
  have h := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab m a)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add] using h

/-- The test character on the group of inactive frequencies. -/
def inactiveCharacter (m a : ℕ) [NeZero m] (z : ZMod m) :
    AddChar (InactiveSubgroup m a) ℂ :=
  (ZMod.stdAddChar.mulShift z).compAddMonoidHom (InactiveSubgroup m a).subtype

@[simp] theorem inactiveCharacter_apply (m a : ℕ) [NeZero m]
    (z : ZMod m) (k : InactiveSubgroup m a) :
    inactiveCharacter m a z k = ZMod.stdAddChar (z * (k : ZMod m)) := rfl

/-- The standard generator of the inactive-frequency group is inactive. -/
theorem inactive_generator_mem (m a : ℕ) [NeZero m] :
    ((m / m.gcd a : ℕ) : ZMod m) ∈ InactiveSubgroup m a := by
  rw [mem_inactiveSubgroup]
  have hprod : a * (m / m.gcd a) = (a / m.gcd a) * m := by
    calc
      _ = ((a / m.gcd a) * m.gcd a) * (m / m.gcd a) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m a)]
      _ = (a / m.gcd a) * ((m / m.gcd a) * m.gcd a) := by ring
      _ = (a / m.gcd a) * m := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left m a)]
  have hcast := congrArg (fun n : ℕ => (n : ZMod m)) hprod
  simpa only [Nat.cast_mul, ZMod.natCast_self, mul_zero] using hcast

/-- The inactive test character is trivial precisely on the gcd-residue class. -/
theorem inactiveCharacter_eq_zero_iff (m a : ℕ) [NeZero m] (z : ZMod m) :
    inactiveCharacter m a z = 0 ↔ m.gcd a ∣ z.val := by
  constructor
  · intro htrivial
    let generator : InactiveSubgroup m a :=
      ⟨((m / m.gcd a : ℕ) : ZMod m), inactive_generator_mem m a⟩
    have hchar := congrArg (fun character : AddChar (InactiveSubgroup m a) ℂ => character generator)
      htrivial
    change ZMod.stdAddChar (z * ((m / m.gcd a : ℕ) : ZMod m)) = 1 at hchar
    have hzero : z * ((m / m.gcd a : ℕ) : ZMod m) = 0 := by
      apply ZMod.injective_stdAddChar
      simpa only [AddChar.map_zero_eq_one] using hchar
    have hdiv : m ∣ z.val * (m / m.gcd a) := by
      apply (ZMod.natCast_eq_zero_iff (z.val * (m / m.gcd a)) m).mp
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hzero
    have hpositive : 0 < m / m.gcd a := Nat.div_pos
      (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_left m a))
      (Nat.gcd_pos_of_pos_left a (NeZero.pos m))
    have hcancel : (m / m.gcd a) * m.gcd a ∣ (m / m.gcd a) * z.val := by
      simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left m a), mul_comm] using hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hpositive hcancel
  · rintro ⟨factor, hfactor⟩
    ext k
    change ZMod.stdAddChar (z * (k : ZMod m)) = 1
    have hk : (a : ZMod m) * (k : ZMod m) = 0 :=
      (mem_inactiveSubgroup m a k).mp k.property
    have hgcd : (m.gcd a : ZMod m) * (k : ZMod m) = 0 := by
      rw [gcd_cast_eq_multiple]
      calc
        _ = (m.gcdB a : ZMod m) * ((a : ZMod m) * (k : ZMod m)) := by ring
        _ = 0 := by rw [hk, mul_zero]
    have hz : z = (m.gcd a : ZMod m) * (factor : ZMod m) := by
      rw [← ZMod.natCast_zmod_val z, hfactor, Nat.cast_mul]
    have hzmul : z * (k : ZMod m) = 0 := by
      rw [hz]
      calc
        _ = (factor : ZMod m) * ((m.gcd a : ZMod m) * (k : ZMod m)) := by ring
        _ = 0 := by rw [hgcd, mul_zero]
    rw [hzmul, AddChar.map_zero_eq_one]

/-- Paper: b:thm-all-moduli, allmod:formula.
The exact scalar inactive Fourier kernel, including every composite modulus. -/
theorem inactive_fourier_kernel (m a : ℕ) [NeZero m] (z : ZMod m) :
    (∑ k : InactiveSubgroup m a, ZMod.stdAddChar ((k : ZMod m) * z)) =
      if m.gcd a ∣ z.val then (m.gcd a : ℂ) else 0 := by
  classical
  have h := AddChar.sum_eq_ite (inactiveCharacter m a z)
  simpa only [inactiveCharacter_apply, inactiveCharacter_eq_zero_iff,
    inactiveSubgroup_card, mul_comm] using h

/-- Reduction of an output residue to the genuine digit-congruence obstruction. -/
abbrev reducedResidue (m a : ℕ) : ZMod m →+* ZMod (m.gcd a) :=
  ZMod.castHom (Nat.gcd_dvd_left m a) (ZMod (m.gcd a))

/-- Divisibility of a residue representative is independent of that representative. -/
theorem reducedResidue_sub_eq_zero_iff (m a : ℕ) [NeZero m] (value word : ZMod m) :
    m.gcd a ∣ (value - word).val ↔ reducedResidue m a value = reducedResidue m a word := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [ZMod.natCast_val]
  change reducedResidue m a (value - word) = 0 ↔ _
  rw [map_sub, sub_eq_zero]

/-- Paper: b:thm-all-moduli, allmod:formula.
The inactive Fourier modes project onto the actual gcd residue, with exact weight. -/
theorem inactive_fourier_kernel_residue (m a : ℕ) [NeZero m] (value word : ZMod m) :
    (∑ k : ZMod m, if (a : ZMod m) * k = 0 then
        ZMod.stdAddChar (k * (value - word)) else 0) =
      if reducedResidue m a value = reducedResidue m a word then (m.gcd a : ℂ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (Finset.univ.filter (fun k : ZMod m => (a : ZMod m) * k = 0))
    (p := fun k => k ∈ InactiveSubgroup m a) (by intro k; simp)]
  rw [inactive_fourier_kernel]
  simp only [reducedResidue_sub_eq_zero_iff]

private theorem prod_ite_zero {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] [Decidable (∀ i, p i)] (f : ι → ℂ) :
    (∏ i : ι, if p i then f i else 0) = if ∀ i, p i then ∏ i : ι, f i else 0 := by
  classical
  by_cases hall : ∀ i, p i
  · simp [hall]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    rw [ite_eq_right hall]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- A word frequency is inactive precisely when each scalar frequency is inactive. -/
def InactiveTuple {ι : Type*} (m a : ℕ) (frequency : ι → ZMod m) : Prop :=
  ∀ i, (a : ZMod m) * frequency i = 0

instance inactiveTupleDecidable {ι : Type*} (m a : ℕ) (frequency : ι → ZMod m) :
    Decidable (InactiveTuple m a frequency) := Classical.propDecidable _

/-- Paper: b:thm-all-moduli, allmod:formula.
The product inactive kernel retains every input-residue constraint. -/
theorem inactive_tuple_fourier_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m a : ℕ) [NeZero m] (value word : ι → ZMod m) :
    tupleDensity (fun _ : ι => m) *
      (∑ frequency : ι → ZMod m, if InactiveTuple m a frequency then
        tupleCharacter (fun _ : ι => m) frequency (value - word) else 0) =
      ((m.gcd a : ℂ) / (m : ℂ)) ^ Fintype.card ι *
        (if ∀ i, reducedResidue m a (value i) = reducedResidue m a (word i)
          then (1 : ℂ) else 0) := by
  classical
  have hsum : (∑ frequency : ι → ZMod m, if InactiveTuple m a frequency then
        tupleCharacter (fun _ : ι => m) frequency (value - word) else 0) =
      ∏ i : ι, if reducedResidue m a (value i) = reducedResidue m a (word i)
        then (m.gcd a : ℂ) else 0 := by
    simp_rw [← inactive_fourier_kernel_residue]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro frequency _
    rw [prod_ite_zero]
    simp only [InactiveTuple, tupleCharacter, Pi.sub_apply]
  rw [hsum, prod_ite_zero]
  simp only [tupleDensity, Finset.prod_const, Finset.card_univ]
  split_ifs <;> simp [div_eq_mul_inv, mul_pow, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m a : ℕ) [NeZero m]
variable {α : Type*} (indices : Finset α) (sample : α → ι → ZMod m) (weight : α → ℂ)

/-- The actual weighted count of the reduced input-residue conditions. -/
def weightedReducedTupleCount (word : ι → ZMod m) : ℂ := by
  classical
  exact ∑ n ∈ indices, weight n *
    if ∀ i, reducedResidue m a (sample n i) = reducedResidue m a (word i)
      then (1 : ℂ) else 0

/-- Paper: b:thm-all-moduli, allmod:formula.
The inactive Fourier projection equals an exact reduced-residue count. -/
theorem inactive_weighted_fourier_projection (word : ι → ZMod m) :
    ((m.gcd a : ℂ) / (m : ℂ)) ^ Fintype.card ι *
      weightedReducedTupleCount m a indices sample weight word =
    tupleDensity (fun _ : ι => m) *
      ∑ frequency : ι → ZMod m, if InactiveTuple m a frequency then
        tupleCharacter (fun _ : ι => m) frequency (-word) *
          tupleExponentialSum (fun _ : ι => m) indices sample weight frequency else 0 := by
  classical
  have hinterchange (frequency : ι → ZMod m) :
      (if InactiveTuple m a frequency then
        tupleCharacter (fun _ : ι => m) frequency (-word) *
          tupleExponentialSum (fun _ : ι => m) indices sample weight frequency else 0) =
      ∑ n ∈ indices, weight n * (if InactiveTuple m a frequency then
        tupleCharacter (fun _ : ι => m) frequency (sample n - word) else 0) := by
    by_cases hfrequency : InactiveTuple m a frequency
    · simp only [hfrequency, ite_true, tupleExponentialSum, Finset.mul_sum,
        tupleCharacter_sub]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · simp [hfrequency]
  simp_rw [hinterchange]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold weightedReducedTupleCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.mul_sum]
  calc
    _ = weight n * (((m.gcd a : ℂ) / (m : ℂ)) ^ Fintype.card ι *
      (if ∀ i, reducedResidue m a (sample n i) = reducedResidue m a (word i)
        then (1 : ℂ) else 0)) := by ring
    _ = _ := by rw [← inactive_tuple_fourier_kernel]; ring

/-- Paper: b:thm-all-moduli, allmod:formula.
The error is exactly the sum over active modes. -/
theorem weightedTupleCount_sub_reducedMainTerm (word : ι → ZMod m) :
    weightedTupleCount (fun _ : ι => m) indices sample weight word -
      ((m.gcd a : ℂ) / (m : ℂ)) ^ Fintype.card ι *
        weightedReducedTupleCount m a indices sample weight word =
    tupleDensity (fun _ : ι => m) *
      ∑ frequency : ι → ZMod m, if ¬ InactiveTuple m a frequency then
        tupleCharacter (fun _ : ι => m) frequency (-word) *
          tupleExponentialSum (fun _ : ι => m) indices sample weight frequency else 0 := by
  classical
  rw [weightedTupleCount_eq_fourier, inactive_weighted_fourier_projection,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases hfrequency : InactiveTuple m a frequency <;> simp [hfrequency]

/-- Paper: b:thm-all-moduli, allmod:formula.
A common bound for active modes bounds the error from the exact residue main
term, with no loss in the number of frequencies. -/
theorem weightedTupleCount_reduced_error_le (word : ι → ZMod m) (bound : ℝ)
    (bound_nonneg : 0 ≤ bound)
    (mode_bound : ∀ frequency : ι → ZMod m, ¬ InactiveTuple m a frequency →
      ‖tupleExponentialSum (fun _ : ι => m) indices sample weight frequency‖ ≤ bound) :
    ‖weightedTupleCount (fun _ : ι => m) indices sample weight word -
      ((m.gcd a : ℂ) / (m : ℂ)) ^ Fintype.card ι *
        weightedReducedTupleCount m a indices sample weight word‖ ≤ bound := by
  classical
  have hcard : 0 < (Fintype.card (ι → ZMod m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (ι → ZMod m) from ⟨0⟩)
  have hsum : ‖∑ frequency : ι → ZMod m, if ¬ InactiveTuple m a frequency then
      tupleCharacter (fun _ : ι => m) frequency (-word) *
        tupleExponentialSum (fun _ : ι => m) indices sample weight frequency else 0‖ ≤
      (Fintype.card (ι → ZMod m) : ℝ) * bound := by
    calc
      _ ≤ ∑ frequency : ι → ZMod m, ‖if ¬ InactiveTuple m a frequency then
          tupleCharacter (fun _ : ι => m) frequency (-word) *
            tupleExponentialSum (fun _ : ι => m) indices sample weight frequency else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _frequency : ι → ZMod m, bound := by
        apply Finset.sum_le_sum
        intro frequency _
        by_cases hfrequency : InactiveTuple m a frequency
        · simpa only [hfrequency, not_true_eq_false, ite_false, norm_zero] using bound_nonneg
        · simpa only [hfrequency, not_false_eq_true, ite_true, norm_mul,
            norm_tupleCharacter, one_mul] using mode_bound frequency hfrequency
      _ = (Fintype.card (ι → ZMod m) : ℝ) * bound := by simp
  rw [weightedTupleCount_sub_reducedMainTerm, norm_mul, tupleDensity_eq_inv_card]
  simp only [norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (ι → ZMod m) : ℝ)⁻¹ *
        ((Fintype.card (ι → ZMod m) : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hcard))
    _ = bound := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard), one_mul]

end
end Targets
end GelfondSarnak
