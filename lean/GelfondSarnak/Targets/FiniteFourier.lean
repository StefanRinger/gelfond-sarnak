import GelfondSarnak.Foundation.Characters
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Finite Fourier expansion for joint residue words

This module is an unconditional finite part of the implication from the
global exponential-sum estimate to joint word counts. It makes no claim
that the global estimate or its analytic consequences have been proved.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (modulus : ι → ℕ) [∀ i, NeZero (modulus i)]

/-- A residue tuple, or a Fourier mode, in a finite product of residue rings. -/
abbrev ResidueTuple := (i : ι) → ZMod (modulus i)

/-- The product character paired with one Fourier mode. -/
def tupleCharacter (frequency value : ResidueTuple modulus) : ℂ :=
  ∏ i : ι, ZMod.stdAddChar (frequency i * value i)

/-- The reciprocal of the number of residue tuples. -/
def tupleDensity : ℂ := ∏ i : ι, (modulus i : ℂ)⁻¹

@[simp] theorem tupleCharacter_zero (value : ResidueTuple modulus) :
    tupleCharacter modulus 0 value = 1 := by
  simp [tupleCharacter]

@[simp] theorem tupleCharacter_at_zero (frequency : ResidueTuple modulus) :
    tupleCharacter modulus frequency 0 = 1 := by
  simp [tupleCharacter]

@[simp] theorem norm_tupleCharacter (frequency value : ResidueTuple modulus) :
    ‖tupleCharacter modulus frequency value‖ = 1 := by
  simp [tupleCharacter, ZMod.stdAddChar_apply, norm_prod]

/-- Paper: master:B, finite joint-residue Fourier inversion. -/
theorem tuple_indicator_eq_fourier (value word : ResidueTuple modulus) :
    (if value = word then (1 : ℂ) else 0) =
      tupleDensity modulus *
        ∑ frequency : ResidueTuple modulus, tupleCharacter modulus frequency (value - word) := by
  classical
  have hindicator : (if value = word then (1 : ℂ) else 0) =
      ∏ i : ι, if value i = word i then (1 : ℂ) else 0 := by
    by_cases h : value = word
    · simp [h]
    · have hpoint : ∃ i, value i ≠ word i := by
        by_contra hnone
        apply h
        funext i
        exact not_not.mp (not_exists.mp hnone i)
      obtain ⟨i, hi⟩ := hpoint
      rw [if_neg h]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  rw [hindicator]
  simp_rw [residue_indicator_eq_fourier]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  rfl

/-- Multiplication of product characters across a sum of residue tuples. -/
theorem tupleCharacter_add (frequency value other : ResidueTuple modulus) :
    tupleCharacter modulus frequency (value + other) =
      tupleCharacter modulus frequency value * tupleCharacter modulus frequency other := by
  simp only [tupleCharacter, Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- Removing the target word multiplies each Fourier mode by a unit-modulus
constant, independent of the sampled index. -/
theorem tupleCharacter_sub (frequency value word : ResidueTuple modulus) :
    tupleCharacter modulus frequency (value - word) =
      tupleCharacter modulus frequency value * tupleCharacter modulus frequency (-word) := by
  simpa only [sub_eq_add_neg] using tupleCharacter_add modulus frequency value (-word)

/-- The density is the reciprocal of the exact size of the residue space. -/
theorem tupleDensity_eq_inv_card :
    tupleDensity modulus = (Fintype.card (ResidueTuple modulus) : ℂ)⁻¹ := by
  simp [tupleDensity, ResidueTuple, Fintype.card_pi, ZMod.card]

variable {α : Type*} (indices : Finset α) (sample : α → ResidueTuple modulus)
  (weight : α → ℂ)

/-- A finite weighted count of a single residue tuple. A zero weight can
encode a negative digital argument or any other prescribed cutoff. -/
def weightedTupleCount (word : ResidueTuple modulus) : ℂ := by
  classical
  exact ∑ n ∈ indices, weight n * if sample n = word then (1 : ℂ) else 0

/-- The exponential sum at one joint residue frequency. -/
def tupleExponentialSum (frequency : ResidueTuple modulus) : ℂ :=
  ∑ n ∈ indices, weight n * tupleCharacter modulus frequency (sample n)

/-- Paper: master:B, the finite Fourier expansion of a joint count. -/
theorem weightedTupleCount_eq_fourier (word : ResidueTuple modulus) :
    weightedTupleCount modulus indices sample weight word =
      tupleDensity modulus *
        ∑ frequency : ResidueTuple modulus,
          tupleCharacter modulus frequency (-word) *
            tupleExponentialSum modulus indices sample weight frequency := by
  classical
  unfold weightedTupleCount tupleExponentialSum
  simp_rw [tuple_indicator_eq_fourier, tupleCharacter_sub]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro frequency _
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Paper: master:B, exact separation of the zero Fourier mode.
The baseline is the actual total weight, including any zero extension. -/
theorem weightedTupleCount_sub_mainTerm (word : ResidueTuple modulus) :
    weightedTupleCount modulus indices sample weight word -
        tupleDensity modulus * (∑ n ∈ indices, weight n) =
      tupleDensity modulus *
        ∑ frequency ∈ (Finset.univ : Finset (ResidueTuple modulus)).erase 0,
          tupleCharacter modulus frequency (-word) *
            tupleExponentialSum modulus indices sample weight frequency := by
  classical
  rw [weightedTupleCount_eq_fourier]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (ResidueTuple modulus))
    (fun frequency => tupleCharacter modulus frequency (-word) *
      tupleExponentialSum modulus indices sample weight frequency) (Finset.mem_univ 0)]
  simp only [tupleCharacter_zero, one_mul, tupleExponentialSum, mul_one]
  ring

/-- Paper: master:B, finite Fourier error transfer.
A common bound for all nonzero modes bounds every residue-count error with
no loss in the number of frequencies. The weights may be complex. -/
theorem weightedTupleCount_error_le (word : ResidueTuple modulus) (bound : ℝ)
    (bound_nonneg : 0 ≤ bound)
    (mode_bound : ∀ frequency : ResidueTuple modulus, frequency ≠ 0 →
      ‖tupleExponentialSum modulus indices sample weight frequency‖ ≤ bound) :
    ‖weightedTupleCount modulus indices sample weight word -
        tupleDensity modulus * (∑ n ∈ indices, weight n)‖ ≤ bound := by
  classical
  have hcard : 0 < (Fintype.card (ResidueTuple modulus) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (ResidueTuple modulus) from ⟨0⟩)
  have hsum :
      ‖∑ frequency ∈ (Finset.univ : Finset (ResidueTuple modulus)).erase 0,
        tupleCharacter modulus frequency (-word) *
          tupleExponentialSum modulus indices sample weight frequency‖ ≤
        (Fintype.card (ResidueTuple modulus) : ℝ) * bound := by
    calc
      _ ≤ ∑ frequency ∈ (Finset.univ : Finset (ResidueTuple modulus)).erase 0,
          ‖tupleCharacter modulus frequency (-word) *
            tupleExponentialSum modulus indices sample weight frequency‖ := norm_sum_le _ _
      _ ≤ ∑ _frequency ∈ (Finset.univ : Finset (ResidueTuple modulus)).erase 0, bound := by
        apply Finset.sum_le_sum
        intro frequency hfrequency
        rw [norm_mul, norm_tupleCharacter, one_mul]
        exact mode_bound frequency (Finset.ne_of_mem_erase hfrequency)
      _ = (((Finset.univ : Finset (ResidueTuple modulus)).erase 0).card : ℝ) * bound := by
        simp
      _ ≤ (Fintype.card (ResidueTuple modulus) : ℝ) * bound := by
        apply mul_le_mul_of_nonneg_right _ bound_nonneg
        exact_mod_cast Finset.card_erase_le (s := (Finset.univ : Finset (ResidueTuple modulus))) (a := 0)
  rw [weightedTupleCount_sub_mainTerm, norm_mul, tupleDensity_eq_inv_card]
  simp only [norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (ResidueTuple modulus) : ℝ)⁻¹ *
        ((Fintype.card (ResidueTuple modulus) : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hcard))
    _ = bound := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard), one_mul]

end
end Targets
end GelfondSarnak
