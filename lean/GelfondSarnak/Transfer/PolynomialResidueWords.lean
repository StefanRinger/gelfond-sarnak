import GelfondSarnak.Targets.WordObstructions
import GelfondSarnak.Transfer.PolynomialSignPartition

/-! # The actual polynomial residue-word family and its translated inputs

These definitions retain every real polynomial of the prescribed degree
bound. Every literal word of a polynomial floor sequence lies in that
family by an exact affine translation.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- The total integer-floor residue sequence, including negative floors. -/
def floorResidueSequence (input : ℝ → ℝ) (modulus : ℕ) (n : ℕ) : ZMod modulus :=
  (Int.floor (input (n : ℝ)) : ZMod modulus)

/-- Paper: b:cons-few-words. The literal family of all residue words
obtained from real polynomials of degree at most `degree`, evaluated at
the fixed integer positions `0, ..., length - 1`. -/
def polynomialResidueWordSet (modulus degree length : ℕ) :
    Set (Fin length → ZMod modulus) :=
  {word | ∃ P : Polynomial ℝ, P.natDegree ≤ degree ∧
    ∀ j : Fin length, (Int.floor (P.eval (j.val : ℝ)) : ZMod modulus) = word j}

/-- Paper: b:cons-few-words. Enlarging the allowed polynomial degree
only enlarges the actual residue-word family. -/
theorem polynomialResidueWordSet_mono (modulus length : ℕ) {first second : ℕ}
    (hdegree : first ≤ second) :
    polynomialResidueWordSet modulus first length ⊆
      polynomialResidueWordSet modulus second length := by
  intro word hword
  obtain ⟨P, hP, hvalues⟩ := hword
  exact ⟨P, hP.trans hdegree, hvalues⟩

/-- Paper: b:cons-few-words, b:cor-digit-normality. Every actual
polynomial floor word is obtained by the real polynomial `P(X+n)` of
the same degree bound. The original floor, modulus and starting index
are kept exactly, including negative values before any initial cutoff. -/
theorem sequenceWord_floorResidue_mem (P : Polynomial ℝ) (degree : ℕ)
    (hdegree : P.natDegree ≤ degree) (modulus length n : ℕ) :
    sequenceWord (floorResidueSequence P.eval modulus) length n ∈
      polynomialResidueWordSet modulus degree length := by
  refine ⟨originalAffinePolynomial P 1 (n : ℝ),
    (originalAffinePolynomial_natDegree_le P 1 (n : ℝ)).trans hdegree, ?_⟩
  intro j
  simp only [originalAffinePolynomial_eval, one_mul, sequenceWord,
    floorResidueSequence, Nat.cast_add]
  rw [add_comm]

/-- Paper: b:cons-few-words. The same actual family as a finite set,
using finiteness of the residue alphabet only. This definition contains
no polynomial upper bound for its cardinality. -/
def polynomialResidueWordFinset (modulus degree length : ℕ) [NeZero modulus] :
    Finset (Fin length → ZMod modulus) := by
  classical
  exact Finset.univ.filter (fun word => word ∈ polynomialResidueWordSet modulus degree length)

/-- Paper: b:cons-few-words. The finite collection represents exactly
the original real-polynomial word family, without extra or omitted words. -/
@[simp] theorem mem_polynomialResidueWordFinset (modulus degree length : ℕ)
    [NeZero modulus] (word : Fin length → ZMod modulus) :
    word ∈ polynomialResidueWordFinset modulus degree length ↔
      word ∈ polynomialResidueWordSet modulus degree length := by
  simp [polynomialResidueWordFinset]

/-- Paper: b:cons-few-words, b:cor-digit-normality. Every actual
polynomial floor word lies in the exact finite polynomial word family.
The missing step toward nonnormality is a strictly subexponential bound
for this collection, not an additional membership hypothesis. -/
theorem sequenceWord_floorResidue_mem_finset (P : Polynomial ℝ) (degree : ℕ)
    (hdegree : P.natDegree ≤ degree) (modulus length n : ℕ) [NeZero modulus] :
    sequenceWord (floorResidueSequence P.eval modulus) length n ∈
      polynomialResidueWordFinset modulus degree length := by
  exact (mem_polynomialResidueWordFinset modulus degree length _).mpr
    (sequenceWord_floorResidue_mem P degree hdegree modulus length n)

end GelfondSarnak.Transfer
