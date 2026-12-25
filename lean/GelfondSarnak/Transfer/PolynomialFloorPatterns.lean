import GelfondSarnak.Transfer.PolynomialCoefficientResidues
import GelfondSarnak.Targets.AffineSignPatterns

/-! # Original polynomial floor words inject into actual affine patterns

The hyperplanes use exactly the original integer word positions. Their
integer thresholds include every normalized value and its endpoint.
Equal ternary patterns therefore imply equal original floor words, also
on a hyperplane. The full real-polynomial family is retained.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- Actual positions paired with the integer levels needed for the
literal normalized values; no synthetic word position is inserted. -/
abbrev PolynomialWordHyperplane (modulus degree length : ℕ) :=
  Fin length × Fin (polynomialWordValueCap modulus degree length + 2)

/-- The genuine affine form: value of the coefficient vector at an
original integer word position minus an actual integer threshold. -/
def polynomialWordAffineForm (modulus degree length : ℕ)
    (row : PolynomialWordHyperplane modulus degree length) : RealAffineForm (Fin (degree + 1)) where
  constant := -(row.2.val : ℝ)
  coefficient := fun i => (row.1.val : ℝ) ^ i.val

/-- Paper: b:cons-few-words. The affine form evaluates exactly to
the original normalized polynomial value minus its integer level. -/
theorem polynomialWordAffineForm_eval (modulus degree length : ℕ)
    (row : PolynomialWordHyperplane modulus degree length)
    (coefficient : Fin (degree + 1) → ℝ) :
    (polynomialWordAffineForm modulus degree length row).eval coefficient =
      coefficientVectorEval coefficient (row.1.val : ℝ) - (row.2.val : ℝ) := by
  unfold RealAffineForm.eval polynomialWordAffineForm coefficientVectorEval
  simp only [mul_comm]
  ring

private theorem floor_le_of_integer_threshold_signs {cap : ℕ} {a b : ℝ}
    (ha0 : 0 ≤ a) (haCap : a ≤ (cap : ℝ))
    (hsign : ∀ k : Fin (cap + 2),
      affineSign (a - (k.val : ℝ)) = affineSign (b - (k.val : ℝ))) :
    Int.floor a ≤ Int.floor b := by
  by_contra hle
  have hlt : Int.floor b + 1 ≤ Int.floor a := by omega
  have hfloor0 : 0 ≤ Int.floor a := Int.floor_nonneg.mpr ha0
  have hfloorCap : Int.floor a ≤ (cap : ℤ) := by
    exact_mod_cast (Int.floor_le a).trans haCap
  have hkCap : (Int.floor a).toNat ≤ cap := by
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hfloorCap
  let k : Fin (cap + 2) := ⟨(Int.floor a).toNat, by omega⟩
  have hk : (k.val : ℝ) = (Int.floor a : ℝ) := by
    dsimp [k]
    exact_mod_cast Int.toNat_of_nonneg hfloor0
  have hb : b - (k.val : ℝ) < 0 := by
    rw [hk]
    have hltReal : (Int.floor b : ℝ) + 1 ≤ (Int.floor a : ℝ) := by exact_mod_cast hlt
    linarith [Int.lt_floor_add_one b]
  have hnegative : affineSign (a - (k.val : ℝ)) = .negative :=
    (hsign k).trans ((affineSign_eq_negative_iff _).mpr hb)
  have ha := (affineSign_eq_negative_iff _).mp hnegative
  rw [hk] at ha
  linarith [Int.floor_le a]

/-- Paper: b:cons-few-words. The actual integer-threshold signs
determine the floor throughout the closed bounded value interval.
Exact zero signs are retained, so integer values are covered as well. -/
theorem floor_eq_of_integer_threshold_signs {cap : ℕ} {a b : ℝ}
    (ha : 0 ≤ a ∧ a ≤ (cap : ℝ)) (hb : 0 ≤ b ∧ b ≤ (cap : ℝ))
    (hsign : ∀ k : Fin (cap + 2),
      affineSign (a - (k.val : ℝ)) = affineSign (b - (k.val : ℝ))) :
    Int.floor a = Int.floor b := by
  exact le_antisymm (floor_le_of_integer_threshold_signs ha.1 ha.2 hsign)
    (floor_le_of_integer_threshold_signs hb.1 hb.2 (fun k => (hsign k).symm))

/-- Paper: b:cons-few-words. Equal actual affine patterns give
equal original floor values at every original position of the word. -/
theorem coefficientVector_floor_eq_of_word_patterns {modulus degree length : ℕ}
    (first second : Fin (degree + 1) → ℝ)
    (hfirst : ∀ i, 0 ≤ first i ∧ first i ≤ modulus)
    (hsecond : ∀ i, 0 ≤ second i ∧ second i ≤ modulus)
    (hpatterns : ∀ row : PolynomialWordHyperplane modulus degree length,
      affineSign ((polynomialWordAffineForm modulus degree length row).eval first) =
        affineSign ((polynomialWordAffineForm modulus degree length row).eval second))
    (j : Fin length) :
    Int.floor (coefficientVectorEval first (j.val : ℝ)) =
      Int.floor (coefficientVectorEval second (j.val : ℝ)) := by
  apply floor_eq_of_integer_threshold_signs
    (coefficientVectorEval_word_bounds first hfirst j)
    (coefficientVectorEval_word_bounds second hsecond j)
  intro k
  simpa only [polynomialWordAffineForm_eval] using hpatterns (j, k)

/-- Paper: b:cons-few-words. The literal finite family of all
real-polynomial residue words injects into the affine sign patterns of
the original integer positions and actual bounded integer thresholds. -/
theorem polynomialResidueWordFinset_card_le_patterns (modulus degree length : ℕ)
    [NeZero modulus] :
    (polynomialResidueWordFinset modulus degree length).card ≤
      (affineSignPatterns (polynomialWordAffineForm modulus degree length)).card := by
  let words := polynomialResidueWordFinset modulus degree length
  have hmodulus : 0 < modulus := Nat.pos_of_ne_zero (NeZero.ne modulus)
  have hwitness : ∀ word : Fin length → ZMod modulus,
      ∃ coefficient : Fin (degree + 1) → ℝ,
        word ∈ words →
          (∀ i, 0 ≤ coefficient i ∧ coefficient i < modulus) ∧
          ∀ j : Fin length,
            (Int.floor (coefficientVectorEval coefficient (j.val : ℝ)) : ZMod modulus) = word j := by
    intro word
    by_cases hword : word ∈ words
    · obtain ⟨coefficient, hcoefficient, hvalues⟩ :=
        polynomialResidueWord_has_bounded_coefficients hmodulus word
          ((mem_polynomialResidueWordFinset modulus degree length word).mp hword)
      exact ⟨coefficient, fun _ => ⟨hcoefficient, hvalues⟩⟩
    · exact ⟨fun _ => 0, fun h => False.elim (hword h)⟩
  choose coefficient hcoefficient using hwitness
  let pattern : (Fin length → ZMod modulus) →
      (PolynomialWordHyperplane modulus degree length → AffineSign) :=
    fun word row => affineSign
      ((polynomialWordAffineForm modulus degree length row).eval (coefficient word))
  apply Finset.card_le_card_of_injOn pattern
  · intro word hword
    exact (mem_affineSignPatterns _ _).mpr ⟨coefficient word, fun _ => rfl⟩
  · intro first hfirst second hsecond heq
    have hf := hcoefficient first hfirst
    have hs := hcoefficient second hsecond
    ext j
    rw [← hf.2 j, ← hs.2 j]
    congr 1
    apply coefficientVector_floor_eq_of_word_patterns
      (coefficient first) (coefficient second)
      (fun i => ⟨(hf.1 i).1, (hf.1 i).2.le⟩)
      (fun i => ⟨(hs.1 i).1, (hs.1 i).2.le⟩)
    intro row
    exact congrFun heq row

end GelfondSarnak.Transfer
