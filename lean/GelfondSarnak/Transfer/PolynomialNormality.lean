import GelfondSarnak.Targets.NormalityFromMain
import GelfondSarnak.Targets.Corollaries
import GelfondSarnak.Transfer.PolynomialGlobalConclusion

/-! # Polynomial word normality and prime-start word normality

The unchanged polynomial main theorem supplies each fixed word length.
The actual total sequence and its finite initial completion are handled
by the generic word-frequency layer, including prime starts. No prime
number theorem, GRH statement or additional estimate is assumed here.
-/

set_option autoImplicit false
noncomputable section
open Classical Filter
open scoped BigOperators Topology

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:cor-digit-normality, master:B. Polynomial joint digit sequences
are normal and have uniform words at prime starts on their literal joint
residue alphabet. The main theorem is applied for every fixed word length. -/
theorem polynomial_joint_word_normality (data : MainData)
    (hinput : polynomialInputs data.input) :
    WordNormal (mainOutputSequence data) ∧ PrimeWordNormal (mainOutputSequence data) := by
  apply wordNormal_of_mainConclusions data
  intro length hlength
  exact polynomial_mainConclusion (data.withWordLength length hlength) hinput

/-- The actual scalar residue sequence, defined at every natural index by
the same natural-floor convention as the joint output sequence. -/
def digitResidueSequence (input : ℝ → ℝ) (q m : ℕ) (n : ℕ) : ZMod m :=
  (floorDigitSum q input n : ZMod m)

/-- Evaluation at the unique base identifies a singleton joint alphabet
with its scalar residue alphabet. -/
def singleMainAlphabetEquiv (input : AdmissibleInput) (q m : ℕ)
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hcoprime : Nat.Coprime m (q - 1)) :
    MainAlphabet (singleMainData input q m hq hm hcoprime) ≃ ZMod m where
  toFun f := f ⟨0, show 0 < (singleMainData input q m hq hm hcoprime).bases.count from
    Nat.zero_lt_one⟩
  invFun a := fun _ => a
  left_inv f := by
    funext i
    have hzero : i = ⟨0, show 0 < (singleMainData input q m hq hm hcoprime).bases.count from
        Nat.zero_lt_one⟩ := by
      ext
      have hc : (singleMainData input q m hq hm hcoprime).bases.count = 1 := rfl
      have hi : i.val < (singleMainData input q m hq hm hcoprime).bases.count := i.isLt
      omega
    rw [hzero]
  right_inv a := rfl

/-- Paper: b:cor-digit-normality (sufficient direction), master:B. For every real polynomial of
degree at least two with positive leading coefficient, coprimality of the output modulus with
`q - 1` gives actual word normality and uniform words at prime starts. The target quantifies over
every positive word length and every word, with limits `m ^ (-length)`. The local `NeZero` instance
is derived from the stated modulus bound. -/
theorem polynomial_digit_normality (P : Polynomial ℝ) (hdegree : 2 ≤ P.natDegree)
    (hleading : 0 < P.leadingCoeff) (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hcoprime : Nat.Coprime m (q - 1)) :
    letI : NeZero m := ⟨by omega⟩
    WordNormal (digitResidueSequence P.eval q m) ∧
      PrimeWordNormal (digitResidueSequence P.eval q m) := by
  letI : NeZero m := ⟨by omega⟩
  let input : AdmissibleInput := .polynomial P hdegree hleading
  let data := singleMainData input q m hq hm hcoprime
  let equivalence := singleMainAlphabetEquiv input q m hq hm hcoprime
  obtain ⟨hinteger, hprime⟩ := polynomial_joint_word_normality data True.intro
  change WordNormal (fun n => equivalence (mainOutputSequence data n)) ∧
    PrimeWordNormal (fun n => equivalence (mainOutputSequence data n))
  exact ⟨hinteger.map_equiv equivalence, hprime.map_equiv equivalence⟩

/-- Paper: def:words, b:cor-digit-normality, b:def-words,
b:cor-digit-normality. Arbitrary choices at finitely many initial indices,
including a different completion at negative polynomial arguments, leave
the polynomial joint normality and prime-start normality unchanged. -/
theorem polynomial_joint_word_normality_of_agree_from (data : MainData)
    (hinput : polynomialInputs data.input) (sequence : ℕ → MainAlphabet data)
    (start : ℕ) (hagree : ∀ n, start ≤ n → sequence n = mainOutputSequence data n) :
    WordNormal sequence ∧ PrimeWordNormal sequence := by
  obtain ⟨hinteger, hprime⟩ := polynomial_joint_word_normality data hinput
  exact ⟨hinteger.of_agree_from start hagree,
    hprime.of_agree_from start hagree⟩

end GelfondSarnak.Transfer
