import GelfondSarnak.Targets.Common

/-!
# The exact joint word target

The constants precede both the cutoff and the residue array. Prime starts
sample the consecutive positions `p + j`, not consecutive primes.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- Fixed data of the joint word theorem. -/
structure MainData where
  input : AdmissibleInput
  bases : DistinctBases
  modulus : Fin bases.count → ℕ
  modulus_ge_two : ∀ i, 2 ≤ modulus i
  modulus_coprime : ∀ i, Nat.Coprime (modulus i) (bases.base i - 1)
  wordLength : ℕ
  wordLength_pos : 1 ≤ wordLength

/-- A prescribed residue word in all of the bases. -/
abbrev ResidueWord (data : MainData) :=
  (i : Fin data.bases.count) → Fin data.wordLength → ZMod (data.modulus i)

/-- The finite count in master:B, including the omission of every starting
index for which one of the digital arguments is negative. -/
def jointWordCount (data : MainData) (word : ResidueWord data)
    (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧
    (∀ j : Fin data.wordLength,
      nonnegativeArgument data.input.eval (n + j.val)) ∧
    (∀ (i : Fin data.bases.count) (j : Fin data.wordLength),
      (floorDigitSum (data.bases.base i) data.input.eval (n + j.val) :
        ZMod (data.modulus i)) = word i j)).card

/-- The common density of a prescribed joint word. -/
def jointWordDensity (data : MainData) : ℝ :=
  ∏ i : Fin data.bases.count, ((data.modulus i : ℝ) ^ data.wordLength)⁻¹

/-- Paper: master:B.
The two estimates use the same positive constants and the same threshold. Proved in
`MainTheorems/Main.lean` as `mainTheorem`. -/
def MainConclusion (data : MainData) : Prop :=
  ∃ (eta C : ℝ) (N₀ : ℕ),
    0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → ∀ word : ResidueWord data,
      |(jointWordCount data word N false : ℝ) -
          (N : ℝ) * jointWordDensity data| ≤
        C * Real.rpow (N : ℝ) (1 - eta) ∧
      |(jointWordCount data word N true : ℝ) -
          (primeCount N : ℝ) * jointWordDensity data| ≤
        C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ)

end
end Targets
end GelfondSarnak
