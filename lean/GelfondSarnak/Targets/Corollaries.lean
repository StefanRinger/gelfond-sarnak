import GelfondSarnak.Targets.Theorems

/-! One-place consequences of the joint word theorem, conditional only on B. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Targets

noncomputable section

/-- The one-place digit-residue count, with the same positive-index and
nonnegative-floor conventions as the joint theorem. -/
def singleDigitCount (input : AdmissibleInput) (q m : ℕ) (residue : ZMod m)
    (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧ nonnegativeArgument input.eval n ∧
      (floorDigitSum q input.eval n : ZMod m) = residue).card

/-- The one-base, one-position instance of the main fixed data. -/
def singleMainData (input : AdmissibleInput) (q m : ℕ)
    (q_ge_two : 2 ≤ q) (m_ge_two : 2 ≤ m) (coprime : Nat.Coprime m (q - 1)) : MainData where
  input := input
  bases := {
    count := 1
    count_pos := le_refl _
    base := fun _ => q
    base_ge_two := fun _ => q_ge_two
    distinct := fun _ _ _ => Subsingleton.elim _ _ }
  modulus := fun _ => m
  modulus_ge_two := fun _ => m_ge_two
  modulus_coprime := fun _ => coprime
  wordLength := 1
  wordLength_pos := le_refl _

@[simp] theorem singleMainData_density (input : AdmissibleInput) (q m : ℕ)
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hcoprime : Nat.Coprime m (q - 1)) :
    jointWordDensity (singleMainData input q m hq hm hcoprime) = (m : ℝ)⁻¹ := by
  change (∏ _i : Fin 1, ((m : ℝ) ^ 1)⁻¹) = (m : ℝ)⁻¹
  simp

@[simp] theorem singleMainData_count (input : AdmissibleInput) (q m : ℕ)
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hcoprime : Nat.Coprime m (q - 1))
    (residue : ZMod m) (N : ℕ) (primeStarts : Bool) :
    jointWordCount (singleMainData input q m hq hm hcoprime) (fun _ _ => residue) N primeStarts =
      singleDigitCount input q m residue N primeStarts := by
  classical
  simp [jointWordCount, singleMainData, singleDigitCount, Fin.forall_fin_one]
  rfl

/-- Paper: master:B. Uniform distribution of one digit sum at prime arguments, with the
exact prime-counting main term and the `1 / log N` error. This also applies to the power inputs
permitted by the paper. The only hypothesis is the digital estimate, proved as
`PowerTransfer.allInputs_globalDigitalEstimate`. -/
theorem primeDigitEquidistribution (global : ProofInputs.GlobalDigitalEstimate)
    (input : AdmissibleInput) (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hcoprime : Nat.Coprime m (q - 1)) :
    ∃ (eta C : ℝ) (N₀ : ℕ), 0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ residue : ZMod m,
        |(singleDigitCount input q m residue N true : ℝ) - (primeCount N : ℝ) / (m : ℝ)| ≤
          C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ) := by
  obtain ⟨eta, C, N₀, heta, hC, hN₀, hcounts⟩ :=
    mainTheorem global (singleMainData input q m hq hm hcoprime)
  refine ⟨eta, C, N₀, heta, hC, hN₀, ?_⟩
  intro N hN residue
  have h := (hcounts N hN (fun _ _ => residue)).2
  simpa only [singleMainData_count, singleMainData_density, div_eq_mul_inv] using h

/-- Paper: master:B.
The corresponding one-place count over positive integer starts, conditional
only on the fixed-input global estimate B. -/
theorem integerDigitEquidistribution (global : ProofInputs.GlobalDigitalEstimate)
    (input : AdmissibleInput) (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hcoprime : Nat.Coprime m (q - 1)) :
    ∃ (eta C : ℝ) (N₀ : ℕ), 0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ residue : ZMod m,
        |(singleDigitCount input q m residue N false : ℝ) - (N : ℝ) / (m : ℝ)| ≤
          C * Real.rpow (N : ℝ) (1 - eta) := by
  obtain ⟨eta, C, N₀, heta, hC, hN₀, hcounts⟩ :=
    mainTheorem global (singleMainData input q m hq hm hcoprime)
  refine ⟨eta, C, N₀, heta, hC, hN₀, ?_⟩
  intro N hN residue
  have h := (hcounts N hN (fun _ _ => residue)).1
  simpa only [singleMainData_count, singleMainData_density, div_eq_mul_inv] using h

end
end Targets
end GelfondSarnak
