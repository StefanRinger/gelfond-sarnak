module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import GelfondSarnak.Foundation.Tactics

@[expose] public section

/-! # The prescribed polynomial return exponents -/

set_option autoImplicit false

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. The Weyl differencing scale exponent. -/
def returnWeylExponent (m k : ℕ) : ℕ := 2 ^ (k + 1) * (m + 2)

/-- Paper: a:weyl-inverse. The short-relation coefficient exponent. -/
def returnRelationExponent (m k : ℕ) : ℕ := k * returnWeylExponent m k + 4 * m + 10

/-- Paper: a:weyl-inverse. The exact recursive return exponent in the paper. -/
def returnExponent : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, k => 10 * k * returnRelationExponent (m + 1) k * (returnExponent m k + 1)

/-- Paper: a:weyl-inverse. -/
theorem returnWeylExponent_pos (m k : ℕ) : 0 < returnWeylExponent m k := by
  unfold returnWeylExponent
  positivity

/-- Paper: a:weyl-inverse. -/
theorem returnRelationExponent_ge_ten (m k : ℕ) : 10 ≤ returnRelationExponent m k := by
  unfold returnRelationExponent
  omega

/-- Paper: a:weyl-inverse. -/
theorem returnExponent_pos (m k : ℕ) (hk : 0 < k) : 0 < returnExponent m k := by
  cases m with
  | zero => simp [returnExponent]
  | succ m =>
    have hD := returnRelationExponent_ge_ten (m + 1) k
    simp only [returnExponent]
    positivity

/-- Paper: a:weyl-inverse. The relation exponent dominates the Weyl scale. -/
theorem returnWeylExponent_le_relation (m k : ℕ) (hk : 1 ≤ k) :
    returnWeylExponent m k ≤ returnRelationExponent m k := by
  have h := Nat.mul_le_mul_right (returnWeylExponent m k) hk
  simp only [one_mul] at h
  unfold returnRelationExponent
  omega

/-- Paper: a:weyl-inverse. The recursive exponent leaves enough room
both for the new return length and for every error in coordinate elimination. -/
theorem returnExponent_margins (m k : ℕ) (hk : 2 ≤ k) :
    let h := returnWeylExponent (m + 1) k
    let D := returnRelationExponent (m + 1) k
    let R₀ := returnExponent m k
    2 * h + 2 ≤ returnExponent (m + 1) k ∧
      D + (D + 3) * R₀ + 1 ≤ returnExponent (m + 1) k ∧
      h + D * (k - 1) + k * (D + 3) * R₀ + 4 ≤ returnExponent (m + 1) k := by
  dsimp only
  let D := returnRelationExponent (m + 1) k
  let h := returnWeylExponent (m + 1) k
  let r := returnExponent m k
  have hD : 10 ≤ D := returnRelationExponent_ge_ten _ _
  have hh : h ≤ D := returnWeylExponent_le_relation _ _ (by omega)
  have hD3 : D + 3 ≤ 2 * D := by omega
  have hkD : 2 * D ≤ k * D := Nat.mul_le_mul_right D hk
  have hkr : 2 * D * r ≤ k * D * r := Nat.mul_le_mul_right r hkD
  have hD3r : (D + 3) * r ≤ 2 * D * r := Nat.mul_le_mul_right r hD3
  have hkD3r : k * ((D + 3) * r) ≤ k * (2 * D * r) := Nat.mul_le_mul_left k hD3r
  have hkminus : D * (k - 1) ≤ D * k := Nat.mul_le_mul_left D (Nat.sub_le _ _)
  change 2 * h + 2 ≤ 10 * k * D * (r + 1) ∧
    D + (D + 3) * r + 1 ≤ 10 * k * D * (r + 1) ∧
    h + D * (k - 1) + k * (D + 3) * r + 4 ≤ 10 * k * D * (r + 1)
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Paper: a:weyl-inverse. The decay in the Weyl estimate is strictly
stronger than the Fourier mean raised to the differencing power. -/
theorem returnWeylExponent_margin (m k : ℕ) (hk : 1 ≤ k) :
    m * 2 ^ (k - 1) + 1 < returnWeylExponent m k := by
  have hpos : 0 < (2 : ℕ) ^ (k - 1) := by positivity
  have hp : (2 : ℕ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by
    have he : k + 1 = (k - 1) + 2 := by omega
    rw [he, pow_add]
    ring
  unfold returnWeylExponent
  rw [hp]
  nlinarith

end GelfondSarnak.Recurrence
