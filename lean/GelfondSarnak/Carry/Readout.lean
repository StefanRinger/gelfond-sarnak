module

public import GelfondSarnak.Carry.Isolation
public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Connecting real cube inputs to the finite carry process

The fractional coordinates generate a bounded initial carry. Reading
one digit block preserves the complete arithmetic value, including all
higher coordinates, and splits every strongly additive weight exactly.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. The initial carry from the fractional coordinates. -/
noncomputable def fractionalCarry {a : ℕ} (v₀ : ℝ) (v : Fin a → ℝ) (ρ : ℝ)
    (ω : CubeVertex a) : ℕ := ⌊v₀ + ∑ i ∈ ω, v i + ρ⌋.toNat

/-- Paper: b:lem-randomoffsets. The fractional total is nonnegative. -/
theorem fractionalTotal_nonneg {a : ℕ} {v₀ ρ : ℝ} {v : Fin a → ℝ}
    (hv₀ : 0 ≤ v₀) (hv : ∀ i, 0 ≤ v i) (hρ : 0 ≤ ρ) (ω : CubeVertex a) :
    0 ≤ v₀ + ∑ i ∈ ω, v i + ρ := by
  exact add_nonneg (add_nonneg hv₀ (Finset.sum_nonneg fun i _ => hv i)) hρ

/-- Paper: b:lem-randomoffsets. There are fewer than `a+2` fractional units. -/
theorem fractionalTotal_lt {a : ℕ} {v₀ ρ : ℝ} {v : Fin a → ℝ}
    (hv₀ : v₀ < 1) (hv : ∀ i, v i < 1) (hρ : ρ < 1) (ω : CubeVertex a) :
    v₀ + ∑ i ∈ ω, v i + ρ < (a : ℝ) + 2 := by
  have hsum : (∑ i ∈ ω, v i) ≤ (ω.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := ω) (f := v) (g := fun _ => (1 : ℝ))
      (fun i _ => (hv i).le)
  have hc : (ω.card : ℝ) ≤ a := by exact_mod_cast cubeVertex_card_le ω
  linarith

/-- Paper: b:lem-randomoffsets. The natural carry is exactly the integer floor. -/
theorem fractionalCarry_cast {a : ℕ} {v₀ ρ : ℝ} {v : Fin a → ℝ}
    (hv₀ : 0 ≤ v₀) (hv : ∀ i, 0 ≤ v i) (hρ : 0 ≤ ρ) (ω : CubeVertex a) :
    (fractionalCarry v₀ v ρ ω : ℤ) = ⌊v₀ + ∑ i ∈ ω, v i + ρ⌋ :=
  Int.toNat_of_nonneg (Int.floor_nonneg.2 (fractionalTotal_nonneg hv₀ hv hρ ω))

/-- Paper: b:lem-randomoffsets. The initial carries lie in the same finite state range. -/
theorem fractionalCarry_le {a : ℕ} {v₀ ρ : ℝ} {v : Fin a → ℝ}
    (hv₀ : 0 ≤ v₀ ∧ v₀ < 1) (hv : ∀ i, 0 ≤ v i ∧ v i < 1)
    (hρ : 0 ≤ ρ ∧ ρ < 1) (ω : CubeVertex a) :
    fractionalCarry v₀ v ρ ω ≤ a + 1 := by
  have hnonneg : 0 ≤ ⌊v₀ + ∑ i ∈ ω, v i + ρ⌋ :=
    Int.floor_nonneg.2 (fractionalTotal_nonneg hv₀.1 (fun i => (hv i).1) hρ.1 ω)
  have hlt : ⌊v₀ + ∑ i ∈ ω, v i + ρ⌋ < (a + 2 : ℕ) := by
    apply Int.floor_lt.2
    simpa using fractionalTotal_lt hv₀.2 (fun i => (hv i).2) hρ.2 ω
  have hnat : fractionalCarry v₀ v ρ ω < a + 2 := (Int.toNat_lt hnonneg).2 hlt
  omega

/-- Paper: b:lem-randomoffsets. On the finite grid all fractional carries are zero. -/
@[simp] theorem fractionalCarry_zero {a : ℕ} (ω : CubeVertex a) :
    fractionalCarry 0 (fun _ : Fin a => 0) 0 ω = 0 := by
  simp [fractionalCarry]

/-- Paper: b:lem-randomoffsets. Exact readout of a real cube vertex as an integer carry. -/
theorem windowReadout_cube {a Q : ℕ} (hQ : 0 < Q) (u₀ D : ℕ) (u : Fin a → ℕ)
    (v₀ ρ : ℝ) (v : Fin a → ℝ) (hv₀ : 0 ≤ v₀) (hv : ∀ i, 0 ≤ v i)
    (hρ : 0 ≤ ρ) (ω : CubeVertex a) :
    windowReadout Q (((u₀ : ℝ) + v₀) / Q +
      (∑ i ∈ ω, ((u i : ℝ) + v i) / Q) + ((D : ℝ) + ρ) / Q) =
      carryRemainder Q u₀ u D (fractionalCarry v₀ v ρ ω) ω := by
  let n := carryTotal u₀ u D 0 ω
  let t := v₀ + ∑ i ∈ ω, v i + ρ
  have heq : ((u₀ : ℝ) + v₀) / Q +
      (∑ i ∈ ω, ((u i : ℝ) + v i) / Q) + ((D : ℝ) + ρ) / Q =
      ((n : ℝ) + t) / Q := by
    rw [← Finset.sum_div]
    dsimp [n, t, carryTotal]
    push_cast
    rw [Finset.sum_add_distrib]
    ring
  have hfloor : ⌊(n : ℝ) + t⌋ = (carryTotal u₀ u D (fractionalCarry v₀ v ρ ω) ω : ℤ) := by
    rw [Int.floor_natCast_add, ← fractionalCarry_cast hv₀ hv hρ ω]
    simp [n, carryTotal]
  rw [heq, windowReadout, floor_mul_fract_div_natCast hQ, hfloor]
  simp only [← Int.natCast_emod, Int.toNat_natCast, carryRemainder]

/-- Paper: b:lem-randomoffsets. One block splits the original weighted total and all higher inputs.
-/
theorem weightedDigitSum_carry_transition {a q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (b x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) :
    weightedDigitSum q w (carryTotal x₀ x d r ω) =
      weightedDigitSum q w
        (carryRemainder (q ^ b) (x₀ % q ^ b) (fun i => x i % q ^ b) (d % q ^ b) r ω) +
      weightedDigitSum q w
        (carryTotal (x₀ / q ^ b) (fun i => x i / q ^ b) (d / q ^ b)
          (carryQuotient (q ^ b) (x₀ % q ^ b) (fun i => x i % q ^ b) (d % q ^ b) r ω) ω) := by
  rw [← carry_transition_identity (q ^ b) x₀ x d r ω]
  exact weightedDigitSum_add_pow_mul hq w hw b _ _
    (carryRemainder_lt (pow_pos (by omega) b) _ _ _ _ _)

/-- Paper: b:lem-randomoffsets. The clearance predicate is exactly the paper's good-block test. -/
theorem goodOffset_iff_paper (a q Z H d : ℕ) :
    GoodOffset a q Z H d ↔
      (a + 2) ^ 2 ≤ d % Z ∧ d % Z < Z - (a + 2) ^ 2 ∧
        d < Z * H - q * Z := by
  constructor
  · intro h
    exact ⟨h.low, by have := h.high; omega, by have := h.top; omega⟩
  · rintro ⟨hl, hh, ht⟩
    exact ⟨hl, by omega, by omega⟩

/-- Paper: b:lem-randomoffsets. The paper's quantitative sizes suffice for the finite pair. -/
theorem paperCarrySizes_sufficient {a s q Z H : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hZ : 32 * s * (a + 2) ^ 2 ≤ Z) (hH : 16 * s * q ≤ H) :
    (a + 2) ^ 2 ≤ Z ∧ q < H := by
  constructor
  · have hh := Nat.mul_le_mul_right ((a + 2) ^ 2) (show 1 ≤ 32 * s by omega)
    simpa using hh.trans hZ
  · have hh := Nat.mul_le_mul_right q (show 2 ≤ 16 * s by omega)
    nlinarith

/-- Paper: b:lem-randomoffsets. An offset splits into its radix digit, fractional tail and integer
part. -/
theorem real_offset_decomposition {Q : ℕ} (hQ : 0 < Q) (c : ℝ) :
    ((windowReadout Q c : ℝ) + Int.fract ((Q : ℝ) * c)) / Q + (⌊c⌋ : ℝ) = c := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hcast : (Q : ℝ) * (⌊c⌋ : ℝ) = ((Q : ℤ) * ⌊c⌋ : ℤ) := by
    push_cast
    rfl
  have hfloor : ⌊(Q : ℝ) * Int.fract c⌋ = ⌊(Q : ℝ) * c⌋ - (Q : ℤ) * ⌊c⌋ := by
    rw [Int.fract, mul_sub, hcast, Int.floor_sub_intCast]
  have hnonneg : 0 ≤ ⌊(Q : ℝ) * Int.fract c⌋ :=
    Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg c))
  have hread : (windowReadout Q c : ℝ) = (⌊(Q : ℝ) * Int.fract c⌋ : ℝ) := by
    unfold windowReadout
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hread, hfloor, Int.fract]
  push_cast
  field_simp
  <;> ring

/-- Paper: b:lem-randomoffsets. The exact integer readout used in the carry proof, for arbitrary
real offsets. -/
theorem windowReadout_cube_offset {a Q : ℕ} (hQ : 0 < Q) (u₀ : ℕ) (u : Fin a → ℕ)
    (v₀ : ℝ) (v : Fin a → ℝ) (c : ℝ) (hv₀ : 0 ≤ v₀) (hv : ∀ i, 0 ≤ v i)
    (ω : CubeVertex a) :
    windowReadout Q (((u₀ : ℝ) + v₀) / Q +
      (∑ i ∈ ω, ((u i : ℝ) + v i) / Q) + c) =
      carryRemainder Q u₀ u (windowReadout Q c)
        (fractionalCarry v₀ v (Int.fract ((Q : ℝ) * c)) ω) ω := by
  have hc := real_offset_decomposition hQ c
  have heq : ((u₀ : ℝ) + v₀) / Q +
      (∑ i ∈ ω, ((u i : ℝ) + v i) / Q) + c =
      (((u₀ : ℝ) + v₀) / Q + (∑ i ∈ ω, ((u i : ℝ) + v i) / Q) +
        ((windowReadout Q c : ℝ) + Int.fract ((Q : ℝ) * c)) / Q) + (⌊c⌋ : ℝ) := by
    conv_lhs => rw [← hc]
    ring
  rw [heq, windowReadout_add_int]
  exact windowReadout_cube hQ u₀ _ u v₀ _ v hv₀ hv (Int.fract_nonneg _) ω

end GelfondSarnak
