module

public import GelfondSarnak.Foundation.Digits
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Finite carry states for difference cubes

Vertices are subsets of the increment coordinates. Every incoming carry
is in `Fin (a + 2)`. The same finite range is preserved by each radix
transition, independently of the offsets and the previous blocks.
-/

set_option autoImplicit false

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: b:lem-randomoffsets. A vertex of an `a`-dimensional cube. -/
abbrev CubeVertex (a : ℕ) := Finset (Fin a)

/-- Paper: b:lem-randomoffsets. The independent inputs of one radix block. -/
abbrev CarryInput (a M : ℕ) := Fin M × (Fin a → Fin M)

/-- Paper: b:lem-randomoffsets. The finite array of incoming carries. -/
abbrev CarryState (a s : ℕ) := Fin s → CubeVertex a → Fin (a + 2)

/-- Paper: b:lem-randomoffsets. The integer presented to one vertex. -/
def carryTotal {a : ℕ} (x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ)
    (ω : CubeVertex a) : ℕ := x₀ + ∑ i ∈ ω, x i + d + r

/-- Paper: b:lem-randomoffsets. The emitted block. -/
def carryRemainder {a : ℕ} (M x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ)
    (ω : CubeVertex a) : ℕ := carryTotal x₀ x d r ω % M

/-- Paper: b:lem-randomoffsets. The outgoing carry. -/
def carryQuotient {a : ℕ} (M x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ)
    (ω : CubeVertex a) : ℕ := carryTotal x₀ x d r ω / M

/-- Paper: b:lem-randomoffsets. A cube vertex contains at most `a` coordinates. -/
theorem cubeVertex_card_le {a : ℕ} (ω : CubeVertex a) : ω.card ≤ a := by
  simpa using Finset.card_le_univ ω

/-- Paper: b:lem-randomoffsets. Only the full vertex has all `a` coordinates. -/
theorem cubeVertex_card_eq_iff {a : ℕ} (ω : CubeVertex a) :
    ω.card = a ↔ ω = Finset.univ := by
  simpa using Finset.card_eq_iff_eq_univ ω

/-- Paper: b:lem-randomoffsets. Constant increments contribute the vertex cardinality. -/
theorem carryTotal_const {a : ℕ} (x₀ P d r : ℕ) (ω : CubeVertex a) :
    carryTotal x₀ (fun _ => P) d r ω = x₀ + ω.card * P + d + r := by
  simp [carryTotal]

/-- Paper: b:lem-randomoffsets. The remainder is a valid block digit. -/
theorem carryRemainder_lt {a M : ℕ} (hM : 0 < M) (x₀ : ℕ) (x : Fin a → ℕ)
    (d r : ℕ) (ω : CubeVertex a) : carryRemainder M x₀ x d r ω < M :=
  Nat.mod_lt _ hM

/-- Paper: b:lem-randomoffsets. Exact quotient/remainder splitting at one vertex. -/
theorem carryRemainder_add_mul_carryQuotient {a : ℕ} (M x₀ : ℕ)
    (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) :
    carryRemainder M x₀ x d r ω + M * carryQuotient M x₀ x d r ω =
      carryTotal x₀ x d r ω := Nat.mod_add_div _ _

/-- Paper: b:lem-randomoffsets. The finite carry range is closed under a block transition. -/
theorem carryQuotient_le {a M : ℕ} (hM : 0 < M) {x₀ : ℕ} {x : Fin a → ℕ}
    {d r : ℕ} (hx₀ : x₀ < M) (hx : ∀ i, x i < M) (hd : d < M)
    (hr : r ≤ a + 1) (ω : CubeVertex a) :
    carryQuotient M x₀ x d r ω ≤ a + 1 := by
  have hsum : (∑ i, x i) + a ≤ a * M := by
    have hh : (∑ i : Fin a, (x i + 1)) ≤ ∑ _i : Fin a, M :=
      Finset.sum_le_sum fun i _ => by exact Nat.succ_le_of_lt (hx i)
    simpa [Finset.sum_add_distrib] using hh
  have hsub : (∑ i ∈ ω, x i) ≤ ∑ i, x i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ω) (by intros; exact Nat.zero_le _)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hM).2
  unfold carryTotal
  nlinarith

/-- Paper: b:lem-randomoffsets. The deterministic finite carry transition. -/
def carryStep {a s M : ℕ} (hM : 0 < M) (u : CarryInput a M)
    (d : Fin s → Fin M) (r : CarryState a s) : CarryState a s :=
  fun j ω => ⟨carryQuotient M u.1.val (fun i => (u.2 i).val) (d j).val (r j ω).val ω,
    Nat.lt_succ_of_le (carryQuotient_le hM u.1.isLt (fun i => (u.2 i).isLt)
      (d j).isLt (Nat.le_of_lt_succ (r j ω).isLt) ω)⟩

/-- Paper: b:lem-randomoffsets. Reading the finite transition gives the arithmetic quotient. -/
@[simp] theorem carryStep_val {a s M : ℕ} (hM : 0 < M) (u : CarryInput a M)
    (d : Fin s → Fin M) (r : CarryState a s) (j : Fin s) (ω : CubeVertex a) :
    (carryStep hM u d r j ω).val =
      carryQuotient M u.1.val (fun i => (u.2 i).val) (d j).val (r j ω).val ω := rfl

/-- Paper: b:lem-randomoffsets. The digit-weight increment of one block is exact. -/
theorem weightedDigitSum_carry_split {a q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hw : w 0 = 0) (b x₀ : ℕ) (x : Fin a → ℕ) (d r : ℕ) (ω : CubeVertex a) :
    weightedDigitSum q w (carryTotal x₀ x d r ω) =
      weightedDigitSum q w (carryRemainder (q ^ b) x₀ x d r ω) +
      weightedDigitSum q w (carryQuotient (q ^ b) x₀ x d r ω) := by
  rw [← carryRemainder_add_mul_carryQuotient (q ^ b) x₀ x d r ω]
  exact weightedDigitSum_add_pow_mul hq w hw b _ _
    (carryRemainder_lt (pow_pos (by omega) b) x₀ x d r ω)

/-- Paper: b:lem-randomoffsets. Simultaneous input decomposition respects the cube sum. -/
theorem carryTotal_decompose_inputs {a : ℕ} (M x₀ : ℕ) (x : Fin a → ℕ)
    (d r : ℕ) (ω : CubeVertex a) :
    carryTotal (x₀ % M) (fun i => x i % M) (d % M) r ω +
      M * (x₀ / M + (∑ i ∈ ω, x i / M) + d / M) =
      carryTotal x₀ x d r ω := by
  have hsum : (∑ i ∈ ω, x i % M) + M * (∑ i ∈ ω, x i / M) = ∑ i ∈ ω, x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.mod_add_div (x i) M
  have hx₀ := Nat.mod_add_div x₀ M
  have hd := Nat.mod_add_div d M
  unfold carryTotal
  nlinarith

/-- Paper: b:lem-randomoffsets. One low block and its carry exactly encode all higher inputs. -/
theorem carry_transition_identity {a : ℕ} (M x₀ : ℕ) (x : Fin a → ℕ)
    (d r : ℕ) (ω : CubeVertex a) :
    carryRemainder M (x₀ % M) (fun i => x i % M) (d % M) r ω +
      M * carryTotal (x₀ / M) (fun i => x i / M) (d / M)
        (carryQuotient M (x₀ % M) (fun i => x i % M) (d % M) r ω) ω =
      carryTotal x₀ x d r ω := by
  have hlow := carryRemainder_add_mul_carryQuotient M (x₀ % M)
    (fun i => x i % M) (d % M) r ω
  have hsplit := carryTotal_decompose_inputs M x₀ x d r ω
  unfold carryTotal at *
  nlinarith

end GelfondSarnak
