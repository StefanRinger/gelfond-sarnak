import GelfondSarnak.Automata.FramedEntryRows
import GelfondSarnak.Automata.HeterogeneousRepresentation

/-!
# Literal product rows for different automata

Every factor is the actual ordinary or centered terminal entry row of
its own frame. The product construction keeps different state types and
the ordinary Hilbert norm. Its norm is the product of the factor norms,
so no factor depending on the number of states is introduced.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The literal product of rows on a dependent finite state product. -/
def dependentProductRow {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (row : (i : I) → EuclideanSpace ℂ (X i)) :
    EuclideanSpace ℂ ((i : I) → X i) :=
  WithLp.toLp 2 (fun x => ∏ i, row i (x i))

@[simp] theorem dependentProductRow_apply {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (row : (i : I) → EuclideanSpace ℂ (X i)) (x : (i : I) → X i) :
    dependentProductRow row x = ∏ i, row i (x i) := rfl

/-- Paper: b:finite-window. The actual dependent product row has
exactly the product of the Hilbert norms of its factors. -/
theorem norm_dependentProductRow {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (row : (i : I) → EuclideanSpace ℂ (X i)) :
    ‖dependentProductRow row‖ = ∏ i, ‖row i‖ := by
  have hsq : ‖dependentProductRow row‖ ^ 2 = (∏ i, ‖row i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    simp only [dependentProductRow_apply, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun i (x : X i) => ‖row i x‖ ^ 2)]
    simp_rw [← EuclideanSpace.norm_sq_eq]
  have hnonneg : 0 ≤ ∏ i, ‖row i‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [norm_nonneg (dependentProductRow row)]

/-- The literal product row on a binary finite state product. -/
def pairedProductRow {X Y : Type*} [Fintype X] [Fintype Y]
    (left : EuclideanSpace ℂ X) (right : EuclideanSpace ℂ Y) :
    EuclideanSpace ℂ (X × Y) := WithLp.toLp 2 (fun x => left x.1 * right x.2)

@[simp] theorem pairedProductRow_apply {X Y : Type*} [Fintype X] [Fintype Y]
    (left : EuclideanSpace ℂ X) (right : EuclideanSpace ℂ Y) (x : X × Y) :
    pairedProductRow left right x = left x.1 * right x.2 := rfl

/-- Paper: b:finite-window. Pairing the actual main and foreign
state rows multiplies their Hilbert norms exactly. -/
theorem norm_pairedProductRow {X Y : Type*} [Fintype X] [Fintype Y]
    (left : EuclideanSpace ℂ X) (right : EuclideanSpace ℂ Y) :
    ‖pairedProductRow left right‖ = ‖left‖ * ‖right‖ := by
  have hsq : ‖pairedProductRow left right‖ ^ 2 = (‖left‖ * ‖right‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [pairedProductRow_apply, norm_mul, mul_pow]
    rw [EuclideanSpace.norm_sq_eq left, EuclideanSpace.norm_sq_eq right]
    exact (Finset.sum_mul_sum _ _ _ _).symm
  have hnonneg := mul_nonneg (norm_nonneg left) (norm_nonneg right)
  nlinarith [norm_nonneg (pairedProductRow left right)]

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- The actual product row, keeping each machine's own frame-base state type. -/
def framedProductRow {a : ℕ}
    (main : CubeVertex a → EuclideanSpace ℂ F.base)
    (foreign : (o : O) → CubeVertex a → EuclideanSpace ℂ (Ff o).base) :
    EuclideanSpace ℂ (F.FramedControlStates Ff a) :=
  pairedProductRow (dependentProductRow main)
    (dependentProductRow fun o => dependentProductRow (foreign o))

@[simp] theorem framedProductRow_apply {a : ℕ}
    (main : CubeVertex a → EuclideanSpace ℂ F.base)
    (foreign : (o : O) → CubeVertex a → EuclideanSpace ℂ (Ff o).base)
    (x : F.FramedControlStates Ff a) :
    F.framedProductRow Ff main foreign x =
      (∏ vertex, main vertex (x.1 vertex)) *
        ∏ o, ∏ vertex, foreign o vertex (x.2 o vertex) := rfl

/-- Paper: b:finite-window. The full heterogeneous terminal
state row has norm at most one whenever each literal coordinate row does. -/
theorem norm_framedProductRow_le_one {a : ℕ}
    (main : CubeVertex a → EuclideanSpace ℂ F.base)
    (foreign : (o : O) → CubeVertex a → EuclideanSpace ℂ (Ff o).base)
    (hmain : ∀ vertex, ‖main vertex‖ ≤ 1)
    (hforeign : ∀ o vertex, ‖foreign o vertex‖ ≤ 1) :
    ‖F.framedProductRow Ff main foreign‖ ≤ 1 := by
  simp only [framedProductRow, norm_pairedProductRow]
  have hleft : ‖dependentProductRow main‖ ≤ 1 := by
    rw [norm_dependentProductRow (X := fun _ : CubeVertex a => F.base) main]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hmain i)
  have hright : ‖dependentProductRow (fun o => dependentProductRow (foreign o))‖ ≤ 1 := by
    rw [norm_dependentProductRow
      (X := fun o : O => CubeVertex a → (Ff o).base)
      (fun o => dependentProductRow (foreign o))]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro o _
    rw [norm_dependentProductRow (X := fun _ : CubeVertex a => (Ff o).base) (foreign o)]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hforeign o i)
  simpa only [one_mul] using mul_le_mul hleft hright (norm_nonneg _) zero_le_one

/-- The literal product of all prescribed ordinary and centered exit rows. -/
def framedTerminalProduct {a : ℕ} (hq : 2 ≤ q) (mainCentered : Bool)
    (foreignCentered : O → Bool) (image : CubeVertex a → Image (M := M))
    (imagef : (o : O) → CubeVertex a → Image (M := Mf o))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    EuclideanSpace ℂ (F.FramedControlStates Ff a) :=
  F.framedProductRow Ff
    (fun vertex => F.framedTerminalRow hq mainCentered (image vertex) outgoing)
    (fun o vertex => (Ff o).framedTerminalRow hq (foreignCentered o) (imagef o vertex) (outgoingf o))

/-- Paper: b:finite-window. The actual complete terminal entry
product has Hilbert norm at most one, including all centered factors. -/
theorem norm_framedTerminalProduct_le_one {a : ℕ} (hq : 2 ≤ q) (mainCentered : Bool)
    (foreignCentered : O → Bool) (image : CubeVertex a → Image (M := M))
    (imagef : (o : O) → CubeVertex a → Image (M := Mf o))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖F.framedTerminalProduct Ff hq mainCentered foreignCentered image imagef outgoing outgoingf‖ ≤ 1 := by
  exact F.norm_framedProductRow_le_one Ff _ _
    (fun vertex => F.norm_framedTerminalRow_le_one hq mainCentered (image vertex) outgoing)
    (fun o vertex => (Ff o).norm_framedTerminalRow_le_one hq (foreignCentered o)
      (imagef o vertex) (outgoingf o))

end ResetFrame
end
end GelfondSarnak.Automata
