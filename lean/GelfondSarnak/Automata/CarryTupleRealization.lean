import GelfondSarnak.Automata.CarryVertexIsolation

/-!
# Concrete carry-control tuples isolate the canonical kernel

At each vertex the tuple is the actual complete-word quotient divided
by its flat counterpart. The geometric one-carry pattern is explicit.
No proper-vertex or full-vertex quotient formulas are assumed here;
they follow from the actual control words.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The actual complete-word quotient for a carry-control pair. -/
def carryControlFullRatio (hq : 2 ≤ q) (d carry : ℕ) (loop padding : List (Fin q))
    (U : Image (M := M)) (low : List (Fin q)) : F.transitionGroup :=
  F.groupTransition U (low ++ (F.carryControlWord hq (d + carry) loop ++ padding)) *
    (F.groupTransition U (low ++ (F.carryControlWord hq carry loop ++ padding)))⁻¹

theorem carryControlFullRatio_eq (hq : 2 ≤ q) (d carry : ℕ) (loop padding : List (Fin q))
    (U : Image (M := M)) (low : List (Fin q)) :
    F.carryControlFullRatio hq d carry loop padding U low =
      F.carryControlRatio hq d carry loop padding (F.act U low) :=
  F.carryControlRatio_prefix hq d carry loop padding low U

/-- The actual full-vertex one-carry tuple, divided by its actual flat
zero-carry choice. All lower words and entering images remain explicit. -/
def carryVertexTuple {J : Type*} [Fintype J] (hq : 2 ≤ q) (d : ℕ)
    (loop padding : List (Fin q)) (incoming : Finset J → Image (M := M))
    (low flat : Finset J → List (Fin q)) : Finset J → F.transitionGroup := fun I =>
  F.carryControlFullRatio hq d (if I = Finset.univ then 1 else 0)
      loop padding (incoming I) (low I) *
    (F.carryControlFullRatio hq d 0 loop padding (incoming I) (flat I))⁻¹

/-- Paper: b:finite-window. The empty vertex cancels exactly because
its lower choice is the flat choice and it has no incoming upper carry. -/
theorem carryVertexTuple_empty {J : Type*} [Fintype J] [Nonempty J]
    (hq : 2 ≤ q) (d : ℕ) (loop padding : List (Fin q))
    (incoming : Finset J → Image (M := M)) (low flat : Finset J → List (Fin q))
    (hempty : low ∅ = flat ∅) : F.carryVertexTuple hq d loop padding incoming low flat ∅ = 1 := by
  have hne : (∅ : Finset J) ≠ Finset.univ := Ne.symm Finset.univ_nonempty.ne_empty
  simp only [carryVertexTuple, if_neg hne, hempty, mul_inv_cancel]

/-- Paper: b:finite-window. Every proper vertex of the actual tuple
lies in K₁, regardless of its lower words and entering minimum image. -/
theorem carryVertexTuple_proper {J : Type*} [Fintype J]
    (hq : 2 ≤ q) (d : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (incoming : Finset J → Image (M := M)) (low flat : Finset J → List (Fin q))
    (I : Finset J) (hI : I ≠ Finset.univ) :
    F.carryVertexTuple hq d loop padding incoming low flat I ∈ F.imageKernel := by
  simp only [carryVertexTuple, if_neg hI, F.carryControlFullRatio_eq]
  exact F.carryControl_sameCarry_mem_imageKernel hq d 0 loop padding hloop σ hσ _ _

/-- Paper: b:finite-window. The full vertex of the actual tuple is the
claimed conjugated carry relation modulo the actual image kernel. -/
theorem carryVertexTuple_full {J : Type*} [Fintype J]
    (hq : 2 ≤ q) (d : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (incoming : Finset J → Image (M := M)) (low flat : Finset J → List (Fin q)) :
    QuotientGroup.mk' F.imageKernel
      (F.carryVertexTuple hq d loop padding incoming low flat Finset.univ) =
    QuotientGroup.mk' F.imageKernel
      ((F.groupTransition F.baseImage padding * σ) * carryComparisonRelation hq F.baseDigit d *
        (F.groupTransition F.baseImage padding * σ)⁻¹) := by
  simp only [carryVertexTuple, if_pos rfl, F.carryControlFullRatio_eq]
  exact F.quotient_carryControl_full_comparison hq F.imageKernel le_rfl d loop padding hloop σ hσ _ _

/-- Paper: b:finite-window. An actual carry-control tuple in D isolates its conjugated carry
relation at the full vertex, after the `K₁` components are removed. -/
theorem carryVertexTuple_isolates {J : Type*} [Fintype J] [Nonempty J]
    (hq : 2 ≤ q) (D : Subgroup (Finset J → F.transitionGroup))
    (hK₁ : ∀ I : Finset J, I.Nonempty → ∀ k ∈ F.imageKernel, Pi.mulSingle I k ∈ D)
    (d : ℕ) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (incoming : Finset J → Image (M := M)) (low flat : Finset J → List (Fin q))
    (hempty : low ∅ = flat ∅)
    (htuple : F.carryVertexTuple hq d loop padding incoming low flat ∈ D) :
    Pi.mulSingle (Finset.univ : Finset J)
      ((F.groupTransition F.baseImage padding * σ) * carryComparisonRelation hq F.baseDigit d *
        (F.groupTransition F.baseImage padding * σ)⁻¹) ∈ D := by
  apply F.fullVertex_mem_of_carry_comparison D hK₁ _ htuple
    (F.carryVertexTuple_empty hq d loop padding incoming low flat hempty)
  · intro I hI _
    exact F.carryVertexTuple_proper hq d loop padding hloop σ hσ incoming low flat I hI
  · exact F.carryVertexTuple_full hq d loop padding hloop σ hσ incoming low flat

/-- Paper: b:finite-window. The actual complete carry-control tuples,
for loops realizing every group element, isolate the entire canonical K
at the full vertex. Common high padding does not restrict the conjugates. -/
theorem carryKernel_fullVertex_mem_of_actual_controls {J : Type*} [Fintype J] [Nonempty J]
    (hq : 2 ≤ q) (D : Subgroup (Finset J → F.transitionGroup))
    (hK₁ : ∀ I : Finset J, I.Nonempty → ∀ k ∈ F.imageKernel, Pi.mulSingle I k ∈ D)
    (padding : List (Fin q)) (loop : F.transitionGroup → List (Fin q))
    (hloop : ∀ σ, F.act F.baseImage (loop σ) = F.baseImage)
    (hσ : ∀ σ, F.groupTransition F.baseImage (loop σ) = σ)
    (incoming : Finset J → Image (M := M))
    (low flat : ℕ → F.transitionGroup → Finset J → List (Fin q))
    (hempty : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ, low d σ ∅ = flat d σ ∅)
    (htuple : ∀ d : ℕ, 1 ≤ d → d < q → ∀ σ,
      F.carryVertexTuple hq d (loop σ) padding incoming (low d σ) (flat d σ) ∈ D)
    {k : F.transitionGroup} (hk : k ∈ F.carryKernel hq) :
    Pi.mulSingle (Finset.univ : Finset J) k ∈ D := by
  apply F.carryKernel_single_mem_of_comparisons hq D Finset.univ
    (hK₁ Finset.univ Finset.univ_nonempty) _ hk
  intro d hd hdq τ
  let σ := (F.groupTransition F.baseImage padding)⁻¹ * τ
  have h := F.carryVertexTuple_isolates hq D hK₁ d (loop σ) padding (hloop σ) σ (hσ σ)
    incoming (low d σ) (flat d σ) (hempty d hd hdq σ) (htuple d hd hdq σ)
  simpa only [σ, mul_inv_cancel_left] using h

end
end ResetFrame
end GelfondSarnak.Automata
