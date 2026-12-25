import GelfondSarnak.Automata.CarryIsolation
import GelfondSarnak.Automata.VertexIsolation
import Mathlib.Logic.Relation

/-!
# Transport of isolated group elements along color paths

The ordered quotient at each edge is multiplied in path order. This
turns actual connected color comparisons into the whole image kernel
at one vertex, without making the ambient tuple subgroup normal.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: b:finite-window. Isolated edge ratios telescope along a
finite color path in an arbitrary, possibly noncommutative, group. -/
theorem singleRatio_mem_of_path {C G I : Type*} [Group G]
    (D : Subgroup (I → G)) (i : I) (b : C → G) (R : C → C → Prop)
    (hedge : ∀ u v, R u v → Pi.mulSingle i (b v * (b u)⁻¹) ∈ D)
    {u v : C} (hpath : Relation.ReflTransGen R u v) :
    Pi.mulSingle i (b v * (b u)⁻¹) ∈ D := by
  induction hpath with
  | refl => simpa only [mul_inv_cancel, Pi.mulSingle_one] using D.one_mem
  | @tail v w _ hvw ih =>
    have h := D.mul_mem (hedge v w hvw) ih
    rw [← Pi.mulSingle_mul] at h
    simpa only [mul_assoc, inv_mul_cancel_left] using h

/-- Paper: b:aut-vertex-tuples. The finite progression comparisons
give the endpoint ratio at each nonempty vertex. -/
theorem singleRatio_mem_of_progression {J G : Type*} [Fintype J] [Group G]
    (D : Subgroup (Finset J → G)) (b : ℕ → G) (n : ℕ)
    (hflat : ∀ i : ℕ, i < Fintype.card J → b i = b 0)
    (htuples : ∀ p : ℕ, Fintype.card J ≤ p → p ≤ n →
      ∀ S : Finset J, S.Nonempty → vertexComparisonTuple b p S ∈ D)
    (I : Finset J) (hI : I.Nonempty) :
    Pi.mulSingle I (b n * (b 0)⁻¹) ∈ D :=
  vertexComparison_isolates D b n hflat htuples n le_rfl I hI

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window, b:aut-K1. Connected color comparisons,
including their actual conjugates, isolate every element of K₁ at the
chosen vertex. No normality of the tuple subgroup is required. -/
theorem imageKernel_single_mem_of_connected {I : Type*}
    (D : Subgroup (I → F.transitionGroup)) (i : I)
    (R : Image (M := M) → Image (M := M) → Prop)
    (hconnected : ∀ U V, Relation.ReflTransGen R U V)
    (hedge : ∀ U V, R U V → ∀ (d : Fin q) (σ : F.transitionGroup),
      Pi.mulSingle i
        (σ * F.groupTransition V [d] * (F.groupTransition U [d])⁻¹ * σ⁻¹) ∈ D)
    {k : F.transitionGroup} (hk : k ∈ F.imageKernel) :
    Pi.mulSingle i k ∈ D := by
  apply normalClosure_single_mem D i _ ?_ hk
  rintro g ⟨⟨U, d⟩, rfl⟩ σ
  let b : Image (M := M) → F.transitionGroup :=
    fun V => σ * F.groupTransition V [d] * σ⁻¹
  have h := singleRatio_mem_of_path D i b R
    (fun V W hVW => by simpa [b, mul_assoc] using hedge V W hVW d σ)
    (hconnected F.baseImage U)
  simpa [b, baseDigit, mul_assoc] using h

end ResetFrame
end
end GelfondSarnak.Automata
