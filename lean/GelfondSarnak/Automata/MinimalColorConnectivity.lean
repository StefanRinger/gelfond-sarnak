import GelfondSarnak.Automata.MinimalColors
import GelfondSarnak.Automata.ColorConnectivity
import GelfondSarnak.Automata.ColorIsolation

/-!
# Connectivity of the actual minimum-image color graph

The realization consists of the real points of the open word cylinders.
Its density and occurrence of every color come from the automaton itself.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical Set

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- A real point with its actual minimum-image color. -/
abbrev MinimalColoredPoint := Σ U : Image (M := M), {x : ℝ // x ∈ F.minimalColor U}

/-- The proximity graph of the actual minimum-image cylinders. -/
def minimalColorProximity (δ : ℝ) : Image (M := M) → Image (M := M) → Prop :=
  ColorProximity (fun p : F.MinimalColoredPoint => p.2.val)
    (fun p : F.MinimalColoredPoint => p.1) δ

/-- Paper: b:finite-window. Every color occurs in the actual real
realization, rather than in a freely chosen connected graph. -/
theorem minimalColorRealization_surjective (hq : 2 ≤ q) :
    Function.Surjective (fun p : F.MinimalColoredPoint => p.1) := by
  intro U
  obtain ⟨x, hx⟩ := F.minimalColor_nonempty hq U
  exact ⟨⟨U, x, hx⟩, rfl⟩

/-- Paper: b:finite-window. The actual realized points are dense
at every positive metric scale throughout the open unit interval. -/
theorem minimalColorRealization_dense (hq : 2 ≤ q)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (η : ℝ) (hη : 0 < η) :
    ∃ p : F.MinimalColoredPoint, |p.2.val - x| < η := by
  let a := max 0 (x - η / 2)
  let b := min 1 (x + η / 2)
  have ha : a < x := max_lt hx.1 (by linarith)
  have hb : x < b := lt_min hx.2 (by linarith)
  obtain ⟨y, hy, hycolor⟩ := F.minimalColors_meet_interval hq a b
    (le_max_left _ _) (ha.trans hb) (min_le_left _ _)
  obtain ⟨U, hU⟩ := mem_iUnion.mp hycolor
  refine ⟨⟨U, y, hU⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · have h := le_max_right (0 : ℝ) (x - η / 2)
    change x - η / 2 ≤ a at h
    change -η < y - x
    linarith [hy.1]
  · have h := min_le_right (1 : ℝ) (x + η / 2)
    change b ≤ x + η / 2 at h
    change y - x < η
    linarith [hy.2]

/-- Paper: b:finite-window. The graph of the actual colored word
cylinders is connected at every positive distance threshold. -/
theorem minimalColorProximity_connected (hq : 2 ≤ q) (δ : ℝ) (hδ : 0 < δ)
    (U V : Image (M := M)) :
    Relation.ReflTransGen (F.minimalColorProximity δ) U V := by
  apply color_proximity_connected
    (fun p : F.MinimalColoredPoint => p.2.val) (fun p : F.MinimalColoredPoint => p.1)
    (F.minimalColorRealization_surjective hq) (Ioo (0 : ℝ) 1) (convex_Ioo 0 1)
  · intro p
    exact F.minimalColor_subset_unit hq p.1 p.2.property
  · exact F.minimalColorRealization_dense hq
  · exact hδ

/-- Paper: b:finite-window, b:aut-K1. Edge comparisons on the actual
color graph suffice to isolate all of K₁ at a prescribed vertex. -/
theorem imageKernel_single_mem_of_minimalColor_edges {I : Type*}
    (hq : 2 ≤ q) (D : Subgroup (I → F.transitionGroup)) (i : I)
    (δ : ℝ) (hδ : 0 < δ)
    (hedge : ∀ U V, F.minimalColorProximity δ U V →
      ∀ (d : Fin q) (σ : F.transitionGroup),
        Pi.mulSingle i
          (σ * F.groupTransition V [d] * (F.groupTransition U [d])⁻¹ * σ⁻¹) ∈ D)
    {k : F.transitionGroup} (hk : k ∈ F.imageKernel) : Pi.mulSingle i k ∈ D :=
  F.imageKernel_single_mem_of_connected D i (F.minimalColorProximity δ)
    (F.minimalColorProximity_connected hq δ hδ) hedge hk

end
end GelfondSarnak.Automata.ResetFrame
