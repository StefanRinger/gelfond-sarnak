import GelfondSarnak.Automata.SimultaneousChoiceGroup
import GelfondSarnak.Automata.MinimalColorConnectivity

/-!
# Kernel isolation in the actual simultaneous comparison group

The finite numeric family has one comparison group throughout. Its actual
image tuples isolate the image kernel on the real connected color graph.
Its actual carry tuples then isolate the complete carry kernel at the
single full vertex. No normality of the comparison group is assumed.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame.ControlGeometry

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} {F : ResetFrame M} {a : ℕ} {epsilon : ℝ}
  (geometry : F.ControlGeometry a epsilon)

/-- Paper: b:finite-window, b:aut-K1. The actual complete choice
group isolates every image-kernel element at every nonempty main
vertex. All tuple and graph inputs are derived from the original
control geometry and the original successful foreign tests. -/
theorem imageKernel_mem_actual_choice_group {O : Type*} {Sf : O → Type*}
    [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
    {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hepsilon : 0 < epsilon)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (incoming : CubeVertex a → Image (M := M))
    (incomingf : (o : O) → CubeVertex a → Image (M := Mf o))
    (offset : O → Fin (q ^ b)) (carry : CubeVertex a → Fin (a + 2))
    (carryf : O → CubeVertex a → Fin (a + 2))
    (hgood : ∀ o test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) (Ff o).resetDigits (offset o))
    (vertex : CubeVertex a) (hvertex : vertex.Nonempty)
    {k : F.transitionGroup} (hk : k ∈ F.imageKernel) :
    Pi.mulSingle vertex k ∈
      mainChoiceComparisonGroup (geometry.fullControlActions Ff hq ha b m L delta
        geometry.middleBudget hblock incoming incomingf offset carry carryf) := by
  let actions := geometry.fullControlActions Ff hq ha b m L delta geometry.middleBudget
    hblock incoming incomingf offset carry carryf
  let D := mainChoiceComparisonGroup actions
  let padding : List (Fin q) := List.replicate m ⟨0, by omega⟩
  have hedge (edge : F.OrientedColorEdge epsilon) (digit : Fin q) (tau : F.transitionGroup) :
      Pi.mulSingle vertex
        (tau * F.groupTransition edge.val.2 [digit] *
          (F.groupTransition edge.val.1 [digit])⁻¹ * tau⁻¹) ∈ D := by
    let sigma := (F.groupTransition F.baseImage padding)⁻¹ * tau
    let sequence : ℕ → F.transitionGroup := fun i =>
      (F.groupTransition F.baseImage padding * sigma) *
        F.groupTransition (geometry.imageAt edge i) [digit] *
        (F.groupTransition F.baseImage padding * sigma)⁻¹
    have hfirst : ∀ i : ℕ, i < Fintype.card (Fin a) → sequence i = sequence 0 := by
      intro i hi
      have hia : i ≤ a := by simpa only [Fintype.card_fin] using hi.le
      dsimp only [sequence]
      rw [geometry.imageAt_first edge i hia, geometry.imageAt_first edge 0 (Nat.zero_le a)]
    have htuples : ∀ p : ℕ, Fintype.card (Fin a) ≤ p → p ≤ geometry.count edge →
        ∀ selected : CubeVertex a, selected.Nonempty → vertexComparisonTuple sequence p selected ∈ D := by
      intro p hpa hpn selected _
      exact geometry.image_tuple_mem_actual_choice_group Ff hq ha b m L hLm delta hblock
        hscale hpadding incoming incomingf offset carry carryf hgood edge digit sigma
        ⟨p, by omega⟩ (by simpa only [Fintype.card_fin] using hpa) selected
    have h := vertexComparison_isolates D sequence (geometry.count edge) hfirst htuples
      (geometry.count edge) le_rfl vertex hvertex
    dsimp only [sequence] at h
    rw [geometry.imageAt_last edge, geometry.imageAt_first edge 0 (Nat.zero_le a)] at h
    simp only [sigma, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel, inv_mul_cancel_left, mul_one] at h
    convert h using 1
    funext j
    by_cases hj : j = vertex <;> simp [hj, mul_assoc]
  have hfinal := F.imageKernel_single_mem_of_minimalColor_edges hq D vertex epsilon hepsilon
    (by
      intro U V hUV digit tau
      rcases F.minimalColorProximity_oriented hq epsilon U V hUV with hsame | hforward | hreverse
      · subst V
        simpa only [mul_assoc, mul_inv_cancel, mul_one, Pi.mulSingle_one] using D.one_mem
      · convert hedge ⟨(U, V), hforward⟩ digit tau using 1
        funext j
        by_cases hj : j = vertex <;> simp [hj]
      · have h := D.inv_mem (hedge ⟨(V, U), hreverse⟩ digit tau)
        have hrev : Pi.mulSingle vertex
            (tau * F.groupTransition V [digit] * (F.groupTransition U [digit])⁻¹ * tau⁻¹) ∈ D := by
          simpa only [← Pi.mulSingle_inv, mul_inv_rev, inv_inv, mul_assoc] using h
        convert hrev using 1
        funext j
        by_cases hj : j = vertex <;> simp [hj]) hk
  convert hfinal using 1
  funext j
  by_cases hj : j = vertex <;> simp [hj]

/-- Paper: b:finite-window. The actual complete numerical control
family isolates the whole canonical carry kernel at the single full
main vertex. Every geometric and foreign cancellation input has already
been proved from the original control construction and original tests.
-/
theorem carryKernel_mem_actual_choice_group {O : Type*} {Sf : O → Type*}
    [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
    {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hepsilon : 0 < epsilon)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ) (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (incoming : CubeVertex a → Image (M := M))
    (incomingf : (o : O) → CubeVertex a → Image (M := Mf o))
    (offset : O → Fin (q ^ b)) (carry : CubeVertex a → Fin (a + 2))
    (carryf : O → CubeVertex a → Fin (a + 2))
    (hgood : ∀ o test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) (Ff o).resetDigits (offset o))
    {k : F.transitionGroup} (hk : k ∈ F.carryKernel hq) :
    Pi.mulSingle (Finset.univ : CubeVertex a) k ∈
      mainChoiceComparisonGroup (geometry.fullControlActions Ff hq ha b m L delta
        geometry.middleBudget hblock incoming incomingf offset carry carryf) := by
  letI : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  let D := mainChoiceComparisonGroup (geometry.fullControlActions Ff hq ha b m L delta
    geometry.middleBudget hblock incoming incomingf offset carry carryf)
  have hfinal := F.carryKernel_fullVertex_mem_of_actual_controls hq D
    (by
      intro vertex hvertex k hk
      convert geometry.imageKernel_mem_actual_choice_group Ff hq ha hepsilon b m L hLm delta
        hblock hscale hpadding incoming incomingf offset carry carryf hgood vertex hvertex hk using 1
      funext j
      by_cases hj : j = vertex <;> simp [hj])
    (List.replicate m ⟨0, by omega⟩) geometry.loop geometry.loop_returns geometry.loop_transition
    incoming (fun _ sigma => geometry.carryLowWord hq b m sigma false carry)
    (fun _ sigma => geometry.carryLowWord hq b m sigma true carry)
    (by intro d hd hdq sigma; exact geometry.carryLowWord_empty hq b m sigma carry)
    (by
      intro d hd hdq sigma
      exact geometry.carry_tuple_mem_actual_choice_group Ff hq ha b m L hLm delta hdelta hblock
        hpadding incoming incomingf offset carry carryf hgood ⟨d, hdq⟩ sigma) hk
  convert hfinal using 1
  funext j
  by_cases hj : j = Finset.univ <;> simp [hj]

/-- Paper: b:finite-window. The carry kernel is isolated in the
comparison group of the distinct actual numerical choices used for
operator weighting. Removal of duplicate construction witnesses loses
none of the proved single-vertex kernel elements. -/
theorem carryKernel_mem_distinct_choice_group {O : Type*} {Sf : O → Type*}
    [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
    {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hepsilon : 0 < epsilon)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ) (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (incoming : CubeVertex a → Image (M := M))
    (incomingf : (o : O) → CubeVertex a → Image (M := Mf o))
    (offset : O → Fin (q ^ b)) (carry : CubeVertex a → Fin (a + 2))
    (carryf : O → CubeVertex a → Fin (a + 2))
    (hgood : ∀ o test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) (Ff o).resetDigits (offset o))
    {k : F.transitionGroup} (hk : k ∈ F.carryKernel hq) :
    Pi.mulSingle (Finset.univ : CubeVertex a) k ∈
      mainChoiceComparisonGroup (fun choice : distinctBlockChoices
        (geometry.canonicalControlFamily hq ha b m L delta geometry.middleBudget hblock).choice =>
          geometry.numericalControlActions Ff hq b incoming incomingf offset carry carryf choice.val) := by
  have h := geometry.carryKernel_mem_actual_choice_group Ff hq ha hepsilon b m L hLm delta hdelta
    hblock hscale hpadding incoming incomingf offset carry carryf hgood hk
  rw [geometry.fullControlActions_eq_numerical Ff hq ha b m L delta geometry.middleBudget
    hblock incoming incomingf offset carry carryf] at h
  rw [mainChoiceComparisonGroup_distinct] at h
  exact h

end
end GelfondSarnak.Automata.ResetFrame.ControlGeometry
