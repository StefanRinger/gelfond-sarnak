import GelfondSarnak.Automata.SlopeCarryFamily
import GelfondSarnak.Automata.SimultaneousKernelIsolation

/-!
# Isolating the reference vertex (two slopes)

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Isolating the reference vertex":
"Induct on `n'` to isolate this ratio separately at every nonempty vertex. […] By connectedness of
the colour graph and the fact that `C_σ` ranges over `G`, this yields `K_1` at each nonempty vertex
separately. Modulo `K_1` put `J(i) = a_{⌊i/q⌋} a_{i mod q}` […] Since all conjugates occur, the
isolated subgroup contains `K`."

The group-theoretic argument is the one of the single-slope window (`vertexComparison_isolates`,
`imageKernel_single_mem_of_minimalColor_edges`, `carryKernel_fullVertex_mem_of_actual_controls`);
here it is applied to any subgroup containing the edge and carry tuples with a common padding.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- The left quotients of a family of choices lie in the comparison group of their image set. -/
theorem choiceComparisonGroup_le_finset {C X G : Type*} [Group G] (ν : C → X) (act : X → G)
    (P : Finset X) (hP : ∀ c, ν c ∈ P) :
    choiceComparisonGroup (fun c => act (ν c)) ≤ choiceComparisonGroup (fun x : P => act x.val) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨r, s⟩, rfl⟩
  exact Subgroup.subset_closure ⟨(⟨ν r, hP r⟩, ⟨ν s, hP s⟩), rfl⟩

/-- A kernel isolated in the main part of a comparison group lies in the group itself. -/
theorem supportedMainKernel_le_of_main {C I G H : Type*} [Group G] [Group H]
    (a : C → (I → G) × H) (K : Subgroup G) (i : I)
    (h : ∀ k ∈ K, Pi.mulSingle i k ∈ mainChoiceComparisonGroup a) :
    supportedMainKernel K i ≤ choiceComparisonGroup a := by
  rintro g ⟨k, hk, rfl⟩
  exact h k hk

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:two-slopes, b:aut-K1, b:finite-window. A subgroup containing all edge tuples (with a
common padding) and all carry tuples contains the carry kernel at the full vertex. -/
theorem carryKernel_mem_of_slope_tuples (hq : 2 ≤ q) {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε)
    (geometry : F.ControlGeometry a ε) (D : Subgroup (CubeVertex a → F.transitionGroup))
    (pad : List (Fin q)) (incoming : CubeVertex a → Image (M := M))
    (himage : ∀ (edge : F.OrientedColorEdge ε) (j : Fin q) (σ : F.transitionGroup) (p : ℕ),
      a ≤ p → p ≤ geometry.count edge → ∀ T : CubeVertex a, T.Nonempty →
        vertexComparisonTuple (fun i =>
          (F.groupTransition F.baseImage pad * σ) * F.groupTransition (geometry.imageAt edge i) [j] *
            (F.groupTransition F.baseImage pad * σ)⁻¹) p T ∈ D)
    (low flat : ℕ → F.transitionGroup → CubeVertex a → List (Fin q))
    (hempty : ∀ j : ℕ, 1 ≤ j → j < q → ∀ σ, low j σ ∅ = flat j σ ∅)
    (hcarry : ∀ j : ℕ, 1 ≤ j → j < q → ∀ σ,
      F.carryVertexTuple hq j (geometry.loop σ) pad incoming (low j σ) (flat j σ) ∈ D)
    {k : F.transitionGroup} (hk : k ∈ F.carryKernel hq) :
    Pi.mulSingle (Finset.univ : CubeVertex a) k ∈ D := by
  letI : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have hK₁ : ∀ vertex : CubeVertex a, vertex.Nonempty → ∀ k ∈ F.imageKernel,
      Pi.mulSingle vertex k ∈ D := by
    intro vertex hvertex k hk
    have hedge (edge : F.OrientedColorEdge ε) (digit : Fin q) (tau : F.transitionGroup) :
        Pi.mulSingle vertex
          (tau * F.groupTransition edge.val.2 [digit] *
            (F.groupTransition edge.val.1 [digit])⁻¹ * tau⁻¹) ∈ D := by
      let sigma := (F.groupTransition F.baseImage pad)⁻¹ * tau
      let sequence : ℕ → F.transitionGroup := fun i =>
        (F.groupTransition F.baseImage pad * sigma) *
          F.groupTransition (geometry.imageAt edge i) [digit] *
          (F.groupTransition F.baseImage pad * sigma)⁻¹
      have hfirst : ∀ i : ℕ, i < Fintype.card (Fin a) → sequence i = sequence 0 := by
        intro i hi
        have hia : i ≤ a := by simpa only [Fintype.card_fin] using hi.le
        dsimp only [sequence]
        rw [geometry.imageAt_first edge i hia, geometry.imageAt_first edge 0 (Nat.zero_le a)]
      have htuples : ∀ p : ℕ, Fintype.card (Fin a) ≤ p → p ≤ geometry.count edge →
          ∀ selected : CubeVertex a, selected.Nonempty →
            vertexComparisonTuple sequence p selected ∈ D := by
        intro p hpa hpn selected hsel
        exact himage edge digit sigma p (by simpa only [Fintype.card_fin] using hpa) hpn selected hsel
      have h := vertexComparison_isolates D sequence (geometry.count edge) hfirst htuples
        (geometry.count edge) le_rfl vertex hvertex
      dsimp only [sequence] at h
      rw [geometry.imageAt_last edge, geometry.imageAt_first edge 0 (Nat.zero_le a)] at h
      simp only [sigma, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left, mul_one] at h
      convert h using 1
      funext j
      by_cases hj : j = vertex <;> simp [hj, mul_assoc]
    have hfinal := F.imageKernel_single_mem_of_minimalColor_edges hq D vertex ε hε
      (by
        intro U V hUV digit tau
        rcases F.minimalColorProximity_oriented hq ε U V hUV with hsame | hforward | hreverse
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
  have hfinal := F.carryKernel_fullVertex_mem_of_actual_controls hq D
    (by
      intro vertex hvertex k hk
      convert hK₁ vertex hvertex k hk using 1
      funext j
      by_cases hj : j = vertex <;> simp [hj])
    pad geometry.loop geometry.loop_returns geometry.loop_transition incoming low flat hempty
    hcarry hk
  convert hfinal using 1
  funext j
  by_cases hj : j = Finset.univ <;> simp [hj]

end ResetFrame

end

end GelfondSarnak.Automata
