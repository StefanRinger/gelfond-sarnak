import GelfondSarnak.Automata.FramedProductRows

/-!
# The actual terminal product lies in the isolated centered space

The supported carry kernel is explicitly identified with the original
carry kernel. Its average changes only the full main vertex. The actual
centered entry row has zero such average, so the complete heterogeneous
terminal product is a vector in the space used by block iteration.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The literal supported subgroup has exactly the original kernel elements. -/
def supportedMainKernelEquiv {I G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (i : I) : K ≃ supportedMainKernel (H := H) K i :=
  Equiv.ofBijective
    (fun k => ⟨(Pi.mulSingle i (k : G), 1), ⟨k, k.property, rfl⟩⟩)
    (by
      constructor
      · intro k l h
        apply Subtype.ext
        have hcoord := congrArg (fun x : supportedMainKernel (H := H) K i => x.val.1 i) h
        simpa using hcoord
      · intro x
        obtain ⟨k, hk, heq⟩ := x.property
        exact ⟨⟨k, hk⟩, Subtype.ext heq.symm⟩)

@[simp] theorem supportedMainKernelEquiv_apply_val {I G H : Type*} [Group G] [Group H]
    (K : Subgroup G) (i : I) (k : K) :
    (supportedMainKernelEquiv (H := H) K i k).val = (Pi.mulSingle i (k : G), 1) := rfl

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

@[simp] theorem framedControlL2_apply {a : ℕ} (g : F.FramedControlGroup Ff a)
    (f : EuclideanSpace ℂ (F.FramedControlStates Ff a)) (x : F.FramedControlStates Ff a) :
    F.framedControlL2 Ff a g f x =
      f ((fun vertex => (g.1 vertex).val.symm (x.1 vertex)),
        fun o vertex => (g.2 o vertex).val.symm (x.2 o vertex)) := rfl

/-- The supported main action changes exactly its one actual state coordinate. -/
theorem framedControlL2_single_apply {a : ℕ} (vertex : CubeVertex a)
    (g : F.transitionGroup) (f : EuclideanSpace ℂ (F.FramedControlStates Ff a))
    (x : F.FramedControlStates Ff a) :
    F.framedControlL2 Ff a (Pi.mulSingle vertex g, 1) f x =
      f (Function.update x.1 vertex (g.val.symm (x.1 vertex)), x.2) := by
  rw [F.framedControlL2_apply]
  apply congrArg (fun y => f y)
  apply Prod.ext
  · funext j
    by_cases hj : j = vertex
    · subst j; simp
    · simp only [Pi.mulSingle_eq_of_ne hj, Subgroup.coe_one, Function.update_of_ne hj]
      rfl
  · funext o j; rfl

/-- Paper: b:aut-centred-entry. The actual product-state
projector is exactly the original carry-kernel mean at the full main
vertex. Every foreign state coordinate remains unchanged. -/
theorem framedKernelAverage_apply {a : ℕ} (hq : 2 ≤ q)
    (f : EuclideanSpace ℂ (F.FramedControlStates Ff a)) (x : F.FramedControlStates Ff a) :
    groupAverage ((F.framedControlL2 Ff a).comp (F.framedControlKernel Ff hq a).subtype) f x =
      (Fintype.card (F.carryKernel hq) : ℂ)⁻¹ *
        ∑ k : F.carryKernel hq,
          f (Function.update x.1 Finset.univ ((k : F.transitionGroup) • x.1 Finset.univ), x.2) := by
  let e : F.carryKernel hq ≃ F.framedControlKernel Ff hq a := supportedMainKernelEquiv
    (H := (o : O) → CubeVertex a → (Ff o).transitionGroup)
    (F.carryKernel hq) (Finset.univ : CubeVertex a)
  have hcard : Fintype.card (F.framedControlKernel Ff hq a) =
      Fintype.card (F.carryKernel hq) := (Fintype.card_congr e).symm
  rw [groupAverage_apply]
  change (((Fintype.card (F.framedControlKernel Ff hq a) : ℂ)⁻¹ •
    ∑ k : F.framedControlKernel Ff hq a, F.framedControlL2 Ff a k f).ofLp x) = _
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hcard]
  have hsum := e.sum_comp
    (fun k : F.framedControlKernel Ff hq a => F.framedControlL2 Ff a k f x)
  rw [← hsum]
  have hpair (k : F.carryKernel hq) : (e k).val =
      (Pi.mulSingle (Finset.univ : CubeVertex a) (k : F.transitionGroup), 1) := by
    convert (supportedMainKernelEquiv_apply_val
      (H := (o : O) → CubeVertex a → (Ff o).transitionGroup)
      (F.carryKernel hq) (Finset.univ : CubeVertex a) k) using 1
    apply Prod.ext
    · funext j
      by_cases hj : j = Finset.univ <;> simp [hj]
    · rfl
  simp_rw [hpair, F.framedControlL2_single_apply]
  congr 1
  have h := Equiv.sum_comp (Equiv.inv (F.carryKernel hq))
    (fun k : F.carryKernel hq =>
      f (Function.update x.1 Finset.univ ((k : F.transitionGroup) • x.1 Finset.univ), x.2))
  exact h

/-- Paper: b:aut-centred-entry. The literal centered terminal
row has zero original carry-kernel mean in its actual frame. -/
theorem stateKernelProjector_centeredTerminalRow (hq : 2 ≤ q)
    (U : Image (M := M)) (outgoing : Automaton.ImageState (S := S)) :
    F.stateKernelProjector hq (F.framedTerminalRow hq true U outgoing) = 0 := by
  by_cases hi : U.val = outgoing.val.1
  · simp only [framedTerminalRow, hi, ↓reduceIte, stateKernelProjector]
    rw [map_sub, groupAverage_idempotent, sub_self]
  · simp [framedTerminalRow, hi]

/-- The actual product row separates one chosen main coordinate exactly. -/
theorem framedProductRow_update {a : ℕ}
    (main : CubeVertex a → EuclideanSpace ℂ F.base)
    (foreign : (o : O) → CubeVertex a → EuclideanSpace ℂ (Ff o).base)
    (x : F.FramedControlStates Ff a) (vertex : CubeVertex a) (v : F.base) :
    F.framedProductRow Ff main foreign (Function.update x.1 vertex v, x.2) =
      main vertex v *
        ((∏ j ∈ Finset.univ.erase vertex, main j (x.1 j)) *
          ∏ o, ∏ j, foreign o j (x.2 o j)) := by
  rw [F.framedProductRow_apply,
    ← Finset.mul_prod_erase Finset.univ
      (fun j => main j (Function.update x.1 vertex v j)) (Finset.mem_univ vertex)]
  simp only [Function.update_self]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Paper: b:finite-window. Centering at the single full main
vertex puts the actual heterogeneous product row in precisely the
normal-centered Hilbert space used by the proved block contraction. -/
theorem framedProductRow_mem_centered {a : ℕ} (hq : 2 ≤ q)
    (main : CubeVertex a → EuclideanSpace ℂ F.base)
    (foreign : (o : O) → CubeVertex a → EuclideanSpace ℂ (Ff o).base)
    (hmain : F.stateKernelProjector hq (main Finset.univ) = 0) :
    F.framedProductRow Ff main foreign ∈ F.FramedCenteredSpace Ff hq a := by
  change groupAverage ((F.framedControlL2 Ff a).comp
    (F.framedControlKernel Ff hq a).subtype) (F.framedProductRow Ff main foreign) = 0
  ext x
  rw [F.framedKernelAverage_apply]
  simp_rw [F.framedProductRow_update]
  rw [← Finset.sum_mul, ← mul_assoc]
  have hmean := congrArg (fun f : EuclideanSpace ℂ F.base => f (x.1 Finset.univ)) hmain
  rw [stateKernelProjector, groupAverage_actionL2Hom_apply] at hmean
  rw [hmean, PiLp.zero_apply, zero_mul]
  rfl

/-- The actual complete terminal product as a vector of the isolated space. -/
def framedCenteredTerminalProduct {a : ℕ} (hq : 2 ≤ q)
    (foreignCentered : O → Bool) (image : CubeVertex a → Image (M := M))
    (imagef : (o : O) → CubeVertex a → Image (M := Mf o))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.FramedCenteredSpace Ff hq a :=
  ⟨F.framedTerminalProduct Ff hq true foreignCentered image imagef outgoing outgoingf,
    F.framedProductRow_mem_centered Ff hq _ _
      (F.stateKernelProjector_centeredTerminalRow hq (image Finset.univ) outgoing)⟩

/-- Paper: b:finite-window. The actual centered terminal product
retains norm at most one in the exact invariant space of block iteration. -/
theorem norm_framedCenteredTerminalProduct_le_one {a : ℕ} (hq : 2 ≤ q)
    (foreignCentered : O → Bool) (image : CubeVertex a → Image (M := M))
    (imagef : (o : O) → CubeVertex a → Image (M := Mf o))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖F.framedCenteredTerminalProduct Ff hq foreignCentered image imagef outgoing outgoingf‖ ≤ 1 :=
  F.norm_framedTerminalProduct_le_one Ff hq true foreignCentered image imagef outgoing outgoingf

end ResetFrame
end
end GelfondSarnak.Automata
