import GelfondSarnak.Automata.CenteredEntry
import GelfondSarnak.Automata.NormalCenteredRepresentation

/-!
# Actual entry rows in the framed state Hilbert space

An ordinary terminal row is the actual state indicator in the frame of
its prescribed exit image. Its centered version subtracts the explicit
carry-kernel orthogonal projection. Both rows have Hilbert norm at most
one. Evaluation after the actual transition gives exactly the ordinary
or centered tracked-pair entry.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:aut-centred-entry. The actual finite permutation
projector evaluates as the uniform orbit mean, with inverse elements
removed by the inversion bijection. -/
theorem groupAverage_actionL2Hom_apply {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [MulAction G X] (K : Subgroup G)
    (f : EuclideanSpace ℂ X) (x : X) :
    groupAverage (actionL2Hom.comp K.subtype) f x =
      (Fintype.card K : ℂ)⁻¹ * ∑ k : K, f ((k : G) • x) := by
  rw [groupAverage_apply]
  change (((Fintype.card K : ℂ)⁻¹ •
    ∑ k : K, actionL2Hom (k : G) f).ofLp x) = _
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, actionL2Hom_apply]
  congr 1
  have h := Equiv.sum_comp (Equiv.inv K) (fun k : K => f ((k : G) • x))
  exact h

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual tracked image/state pair represented by a frame coordinate. -/
def framedImageState (U : Image (M := M)) (v : F.base) : Automaton.ImageState (S := S) :=
  ⟨(U.val, (F.frame U v).val), (F.frame U v).property⟩

/-- Paper: b:aut-frames. Reading a word from the actual framed
state transports both its image and its state by the proved cocycle. -/
theorem tracked_run_framedImageState (U : Image (M := M)) (w : List (Fin q))
    (v : F.base) :
    M.tracked.run w (F.framedImageState U v) =
      F.framedImageState (F.act U w) ((F.groupTransition U w : Equiv.Perm F.base) v) := by
  apply Subtype.ext
  rw [M.tracked_run]
  apply Prod.ext
  · rfl
  · exact (F.frame_transition U w v).symm

/-- The literal indicator of an actual state, as a Hilbert row in one frame. -/
def framedStateIndicator (U : Image (M := M)) (s : S) : EuclideanSpace ℂ F.base :=
  if hs : s ∈ U.val then EuclideanSpace.single ((F.frame U).symm ⟨s, hs⟩) 1 else 0

/-- Paper: b:aut-centred-entry. The framed Hilbert indicator
has its literal state-indicator values, including states outside the image. -/
theorem framedStateIndicator_apply (U : Image (M := M)) (s : S) (v : F.base) :
    F.framedStateIndicator U s v = if (F.frame U v).val = s then 1 else 0 := by
  by_cases hs : s ∈ U.val
  · rw [framedStateIndicator, dif_pos hs, EuclideanSpace.single_apply]
    have heq : v = (F.frame U).symm ⟨s, hs⟩ ↔ (F.frame U v).val = s := by
      constructor
      · intro h; rw [h, Equiv.apply_symm_apply]
      · intro h
        apply (F.frame U).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext h
    simp only [heq]
  · have hne : (F.frame U v).val ≠ s := by
      intro h
      exact hs (h ▸ (F.frame U v).property)
    simp only [framedStateIndicator, dif_neg hs, PiLp.zero_apply, if_neg hne]

/-- Paper: b:aut-centred-entry. Every literal framed state
indicator has Hilbert norm at most one. -/
theorem norm_framedStateIndicator_le_one (U : Image (M := M)) (s : S) :
    ‖F.framedStateIndicator U s‖ ≤ 1 := by
  by_cases hs : s ∈ U.val <;>
    simp [framedStateIndicator, hs, EuclideanSpace.norm_single]

/-- The actual carry-kernel projector on the frame-base Hilbert space. -/
def stateKernelProjector (hq : 2 ≤ q) :=
  groupAverage ((actionL2Hom : F.transitionGroup →*
    (EuclideanSpace ℂ F.base ≃ₗᵢ[ℂ] EuclideanSpace ℂ F.base)).comp (F.carryKernel hq).subtype)

/-- Paper: b:aut-centred-entry. The Hilbert projector subtracts
exactly the original framed probability-law coordinate. -/
theorem stateKernelProjector_indicator (hq : 2 ≤ q) (U : Image (M := M))
    (s : S) (v : F.base) :
    F.stateKernelProjector hq (F.framedStateIndicator U s) v =
      ((F.framedLaw hq U (fun t : S => t) (F.frame U v)).mass s : ℂ) := by
  rw [stateKernelProjector, groupAverage_actionL2Hom_apply]
  simp only [framedStateIndicator_apply, framedLaw, Equiv.symm_apply_apply,
    OutputLaw.uniformImage, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [div_eq_mul_inv, mul_comm]

/-- The literal ordinary or carry-kernel-centered terminal state row.
Its image guard is part of the actual tracked-pair entry. -/
def framedTerminalRow (hq : 2 ≤ q) (centered : Bool) (U : Image (M := M))
    (outgoing : Automaton.ImageState (S := S)) : EuclideanSpace ℂ F.base :=
  if U.val = outgoing.val.1 then
    if centered then F.framedStateIndicator U outgoing.val.2 -
      F.stateKernelProjector hq (F.framedStateIndicator U outgoing.val.2)
    else F.framedStateIndicator U outgoing.val.2
  else 0

/-- Paper: b:aut-centred-entry. Actual ordinary and centered
terminal rows have Hilbert norm at most one; centering introduces no
factor two. -/
theorem norm_framedTerminalRow_le_one (hq : 2 ≤ q) (centered : Bool)
    (U : Image (M := M)) (outgoing : Automaton.ImageState (S := S)) :
    ‖F.framedTerminalRow hq centered U outgoing‖ ≤ 1 := by
  by_cases hi : U.val = outgoing.val.1
  · cases centered with
    | false => simpa [framedTerminalRow, hi] using
        F.norm_framedStateIndicator_le_one U outgoing.val.2
    | true =>
        simp only [framedTerminalRow, hi, ↓reduceIte, stateKernelProjector]
        exact (groupAverage_centered_norm_le
          ((actionL2Hom : F.transitionGroup →*
            (EuclideanSpace ℂ F.base ≃ₗᵢ[ℂ] EuclideanSpace ℂ F.base)).comp
              (F.carryKernel hq).subtype)
          (F.framedStateIndicator U outgoing.val.2)).trans
            (F.norm_framedStateIndicator_le_one U outgoing.val.2)
  · simp [framedTerminalRow, hi]

/-- Paper: b:aut-centred-entry. Evaluation of the actual
terminal row is the exact tracked ordinary or centered entry at an
empty remaining word. -/
theorem framedTerminalRow_apply (hq : 2 ≤ q) (centered : Bool)
    (U : Image (M := M)) (outgoing : Automaton.ImageState (S := S)) (v : F.base) :
    F.framedTerminalRow hq centered U outgoing v =
      if centered then F.centeredWindowEntry hq (F.framedImageState U v) outgoing []
      else M.ordinaryWindowEntry (F.framedImageState U v) outgoing [] := by
  have hmin : M.MinimalImage U.val := U.property
  have hminout : U.val = outgoing.val.1 → M.MinimalImage outgoing.val.1 := fun h => h ▸ hmin
  by_cases hi : U.val = outgoing.val.1
  · cases centered <;>
      simp [framedTerminalRow, hi, framedStateIndicator_apply,
        stateKernelProjector_indicator, centeredWindowEntry, Automaton.ordinaryWindowEntry,
        Automaton.run_nil, framedImageState, stateLaw, hminout hi]
  · cases centered <;>
      simp [framedTerminalRow, hi, centeredWindowEntry, Automaton.ordinaryWindowEntry,
        Automaton.run_nil, framedImageState]

/-- Paper: b:finite-window. The actual word entry is the matrix
coordinate of the actual framed transition against its actual terminal
row. The images and the state-law subtraction both agree exactly. -/
theorem actual_entry_eq_framed_row (hq : 2 ≤ q) (centered : Bool)
    (U : Image (M := M)) (outgoing : Automaton.ImageState (S := S))
    (w : List (Fin q)) (v : F.base) :
    (if centered then F.centeredWindowEntry hq (F.framedImageState U v) outgoing w
     else M.ordinaryWindowEntry (F.framedImageState U v) outgoing w) =
      F.framedTerminalRow hq centered (F.act U w) outgoing
        ((F.groupTransition U w : Equiv.Perm F.base) v) := by
  rw [F.framedTerminalRow_apply]
  cases centered <;>
    simp only [Bool.false_eq_true, ↓reduceIte, centeredWindowEntry,
      Automaton.ordinaryWindowEntry, Automaton.run_nil, F.tracked_run_framedImageState,
      F.act_nil, F.groupTransition_nil, Subgroup.coe_one, Equiv.Perm.one_apply]

end ResetFrame
end
end GelfondSarnak.Automata
