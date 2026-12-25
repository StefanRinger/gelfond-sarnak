import GelfondSarnak.Automata.HeterogeneousBlock
import GelfondSarnak.Automata.BackwardIteration

/-!
# Uniform iteration of the actual heterogeneous window blocks

The finite configurations are the actual image and carry arrays. The
operator at each numerical input is the actual framed transition, on
the centered product-state space. All original offset tests and every
numerical input are retained.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame.ControlGeometry

noncomputable section
open Classical

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} {F : ResetFrame M}
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
  {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)

/-- The actual centered unitary selected by each numerical block input. -/
def actualBlockUnitary (hq : 2 ≤ q) (b : ℕ) (offset : O → Fin (q ^ b))
    (state : F.FramedControlConfiguration Ff a) (choice : CarryInput a (q ^ b)) :
    F.FramedCenteredSpace Ff hq a ≃ₗᵢ[ℝ] F.FramedCenteredSpace Ff hq a :=
  normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
    (geometry.numericalControlActions Ff hq b state.1 state.2.1 offset
      state.2.2.1 state.2.2.2 choice)

/-- One original high test and one original middle test per control family,
simultaneously for all actual foreign offsets. -/
def originalBlockGood (hq : 2 ≤ q) (b m L : ℕ) (delta : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (offset : O → Fin (q ^ b)) : Prop :=
  ∀ o test,
    (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
      (by omega) (Ff o).resetDigits (offset o)

/-- Paper: b:finite-window. The actual heterogeneous block operators
have one strictly positive capped loss, uniform over every incoming
image/carry configuration and every list of original offset blocks.
The finite choices, their common next configuration and the carry-kernel
isolation are constructed in the proof from the actual geometry.
This is the operator iteration; the cell-entry identity is separate. -/
theorem actual_uniform_backward_decay
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hepsilon : 0 < epsilon)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ) (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ g : ℝ, 0 < g ∧ g ≤ cap ∧ g ≤ 1 ∧
      ∀ (offsets : List (O → Fin (q ^ b)))
        (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a),
        (∀ state, ‖row state‖ ≤ 1) → ∀ state,
          ‖backwardRowIterate (geometry.actualBlockUnitary Ff hq b)
            (fun offset state => F.framedConfigurationStep Ff hq b state offset)
            offsets row state‖ ≤
          Real.exp (-g * (backwardGoodBlockCount
            (geometry.originalBlockGood Ff hq b m L delta hblock) offsets : ℝ)) := by
  letI : InnerProductSpace ℝ (F.FramedCenteredSpace Ff hq a) :=
    InnerProductSpace.rclikeToReal ℂ _
  letI : FiniteDimensional ℝ (F.FramedCenteredSpace Ff hq a) :=
    FiniteDimensional.trans ℝ ℂ _
  apply exists_uniform_backward_decay (geometry.actualBlockUnitary Ff hq b)
    (fun offset state => F.framedConfigurationStep Ff hq b state offset)
    (geometry.originalBlockGood Ff hq b m L delta hblock) cap hcap
  intro offset hgood state
  let data := geometry.canonicalControlFamily hq ha b m L delta geometry.middleBudget hblock
  have hP : (distinctBlockChoices data.choice).Nonempty := by
    let chosen : geometry.Choice := Sum.inr (⟨0, by omega⟩, 1, false, false)
    exact ⟨_, (mem_distinctBlockChoices _ _).mpr ⟨chosen, rfl⟩⟩
  obtain ⟨target, hout⟩ := geometry.framedConfigurationStep_common Ff hq ha b m L hLm delta
    hblock hpadding state offset hgood
  refine ⟨distinctBlockChoices data.choice, hP, target, hout, ?_⟩
  intro x hfixed
  apply normalCentered_eq_zero_of_leftQuotients (F.framedControlL2 Ff a)
    (F.framedControlKernel Ff hq a)
    (fun j : distinctBlockChoices data.choice =>
      geometry.numericalControlActions Ff hq b state.1 state.2.1 offset
        state.2.2.1 state.2.2.2 j.val)
    (supportedMainKernel_le_choice_group _ _ _ (by
      intro k hk
      convert geometry.carryKernel_mem_distinct_choice_group Ff hq ha hepsilon b m L hLm delta hdelta
        hblock hscale hpadding state.1 state.2.1 offset state.2.2.1 state.2.2.2 hgood hk using 1
      funext j
      by_cases hj : j = Finset.univ <;> simp [hj])) x
  intro r s
  have h := congrArg (fun y : F.FramedCenteredSpace Ff hq a =>
    (y : EuclideanSpace ℂ (F.FramedControlStates Ff a))) (hfixed r s)
  simpa only [actualBlockUnitary, normalCenteredReal_apply_coe,
    normalCenteredReal_symm_apply_coe] using h

end
end GelfondSarnak.Automata.ResetFrame.ControlGeometry
