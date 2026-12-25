import GelfondSarnak.Automata.HeterogeneousRepresentation

/-!
# Actual heterogeneous good-block contraction

The block state consists of the actual incoming minimal images and
bounded carries. Each numerical input determines its literal next state.
All prescribed distinct choices have one such next state under the
original offset tests. The strict block gap consequently has no supplied
outgoing-data or comparison-group premise.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- The actual finite block state: all incoming images and all incoming carries. -/
abbrev FramedControlConfiguration (_F : ResetFrame M)
    (_Ff : (o : O) → ResetFrame (Mf o)) (a : ℕ) :=
  (CubeVertex a → Image (M := M)) ×
    ((o : O) → CubeVertex a → Image (M := Mf o)) ×
      (CubeVertex a → Fin (a + 2)) × (O → CubeVertex a → Fin (a + 2))

/-- The literal deterministic block transition on the actual finite state set. -/
def framedConfigurationStep {a : ℕ} (hq : 2 ≤ q) (b : ℕ)
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin (q ^ b))
    (choice : CarryInput a (q ^ b)) : F.FramedControlConfiguration Ff a :=
  (fun vertex => F.act (state.1 vertex) (fixedLSDWord (by omega) b
      (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex)),
    (fun o vertex => (Ff o).act (state.2.1 o vertex) (fixedLSDWord (by omega) b
      (carryTotal choice.1.val (fun i => (choice.2 i).val)
        (offset o).val (state.2.2.2 o vertex).val vertex))),
    (fun vertex => ⟨carryQuotient (q ^ b) choice.1.val (fun i => (choice.2 i).val)
      0 (state.2.2.1 vertex).val vertex,
      Nat.lt_succ_of_le (carryQuotient_le (pow_pos (by omega) b) choice.1.isLt
        (fun i => (choice.2 i).isLt) (pow_pos (by omega) b)
        (Nat.le_of_lt_succ (state.2.2.1 vertex).isLt) vertex)⟩),
    (fun o vertex => ⟨carryQuotient (q ^ b) choice.1.val (fun i => (choice.2 i).val)
      (offset o).val (state.2.2.2 o vertex).val vertex,
      Nat.lt_succ_of_le (carryQuotient_le (pow_pos (by omega) b) choice.1.isLt
        (fun i => (choice.2 i).isLt) (offset o).isLt
        (Nat.le_of_lt_succ (state.2.2.2 o vertex).isLt) vertex)⟩))

namespace ControlGeometry

variable {F} {a : ℕ} {epsilon : ℝ} (geometry : F.ControlGeometry a epsilon)

/-- Paper: b:finite-window. The actual distinct common control
choices have exactly one common next finite configuration. Both the
image arrays and all bounded carry coordinates are included. -/
theorem framedConfigurationStep_common (hq : 2 ≤ q) (ha : 1 ≤ a)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin (q ^ b))
    (hgood : ∀ o test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) (Ff o).resetDigits (offset o)) :
    ∃ target : F.FramedControlConfiguration Ff a,
      ∀ choice ∈ distinctBlockChoices
        (geometry.canonicalControlFamily hq ha b m L delta geometry.middleBudget hblock).choice,
        F.framedConfigurationStep Ff hq b state offset choice = target := by
  let data := geometry.canonicalControlFamily hq ha b m L delta geometry.middleBudget hblock
  have hmb : m ≤ b := by have h := (hblock.1 1).2.1; omega
  have hLb : L ≤ b := hLm.trans hmb
  let extra (o : O) (cv : geometry.Choice × CubeVertex a) : ℕ :=
    carryTotal (data.base cv.1) (data.increment cv.1) 0 (state.2.2.2 o cv.2).val cv.2
  have hsmall (o : O) (cv : geometry.Choice × CubeVertex a) :
      (extra o cv : ℝ) < delta * (q ^ (b - L) : ℕ) := by
    have htotal := data.total_lt_padding_cut cv.1 cv.2 (state.2.2.2 o cv.2)
    have hR : (extra o cv : ℝ) < (q ^ (b - m) : ℕ) := by
      dsimp only [extra]
      exact_mod_cast htotal
    have hhigh := common_high_padding_bound (by omega : 0 < q) hLm hmb delta hpadding
    have hnonneg : (0 : ℝ) ≤ (q ^ (b - m) : ℕ) := Nat.cast_nonneg _
    linarith
  have hex (o : O) : ∃ V : Image (M := Mf o),
      ∀ cv (U : Image (M := Mf o)),
        (Ff o).act U (fixedLSDWord (by omega) b ((offset o).val + extra o cv)) = V ∧
          ((offset o).val + extra o cv) / q ^ b = 0 :=
    (Ff o).original_high_test_common_outgoing hq b L hLb delta (offset o) (extra o)
      (hgood o none) (hsmall o)
  choose foreign hforeign using hex
  have hmain := F.canonical_control_family_outgoing hq b m data.loop data.loop_returns
    (fun c vertex => data.low c vertex (state.2.2.1 vertex))
    (fun c vertex => data.tag c vertex (state.2.2.1 vertex))
    (fun c vertex => carryTotal (data.base c) (data.increment c) 0 (state.2.2.1 vertex).val vertex)
    (fun c vertex => data.length c vertex (state.2.2.1 vertex))
    (fun c vertex => data.value c vertex (state.2.2.1 vertex))
  let target : F.FramedControlConfiguration Ff a :=
    ((fun _ => F.act F.baseImage (List.replicate m ⟨0, by omega⟩)),
      (fun o _ => foreign o), (fun _ => ⟨0, by omega⟩), (fun _ _ => ⟨0, by omega⟩))
  refine ⟨target, ?_⟩
  intro choice hchoice
  obtain ⟨c, rfl⟩ := (mem_distinctBlockChoices data.choice choice).mp hchoice
  have hnumber (d r : ℕ) (vertex : CubeVertex a) :
      carryTotal (data.choice c).1.val (fun i => ((data.choice c).2 i).val) d r vertex =
        d + carryTotal (data.base c) (data.increment c) 0 r vertex := by
    simp only [CanonicalBlockFamily.choice_base, CanonicalBlockFamily.choice_increment,
      carryTotal, Nat.add_zero]
    omega
  apply Prod.ext
  · funext vertex
    exact (hmain c vertex (state.1 vertex)).1
  · apply Prod.ext
    · funext o vertex
      change (Ff o).act (state.2.1 o vertex) (fixedLSDWord (by omega) b
        (carryTotal (data.choice c).1.val (fun i => ((data.choice c).2 i).val)
          (offset o).val (state.2.2.2 o vertex).val vertex)) = foreign o
      rw [hnumber]
      exact (hforeign o (c, vertex) (state.2.1 o vertex)).1
    · apply Prod.ext
      · funext vertex
        apply Fin.ext
        exact (hmain c vertex (state.1 vertex)).2
      · funext o vertex
        apply Fin.ext
        change carryTotal (data.choice c).1.val (fun i => ((data.choice c).2 i).val)
          (offset o).val (state.2.2.2 o vertex).val vertex / q ^ b = 0
        rw [hnumber]
        exact (hforeign o (c, vertex) (state.2.1 o vertex)).2

/-- Paper: b:finite-window. An original good offset block strictly
contracts the actual heterogeneous centered product-state rows. The
literal next configurations and actual left-quotient isolation are
proved internally; no finished contraction or outgoing-array premise
occurs in the statement. -/
theorem actual_good_block_strict_gap (hq : 2 ≤ q) (ha : 1 ≤ a) (hepsilon : 0 < epsilon)
    (b m L : ℕ) (hLm : L ≤ m) (delta : ℝ) (hdelta : 0 < delta)
    (hblock : geometry.CommonBlockLengths hq m L delta geometry.middleBudget b)
    (hscale : epsilon * (q ^ L : ℕ) ≤ delta)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (state : F.FramedControlConfiguration Ff a) (offset : O → Fin (q ^ b))
    (hgood : ∀ o test,
      (geometry.originalTests hq b m L delta geometry.middleBudget hblock test).Good
        (by omega) (Ff o).resetDigits (offset o)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ (row : F.FramedControlConfiguration Ff a → F.FramedCenteredSpace Ff hq a)
        (B : ℝ), 0 ≤ B → (∀ t, ‖row t‖ ≤ B) →
          ‖blockRowAverage (fun choice =>
            normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
              (geometry.numericalControlActions Ff hq b state.1 state.2.1 offset
                state.2.2.1 state.2.2.2 choice))
              (F.framedConfigurationStep Ff hq b state offset) row‖ ≤ c * B := by
  obtain ⟨target, hout⟩ := geometry.framedConfigurationStep_common Ff hq ha b m L hLm delta
    hblock hpadding state offset hgood
  exact geometry.heterogeneous_control_block_strict_gap Ff hq ha hepsilon b m L hLm delta hdelta
    hblock hscale hpadding state.1 state.2.1 offset state.2.2.1 state.2.2.2 hgood
    (F.framedConfigurationStep Ff hq b state offset) target hout

end ControlGeometry
end
end GelfondSarnak.Automata.ResetFrame
