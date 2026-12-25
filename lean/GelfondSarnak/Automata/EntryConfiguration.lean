import GelfondSarnak.Automata.FramedEntryCube
import GelfondSarnak.Automata.SegmentFailures
import GelfondSarnak.Automata.ResetOccurrence
import GelfondSarnak.Carry.States

/-!
# Actual tracked configurations before the low reset

The image/state pairs remain arbitrary tracked pairs until the actual
low word is read. A minimum-rank configuration is then identified with
its literal frame coordinates.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- All actual incoming tracked pairs and bounded carries, before minimum rank. -/
abbrev EntryConfiguration (_F : ResetFrame M) (_Ff : (o : O) → ResetFrame (Mf o)) (a : ℕ) :=
  (CubeVertex a → Automaton.ImageState (S := S)) ×
    ((o : O) → CubeVertex a → Automaton.ImageState (S := Sf o)) ×
      (CubeVertex a → Fin (a + 2)) × (O → CubeVertex a → Fin (a + 2))

/-- Minimum rank of every actual image in a tracked cube configuration. -/
def EntryConfiguration.Minimal {a : ℕ} (state : F.EntryConfiguration Ff a) : Prop :=
  (∀ vertex, M.MinimalImage (state.1 vertex).val.1) ∧
    ∀ o vertex, (Mf o).MinimalImage (state.2.1 o vertex).val.1

/-- The actual tracked configuration after reading one low word block. -/
def entryConfigurationStep {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R)
    (state : F.EntryConfiguration Ff a) (offset : O → Fin R)
    (choice : CarryInput a R) : F.EntryConfiguration Ff a :=
  ((fun vertex => M.tracked.run (fixedLSDWord (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex))
        (state.1 vertex)),
    (fun o vertex => (Mf o).tracked.run (fixedLSDWord (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val)
        (offset o).val (state.2.2.2 o vertex).val vertex)) (state.2.1 o vertex)),
    (fun vertex => ⟨carryQuotient R choice.1.val (fun i => (choice.2 i).val)
      0 (state.2.2.1 vertex).val vertex,
      Nat.lt_succ_of_le (carryQuotient_le hR choice.1.isLt (fun i => (choice.2 i).isLt)
        hR (Nat.le_of_lt_succ (state.2.2.1 vertex).isLt) vertex)⟩),
    (fun o vertex => ⟨carryQuotient R choice.1.val (fun i => (choice.2 i).val)
      (offset o).val (state.2.2.2 o vertex).val vertex,
      Nat.lt_succ_of_le (carryQuotient_le hR choice.1.isLt (fun i => (choice.2 i).isLt)
        (offset o).isLt (Nat.le_of_lt_succ (state.2.2.2 o vertex).isLt) vertex)⟩))

/-- The same actual minimum-rank configuration, in the finite block state type. -/
def entryFrameConfiguration {a : ℕ} (state : F.EntryConfiguration Ff a)
    (hmin : EntryConfiguration.Minimal F Ff state) : F.FramedControlConfiguration Ff a :=
  ((fun vertex => ⟨(state.1 vertex).val.1, hmin.1 vertex⟩),
    (fun o vertex => ⟨(state.2.1 o vertex).val.1, hmin.2 o vertex⟩), state.2.2)

/-- The literal frame coordinates of all actual tracked states. -/
def entryFrameCoordinates {a : ℕ} (state : F.EntryConfiguration Ff a)
    (hmin : EntryConfiguration.Minimal F Ff state) : F.FramedControlStates Ff a :=
  ((fun vertex => (F.frame ((F.entryFrameConfiguration Ff state hmin).1 vertex)).symm
      ⟨(state.1 vertex).val.2, (state.1 vertex).property⟩),
    fun o vertex => ((Ff o).frame ((F.entryFrameConfiguration Ff state hmin).2.1 o vertex)).symm
      ⟨(state.2.1 o vertex).val.2, (state.2.1 o vertex).property⟩)

/-- Paper: b:aut-frames. Passing an actual minimum-rank
tracked pair to frame coordinates and back recovers it exactly. -/
theorem framedImageState_entryFrame_main {a : ℕ} (state : F.EntryConfiguration Ff a)
    (hmin : EntryConfiguration.Minimal F Ff state) (vertex : CubeVertex a) :
    F.framedImageState ((F.entryFrameConfiguration Ff state hmin).1 vertex)
      ((F.entryFrameCoordinates Ff state hmin).1 vertex) = state.1 vertex := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val
      ((F.frame ((F.entryFrameConfiguration Ff state hmin).1 vertex)).apply_symm_apply
        ⟨(state.1 vertex).val.2, (state.1 vertex).property⟩)

theorem framedImageState_entryFrame_foreign {a : ℕ} (state : F.EntryConfiguration Ff a)
    (hmin : EntryConfiguration.Minimal F Ff state) (o : O) (vertex : CubeVertex a) :
    (Ff o).framedImageState ((F.entryFrameConfiguration Ff state hmin).2.1 o vertex)
      ((F.entryFrameCoordinates Ff state hmin).2 o vertex) = state.2.1 o vertex := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val
      (((Ff o).frame ((F.entryFrameConfiguration Ff state hmin).2.1 o vertex)).apply_symm_apply
        ⟨(state.2.1 o vertex).val.2, (state.2.1 o vertex).property⟩)

/-- The actual tracked-pair cube before any minimum-rank entry separation. -/
def entryCube {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.EntryConfiguration Ff a) (offset : O → Fin R) (choice : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (∏ vertex, F.wordEntry hq true (state.1 vertex) outgoing
    (fixedLSDWord (by omega) length
      (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex))) *
    ∏ o, ∏ vertex, (Ff o).wordEntry hq (centered o) (state.2.1 o vertex) (outgoingf o)
      (fixedLSDWord (by omega) length (carryTotal choice.1.val (fun i => (choice.2 i).val)
        (offset o).val (state.2.2.2 o vertex).val vertex))

/-- The original complete finite tracked-pair entry average. -/
def entryAverage {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.EntryConfiguration Ff a) (offset : O → Fin R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (Fintype.card (CarryInput a R) : ℂ)⁻¹ *
    ∑ choice, F.entryCube Ff hq centered length state offset choice outgoing outgoingf

/-- Paper: b:finite-window. Once the actual configuration is
minimal, its literal entry cube equals the previously identified framed
matrix coordinate, with all carries unchanged. -/
theorem entryCube_eq_framed {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.EntryConfiguration Ff a) (hmin : EntryConfiguration.Minimal F Ff state)
    (offset : O → Fin R) (choice : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.entryCube Ff hq centered length state offset choice outgoing outgoingf =
      F.framedEntryCube Ff hq centered length (F.entryFrameConfiguration Ff state hmin)
        offset choice (F.entryFrameCoordinates Ff state hmin) outgoing outgoingf := by
  simp only [entryCube, framedEntryCube, F.framedImageState_entryFrame_main,
    F.framedImageState_entryFrame_foreign]
  rfl

/-- Paper: b:finite-window. The whole actual minimum-rank entry
average is the literal framed entry average, not a replacement bounded test. -/
theorem entryAverage_eq_framed {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.EntryConfiguration Ff a) (hmin : EntryConfiguration.Minimal F Ff state)
    (offset : O → Fin R) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.entryAverage Ff hq centered length state offset outgoing outgoingf =
      F.framedEntryAverage Ff hq centered length (F.entryFrameConfiguration Ff state hmin)
        offset (F.entryFrameCoordinates Ff state hmin) outgoing outgoingf := by
  simp only [entryAverage, framedEntryAverage, F.entryCube_eq_framed Ff hq centered length state hmin]

/-- Paper: b:finite-window. Even before the low reset succeeds,
the original actual entry-cube summand has modulus at most one. -/
theorem norm_entryCube_le_one {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : F.EntryConfiguration Ff a) (offset : O → Fin R) (choice : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖F.entryCube Ff hq centered length state offset choice outgoing outgoingf‖ ≤ 1 := by
  simp only [entryCube, norm_mul, norm_prod]
  have hmain : (∏ vertex, ‖F.wordEntry hq true (state.1 vertex) outgoing
      (fixedLSDWord (by omega) length
        (carryTotal choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 vertex).val vertex))‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun vertex _ => F.norm_wordEntry_le_one hq true _ _ _)
  have hforeign : (∏ o, ∏ vertex, ‖(Ff o).wordEntry hq (centered o)
      (state.2.1 o vertex) (outgoingf o) (fixedLSDWord (by omega) length
        (carryTotal choice.1.val (fun i => (choice.2 i).val)
          (offset o).val (state.2.2.2 o vertex).val vertex))‖) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro o _; exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    · intro o _
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun vertex _ => (Ff o).norm_wordEntry_le_one hq (centered o) _ _ _)
  have hforeign0 : 0 ≤ ∏ o, ∏ vertex, ‖(Ff o).wordEntry hq (centered o)
      (state.2.1 o vertex) (outgoingf o) (fixedLSDWord (by omega) length
        (carryTotal choice.1.val (fun i => (choice.2 i).val)
          (offset o).val (state.2.2.2 o vertex).val vertex))‖ :=
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  simpa only [one_mul] using mul_le_mul hmain hforeign hforeign0 zero_le_one

/-- Paper: b:finite-window. The original complete finite entry
average is bounded by one before any successful-entry restriction. -/
theorem norm_entryAverage_le_one {a R : ℕ} (hq : 2 ≤ q) (hR : 0 < R)
    (centered : O → Bool) (length : ℕ) (state : F.EntryConfiguration Ff a)
    (offset : O → Fin R) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖F.entryAverage Ff hq centered length state offset outgoing outgoingf‖ ≤ 1 := by
  letI : Nonempty (CarryInput a R) := ⟨(⟨0, hR⟩, fun _ => ⟨0, hR⟩)⟩
  have hc : (0 : ℝ) < Fintype.card (CarryInput a R) := by exact_mod_cast Fintype.card_pos
  unfold entryAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (CarryInput a R) : ℝ)⁻¹ *
        ∑ choice : CarryInput a R, ‖F.entryCube Ff hq centered length state offset choice outgoing outgoingf‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (Fintype.card (CarryInput a R) : ℝ)⁻¹ * ∑ _choice : CarryInput a R, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun choice _ => F.norm_entryCube_le_one Ff hq centered length state offset choice outgoing outgoingf)
        (inv_nonneg.mpr hc.le)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hc.ne']

end
end GelfondSarnak.Automata.ResetFrame
