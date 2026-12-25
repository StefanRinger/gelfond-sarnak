import GelfondSarnak.Automata.PrimitiveReachability

/-!
# The four-state Rudin--Shapiro automaton

The first coordinate records parity and the second the preceding digit.
All finite tables below are kernel-checked with `decide`; arbitrary words
are handled by induction using those tables.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.RudinShapiro

abbrev State := Bool × Bool

/-- The two input digits, indexed by their Boolean value. -/
def digit (b : Bool) : Fin 2 := if b then 1 else 0

/-- Paper: b:rudin-shapiro. The actual four-state machine. -/
def machine : Automaton 2 State where
  initial := (false, false)
  step d s := if d.val = 0 then (s.1, false) else (Bool.xor s.1 s.2, true)

def output (s : State) : Bool := s.1

/-- The two image fibres, distinguished by the preceding digit. -/
def stateImage (b : Bool) : Finset State := Finset.univ.filter fun s => s.2 = b

@[simp] theorem mem_stateImage (b : Bool) (s : State) : s ∈ stateImage b ↔ s.2 = b := by
  simp [stateImage]

@[simp] theorem stateImage_card (b : Bool) : (stateImage b).card = 2 := by
  cases b <;> decide

/-- Paper: b:rudin-shapiro. A single digit sends the full state
set onto exactly its prescribed two-state image. -/
theorem image_univ_digit (b : Bool) :
    machine.image Finset.univ [digit b] = stateImage b := by
  cases b <;> decide

/-- The complete finite table for the image transition on the two fibres. -/
theorem image_stateImage_digit (b c : Bool) :
    machine.image (stateImage b) [digit c] = stateImage c := by
  cases b <;> cases c <;> decide

theorem image_univ_single (d : Fin 2) :
    ∃ b : Bool, machine.image Finset.univ [d] = stateImage b := by
  exact (by decide : ∀ d : Fin 2, ∃ b : Bool, machine.image Finset.univ [d] = stateImage b) d

theorem image_stateImage_single (b : Bool) (d : Fin 2) :
    ∃ c : Bool, machine.image (stateImage b) [d] = stateImage c := by
  exact (by decide : ∀ b : Bool, ∀ d : Fin 2,
    ∃ c : Bool, machine.image (stateImage b) [d] = stateImage c) b d

/-- Paper: b:rudin-shapiro. Arbitrary words preserve the family
of two-state images; only the finite transition table is enumerated. -/
theorem image_stateImage_word (w : List (Fin 2)) (b : Bool) :
    ∃ c : Bool, machine.image (stateImage b) w = stateImage c := by
  induction w generalizing b with
  | nil => exact ⟨b, machine.image_nil _⟩
  | cons d w ih =>
    obtain ⟨c, hc⟩ := image_stateImage_single b d
    obtain ⟨e, he⟩ := ih c
    refine ⟨e, ?_⟩
    change machine.image (stateImage b) ([d] ++ w) = stateImage e
    rw [machine.image_append, hc, he]

/-- Paper: b:rudin-shapiro. Every actual full-set word image is
either the full four-state set or one of the two stated fibres. -/
theorem image_univ_word (w : List (Fin 2)) :
    machine.image Finset.univ w = Finset.univ ∨
      ∃ b : Bool, machine.image Finset.univ w = stateImage b := by
  cases w with
  | nil => exact Or.inl (machine.image_nil _)
  | cons d w =>
    obtain ⟨b, hb⟩ := image_univ_single d
    obtain ⟨c, hc⟩ := image_stateImage_word w b
    refine Or.inr ⟨c, ?_⟩
    change machine.image Finset.univ ([d] ++ w) = stateImage c
    rw [machine.image_append, hb, hc]

/-- Paper: b:rudin-shapiro. Both specified fibres are actual
minimum-rank images, with rank exactly two. -/
theorem minimal_stateImage (b : Bool) : machine.MinimalImage (stateImage b) := by
  refine ⟨⟨[digit b], image_univ_digit b⟩, ?_⟩
  intro w
  rcases image_univ_word w with h | ⟨c, h⟩
  · rw [h, stateImage_card]
    decide
  · rw [h, stateImage_card, stateImage_card]

/-- Paper: b:rudin-shapiro. There are exactly the two stated
minimal images; no unexamined word can produce a smaller third image. -/
theorem minimalImage_iff (U : Finset State) :
    machine.MinimalImage U ↔ ∃ b : Bool, U = stateImage b := by
  constructor
  · intro hU
    obtain ⟨w, hw⟩ := hU.1
    rcases image_univ_word w with h | ⟨b, h⟩
    · have hsmall := hU.2 [digit false]
      rw [← hw, h, image_univ_digit, stateImage_card] at hsmall
      have hbad : 4 ≤ 2 := hsmall
      omega
    · exact ⟨b, hw.symm.trans h⟩
  · rintro ⟨b, rfl⟩
    exact minimal_stateImage b

/-- Paper: b:rudin-shapiro. The advertised state set is fully
reachable; the four displayed witnesses are actual finite words. -/
theorem all_states_reachable : ∀ s : State, machine.Reachable s := by
  rintro ⟨p, c⟩
  cases p <;> cases c
  · exact ⟨[], rfl⟩
  · exact ⟨[1], rfl⟩
  · exact ⟨[1, 1, 0], rfl⟩
  · exact ⟨[1, 1], rfl⟩

/-- Paper: b:rudin-shapiro. High-zero padding preserves the
output at every state, including the initial one. -/
theorem output_zero_invariant (s : State) : output (machine.step 0 s) = output s := rfl

/-- Paper: b:rudin-shapiro. The explicit minimum-rank reset is
the one-letter word zero and its image is the zero fibre. -/
def resetFrame : ResetFrame machine where
  base := stateImage false
  minimal := minimal_stateImage false
  word := [0]
  word_nonempty := by decide
  image_eq := image_univ_digit false
  fixes := by decide

end GelfondSarnak.Automata.RudinShapiro
