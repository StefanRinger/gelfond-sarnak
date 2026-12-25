import GelfondSarnak.Automata.LSDOutput

/-!
# Actual ordinary and centered automaton entries

The entering pair is an arbitrary tracked finite image/state pair. At a
minimum-rank exit the actual carry-kernel law is subtracted; at a
nonminimal exit the ordinary entry is retained. Both entries have modulus
at most one, as required by the finite window statement.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

namespace OutputLaw

variable {A : Type*} [Fintype A]

/-- Paper: b:aut-centred-entry. Subtracting a probability coordinate
from an indicator has modulus at most one, without a factor-two loss. -/
theorem norm_centered_indicator_le_one (ν : OutputLaw A) (a b : A) :
    ‖(if a = b then (1 : ℂ) else 0) - (ν.mass b : ℂ)‖ ≤ 1 := by
  by_cases hab : a = b
  · rw [if_pos hab]
    calc
      ‖1 - (ν.mass b : ℂ)‖ = |1 - ν.mass b| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ = 1 - ν.mass b := abs_of_nonneg (sub_nonneg.mpr (ν.mass_le_one b))
      _ ≤ 1 := sub_le_self _ (ν.nonnegative b)
  · simp only [if_neg hab, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ν.nonnegative b)]
    exact ν.mass_le_one b

end OutputLaw

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- The actual ordinary transition entry, recording both image and state. -/
def ordinaryWindowEntry (incoming outgoing : ImageState (S := S)) (w : List (Fin q)) : ℂ :=
  if (M.tracked.run w incoming).val.1 = outgoing.val.1 then
    if (M.tracked.run w incoming).val.2 = outgoing.val.2 then 1 else 0
  else 0

/-- Paper: b:aut-centred-entry. The ordinary entry is exactly the
indicator of the actual tracked transition, not an arbitrary bounded test. -/
theorem ordinaryWindowEntry_eq_indicator (incoming outgoing : ImageState (S := S))
    (w : List (Fin q)) :
    M.ordinaryWindowEntry incoming outgoing w =
      if M.tracked.run w incoming = outgoing then 1 else 0 := by
  have heq : M.tracked.run w incoming = outgoing ↔
      (M.tracked.run w incoming).val.1 = outgoing.val.1 ∧
        (M.tracked.run w incoming).val.2 = outgoing.val.2 := by
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨himage, hstate⟩
      exact Subtype.ext (Prod.ext himage hstate)
  by_cases hi : (M.tracked.run w incoming).val.1 = outgoing.val.1 <;>
    by_cases hs : (M.tracked.run w incoming).val.2 = outgoing.val.2 <;>
      simp [ordinaryWindowEntry, heq, hi, hs]

/-- Paper: b:aut-centred-entry. Every actual ordinary entry has
modulus at most one. -/
theorem norm_ordinaryWindowEntry_le_one (incoming outgoing : ImageState (S := S))
    (w : List (Fin q)) : ‖M.ordinaryWindowEntry incoming outgoing w‖ ≤ 1 := by
  rw [M.ordinaryWindowEntry_eq_indicator]
  by_cases h : M.tracked.run w incoming = outgoing <;> simp [h]

end Automaton

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-centred-entry. The actual centered entry subtracts
the exact carry-kernel orbit probability at a minimal exit and retains
the ordinary entry at a nonminimal exit. -/
def centeredWindowEntry (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (w : List (Fin q)) : ℂ :=
  let reached := M.tracked.run w incoming
  if reached.val.1 = outgoing.val.1 then
    if M.MinimalImage reached.val.1 then
      (if reached.val.2 = outgoing.val.2 then 1 else 0) -
        ((F.stateLaw hq (fun s : S => s) reached).mass outgoing.val.2 : ℂ)
    else if reached.val.2 = outgoing.val.2 then 1 else 0
  else 0

theorem centeredWindowEntry_of_image_ne (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (w : List (Fin q))
    (himage : (M.tracked.run w incoming).val.1 ≠ outgoing.val.1) :
    F.centeredWindowEntry hq incoming outgoing w = 0 := by
  simp only [centeredWindowEntry, if_neg himage]

/-- Paper: b:aut-centred-entry. The nonminimal exit branch is exactly
the ordinary tracked transition entry. -/
theorem centeredWindowEntry_of_nonminimal (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (w : List (Fin q))
    (hout : ¬ M.MinimalImage outgoing.val.1) :
    F.centeredWindowEntry hq incoming outgoing w = M.ordinaryWindowEntry incoming outgoing w := by
  by_cases hi : (M.tracked.run w incoming).val.1 = outgoing.val.1
  · have hr : ¬ M.MinimalImage (M.tracked.run w incoming).val.1 := by simpa only [hi] using hout
    simp only [centeredWindowEntry, Automaton.ordinaryWindowEntry, if_pos hi, if_neg hr]
  · simp only [centeredWindowEntry, Automaton.ordinaryWindowEntry, if_neg hi]

/-- Paper: b:aut-centred-entry. At a minimal exit the exact orbit
law coordinate, guarded by image agreement, is subtracted. -/
theorem centeredWindowEntry_of_minimal (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (w : List (Fin q))
    (hout : M.MinimalImage outgoing.val.1) :
    F.centeredWindowEntry hq incoming outgoing w = M.ordinaryWindowEntry incoming outgoing w -
      (if (M.tracked.run w incoming).val.1 = outgoing.val.1 then
        ((F.stateLaw hq (fun s : S => s) (M.tracked.run w incoming)).mass outgoing.val.2 : ℂ)
       else 0) := by
  by_cases hi : (M.tracked.run w incoming).val.1 = outgoing.val.1
  · have hr : M.MinimalImage (M.tracked.run w incoming).val.1 := by simpa only [hi] using hout
    simp only [centeredWindowEntry, Automaton.ordinaryWindowEntry, if_pos hi, if_pos hr]
  · simp only [centeredWindowEntry, Automaton.ordinaryWindowEntry, if_neg hi, sub_zero]

/-- Paper: b:aut-centred-entry. Every actual centered entry has
modulus at most one, including arbitrary nonminimal entering images. -/
theorem norm_centeredWindowEntry_le_one (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (w : List (Fin q)) :
    ‖F.centeredWindowEntry hq incoming outgoing w‖ ≤ 1 := by
  by_cases hi : (M.tracked.run w incoming).val.1 = outgoing.val.1
  · by_cases hr : M.MinimalImage (M.tracked.run w incoming).val.1
    · simp only [centeredWindowEntry, if_pos hi, if_pos hr]
      have h := (F.stateLaw hq (fun s : S => s) (M.tracked.run w incoming)).norm_centered_indicator_le_one
        (M.tracked.run w incoming).val.2 outgoing.val.2
      by_cases hs : (M.tracked.run w incoming).val.2 = outgoing.val.2
      · simpa only [if_pos hs] using h
      · simpa only [if_neg hs] using h
    · simp only [centeredWindowEntry, if_pos hi, if_neg hr]
      by_cases hs : (M.tracked.run w incoming).val.2 = outgoing.val.2 <;> simp [hs]
  · simp only [centeredWindowEntry, if_neg hi, norm_zero, zero_le_one]

/-- Paper: b:finite-window. After a minimal image is reached, an
entry prescribing a nonminimal exit vanishes pointwise. -/
theorem centeredWindowEntry_zero_of_minimal_incoming (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (w : List (Fin q))
    (hin : M.MinimalImage incoming.val.1) (hout : ¬ M.MinimalImage outgoing.val.1) :
    F.centeredWindowEntry hq incoming outgoing w = 0 := by
  apply F.centeredWindowEntry_of_image_ne hq incoming outgoing w
  intro heq
  have hr := congrArg Prod.fst (M.tracked_run w incoming)
  change (M.tracked.run w incoming).val.1 = M.image incoming.val.1 w at hr
  have hmin := hin.image M w
  rw [← hr, heq] at hmin
  exact hout hmin

end ResetFrame
end
end GelfondSarnak.Automata
