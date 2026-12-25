import GelfondSarnak.Automata.FramedEntryRows

/-!
# Exact centered insertion at an actual window boundary

The tracked image and state form one boundary index. At a minimal exit
the selected transition is centered against the actual carry-kernel law;
at a nonminimal exit its ordinary entry keeps the original balanced
terminal output. Higher transitions remain ordinary throughout.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- The original image and state indicators are exactly one tracked-pair index. -/
theorem imageState_eq_iff (x y : ImageState (S := S)) :
    x = y ↔ x.val.1 = y.val.1 ∧ x.val.2 = y.val.2 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨hi, hs⟩; exact Subtype.ext (Prod.ext hi hs)

/-- Paper: b:aut-comparison. Expanding a terminal row through
all actual tracked boundary indices is an exact finite identity. -/
theorem sum_ordinaryWindowEntry_mul (incoming : ImageState (S := S))
    (word : List (Fin q)) (row : ImageState (S := S) → ℂ) :
    (∑ outgoing, M.ordinaryWindowEntry incoming outgoing word * row outgoing) =
      row (M.tracked.run word incoming) := by
  simp [M.ordinaryWindowEntry_eq_indicator]

end Automaton

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- The actual carry-kernel law on the full tracked pair, preserving its image. -/
def trackedKernelLaw (hq : 2 ≤ q) (x : Automaton.ImageState (S := S)) :
    OutputLaw (Automaton.ImageState (S := S)) :=
  if hx : M.MinimalImage x.val.1 then
    OutputLaw.uniformImage (fun k : F.carryKernel hq =>
      F.framedImageState ⟨x.val.1, hx⟩
        ((k : F.transitionGroup) • ((F.frame ⟨x.val.1, hx⟩).symm ⟨x.val.2, x.property⟩)))
  else OutputLaw.pointMass x

/-- The original scalar expectation of the actual finite state law. -/
def stateOutputMean (hq : 2 ≤ q) (output : S → ℂ)
    (x : Automaton.ImageState (S := S)) : ℂ :=
  (F.stateLaw hq (fun s : S => s) x).expectation output

/-- Paper: b:aut-centred-insertion. Lifting the state law to
the full tracked pair adds only its exact image guard. -/
theorem trackedKernelLaw_mass (hq : 2 ≤ q)
    (x y : Automaton.ImageState (S := S)) :
    (F.trackedKernelLaw hq x).mass y =
      if x.val.1 = y.val.1 then (F.stateLaw hq (fun s : S => s) x).mass y.val.2 else 0 := by
  unfold trackedKernelLaw stateLaw
  by_cases hx : M.MinimalImage x.val.1
  · simp only [dif_pos hx, framedLaw, OutputLaw.uniformImage]
    by_cases hi : x.val.1 = y.val.1
    · simp only [if_pos hi, Automaton.imageState_eq_iff, framedImageState, hi,
        true_and, ↓reduceIte]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> rfl
    · simp only [if_neg hi, Automaton.imageState_eq_iff, framedImageState, hi,
        false_and, ↓reduceIte, Finset.sum_const_zero, zero_div]
  · simp only [dif_neg hx, OutputLaw.pointMass, Automaton.imageState_eq_iff]
    by_cases hi : x.val.1 = y.val.1 <;> simp [hi]

/-- Paper: b:aut-centred-insertion. The lifted tracked law
has exactly the original state-output expectation. -/
theorem trackedKernelLaw_state_expectation (hq : 2 ≤ q) (output : S → ℂ)
    (x : Automaton.ImageState (S := S)) :
    (F.trackedKernelLaw hq x).expectation (fun y => output y.val.2) =
      F.stateOutputMean hq output x := by
  unfold trackedKernelLaw stateOutputMean stateLaw
  split_ifs <;> simp only [framedLaw, OutputLaw.uniformImage_expectation,
    OutputLaw.pointMass_expectation, framedImageState]

/-- Paper: b:aut-centred-insertion. The selected entry is
the ordinary tracked transition minus its actual minimal-exit law. -/
theorem centeredWindowEntry_eq_trackedLaw_sub (hq : 2 ≤ q)
    (incoming outgoing : Automaton.ImageState (S := S)) (word : List (Fin q)) :
    F.centeredWindowEntry hq incoming outgoing word =
      M.ordinaryWindowEntry incoming outgoing word -
        if M.MinimalImage (M.tracked.run word incoming).val.1 then
          ((F.trackedKernelLaw hq (M.tracked.run word incoming)).mass outgoing : ℂ)
        else 0 := by
  rw [F.trackedKernelLaw_mass]
  unfold centeredWindowEntry Automaton.ordinaryWindowEntry
  split_ifs <;> simp_all

/-- Paper: b:aut-centred-insertion. Summing the selected
centered entry against an arbitrary actual boundary row gives precisely
that row minus its true orbit mean at a minimal exit. -/
theorem sum_centeredWindowEntry_mul (hq : 2 ≤ q)
    (incoming : Automaton.ImageState (S := S)) (word : List (Fin q))
    (row : Automaton.ImageState (S := S) → ℂ) :
    (∑ outgoing, F.centeredWindowEntry hq incoming outgoing word * row outgoing) =
      if M.MinimalImage (M.tracked.run word incoming).val.1 then
        row (M.tracked.run word incoming) -
          (F.trackedKernelLaw hq (M.tracked.run word incoming)).expectation row
      else row (M.tracked.run word incoming) := by
  by_cases hmin : M.MinimalImage (M.tracked.run word incoming).val.1
  · simp only [F.centeredWindowEntry_eq_trackedLaw_sub, hmin, ↓reduceIte,
      sub_mul, Finset.sum_sub_distrib, M.sum_ordinaryWindowEntry_mul, OutputLaw.expectation]
  · simp only [F.centeredWindowEntry_eq_trackedLaw_sub, hmin, ↓reduceIte,
      sub_zero, M.sum_ordinaryWindowEntry_mul]

/-- Paper: b:aut-law. The actual scalar state expectation
is the original orbit average on every actual minimal entering image. -/
theorem stateOutputMean_of_minimal (hq : 2 ≤ q) (output : S → ℂ)
    (x : Automaton.ImageState (S := S)) (hx : M.MinimalImage x.val.1) :
    F.stateOutputMean hq output x =
      F.framedAverage hq ⟨x.val.1, hx⟩ output ⟨x.val.2, x.property⟩ := by
  simp only [stateOutputMean, stateLaw, dif_pos hx, F.framedLaw_expectation]
  rfl

/-- Paper: b:aut-centred-insertion. The actual structured
state mean transports through every higher word once minimum rank has
been reached, with the literal higher output row. -/
theorem stateOutputMean_tracked_run_of_minimal (hq : 2 ≤ q)
    (output : S → ℂ) (x : Automaton.ImageState (S := S))
    (hx : M.MinimalImage x.val.1) (higher : List (Fin q)) :
    F.stateOutputMean hq output (M.tracked.run higher x) =
      F.stateOutputMean hq (fun s => output (M.run higher s)) x := by
  have hpair : M.tracked.run higher x =
      (⟨(M.image x.val.1 higher, M.run higher x.val.2),
        M.run_mem_image higher x.property⟩ : Automaton.ImageState (S := S)) :=
    Subtype.ext (M.tracked_run higher x)
  rw [hpair, F.stateOutputMean_of_minimal hq output _ (hx.image M higher),
    F.stateOutputMean_of_minimal hq _ x hx]
  exact F.framedAverage_transport hq ⟨x.val.1, hx⟩ higher output ⟨x.val.2, x.property⟩

/-- The literal boundary output: original higher row at a minimal exit,
and the original balanced higher row before minimum rank is reached. -/
def centeredBoundaryOutput (_F : ResetFrame M)
    (ordinary balanced : Automaton.ImageState (S := S) → ℂ)
    (x : Automaton.ImageState (S := S)) : ℂ :=
  if M.MinimalImage x.val.1 then ordinary x else balanced x

/-- Paper: b:aut-centred-insertion. The actual orbit law
at a minimal image sees exactly the ordinary higher terminal row. -/
theorem trackedKernelLaw_boundary_expectation (hq : 2 ≤ q)
    (x : Automaton.ImageState (S := S)) (hx : M.MinimalImage x.val.1)
    (ordinary balanced : Automaton.ImageState (S := S) → ℂ) :
    (F.trackedKernelLaw hq x).expectation
      (F.centeredBoundaryOutput ordinary balanced) =
        (F.trackedKernelLaw hq x).expectation ordinary := by
  simp only [trackedKernelLaw, dif_pos hx, OutputLaw.uniformImage_expectation,
    centeredBoundaryOutput, framedImageState, hx, ↓reduceIte]

/-- Paper: b:aut-centred-insertion. One actual selected
centered transition expands into the exact minimal and nonminimal
boundary branches prescribed by the comparison proof. -/
theorem sum_centeredWindowEntry_boundary (hq : 2 ≤ q)
    (incoming : Automaton.ImageState (S := S)) (word : List (Fin q))
    (ordinary balanced : Automaton.ImageState (S := S) → ℂ) :
    (∑ outgoing, F.centeredWindowEntry hq incoming outgoing word *
      F.centeredBoundaryOutput ordinary balanced outgoing) =
      if M.MinimalImage (M.tracked.run word incoming).val.1 then
        ordinary (M.tracked.run word incoming) -
          (F.trackedKernelLaw hq (M.tracked.run word incoming)).expectation ordinary
      else balanced (M.tracked.run word incoming) := by
  rw [F.sum_centeredWindowEntry_mul]
  by_cases hx : M.MinimalImage (M.tracked.run word incoming).val.1
  · rw [if_pos hx, if_pos hx, F.trackedKernelLaw_boundary_expectation hq _ hx]
    simp only [centeredBoundaryOutput, hx, ↓reduceIte]
  · simp only [hx, ↓reduceIte, centeredBoundaryOutput]

/-- The actual balanced scalar output after reading the remaining higher word. -/
def higherBalancedOutput (hq : 2 ≤ q) (output : S → ℂ) (higher : List (Fin q))
    (x : Automaton.ImageState (S := S)) : ℂ :=
  output (M.run higher x.val.2) - F.stateOutputMean hq output (M.tracked.run higher x)

/-- Paper: b:aut-centred-insertion. At a minimal boundary
the actual balanced higher output is precisely its ordinary higher row
minus the transported original carry-kernel expectation. -/
theorem higherBalancedOutput_of_minimal (hq : 2 ≤ q) (output : S → ℂ)
    (higher : List (Fin q)) (x : Automaton.ImageState (S := S))
    (hx : M.MinimalImage x.val.1) :
    F.higherBalancedOutput hq output higher x =
      output (M.run higher x.val.2) - (F.trackedKernelLaw hq x).expectation
        (fun y => output (M.run higher y.val.2)) := by
  rw [higherBalancedOutput, F.stateOutputMean_tracked_run_of_minimal hq output x hx,
    F.trackedKernelLaw_state_expectation hq (fun s => output (M.run higher s)) x]

/-- Paper: b:aut-centred-insertion. The actual balanced
higher output equals a single selected centered transition, expanded
over the full tracked boundary index. At a nonminimal selected exit the
ordinary entry retains the original balanced higher terminal output. -/
theorem centered_insertion (hq : 2 ≤ q) (output : S → ℂ)
    (incoming : Automaton.ImageState (S := S)) (selected higher : List (Fin q)) :
    F.higherBalancedOutput hq output higher (M.tracked.run selected incoming) =
      ∑ outgoing, F.centeredWindowEntry hq incoming outgoing selected *
        F.centeredBoundaryOutput (fun x => output (M.run higher x.val.2))
          (F.higherBalancedOutput hq output higher) outgoing := by
  symm
  rw [F.sum_centeredWindowEntry_boundary]
  split_ifs with hx
  · exact (F.higherBalancedOutput_of_minimal hq output higher _ hx).symm
  · rfl

/-- Paper: b:aut-comparison. The original scalar state-law
mean preserves every uniform terminal-output bound. -/
theorem norm_stateOutputMean_le (hq : 2 ≤ q) (output : S → ℂ)
    (B : ℝ) (hout : ∀ s, ‖output s‖ ≤ B) (x : Automaton.ImageState (S := S)) :
    ‖F.stateOutputMean hq output x‖ ≤ B := by
  by_cases hx : M.MinimalImage x.val.1
  · rw [F.stateOutputMean_of_minimal hq output x hx]
    exact F.norm_framedAverage_le hq _ output B hout _
  · simpa only [stateOutputMean, stateLaw, dif_neg hx,
      OutputLaw.pointMass_expectation] using hout x.val.2

/-- Paper: b:aut-comparison. The actual balanced higher
terminal output has the source factor-two bound. -/
theorem norm_higherBalancedOutput_le_two (hq : 2 ≤ q) (output : S → ℂ)
    (hout : ∀ s, ‖output s‖ ≤ 1) (higher : List (Fin q))
    (x : Automaton.ImageState (S := S)) :
    ‖F.higherBalancedOutput hq output higher x‖ ≤ 2 := by
  unfold higherBalancedOutput
  exact (norm_sub_le _ _).trans (by
    have h := add_le_add (hout (M.run higher x.val.2))
      (F.norm_stateOutputMean_le hq output 1 hout (M.tracked.run higher x))
    norm_num at h ⊢
    exact h)

end ResetFrame
end
end GelfondSarnak.Automata
