import GelfondSarnak.Automata.WindowFramedDecay

/-!
# The framed window moment bound at every original base-power length

The actual upper window is split into its Euclidean quotient of complete
blocks and its literal remainder digits. Equality casts preserve both the
original finite entry average and every original radix-prefix moment.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- Paper: b:finite-window. An equality cast of the finite input
modulus leaves the literal framed entry average unchanged. -/
theorem framedEntryAverage_cast_modulus {a R T : ℕ} (hq : 2 ≤ q)
    (centered : O → Bool) (length : ℕ) (hRT : R = T)
    (state : F.FramedControlConfiguration Ff a) (D : O → Fin R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.framedEntryAverage Ff hq centered length state
      (fun o => Fin.cast hRT (D o)) x outgoing outgoingf =
      F.framedEntryAverage Ff hq centered length state D x outgoing outgoingf := by
  subst T
  rfl

end ResetFrame

/-- Paper: b:finite-window. An equality cast of the observation
modulus preserves every original quotient-and-remainder moment. -/
theorem automataOffsetMomentMajorant_cast_modulus {s R Q T m : ℕ}
    (hR : 0 < R) (j₀ : Fin s) (bad : Fin s → Finset (Fin R))
    (hQT : Q = T) (D : Fin s → Fin Q) (g : ℝ) :
    automataOffsetMomentMajorant (m := m) hR j₀ bad (fun j => Fin.cast hQT (D j)) g =
      automataOffsetMomentMajorant (m := m) hR j₀ bad D g := by
  subst T
  rfl

namespace FiniteWindowScales

variable {q s a : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} {frames : ∀ j, ResetFrame (M j)}
  {hq : 2 ≤ q} {j₀ : Fin s} [Fintype {j : Fin s // j ≠ j₀}]
  (scales : FiniteWindowScales frames hq j₀ a)

/-- Paper: b:finite-window. At every original base-power window
length the actual framed finite entry cube is bounded by the original
offset moment majorant, with exactly `length / blockLength` complete
blocks. The positive capped gap is uniform in the length, all offsets,
all incoming configurations, every terminal pair and all foreign
ordinary or centered choices. -/
theorem exists_uniform_framedEntry_power_moment_bound (ha : 1 ≤ a) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      ∀ (length : ℕ) (D : Fin s → Fin (q ^ length))
        (centered : {j : Fin s // j ≠ j₀} → Bool)
        (state : (frames j₀).FramedControlConfiguration
          (fun j : {j : Fin s // j ≠ j₀} => frames j.val) a)
        (x : (frames j₀).FramedControlStates
          (fun j : {j : Fin s // j ≠ j₀} => frames j.val) a)
        (outgoing : Automaton.ImageState (S := S j₀))
        (outgoingf : (j : {j : Fin s // j ≠ j₀}) → Automaton.ImageState (S := S j.val)),
        Real.sqrt ‖(frames j₀).framedEntryAverage
          (fun j : {j : Fin s // j ≠ j₀} => frames j.val) hq centered
          length state (fun o => D o.val) x outgoing outgoingf‖ ≤
          automataOffsetMomentMajorant (m := length / scales.blockLength)
            (pow_pos (by omega : 0 < q) scales.blockLength) j₀ (badSet scales) D g := by
  obtain ⟨g, hg, hsg, hg1, hentry⟩ := scales.exists_uniform_framedEntry_moment_bound ha
  refine ⟨g, hg, hsg, hg1, ?_⟩
  intro length D centered state x outgoing outgoingf
  let k := length % scales.blockLength
  let m := length / scales.blockLength
  have hlength : scales.blockLength * m + k = length := by
    simpa only [m, k, Nat.add_comm] using Nat.mod_add_div length scales.blockLength
  have hmodulus : carryTreeModulus (q ^ scales.blockLength) (q ^ k) m = q ^ length := by
    rw [carryTreeModulus_base_power, hlength]
  let D' (j : Fin s) : Fin (carryTreeModulus (q ^ scales.blockLength) (q ^ k) m) :=
    Fin.cast hmodulus.symm (D j)
  have hbound := hentry k m D' centered state x outgoing outgoingf
  have haverage : (frames j₀).framedEntryAverage
      (fun j : {j : Fin s // j ≠ j₀} => frames j.val) hq centered
      (scales.blockLength * m + k) state (fun o => D' o.val) x outgoing outgoingf =
      (frames j₀).framedEntryAverage
        (fun j : {j : Fin s // j ≠ j₀} => frames j.val) hq centered
        length state (fun o => D o.val) x outgoing outgoingf := by
    rw [hlength]
    exact (frames j₀).framedEntryAverage_cast_modulus
      (fun j : {j : Fin s // j ≠ j₀} => frames j.val) hq centered length
      hmodulus.symm state (fun o => D o.val) x outgoing outgoingf
  rw [haverage, automataOffsetMomentMajorant_cast_modulus
    (pow_pos (by omega : 0 < q) scales.blockLength) j₀ (badSet scales)
      hmodulus.symm D g] at hbound
  exact hbound

end FiniteWindowScales
end
end GelfondSarnak.Automata
