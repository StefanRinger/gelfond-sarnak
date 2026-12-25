import GelfondSarnak.Automata.WindowFramedPowerDecay
import GelfondSarnak.Automata.EntryLowSeparation
import GelfondSarnak.Automata.OriginalEntryReset

/-!
# The actual raw window obeys the original offset moment majorant

The counted low reset, exact unconditioned low/high identity and actual
upper framed contraction are composed here. All constants precede the
window length, incoming image histories, carries, offsets and entries.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.FiniteWindowScales

noncomputable section
open Classical

variable {q s a : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} {frames : ∀ j, ResetFrame (M j)}
  {hq : 2 ≤ q} {j₀ : Fin s}
  (scales : FiniteWindowScales frames hq j₀ a)

/-- Paper: b:finite-window. The complete raw tracked-entry
window satisfies the actual original single-offset majorant. Its low
reset and upper contraction constants are positive and uniform before
all lengths, reachable incoming images, carries and terminal entries. -/
theorem exists_uniform_rawEntry_moment_bound (ha : 1 ≤ a) :
    ∃ g kappa K : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      0 < kappa ∧ 0 < K ∧ ∀ (ell : ℕ)
        (D : Fin s → Fin (q ^ (ell / 2) * q ^ (ell - ell / 2)))
        (centered : {j : Fin s // j ≠ j₀} → Bool)
        (state : (frames j₀).EntryConfiguration
          (fun j : {j : Fin s // j ≠ j₀} => frames j.val) a),
        ResetFrame.EntryConfiguration.Reachable (frames j₀)
          (fun j : {j : Fin s // j ≠ j₀} => frames j.val) state →
        ∀ (outgoing : Automaton.ImageState (S := S j₀))
          (outgoingf : (j : {j : Fin s // j ≠ j₀}) → Automaton.ImageState (S := S j.val)),
        Real.sqrt ‖(frames j₀).entryAverage
          (fun j : {j : Fin s // j ≠ j₀} => frames j.val) hq centered ell state
          (fun o => D o.val) outgoing outgoingf‖ ≤
          K * ((q : ℝ) ^ ell) ^ (-kappa) +
            automataOffsetMomentMajorant (m := halfWindowBlockCount ell scales.blockLength)
              (pow_pos (by omega : 0 < q) scales.blockLength) j₀ (badSet scales)
              (fun j => (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2))
                (pow_pos (by omega : 0 < q) (ell / 2)) (D j)).2) g := by
  obtain ⟨g, hg, hsg, hg1, hframed⟩ :=
    scales.exists_uniform_framedEntry_power_moment_bound ha
  obtain ⟨kappa, K, hkappa, hK, hreset⟩ :=
    exists_windowEntryReset_sqrt_power_bound frames hq j₀ a
  refine ⟨g, kappa, K, hg, hsg, hg1, hkappa, hK, ?_⟩
  intro ell D centered state hreach outgoing outgoingf
  let Ff := fun j : {j : Fin s // j ≠ j₀} => frames j.val
  let hlo : 0 < q ^ (ell / 2) := pow_pos (by omega) _
  let low (j : Fin s) : Fin (q ^ (ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D j)).1
  let high (j : Fin s) : Fin (q ^ (ell - ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D j)).2
  let B := automataOffsetMomentMajorant (m := halfWindowBlockCount ell scales.blockLength)
    (pow_pos (by omega : 0 < q) scales.blockLength) j₀ (badSet scales) high g
  have hB : 0 ≤ B := automataOffsetMomentMajorant_nonneg _ _ _ _ _
  have hupper (upper : (frames j₀).EntryConfiguration Ff a)
      (hmin : ResetFrame.EntryConfiguration.Minimal (frames j₀) Ff upper) :
      Real.sqrt ‖(frames j₀).entryAverage Ff hq centered (ell - ell / 2) upper
        (fun o => high o.val) outgoing outgoingf‖ ≤ B := by
    rw [(frames j₀).entryAverage_eq_framed Ff hq centered (ell - ell / 2) upper hmin]
    exact hframed (ell - ell / 2) high centered
      ((frames j₀).entryFrameConfiguration Ff upper hmin)
      ((frames j₀).entryFrameCoordinates Ff upper hmin) outgoing outgoingf
  have hlow := (frames j₀).sqrt_norm_entryAverage_join_le_reset Ff hq centered
    (ell / 2) (ell - ell / 2) state hreach (fun o => low o.val) (fun o => high o.val)
    outgoing outgoingf hB hupper
  have hlength : ell / 2 + (ell - ell / 2) = ell :=
    Nat.add_sub_of_le (Nat.div_le_self ell 2)
  have hjoin : joinFramedOffsets hlo (fun o : {j : Fin s // j ≠ j₀} => low o.val)
      (fun o => high o.val) = (fun o => D o.val) := by
    funext o
    exact (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo).symm_apply_apply (D o.val)
  rw [hlength, hjoin] at hlow
  exact hlow.trans (add_le_add (hreset ell) le_rfl)

end
end GelfondSarnak.Automata.FiniteWindowScales
