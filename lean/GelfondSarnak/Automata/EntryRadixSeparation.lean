import GelfondSarnak.Automata.EntryConfiguration

/-!
# Exact low-entry separation for the original tracked-pair cube

The complete finite average is split into low and upper inputs without
conditioning the offset law. The low word updates the actual tracked
image/state pairs and carries before the upper average is evaluated.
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

/-- Paper: b:finite-window. Every full entry-cube summand is
its upper cube evaluated from the actual tracked low-word configuration,
including arbitrary nonminimal entering images. -/
theorem entryCube_join {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (l k : ℕ)
    (state : F.EntryConfiguration Ff a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.entryCube Ff hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) outgoing outgoingf =
      F.entryCube Ff hq centered k
        (F.entryConfigurationStep Ff hq l (pow_pos (by omega : 0 < q) l) state d u)
        D v outgoing outgoingf := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let hT : 0 < q ^ k := pow_pos (by omega) k
  have hword (d : Fin (q ^ l)) (D : Fin (q ^ k)) (r : ℕ) (vertex : CubeVertex a) :=
    fixedLSDWord_join hq l k u v d D r vertex
  have hmain (r : ℕ) (vertex : CubeVertex a) := hword ⟨0, hR⟩ ⟨0, hT⟩ r vertex
  have hz : ((finLowHighEquiv (q ^ l) (q ^ k) hR).symm
      (⟨0, hR⟩, ⟨0, hT⟩)).val = 0 := by
    change 0 + q ^ l * 0 = 0
    omega
  simp only [hz] at hmain
  unfold entryCube
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro vertex _
    rw [hmain, F.wordEntry_append]
    rfl
  · apply Finset.prod_congr rfl
    intro o _
    apply Finset.prod_congr rfl
    intro vertex _
    simp only [joinFramedOffsets]
    rw [hword, (Ff o).wordEntry_append]
    rfl

/-- Paper: b:finite-window. The full original
average is the complete average of actual upper entry averages over
all low inputs. Neither side conditions on reset success. -/
theorem entryAverage_join {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (l k : ℕ)
    (state : F.EntryConfiguration Ff a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    F.entryAverage Ff hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) outgoing outgoingf =
      (Fintype.card (CarryInput a (q ^ l)) : ℂ)⁻¹ *
        ∑ u : CarryInput a (q ^ l), F.entryAverage Ff hq centered k
          (F.entryConfigurationStep Ff hq l (pow_pos (by omega : 0 < q) l) state d u)
          D outgoing outgoingf := by
  unfold entryAverage
  rw [← (carryInputLowHighEquiv a (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm.sum_comp
    (fun choice => F.entryCube Ff hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) choice outgoing outgoingf)]
  rw [Fintype.sum_prod_type]
  change _ * (∑ u : CarryInput a (q ^ l), ∑ v : CarryInput a (q ^ k),
    F.entryCube Ff hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) outgoing outgoingf) = _
  simp_rw [F.entryCube_join]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

end
end GelfondSarnak.Automata.ResetFrame
