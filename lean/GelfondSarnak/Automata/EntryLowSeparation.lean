import GelfondSarnak.Automata.EntryExceptionAverage

/-!
# Exact entry separation with the original low reset error

This finite averaging lemma separates the explicitly counted low
exception from any uniform estimate on actual minimum-rank upper
configurations. The contraction theorem supplies that upper estimate.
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

/-- Paper: b:finite-window. The complete
original window average loses only the counted low-reset error before
the actual minimum-rank upper estimate applies. -/
theorem norm_entryAverage_join_le_reset {a : ℕ} (hq : 2 ≤ q)
    (centered : O → Bool) (l k : ℕ) (state : F.EntryConfiguration Ff a)
    (hreach : EntryConfiguration.Reachable F Ff state)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o))
    {B : ℝ} (hB : 0 ≤ B)
    (hupper : ∀ upper : F.EntryConfiguration Ff a,
      EntryConfiguration.Minimal F Ff upper →
        ‖F.entryAverage Ff hq centered k upper D outgoing outgoingf‖ ≤ B) :
    ‖F.entryAverage Ff hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) outgoing outgoingf‖ ≤
      F.entryResetError Ff a l + B := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  letI : Nonempty (Fin (q ^ l)) := ⟨⟨0, hR⟩⟩
  let bad : Finset (CarryInput a (q ^ l)) := Finset.univ.filter fun u =>
    u.1 ∈ F.entryLowResetBadSet Ff (by omega) l state d u.2
  have hbad : (bad.card : ℝ) / (Fintype.card (CarryInput a (q ^ l)) : ℝ) ≤
      F.entryResetError Ff a l := by
    have hp := product_exception_fraction_le
      (B := Fin (q ^ l)) (I := Fin a → Fin (q ^ l))
      (fun increments => F.entryLowResetBadSet Ff (by omega) l state d increments)
      (epsilon := F.entryResetError Ff a l) (by
        intro increments
        simpa only [Fintype.card_fin] using F.entryLowResetBadSet_fraction Ff
          (by omega) hR l (dvd_refl _) state d increments)
    simp only [CarryInput, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hp ⊢
    convert hp using 1
    congr 2
    apply congrArg Finset.card
    ext u
    simp [bad]
  rw [F.entryAverage_join Ff hq centered l k]
  have hnorm := norm_finiteMean_le_exception
    (fun u : CarryInput a (q ^ l) => F.entryAverage Ff hq centered k
      (F.entryConfigurationStep Ff hq l hR state d u) D outgoing outgoingf)
    bad hB
    (fun u => F.norm_entryAverage_le_one Ff hq (pow_pos (by omega : 0 < q) k)
      centered k _ D outgoing outgoingf)
    (by
      intro u hu
      apply hupper
      apply F.entryLowReset_success_minimal Ff hq l state hreach d u.2 u.1
      intro hmem
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  exact hnorm.trans (add_le_add hbad le_rfl)

/-- Paper: b:finite-window. Taking the square
root preserves the source separation: square-root reset error plus
the actual square-root upper-window bound. -/
theorem sqrt_norm_entryAverage_join_le_reset {a : ℕ} (hq : 2 ≤ q)
    (centered : O → Bool) (l k : ℕ) (state : F.EntryConfiguration Ff a)
    (hreach : EntryConfiguration.Reachable F Ff state)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o))
    {B : ℝ} (hB : 0 ≤ B)
    (hupper : ∀ upper : F.EntryConfiguration Ff a,
      EntryConfiguration.Minimal F Ff upper →
        Real.sqrt ‖F.entryAverage Ff hq centered k upper D outgoing outgoingf‖ ≤ B) :
    Real.sqrt ‖F.entryAverage Ff hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) outgoing outgoingf‖ ≤
      Real.sqrt (F.entryResetError Ff a l) + B := by
  have hn := F.norm_entryAverage_join_le_reset Ff hq centered l k state hreach
    d D outgoing outgoingf (sq_nonneg B) (by
      intro upper hmin
      have h := hupper upper hmin
      have hs := Real.sq_sqrt (norm_nonneg
        (F.entryAverage Ff hq centered k upper D outgoing outgoingf))
      have hs0 := Real.sqrt_nonneg
        ‖F.entryAverage Ff hq centered k upper D outgoing outgoingf‖
      nlinarith)
  have he : 0 ≤ F.entryResetError Ff a l := by
    unfold entryResetError
    apply mul_nonneg (by positivity)
    exact add_nonneg (resetProbability_nonneg (by omega) _ _)
      (Finset.sum_nonneg fun o _ => resetProbability_nonneg (by omega) _ _)
  apply (Real.sqrt_le_sqrt hn).trans
  have hs := Real.sq_sqrt (add_nonneg he (sq_nonneg B))
  have hs0 := Real.sqrt_nonneg (F.entryResetError Ff a l + B ^ 2)
  have heq := Real.sq_sqrt he
  have he0 := Real.sqrt_nonneg (F.entryResetError Ff a l)
  nlinarith

end
end GelfondSarnak.Automata.ResetFrame
