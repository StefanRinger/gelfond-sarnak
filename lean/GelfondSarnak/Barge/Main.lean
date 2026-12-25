import GelfondSarnak.Barge.Quotient
import GelfondSarnak.Barge.BargeLP

/-!
# Weak finiteness of all Pisot numbers (Barge, ETDS 2018, Corollary 17)

Integer `β`: direct. Otherwise, if `(W)` failed for `β`, rank one and the hypothesis `Star` would
fail for the `β`-substitution (`weakAt_of_rank1`, `weakAt_of_star`). In the simple Parry case the
initial letter map is eventually constant and the terminal one injective; in the non-simple case
Barge's §4 gives initial stability and the criteria `FP`, `LP`. Either way the quotient
substitution contradicts Lemma `dec prototiles` of arXiv:1403.7826 (`false_of_quotient`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Barge

open GelfondSarnak.Pisot TSubst

/-- An injective self-map of a finite type has a power equal to the identity. -/
theorem exists_iterate_eq_id_of_injective {α : Type} [Finite α] {f : α → α}
    (hf : Function.Injective f) : ∃ n : ℕ, 0 < n ∧ ∀ a, f^[n] a = a := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  let σ : Equiv.Perm α := Equiv.ofBijective f hb
  refine ⟨orderOf σ, orderOf_pos σ, fun a => ?_⟩
  have h : (⇑(σ ^ orderOf σ)) a = a := by rw [pow_orderOf_eq_one σ]; rfl
  rwa [Equiv.Perm.coe_pow] at h

theorem weakAt_of_pisot {β : ℝ} (hP : IsPisot β) : WeakAt β := by
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  by_cases hint : ∃ n : ℤ, β = n
  · obtain ⟨n, hn⟩ := hint
    exact weakAt_of_int hP n hn
  push Not at hint
  by_contra hW
  have hr : ¬ (bargeSubst hP).Rank1 β := fun h => hW (weakAt_of_rank1 hP hint h)
  have hst : ¬ (bargeSubst hP).Star := fun h => hW (weakAt_of_star hP hint h)
  have hS := isPisotOver_barge hP hint
  by_cases hns : NonSimple β
  · exact (bargeSubst hP).false_of_quotient hS (dis_barge hns hr) hst hr (fp_barge hns hr)
      (lp_eventually hns hr)
  · obtain ⟨n, c, hc⟩ := iec_barge hP hns
    obtain ⟨p, hp, hpid⟩ := exists_iterate_eq_id_of_injective (tinj_barge hP hns)
    refine (bargeSubst hP).false_of_quotient hS (dis_of_iec ⟨n, c, hc⟩) hst hr
      ⟨n, fun a b => ?_⟩ ⟨p, hp, fun a => ?_⟩
    · rw [hc a, hc b]
      exact fp_refl c
    · rw [hpid a]
      exact lp_refl a

/-- Barge, ETDS 2018, Corollary 17: all Pisot numbers are weakly finitary. -/
theorem weakFiniteness_holds : GelfondSarnak.Pisot.WeakFiniteness :=
  weakFiniteness_of_weakAt fun _ hP => weakAt_of_pisot hP

end GelfondSarnak.Barge
