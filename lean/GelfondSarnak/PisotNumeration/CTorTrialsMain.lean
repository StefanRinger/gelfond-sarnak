import GelfondSarnak.PisotNumeration.CTorCount

/-!
# Separated trials on `V^m` (Paper, Lemma `c:separated-trials`)

The generic statements of `CTorTrials.lean` and `CTorCount.lean` for the joint torus `V^m`
with the diagonal action of `A` (and for `V` itself), using the domination and growth of
combined rows from `CTorDom.lean`:

* `ctor_trials_exact`: `CTorTrialsExact β`;
* `ctor_trials_approx`: `CTorTrialsApprox β`;
* `ctor_trials_positive`: `CTorTrialsPositive β`;
* `ctor_trials_bad`: `CTorTrialsBad β`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ctorTor_domHyp_V (hP : IsPisot β) : CTorDomHyp (calgA β) := fun B => by
  obtain ⟨G₀, h⟩ := ctorTor_dom_V hP B
  exact ⟨G₀, fun G hG L κ e hκ hgap hsum => h G hG L κ e hκ hgap hsum⟩

theorem ctorTor_growthHyp_V (hP : IsPisot β) : CTorGrowthHyp β (calgA β) := by
  obtain ⟨C, hC, h⟩ := ctorTor_growth_V hP
  exact ⟨C, hC, fun e k B hk p => h e k B hk p⟩

theorem ctorTor_domHyp_Vm (hP : IsPisot β) (m : ℕ) : CTorDomHyp (ctorAm β m) := fun B => by
  obtain ⟨G₀, h⟩ := ctorTor_dom_Vm hP m B
  exact ⟨G₀, fun G hG L κ e hκ hgap hsum => h G hG L κ e hκ hgap hsum⟩

theorem ctorTor_growthHyp_Vm (hP : IsPisot β) (m : ℕ) : CTorGrowthHyp β (ctorAm β m) := by
  obtain ⟨C, hC, h⟩ := ctorTor_growth_Vm hP m
  exact ⟨C, hC, fun e k B hk p => h e k B hk p⟩

/-- Paper: c:separated-trials, exact Haar factorization on `V^m`. -/
theorem ctor_trials_exact (hP : IsPisot β) : CTorTrialsExact β :=
  fun m _ P hP' => ctorTor_trials_exact_gen _ (ctorTor_domHyp_Vm hP m) P hP'

/-- Paper: c:separated-trials, approximate laws on `V^m`. -/
theorem ctor_trials_approx (hP : IsPisot β) : CTorTrialsApprox β :=
  fun m _ P hP' _ _ hκ hκη => ctorTor_trials_approx_gen hP.2.1 _ (ctorTor_domHyp_Vm hP m)
    (ctorTor_growthHyp_Vm hP m) P hP' hκ hκη

/-- Paper: c:separated-trials, positive open events on `V^m`. -/
theorem ctor_trials_positive (hP : IsPisot β) : CTorTrialsPositive β :=
  fun m U hU hpos _ _ hκ hκη => ctorTor_trials_positive_gen hP.2.1 _ (ctorTor_domHyp_Vm hP m)
    (ctorTor_growthHyp_Vm hP m) U hU hpos hκ hκη

/-- Paper: c:separated-trials, small closed bad events on `V^m`. -/
theorem ctor_trials_bad (hP : IsPisot β) : CTorTrialsBad β :=
  fun m _ _ hκ hκη _ hδ => ctorTor_trials_bad_gen hP.2.1 _ (ctorTor_domHyp_Vm hP m)
    (ctorTor_growthHyp_Vm hP m) hκ hκη hδ

end GelfondSarnak.PisotNumeration
