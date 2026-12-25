import GelfondSarnak.PisotResidues.ResUniform
import GelfondSarnak.PisotResidues.ResPisotLaw
import GelfondSarnak.PisotResidues.PreperiodResidue
import GelfondSarnak.PisotResidues.ResWord
import GelfondSarnak.PisotResidues.RankCriterion
import GelfondSarnak.PisotResidues.RankCongruence

/-!
# Propositions `c:pisot-resonance` and `c:rank-resonance`

* `cpisotResonance_holds : CPisotResonanceStatement`: the resonance law (1)–(6) of the reading
  of `z_+(v) (mod D)` and the uniformity of the linear integer law modulo every fixed modulus;
* `crankResonance_holds : CRankResonanceStatement`: the same for the rank score `z_G`, together
  with the arithmetic criterion (`crankCriterion_holds`) and the rank congruence
  (`rankCongruenceInput_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

local notation "𝐗" => (Polynomial.X : Polynomial ℚ)

/-- Paper: Proposition c:pisot-resonance. -/
theorem cpisotResonance_holds : CPisotResonanceStatement := by
  intro β _ hP hβZ
  have hβZ' : ∀ m : ℤ, β ≠ m := fun m h => hβZ m h.symm
  have hβ0 : β ≠ 0 := by have := hP.2.1; positivity
  have hD := calg_resonanceD_pos hP
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, -, -, hterm⟩ :=
    cTermTerminal_holds Barge.weakFiniteness_holds β hP 1 one_pos
  refine ⟨B, t₀, hε, ht₀, ?_⟩
  have hc1 : ∃ x : Fld β, (x : ℝ) = (pisotReading β B t₀).c := ⟨1, by simp [pisotReading]⟩
  obtain ⟨Cβc, Csize, hC, hrep, hsize, hpt⟩ :=
    rs_rayTori hP hβZ' (pisotReading β B t₀) hc1 one_pos hD
  have htor := rpis_torus hP B ht₀
  have hag := rpis_agrees hP B t₀ (by
    obtain ⟨w₀, h⟩ := hterm 1
    exact ⟨w₀, fun s w hw D hD v l hl hm =>
      ⟨((h s w hw D hD v).1 l hl hm).1, ((h s w hw D hD v).1 l hl hm).2.1⟩⟩)
  have hpw := rpis_piecewise hP B t₀ Cβc Csize hsize
  have hfail := rs_failure Barge.weakFiniteness_holds hP hβZ' (pisotReading β B t₀) hc1 one_pos
    hD B hε (fun s w x => Iff.rfl)
  have hform := res_formula_gen _ _ Cβc hP hβZ' hD hD hC hpt htor hag hpw hfail
  have hlim := res_limits_gen _ _ Cβc hP hβZ' hD hD hC hrep hpt htor hag hpw hfail hform
  refine ⟨⟨Cβc, hC, hrep, htor, hag, hpw, hfail, hform, hlim⟩, ?_⟩
  have hword : ResidueWordLaw (fun v => (pisotScore β 1 v : ℤ)) (pisotReading β B t₀).Dz 𝐗 {0} :=
    cpreperiodResidue_holds.1
      { β := β, pisot := hP, nonintegral := hβZ', c := 1, c_mem := ⟨1, by simp⟩,
        c_pos := one_pos, P := 𝐗, P_int := ru_X_int, P_deg := by rw [ru_X_deg],
        P_lead := ru_X_lead, S := {0}, S_nonempty := Finset.singleton_nonempty 0,
        S_linear := fun _ => Finset.card_singleton 0 }
  refine ru_uniform (pisotReading β B t₀) _ Cβc hP hβZ' hD hD hC 1 (by simp [pisotReading])
    one_pos ⟨0, fun R _ => ru_trace_pow_int R⟩ hrep hpt htor hpw hfail hlim
    (fun s w x hs => ?_) hword
  have h := pisot_readZ_shift hD hβ0 B ht₀ s w x (ruE0 β) hs
  rw [ru_E0_sum, Int.cast_one] at h
  exact h

/-- Paper: Proposition c:rank-resonance. -/
theorem crankResonance_holds : CRankResonanceStatement := by
  refine ⟨?_, crankCriterion_holds, rankCongruenceInput_holds⟩
  intro β _ hP hβZ mu hmu bstar c hc htr
  have hβZ' : ∀ m : ℤ, β ≠ m := fun m h => hβZ m h.symm
  have hβ0 : β ≠ 0 := by have := hP.2.1; positivity
  have hD := calg_resonanceD_pos hP
  obtain ⟨B, t₀, hε, ht₀, Cβc, hC, hrep, hpt, htor, hag, hpw, hfail, hform⟩ :=
    rres_formula hP hβZ mu hmu bstar c hc htr
  have hlim := res_limits_gen _ _ Cβc hP hβZ' hD hD hC hrep hpt htor hag hpw hfail hform
  refine ⟨B, t₀, hε, ht₀, ⟨Cβc, hC, hrep, htor, hag, hpw, hfail, hform, hlim⟩, ?_⟩
  have hword : ResidueWordLaw (crankScore β mu bstar) (resonanceD β) 𝐗 {0} :=
    crankResidueWord_holds β hP hβZ mu hmu bstar c hc htr 𝐗 ru_X_int (by rw [ru_X_deg]) ru_X_lead
      {0} (Finset.singleton_nonempty 0) (fun _ => Finset.card_singleton 0)
  have hG : ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ G : ℤ,
      Algebra.trace ℚ (Fld β) (c * gen β ^ R) = G := by
    obtain ⟨i₀, hi₀⟩ := htr
    refine ⟨i₀, fun R hR => ⟨(crankG β mu R : ℤ), ?_⟩⟩
    have h := hi₀ R hR
    push_cast
    exact_mod_cast h.symm
  refine ru_uniform (rankReading β mu bstar (c : ℝ) B t₀) _ Cβc hP hβZ' hD hD hC c rfl hc hG
    hrep hpt htor hpw hfail hlim (fun s w x hs => ?_) hword
  have h := rank_readZ_shift hD hβ0 mu bstar (c : ℝ) B ht₀ s w x (ruE0 β) hs
  rw [ru_E0_sum, Int.cast_one] at h
  exact h

end GelfondSarnak.PisotResidues
