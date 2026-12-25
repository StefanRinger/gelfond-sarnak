import GelfondSarnak.Effective.Terminates
import GelfondSarnak.Effective.WordBound

/-!
# Effective savings

Paper: e:effective, the last sentence of master:E. For a primitive substitution in either class
(irreducible Pisot incidence, or two letters) and a nontrivial word output:

* the executable searches `effRun` and `effWordRun` terminate. Their inputs are the substitution,
  the base and the output; the Perron value is not an input;
* they return finite certificates, which are checked by the Boolean function `effCheck` in exact
  rational arithmetic;
* the rational savings and constants computed from the returned certificates are valid in the
  full-torus moment estimate (e:pisot), in the word estimates (eq:main-word-exception, eq:main-word-moment) with the
  common carrier, and in the line estimates for every fixed positive integral column.

As in the paper.

The proof differs from the paper in one point, the statement does not. The paper certifies a strict
integral in the Pisot class and a fibre average with a Fejér kernel in the binary class. Here one
certificate format serves both classes and all bases: a rational trigonometric majorant of
`θ^{-h/2} ‖B_h‖_F` whose nonaveraging part is at most `1 - κ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

variable {d : ℕ}

/-- Paper: e:effective. Every certificate which passes for a word output gives the word estimates,
their moments and the carrier, with the rational data computed from it. -/
theorem effWordCheck_word {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (π : WordOutput d b) (hπ : NontrivialOutput π)
    (c : EffCert d) (hc : effWordCheck σ π c = true) : EffWordBound σ θ π (effWord σ π c) := by
  have hB := (effS_checked hc).aux
  exact effWord_sound σ θ hprim hθ π hπ c hB
    (effCheck_sound σ θ hθ _ (effWordBase_positive hB hπ) c hc)

/-- Paper: e:effective. The searches terminate, and the rational savings and constants computed
from the returned certificates are valid: for all matrix subproducts, the first moments and the
almost sure exponent on the full torus and on the line of every positive integral column, and for
the word estimates. -/
theorem effective_savings {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hclass : EffClass σ θ) (π : WordOutput d b)
    (hπ : NontrivialOutput π) :
    (∃ h : EffTerminates σ .torus,
      effCheck σ .torus (effRun σ .torus h) = true ∧
      0 < (effRun σ .torus h).momentSaving ∧
      EffBase.torus.Products σ θ ((effRun σ .torus h).const σ) (effRun σ .torus h).rate
        (effRun σ .torus h).gamma ∧
      EffBase.torus.MomentBound σ θ ((effRun σ .torus h).momentConst σ)
        (effRun σ .torus h).momentSaving) ∧
    (∃ h : EffWordTerminates σ π,
      effWordCheck σ π (effWordRun σ π h) = true ∧
      0 < (effWord σ π (effWordRun σ π h)).epsilon ∧ 0 < (effWord σ π (effWordRun σ π h)).delta ∧
      EffWordBound σ θ π (effWord σ π (effWordRun σ π h))) ∧
    ∀ u : Fin d → ℕ, (∀ i, 0 < u i) → ∃ h : EffTerminates σ (.line u),
      effCheck σ (.line u) (effRun σ (.line u) h) = true ∧
      0 < (effRun σ (.line u) h).momentSaving ∧
      (EffBase.line u).Products σ θ ((effRun σ (.line u) h).const σ)
        (effRun σ (.line u) h).rate (effRun σ (.line u) h).gamma ∧
      (EffBase.line u).MomentBound σ θ ((effRun σ (.line u) h).momentConst σ)
        (effRun σ (.line u) h).momentSaving := by
  have hpos : ∀ (base : EffBase d) (C : ℝ) (ε : ℚ), base.MomentBound σ θ C ε → 0 < ε := by
    intro base C ε h
    cases base <;> exact_mod_cast h.2.1
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · have h := effTerminates σ θ hprim hθ hclass .torus trivial
    have hm := effCheck_moment σ θ hprim hθ .torus trivial _ (effRun_check σ .torus h)
    exact ⟨h, effRun_check σ .torus h, hpos _ _ _ hm,
      effCheck_sound σ θ hθ .torus trivial _ (effRun_check σ .torus h), hm⟩
  · have h := effWordTerminates σ θ hprim hθ hclass π hπ
    have hw := effWordCheck_word σ θ hprim hθ π hπ _ (effWordRun_check σ π h)
    obtain ⟨W, h1, h2, -⟩ := id hw
    refine ⟨h, effWordRun_check σ π h, ?_, ?_, hw⟩
    · exact_mod_cast h1 ▸ W.epsilon_pos
    · exact_mod_cast h2 ▸ W.delta_pos
  · have h := effTerminates σ θ hprim hθ hclass (.line u) hu
    have hm := effCheck_moment σ θ hprim hθ (.line u) hu _ (effRun_check σ (.line u) h)
    exact ⟨h, effRun_check σ (.line u) h, hpos _ _ _ hm,
      effCheck_sound σ θ hθ (.line u) hu _ (effRun_check σ (.line u) h), hm⟩

end GelfondSarnak.Spectral
