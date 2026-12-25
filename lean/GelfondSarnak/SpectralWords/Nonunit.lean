import GelfondSarnak.SpectralWords.Statements

/-!
# Paper: e:irreducible-nonunit

The analytic part is `Spectral.masterE_irreducible` in the nonunit case. The last sentence (a
terminating finite-certificate procedure) uses the certificate search of e:effective
(`Effective/`): its soundness (`effCheck_sound`, `effWordCheck_word`, `effCheck_moment`) does not
depend on the class, and its termination only needs the gap data `EffGapData`. For irreducible
incidence polynomials the gap data come from the strict torus moment and the independence of the
Perron column, exactly as in the Pisot branch of `Spectral.effGapData_holds`
(Effective/GapMain.lean), which used the Pisot property only through `masterE_pisot`. The
declarations below are copies of `effGapData_holds` (Pisot branch), `effTerminates`,
`effWordTerminates` and `effective_savings` for the class "irreducible and `|det M| ≥ 2`".
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SpectralWords

open MeasureTheory
open GelfondSarnak.Spectral

variable {d : ℕ}

/-- An irreducible incidence polynomial forces a nonempty alphabet. -/
theorem nonunit_pos {σ : Substitution (Fin d)} (hirr : IrreducibleIncidence σ) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (by simpa only [IrreducibleIncidence, Matrix.charpoly_isEmpty] using hirr)
      (not_irreducible_one (M := Polynomial ℚ))
  · exact hd

/-- Paper: e:irreducible-nonunit, effectiveness. The gap data for an irreducible incidence
polynomial with a strict torus moment (copy of the Pisot branch of `effGapData_holds`, with the
torus moment of `masterE_irreducible`). -/
theorem effGapData_irreducible (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|) (base : EffBase d) :
    EffGapData σ θ base := by
  obtain ⟨C, ε, hC, hε, hmom, -⟩ := (masterE_irreducible σ θ hprim hθ hirr hcase).torus
  have hd : 0 < d := nonunit_pos hirr
  obtain ⟨hθ1, v, hv, hev⟩ := hθ
  refine effGap_independent σ θ hprim hθ1 v hv hev hd (fun k hk => ?_) C ε
    ⟨hC, hε, fun n hn => (hmom n hn).2⟩ base
  by_contra hk0
  have hv0 : v ≠ 0 := fun h => (hv ⟨0, hd⟩).ne' (congrFun h _)
  refine ampRow_dot_ne_zero σ hirr θ v hv0 hev (fun i => (k i : ℚ)) (fun h => hk0 ?_) ?_
  · funext i
    have := congrFun h i
    simpa using this
  · simpa using hk

/-- Copy of `effTerminates` for the irreducible class. -/
theorem effTerminates_irreducible (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|) (base : EffBase d) :
    EffTerminates σ base := by
  obtain ⟨B, hB⟩ := effAux_exists σ θ hprim hθ (nonunit_pos hirr)
  obtain ⟨c, -, hc⟩ := effCert_exists_of_gap σ θ hprim hθ base B hB
    (effGapData_irreducible σ θ hprim hθ hirr hcase base)
  exact ⟨_, effSearch_encode hc⟩

/-- Copy of `effWordTerminates` for the irreducible class. -/
theorem effWordTerminates_irreducible {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|)
    (π : WordOutput d b) : EffWordTerminates σ π := by
  obtain ⟨B, hB⟩ := effAux_exists σ θ hprim hθ (nonunit_pos hirr)
  obtain ⟨c, rfl, hc⟩ := effCert_exists_of_gap σ θ hprim hθ (effWordBase σ π B) B hB
    (effGapData_irreducible σ θ hprim hθ hirr hcase _)
  exact ⟨_, effWordSearch_encode hc⟩

/-- Copy of `effective_savings` for every irreducible incidence polynomial with a Pisot or nonunit
Perron value. -/
theorem effectiveSavings_irreducible {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hcase : PisotIncidence σ θ ∨ 2 ≤ |(rationalIncidence σ).det|) (π : WordOutput d b)
    (hπ : NontrivialOutput π) : EffectiveSavingsConclusion σ θ π := by
  have hpos : ∀ (base : EffBase d) (C : ℝ) (ε : ℚ), base.MomentBound σ θ C ε → 0 < ε := by
    intro base C ε h
    cases base <;> exact_mod_cast h.2.1
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · have h := effTerminates_irreducible σ θ hprim hθ hirr hcase .torus
    have hm := effCheck_moment σ θ hprim hθ .torus trivial _ (effRun_check σ .torus h)
    exact ⟨h, effRun_check σ .torus h, hpos _ _ _ hm,
      effCheck_sound σ θ hθ .torus trivial _ (effRun_check σ .torus h), hm⟩
  · have h := effWordTerminates_irreducible σ θ hprim hθ hirr hcase π
    have hw := effWordCheck_word σ θ hprim hθ π hπ _ (effWordRun_check σ π h)
    obtain ⟨W, h1, h2, -⟩ := id hw
    refine ⟨h, effWordRun_check σ π h, ?_, ?_, hw⟩
    · exact_mod_cast h1 ▸ W.epsilon_pos
    · exact_mod_cast h2 ▸ W.delta_pos
  · have h := effTerminates_irreducible σ θ hprim hθ hirr hcase (.line u)
    have hm := effCheck_moment σ θ hprim hθ (.line u) hu _ (effRun_check σ (.line u) h)
    exact ⟨h, effRun_check σ (.line u) h, hpos _ _ _ hm,
      effCheck_sound σ θ hθ (.line u) hu _ (effRun_check σ (.line u) h), hm⟩

/-- Paper: e:irreducible-nonunit. -/
theorem irreducibleNonunitStatement_holds : IrreducibleNonunitStatement := by
  intro d σ θ hprim hθ hirr hdet
  exact ⟨masterE_irreducible σ θ hprim hθ hirr (Or.inr hdet), fun b π hπ =>
    effectiveSavings_irreducible σ θ hprim hθ hirr (Or.inr hdet) π hπ⟩

end GelfondSarnak.SpectralWords
