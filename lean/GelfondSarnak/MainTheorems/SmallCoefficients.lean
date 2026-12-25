import GelfondSarnak.Subspace.Consequences
import GelfondSarnak.PisotNumeration.CNegStatement
import GelfondSarnak.PisotNumeration.CSampLocalHyp

/-!
# `CSmallCoefficientsStatement` from the Subspace Theorem

Paper, Appendix `pisot.tex`, Lemma `c:small-coefficients` and its consequence
`c:negative-frequency`. Theorem C uses them in the form `CSmallCoefficientsStatement`
(`PisotNumeration/CNegStatement.lean`). The directory `Subspace` proves them in the form
`Subspace.SmallCoefficientsStatement` (from the fixed-form Subspace Theorem `subspace_holds`) and
`Subspace.NegativeFrequencyStatement` (its consequence). This file converts between the two.

* Heights: Theorem C uses the absolute logarithmic height `NumberField.absLogHeight₁`, the
  directory `Subspace` the relative one `Height.logHeight₁ = d · absLogHeight₁`
  (`d = [K : ℚ]`, `NumberField.absLogHeight₁_eq`). The parameter `H` is therefore rescaled
  to `d H` and `δ` to `δ / d`.
* Places: Theorem C takes the units of `𝒪_K[1/m]` (`CNegSUnit m`), `Subspace` the units
  outside a finite set `S` of finite places. Take `S` the finite places with `|m|_v ≠ 1`;
  outside `S`, `m^e x` and `m^e x⁻¹` integral give `|x|_v ≤ 1` and `|x⁻¹|_v ≤ 1`.
* Conclusion: `Subspace` bounds `max_i |a_i u_i|`, Theorem C each `|a_i u_i|`.
* `c:negative-frequency`: the statement in `Subspace` has no nonintegrality premise, and
  `pisotRho` is `csampRho` by definition.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration NumberField

/-- An `S`-unit of `𝒪_K[1/m]` has absolute value `1` at every finite place with `|m|_v = 1`. -/
theorem cnegSUnit_place_eq_one {K : Type} [Field K] [NumberField K] {m : ℕ} {x : K}
    (hx : CNegSUnit m x) (v : FinitePlace K) (hv : v (m : K) = 1) : v x = 1 := by
  obtain ⟨hx0, e, h1, h2⟩ := hx
  have a1 := Subspace.finitePlace_le_one_of_isIntegral v h1
  have a2 := Subspace.finitePlace_le_one_of_isIntegral v h2
  rw [map_mul, map_pow, hv, one_pow, one_mul] at a1 a2
  rw [map_inv₀] at a2
  have hpos : 0 < v x := by
    rw [FinitePlace.pos_iff]; exact hx0
  have : 1 ≤ v x := by
    rwa [inv_le_one₀ hpos] at a2
  exact le_antisymm a1 this

/-- Paper, `c:small-coefficients` in the form used by Theorem C, from the form proved in
`Subspace`. -/
theorem cSmallCoefficientsSum_of (h : Subspace.SmallCoefficientsStatement) :
    CSmallCoefficientsSum := by
  intro K _ _ φ m hm r hr c₀ C₀ δ hc₀ hC₀ hδ
  classical
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  have hdpos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfin : (Function.mulSupport fun v : FinitePlace K => v (m : K)).Finite :=
    FinitePlace.hasFiniteMulSupport hm0
  obtain ⟨η, hη, H₀, hH⟩ := h K hfin.toFinset φ r hr c₀ C₀ (δ / d) hc₀ hC₀ (div_pos hδ hdpos)
  refine ⟨η, H₀ / d, hη, fun H hH₀ u a hu hu₁ hu₂ ha ha₁ i => ?_⟩
  have habs : ∀ x : K, Height.logHeight₁ x = d * absLogHeight₁ x := fun x => by
    rw [absLogHeight₁_eq, ← hd, mul_div_assoc', mul_div_cancel_left₀ _ hdpos.ne']
  have hdH : H₀ ≤ d * H := by
    rw [div_le_iff₀ hdpos] at hH₀; linarith
  have key := hH (d * H) hdH u a
    (fun i v hv => cnegSUnit_place_eq_one (hu i) v (by
      rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] at hv; exact hv))
    (fun i => by rw [habs]; nlinarith [hu₁ i])
    (fun i j hij => by rw [habs]; nlinarith [hu₂ i j hij])
    ha
    (fun i => by rw [habs]; nlinarith [ha₁ i])
  have hexp : δ / d * (d * H) = δ * H := by field_simp
  rw [hexp] at key
  refine le_trans ?_ key
  gcongr
  exact le_ciSup (f := fun i => ‖φ (a i * u i)‖) (Set.finite_range _).bddAbove i

/-- Paper, `c:negative-frequency` in the form used by Theorem C, from the form proved in
`Subspace`. -/
theorem cNegativeFrequency_of (h : Subspace.NegativeFrequencyStatement) :
    CNegativeFrequency := by
  intro β _ hP _ δ hδ
  exact h β hP δ hδ

/-- Paper, Lemma `c:small-coefficients` with its consequence `c:negative-frequency`: the input
`CSmallCoefficientsStatement` of Theorem C, proved (from the fixed-form
subspace theorem `Subspace.subspace_holds`). -/
theorem cSmallCoefficientsStatement_holds : CSmallCoefficientsStatement :=
  ⟨cSmallCoefficientsSum_of Subspace.smallCoefficients_holds,
    cNegativeFrequency_of Subspace.negativeFrequency_holds⟩

end GelfondSarnak.MainTheorems
