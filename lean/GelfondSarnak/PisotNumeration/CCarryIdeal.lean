import GelfondSarnak.PisotNumeration.CCarryChain

/-!
# The exact carry ideal (Paper, Appendix C, Lemma `c:carry-ideal`, with `c:colour-difference`)

Final assembly: `ccarryIdeal_holds : CCarryIdealStatement`, i.e. under Barge's weak finiteness
`WeakFiniteness`, for every Pisot number `β`:

1. the colour differences `[s_β(y+Δ)−s_β(y)] − [s_β(x+Δ)−s_β(x)]` generate `Dℤ`
   (`ccarry_span_colourSet`);
2. for every `Δ ∈ ℤ[1/β]_{>0}` the digit increment `R = ccarryR β Δ` is locally constant on its
   open domain, which is dense in `(0, ∞)`, and realises every pair colour
   (`ccarry_incrementFunction`);
3. a fixed finite list of colour differences suffices (`ccarry_colour_list`), and for every
   `b ≥ 2`, `η > 0` the order-`b` differences `c:colour-difference` of the increments for the
   displacements of that list generate `Dℤ` (`ccarry_span_diffSet`), with a finite list.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:carry-ideal (with c:colour-difference), for one Pisot number. -/
theorem ccarryIdeal_of (hW : WeakFiniteness) {β : ℝ} (hP : IsPisot β) : CCarryIdeal β := by
  refine ⟨ccarry_span_colourSet hW hP, fun Δ hΔ hΔz => ccarry_incrementFunction hW hP hΔ hΔz, ?_⟩
  obtain ⟨L, hL, hspan⟩ := ccarry_colour_list hW hP
  refine ⟨L, hL, hspan, fun b hb η hη => ?_⟩
  have hD := ccarry_span_diffSet hW hP L hL hspan (b := b) (by omega) hη
  refine ⟨hD, ?_⟩
  refine ccarry_finite_list
    (fun q : ℝ × ℝ × ℝ => q.1 ∈ L.map Prod.fst ∧ CCarryProgression β q.1 b η q.2.1 q.2.2)
    (fun q => ccarryOrderDiff (ccarryR β q.1) b q.2.1 q.2.2) ?_
  rw [← hD]
  congr 1
  ext m
  constructor
  · rintro ⟨⟨Δ, y₀, u⟩, ⟨hΔ, hpr⟩, rfl⟩
    exact ⟨Δ, hΔ, y₀, u, hpr, rfl⟩
  · rintro ⟨Δ, hΔ, y₀, u, hpr, rfl⟩
    exact ⟨⟨Δ, y₀, u⟩, ⟨hΔ, hpr⟩, rfl⟩

/-- Paper: c:carry-ideal (with c:colour-difference). Under Barge's weak finiteness, for every
Pisot number `β` the colour differences generate `D_βℤ` with a finite list, the increments `R` are
locally constant on open dense domains, and for every `b ≥ 2`, `η > 0` finitely many order-`b`
differences `c:colour-difference` generate `D_βℤ`. -/
theorem ccarryIdeal_holds : CCarryIdealStatement :=
  fun hW _ hP => ccarryIdeal_of hW hP

end GelfondSarnak.PisotNumeration
