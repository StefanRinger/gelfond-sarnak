import GelfondSarnak.PisotNumeration.CFOrbTTable
import GelfondSarnak.PisotNumeration.CFOrbTail
import GelfondSarnak.PisotNumeration.CFOrbFinal

/-!
# Lemma `c:finite-tail` for the product-machine rule, and Theorem
`c:finite-state-orbit`, case 1, from the comparison

Paper, Lemma `c:finite-tail` ("Finite tail information") as used in the proof of Theorem
`c:finite-state-orbit`: "On lower success, Lemma `c:finite-tail` makes this expectation the
finite table `𝒯_{U,t,w}(x_v)`."

* `cfOrbFiniteTail_holds : CFOrbFiniteTail`: the marker data of `CTermTerminal`
  (`cTermTerminal_holds`, from weak finiteness through Lemma `c:marker`) and, for `w` large in
  terms of the cap bound, the marker remainder, `g₀` and the cylinder width, the identification
  `cfOrbT_table_eq` of the orbit expectation `F̄_L^{orb}(v)` (`cfcmpOrb`) with the terminal table.
* `finiteStateOrbitCase1_of_cmp`, `finiteStateOrbitQualCase1_of_cmp`: Theorem
  `c:finite-state-orbit`, case 1 (power part under `GRHDirichlet`, qualitative part without), from
  weak finiteness and the comparison statements only.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- Paper: c:finite-tail (with c:quotient-lift and the chart reading of `c:terminal`), for the
product-machine rule of a cylinder: on the three low requirements the orbit expectation
`F̄_L^{orb}(v)` is the terminal table `𝒯_{U,W,w}(x_v)`, for every common terminal
cut `W ≥ cfcmpTop`. -/
theorem cfOrbFiniteTail_holds : CFOrbFiniteTail := by
  intro hW β _ hP _ c hc S _ _ M o hM0 Fr h₀ Φ s D₁
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨B, t₀, v₀, cmin, hε, hv₀, ht₀, -, hcmin, h2v, hrest⟩ :=
    cTermTerminal_holds hW β hP (c : ℝ) hc
  obtain ⟨w₀, hw₀⟩ := hrest h₀
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / v₀) hβ
  have hgap : 0 < cmin - 2 * v₀ := by linarith
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt ((h₀ : ℝ) / ((c : ℝ) * (cmin - 2 * v₀))) hβ
  refine ⟨B, t₀, w₀ + w₂ + 60 * (g0 β + N + 1), hε, ht₀, fun w hw v hsucc W hTW => ?_⟩
  rw [cfOrb_cfcmpOrb_eq]
  obtain ⟨part1, -, -⟩ := hw₀ s w (by omega) (Fr.D0 (Nat.succ_pos _)) (Fr.D0_pos _) v
  have hwN : cTermL β s w + w / 5 + g0 β + N ≤ cTermA3 β s * w + 3 * w / 4 := by
    unfold cTermL; omega
  have hwh : (h₀ : ℝ) / ((c : ℝ) * β ^ w) < cmin - 2 * v₀ := by
    have hpw : β ^ w₂ ≤ β ^ w := pow_le_pow_right₀ hβ.le (by omega)
    have hcp : (0 : ℝ) < (c : ℝ) * β ^ w := mul_pos hc (pow_pos hβ0 _)
    rw [div_lt_iff₀ hcp]
    rw [div_lt_iff₀ (mul_pos hc hgap)] at hw₂
    calc (h₀ : ℝ) < β ^ w₂ * ((c : ℝ) * (cmin - 2 * v₀)) := hw₂
      _ ≤ β ^ w * ((c : ℝ) * (cmin - 2 * v₀)) :=
          mul_le_mul_of_nonneg_right hpw (mul_pos hc hgap).le
      _ = (cmin - 2 * v₀) * ((c : ℝ) * β ^ w) := by ring
  exact (cfOrbT_table_eq hW hP ⟨Fr, B, t₀, (c : ℝ), s, h₀⟩ o Φ hM0 hc hv₀ hcmin hN hwN hwh v
    part1 hsucc hTW).symm

/-- Paper: c:finite-state-orbit, case 1, power part, from weak finiteness, Dirichlet GRH and
the comparison statement `CFCmpStatement` -/
theorem finiteStateOrbitCase1_of_cmp (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpStatement β) : FiniteStateOrbitCase1 :=
  finiteStateOrbitCase1_of_tail hW hGRH hCmp cfOrbFiniteTail_holds

/-- Paper: c:finite-state-orbit, case 1, qualitative part (no GRH), from weak finiteness and
the comparison statement `CFCmpQualStatement` -/
theorem finiteStateOrbitQualCase1_of_cmp (hW : WeakFiniteness)
    (hCmpQ : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpQualStatement β) : FiniteStateOrbitQualCase1 :=
  finiteStateOrbitQualCase1_of_tail hW hCmpQ cfOrbFiniteTail_holds

end GelfondSarnak.PisotNumeration
