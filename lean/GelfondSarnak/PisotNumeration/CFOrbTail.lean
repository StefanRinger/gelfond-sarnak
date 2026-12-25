import GelfondSarnak.PisotNumeration.CFOrbTermSum

/-!
# Lemma `c:finite-tail` for the product-machine rule (statement)

Paper, Lemma `c:finite-tail` ("Finite tail information"), as used in the proof of Theorem
`c:finite-state-orbit`: "On lower success, Lemma `c:finite-tail` makes this expectation the
finite table `𝒯_{U,t,w}(x_v)`."

`CFOrbFiniteTail`: there are marker data (Lemma `c:marker`: a box `U₀` with radius `ε > 0` and
chart offset `t₀ ∈ ℤ[β^{−1}]`) such that for all large `w`, on the three low requirements of
`c:marker-failure` (`cTermLowSuccess`: a marker in the lower band, a reset `0^{g₀}z` in
`[L, L + w/5)`, a marker in the upper band) the orbit expectation `F̄_L^{orb}(v)` of the
product-machine rule (`cfcmpOrb`, at the terminal cut `cfcmpTop` of the comparison) equals the
terminal table `𝒯_{U,t,w}(x_v)` (`CTermSetup.table`) at the torus point
`x_v = p_R(v/(cD₀))`, for every common terminal cut `W ≥ cfcmpTop` (with the terminal image
`U = cTermImage` and `t = W`). The statement includes the invariance of the orbit expectation
under further high zeros (the cylinder machine ignores leading zeros).

In the paper this is Lemma `c:finite-tail` with its formula (c:finite-tail-formula), Lemma
`c:quotient-lift`/`c:high-lift` (the chart class of the upper marker) and the chart reading of
Section `c:terminal`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- Paper: c:finite-tail (with c:quotient-lift and the chart reading of `c:terminal`), for the
product-machine rule of a cylinder: on the three low requirements, the orbit expectation
`F̄_L^{orb}(v)` is the terminal table `𝒯_{U,W,w}(x_v)`, for every common terminal
cut `W` above the terminal cut `cfcmpTop` of the comparison. -/
def CFOrbFiniteTail : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ),
  M.step 0 M.initial = M.initial →
  ∀ (Fr : PisotFrame (lowFirst M) β) (h₀ : ℕ) (Φ : (Fin h₀ → ℂ) → ℂ) (s D₁ : ℕ),
    ∃ (B : CTermBox β) (t₀ : ℝ) (w₁ : ℕ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧
      ∀ w : ℕ, w₁ ≤ w → ∀ v : ℕ,
      cTermLowSuccess β B (cTermRho Fr) (c : ℝ) (Fr.D0 (Nat.succ_pos _)) s w (v : ℝ) →
      ∀ W : ℕ, cfcmpTop β (S → S) ((v : ℝ) / (c : ℝ)) (cTermL β s w) ≤ W →
        cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ (cTermL β s w) (v : ℝ) =
          (⟨Fr, B, t₀, (c : ℝ), s, h₀⟩ : CTermSetup β M).table (cylTable M o Φ)
            (cTermImage Fr s w W ((v : ℝ) / (c : ℝ))) W w
            (cTermPt β (c : ℝ) (Fr.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ))

end GelfondSarnak.PisotNumeration
