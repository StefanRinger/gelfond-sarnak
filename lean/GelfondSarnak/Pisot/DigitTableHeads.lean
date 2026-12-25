import GelfondSarnak.Pisot.Tables

/-!
# Statements for the machine part of `d:pisot-pair` (Appendix E with Appendix C)

The three analytic steps of the proof of Theorem `d:pisot-pair` after Theorem `c:trace-address`,
stated for the terminal tables `F_L`, `G_L` and the orbit table `V_L` of `Pisot/Tables.lean`, and
the existence of frame data:

* `PisotFrameExists` (Section `c:frames`): a return word `z` of full type acting identically on a
  minimal image `V₀` exists.
* `CommonUpperWord` (Appendix E, paragraph "We also use the common-upper-word event", with Lemma
  `c:marker-failure`): at `L = A₃w + ⌊w/3⌋` all fixed increments have the same digits as the base
  input above `L`, except on proportion `O(β^{−cw}) + o(1)`, uniformly in the shift.
* `PisotIntegerChange` (Proposition `d:pisot-integer-change`, (d:pisot-centered)).
* `OrbitTableApprox` (proof of `d:pisot-pair`, paragraphs "We detail the approximation of
  `V(n) = V_L(v₁(n))`" and "At `k = ⌊log_β N⌋` require a terminal reset" and "On each resulting
  interval…", with Lemmas `c:frame-quotient`, `c:marker-failure`, `c:quotient-lift`,
  `c:finite-tail`, `c:ray-tori`, `d:low-boundary`).

Errors `O(β^{−cw}) + o_w(1)` are stated in the weaker form used in the proof: for every `ε > 0`
and all large `w`, the upper limit in `N` is at most `ε`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata Filter

open scoped ComplexConjugate

noncomputable section

/-- The constant `A₃ = 1000(d + 1)(s + 1)2^s` of Section `c:terminal` for linear sampling
(`s = 1`), `d = [ℚ(β) : ℚ]`. -/
def A3 (β : ℝ) : ℕ := 4000 * (Module.finrank ℚ (Fld β) + 1)

/-- The low cut `L = A₃w + ⌊w/3⌋` at the size `w`. -/
def lowCut (β : ℝ) (w : ℕ) : ℕ := A3 β * w + w / 3

/-- A trigonometric polynomial `∑_k A_k e(θ_k n)`. -/
def trigPoly {k : ℕ} (A : Fin k → ℂ) (θ : Fin k → ℝ) (n : ℕ) : ℂ :=
  ∑ i, A i * Complex.exp (2 * Real.pi * Complex.I * (θ i * n))

/-- Statement, proved as `pisotFrameExists_holds` in `Pisot/FrameExists.lean` (Appendix C,
Section `c:frames`): frame data exist. "Connecting a minimum-rank path back to `a₀`, appending
`g₀` zeros and taking a power gives a return word `z` acting identically on `V₀ = S_{a₀} z`."
-/
def PisotFrameExists : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
      Nonempty (PisotFrame (lowFirst M) β)

open Classical in
/-- Statement, proved as `commonUpperWord_holds` in `Pisot/CommonUpper.lean` (Appendix E,
paragraph "We also use the common-upper-word event", with Lemma `c:marker-failure` for
linear sampling). For a fixed slope `a` and fixed increments `I`, at `L = A₃w + ⌊w/3⌋` all
increments have the same digits as the base input `an + b` above `L`, except on proportion
`O(β^{−cw}) + o(1)`, uniformly in the shift `b ≥ 0`. -/
def CommonUpperWord : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ a : ℕ, 1 ≤ a → ∀ (H : ℕ) (I : Fin H → ℕ) (ε : ℝ), 0 < ε →
      ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
        ((((Finset.range N).filter fun n => ¬ UpperAgree β I (lowCut β w) (a * n + b)).card : ℕ) :
          ℝ) ≤ ε * N

/-- Statement, proved as `pisotIntegerChange_of` in `Pisot/IntChangeMain.lean` (Appendix E,
Proposition `d:pisot-integer-change`, (d:pisot-centered)). For the fixed machine there is a prime
threshold `p₀`, independent of the lists, cut and tables, such that for a prime `p > p₀`,
`1 ≤ q < p` with `(p, q) = 1`, every cut `L`, increment lists and bounded terminal tables,
`limsup_N sup_{b₁, b₂ ≥ 0, θ} |N⁻¹ ∑_{n<N} (F_L(u₁(n)) − V_L(u₁(n))) conj(G_L(u₂(n))) e(θn)| =
0` with `u₁(n) = pn + b₁`, `u₂(n) = qn + b₂`. -/
def PisotIntegerChange : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
      (Fr : PisotFrame (lowFirst M) β),
    ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → p₀ < p → 1 ≤ q → q < p → Nat.Coprime p q →
      ∀ (L H₁ H₂ : ℕ) (I₁ : Fin H₁ → ℕ) (I₂ : Fin H₂ → ℕ) (tab₁ : TermTable β S H₁)
        (tab₂ : TermTable β S H₂),
        (∃ B : ℝ, ∀ lw T, ‖tab₁ lw T‖ ≤ B) → (∃ B : ℝ, ∀ lw T, ‖tab₂ lw T‖ ≤ B) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (b₁ b₂ : ℕ) (θ : ℝ),
          ‖∑ n ∈ Finset.range N,
              (finalTable M tab₁ I₁ L (p * n + b₁) - orbitTable Fr tab₁ I₁ L (p * n + b₁)) *
                conj (finalTable M tab₂ I₂ L (q * n + b₂)) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ * n))‖ ≤ ε * N

/-- Statement, proved as `orbitTableApprox_of` in `Pisot/OrbitApprox.lean` (Appendix E, proof of
Theorem `d:pisot-pair`, the approximation `Z` of the orbit table; Lemmas `c:frame-quotient`,
`c:marker-failure`, `c:quotient-lift`, `c:finite-tail`, `c:ray-tori`, `d:low-boundary`). For a
fixed slope `a`, increments and a terminal table bounded by `B`, the orbit table
`V(n) = V_L(an + b)` at `L = A₃w + ⌊w/3⌋` has, up to mean absolute error `O(β^{−cw}) + o_w(1)`, an
approximation `Z(n)` of modulus at most `B` that is on `O_w(1)` intervals a trigonometric
polynomial with frequencies in one fixed finite set `Θ_w` and coefficients `O_w(1)`, uniformly in
`b`. -/
def OrbitTableApprox : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
      (Fr : PisotFrame (lowFirst M) β),
    ∀ a : ℕ, 1 ≤ a → ∀ (H : ℕ) (I : Fin H → ℕ) (tab : TermTable β S H) (B : ℝ),
      (∀ lw T, ‖tab lw T‖ ≤ B) → ∀ ε : ℝ, 0 < ε →
      ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
        ∃ (k : ℕ) (θ : Fin k → ℝ) (C : ℝ) (J : ℕ), ∀ᶠ N : ℕ in atTop, ∀ b : ℕ,
          ∃ (c : ℕ → ℕ) (A : ℕ → Fin k → ℂ),
            Monotone c ∧ c 0 = 0 ∧ c J = N ∧ (∀ i j, ‖A i j‖ ≤ C) ∧
            (∀ i < J, ∀ n ∈ Finset.Ico (c i) (c (i + 1)), ‖trigPoly (A i) θ n‖ ≤ B) ∧
            ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
              ‖orbitTable Fr tab I (lowCut β w) (a * n + b) - trigPoly (A i) θ n‖ ≤ ε * N

end

end GelfondSarnak.Pisot
