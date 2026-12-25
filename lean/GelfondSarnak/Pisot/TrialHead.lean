import GelfondSarnak.Pisot.PermOp
import GelfondSarnak.Pisot.LowBoundary

/-!
# The head of Lemma `d:pisot-trial` in integer form (Appendix E)

Lemma `d:pisot-trial` ("A successful finite class") for the two machines of
Proposition `d:pisot-integer-change` (both are the low-first machine of `M` with the frame `Fr`),
stated for real inputs `px`, `qx + z` instead of solenoid points: real inputs use their greedy
codes, which are compatible codings of their solenoid points (Lemma `c:solenoid-code`), so this is
a consequence of the lemma for the solenoid.

* `bandWord β x k C₀`: the digits of `x` at the places `k − C₀, …, k + C₀ − 1`, low first (the word
  on `[−C₀, C₀)` at cut zero of `β^{−k}x`).
* `BandSplit`: split points `e ≤ ⌊2C₀/3⌋`, `f − g₀ ≥ 2C₀ − ⌊2C₀/3⌋` ending runs of `g₀` zeros
  inside the two outer thirds; the middle `mid e f w = w[e, f)` is then padded, and the part below
  it ends with `0^{g₀}`, so it is entered at the full type.
* `IsBandPartition`: a partition `cls` of word pairs into classes: every nontrivial class agrees
  with its base pair on both outer thirds (`AgreeThirds`), consists of legal words with equal exit
  images from every minimal image (of type `a₀`) through the middles, and has value changes
  `(pδ, qδ)` with a common integral `δ ∈ ℚ(β)`; ineligible pairs are singletons.
* `Contracts`: the class mean of `e(θ Tr(β^k δ)) π(g(U₁, mid w₁))|_𝓗 ⊗ π(g(U₂, mid w₂))` has norm
  at most `1 − ε₁` on `𝓗 ⊗ ℂ^{V₀}` (`perpSub`), for every `θ`, `k` and minimal entrances.
* `PisotTrial`: for `p > p₀` prime, `1 ≤ q < p`, `(p, q) = 1` there are `C₀`, `B`, `ε₁ > 0`, a
  partition and finitely many boxes of radius `ε_b > 0` at the coordinate `k + B` such that for
  every shift `z` and center `k ≥ C₀` one box forces the band pair of `(px, qx + z)` into a
  contracting class.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-- A pair of low-first words. -/
abbrev WPair (β : ℝ) := List (Dig β) × List (Dig β)

/-- The band word of `x` at the center `k`: the digits at the places `k − C₀, …, k + C₀ − 1`,
low first. -/
def bandWord (β x : ℝ) (k C₀ : ℕ) : List (Dig β) := toLetters β (digitsLF β x (k - C₀) (2 * C₀))

/-- The middle `w[e, f)` of a low-first word. -/
def mid {α : Type} (e f : ℕ) (w : List α) : List α := (w.take f).drop e

/-- Split points `e`, `f` in the two outer thirds, each ending a run of `g₀` zeros inside its
third: `w[e − g₀, e) = 0^{g₀}` with `e ≤ ⌊2C₀/3⌋`, and `w[f − g₀, f) = 0^{g₀}` with
`f − g₀ ≥ 2C₀ − ⌊2C₀/3⌋`. -/
def BandSplit (β : ℝ) (C₀ : ℕ) (w : List (Dig β)) (e f : ℕ) : Prop :=
  w.length = 2 * C₀ ∧ g0 β ≤ e ∧ e ≤ 2 * C₀ / 3 ∧ 2 * C₀ - 2 * C₀ / 3 + g0 β ≤ f ∧ f ≤ 2 * C₀ ∧
    (w.take e).drop (e - g0 β) = List.replicate (g0 β) 0 ∧
    (w.take f).drop (f - g0 β) = List.replicate (g0 β) 0

/-- Agreement on the two outer thirds `[0, ⌊2C₀/3⌋)` and `[2C₀ − ⌊2C₀/3⌋, 2C₀)`. -/
def AgreeThirds {α : Type} (C₀ : ℕ) (w w' : List α) : Prop :=
  w.length = w'.length ∧ w.take (2 * C₀ / 3) = w'.take (2 * C₀ / 3) ∧
    w.drop (2 * C₀ - 2 * C₀ / 3) = w'.drop (2 * C₀ - 2 * C₀ / 3)

/-- The trace `Tr_{ℚ(β)/ℚ}(β^k δ)` as a real number. -/
def trPow (β : ℝ) (k : ℕ) (δ : Fld β) : ℝ :=
  ((Algebra.trace ℚ (Fld β) (gen β ^ k * δ) : ℚ) : ℝ)

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

/-- The structure of a class `𝒞` with base pair `w` and split points `(e₁, f₁, e₂, f₂)`: agreement
on both outer thirds, legality, equal exit images through the middles from every minimal image, and
value changes `(pδ, qδ)` with integral `δ`. -/
def ClassShape (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (w : WPair β) (𝒞 : Finset (WPair β))
    (e₁ f₁ e₂ f₂ : ℕ) (δ : WPair β → Fld β) : Prop :=
  BandSplit β C₀ w.1 e₁ f₁ ∧ BandSplit β C₀ w.2 e₂ f₂ ∧
    ∀ w' ∈ 𝒞, AgreeThirds C₀ w.1 w'.1 ∧ AgreeThirds C₀ w.2 w'.2 ∧
      LegalLF β w'.1 ∧ LegalLF β w'.2 ∧
      (∀ U, MinImage (lowFirst M) β U →
        (lowFirst M).image U (mid e₁ f₁ w'.1) = (lowFirst M).image U (mid e₁ f₁ w.1) ∧
        (lowFirst M).image U (mid e₂ f₂ w'.2) = (lowFirst M).image U (mid e₂ f₂ w.2)) ∧
      IsIntegral ℤ (δ w') ∧
      valLF β w'.1 - valLF β w.1 = p * ((δ w' : Fld β) : ℝ) ∧
      valLF β w'.2 - valLF β w.2 = q * ((δ w' : Fld β) : ℝ)

/-- A partition of the word pairs into band classes: every pair lies in its class, classes are
determined by any member, and every class is a singleton or has a class shape. -/
def IsBandPartition (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (cls : WPair β → Finset (WPair β)) :
    Prop :=
  (∀ w, w ∈ cls w) ∧ (∀ w w', w' ∈ cls w → cls w' = cls w) ∧
    ∀ w, cls w = {w} ∨ ∃ (e₁ f₁ e₂ f₂ : ℕ) (δ : WPair β → Fld β),
      ClassShape M p q C₀ w (cls w) e₁ f₁ e₂ f₂ δ

/-- Paper, Appendix E, Lemma `d:pisot-trial`, (d:trial-unitaries): the class of `w` contracts:
with some class shape, the class mean of `e(θ Tr(β^k δ)) π(g(U₁, mid w₁))|_𝓗 ⊗ π(g(U₂, mid w₂))`
has norm at most `1 − ε₁` on `𝓗 ⊗ ℂ^{V₀}`, for every `θ`, `k` and minimal entrances `U₁, U₂`. -/
def Contracts {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) (p q C₀ : ℕ)
    (ε₁ : ℝ) (cls : WPair β → Finset (WPair β)) (w : WPair β) : Prop :=
  ∃ (e₁ f₁ e₂ f₂ : ℕ) (δ : WPair β → Fld β), ClassShape M p q C₀ w (cls w) e₁ f₁ e₂ f₂ δ ∧
    ∀ (θ : ℝ) (k : ℕ) (U₁ U₂ : Finset (S → S)), MinImage (lowFirst M) β U₁ →
      MinImage (lowFirst M) β U₂ → ∀ v ∈ perpSub (V₂ := Fr.V0) Fr.frameK,
        ‖(((cls w).card : ℂ))⁻¹ • ∑ w' ∈ cls w, ePhase (θ * trPow β k (δ w')) •
          permOp (Fr.toPerm (Fr.gAct U₁ (mid e₁ f₁ w'.1)))
            (Fr.toPerm (Fr.gAct U₂ (mid e₂ f₂ w'.2))) v‖ ≤ (1 - ε₁) * ‖v‖

/-- Statement, proved as `pisotTrial_of` in `Pisot/TrialAssembly.lean` (Appendix E, Lemma
`d:pisot-trial`, "A successful finite class", in integer form). For the frame machine there is a
prime threshold `p₀` such that for a prime `p > p₀`, `1 ≤ q < p`, `(p, q) = 1`, there are a band
size `C₀`, a box coordinate `B`, a gap `ε₁ > 0`, a partition of the band word pairs into classes
and finitely many boxes of radius `ε_b > 0` such that for every shift `z` and center `k ≥ C₀` one
of the boxes, tested at the coordinate `k + B` of `x`, forces the band pair of `(px, qx + z)` at
the center `k` into a contracting class. -/
def PisotTrial : Prop :=
  ∀ (β : ℝ) (hP : IsPisot β), (∀ n : ℤ, (n : ℝ) ≠ β) →
    letI : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
    ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
      (Fr : PisotFrame (lowFirst M) β),
    ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → p₀ < p → 1 ≤ q → q < p → Nat.Coprime p q →
      ∃ (C₀ B : ℕ) (ε₁ εb : ℝ) (cls : WPair β → Finset (WPair β))
        (boxes : Finset (Fin (dimP β) → ℝ)),
        0 < ε₁ ∧ 0 < εb ∧ IsBandPartition M p q C₀ cls ∧
        ∀ (z : ℝ) (k : ℕ), C₀ ≤ k → ∃ P ∈ boxes, ∀ x : ℝ, 0 ≤ x → 0 ≤ q * x + z →
          (∀ j, dZ (physPoint β (-(x / β ^ (k + B))) j - P j) < εb) →
          Contracts Fr p q C₀ ε₁ cls (bandWord β (p * x) k C₀, bandWord β (q * x + z) k C₀)

end

end GelfondSarnak.Pisot
