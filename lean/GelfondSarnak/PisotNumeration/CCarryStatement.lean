import GelfondSarnak.PisotNumeration.Interface
import Mathlib.RingTheory.Ideal.Span

/-!
# The exact carry ideal: statement (Paper, Appendix C, `c:carry-ideal`)

Paper, Appendix C, subsection `c:finite-changes`, Lemma `c:carry-ideal` with the displayed
order-`b` differences `c:colour-difference`.

Notation of the paper and its formalisation:

* `s_β(x)`, the sum of *all* digits of the finite greedy expansion of `x ∈ Fin(β)`:
  `ccarryDigitSum β x` (the digit sum of a chosen legal word `l` with `x = val(l)/β^e`; it does
  not depend on the choice, `ccarryDigitSum_eq` in `CCarryWords`).
* the increment of a finite pair `x, x + Δ`: `ccarryIncr β Δ x = s_β(x+Δ) − s_β(x)`;
  a *finite pair* of displacement `Δ` is `CCarryPair β Δ x`: `Δ > 0`, `x, x+Δ ∈ Fin(β)`.
* the integers `[s_β(y+Δ)−s_β(y)] − [s_β(x+Δ)−s_β(x)]`: `ccarryColour β Δ x y`, and the set of
  all of them `ccarryColourSet β`.
* the *certificates* of the proof: a certificate at `y` for the displacement `Δ` with colour `r`
  (`CCarryCert β Δ y r`) consists of finite `t, t+Δ` whose finite supports lie above `a + g₀`
  (i.e. `t = val(l) β^{a+g₀}`, `t + Δ = val(l') β^{a+g₀}` with legal words `l, l'`), a lower cut
  `a ∈ ℤ`, and `y = t + v` with `0 < v < β^a`; the colour is `r = s_β(t+Δ) − s_β(t)`.
* the locally constant digit increment `R = ccarryR β Δ` on its open domain
  `ccarryDom β Δ` (the union of the certificate intervals); `CCarryIncrementFunction β Δ`
  collects its properties: the domain is open, contained in `(0, ∞)` and dense there; every
  certificate gives the value of `R` (certificates agree on overlaps); `R` is locally constant
  on the domain; every original pair colour occurs arbitrarily close to the right of the pair.
* the order-`b` difference `m = ∑_{i=0}^b (−1)^i C(b,i) R(y₀ + iu)` of `c:colour-difference`:
  `ccarryOrderDiff R b y₀ u`; its admissibility conditions (`y₀, u ∈ ℤ[1/β]`, `0 < b|u| < η`,
  all displayed points in the open domain): `CCarryProgression`.
* `D = D_β = |f(1)|`: `resonanceD β`.

`CCarryIdeal β` is the conclusion of the lemma and `CCarryIdealStatement` the lemma, with
Barge's weak finiteness `WeakFiniteness` as the only premise.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

open Classical in
/-- Paper: c:finite-changes. `s_β(x)`: the sum of all digits of the finite greedy expansion of
`x ∈ Fin(β)` (zero, by convention, off `Fin(β)`; only used on finite expansions). -/
def ccarryDigitSum (β x : ℝ) : ℕ :=
  if h : FinExp β x then (Classical.choose h).sum else 0

/-- A finite pair of displacement `Δ`: `Δ > 0` and `x, x + Δ ∈ Fin(β)`. -/
def CCarryPair (β Δ x : ℝ) : Prop :=
  0 < Δ ∧ FinExp β x ∧ FinExp β (x + Δ)

/-- The digit increment `s_β(x+Δ) − s_β(x)` of the pair `x, x+Δ`. -/
def ccarryIncr (β Δ x : ℝ) : ℤ :=
  (ccarryDigitSum β (x + Δ) : ℤ) - ccarryDigitSum β x

/-- Paper: c:carry-ideal. `[s_β(y+Δ) − s_β(y)] − [s_β(x+Δ) − s_β(x)]`. -/
def ccarryColour (β Δ x y : ℝ) : ℤ :=
  ccarryIncr β Δ y - ccarryIncr β Δ x

/-- Paper: c:carry-ideal. The set of the integers
`[s_β(y+Δ)−s_β(y)] − [s_β(x+Δ)−s_β(x)]`, `Δ > 0`, `x, x+Δ, y, y+Δ ∈ Fin(β)`. -/
def ccarryColourSet (β : ℝ) : Set ℤ :=
  {m | ∃ Δ x y : ℝ, CCarryPair β Δ x ∧ CCarryPair β Δ y ∧ m = ccarryColour β Δ x y}

/-- Paper: c:carry-ideal (proof). A certificate at `y` for the displacement `Δ` with colour
`r`: finite `t, t + Δ` with both finite supports above `a + g₀`, a lower cut `a`, and
`y = t + v`, `0 < v < β^a`; the colour is `r = s_β(t+Δ) − s_β(t)`. -/
def CCarryCert (β Δ y : ℝ) (r : ℤ) : Prop :=
  ∃ (t : ℝ) (a : ℤ) (l l' : List ℕ), Legal β l ∧ Legal β l' ∧
    t = hornerR β l * β ^ (a + (g0 β : ℤ)) ∧ t + Δ = hornerR β l' * β ^ (a + (g0 β : ℤ)) ∧
    t < y ∧ y < t + β ^ a ∧ r = ccarryIncr β Δ t

/-- Paper: c:carry-ideal. The open domain of the locally constant digit increment: the union
of the certificate intervals. -/
def ccarryDom (β Δ : ℝ) : Set ℝ :=
  {y | ∃ r, CCarryCert β Δ y r}

open Classical in
/-- Paper: c:carry-ideal. The locally constant digit increment `R` for the displacement `Δ`:
the colour of any certificate at `y` (zero off the domain). -/
def ccarryR (β Δ y : ℝ) : ℤ :=
  if h : ∃ r, CCarryCert β Δ y r then h.choose else 0

/-- Paper: c:colour-difference. `m = ∑_{i=0}^b (−1)^i C(b,i) R(y₀ + iu)`. -/
def ccarryOrderDiff (R : ℝ → ℤ) (b : ℕ) (y₀ u : ℝ) : ℤ :=
  ∑ i ∈ Finset.range (b + 1), (-1) ^ i * (b.choose i : ℤ) * R (y₀ + i * u)

/-- Paper: c:colour-difference, the side conditions: `y₀, u ∈ ℤ[1/β]`, `0 < b|u| < η`, and
all displayed points `y₀ + iu`, `0 ≤ i ≤ b`, lie in the open domain of `R`. -/
def CCarryProgression (β Δ : ℝ) (b : ℕ) (η y₀ u : ℝ) : Prop :=
  y₀ ∈ ZInv β ∧ u ∈ ZInv β ∧ 0 < (b : ℝ) * |u| ∧ (b : ℝ) * |u| < η ∧
    ∀ i : ℕ, i ≤ b → y₀ + i * u ∈ ccarryDom β Δ

/-- The set of the order-`b` differences `c:colour-difference` for displacements from `Δs`. -/
def ccarryDiffSet (β : ℝ) (Δs : List ℝ) (b : ℕ) (η : ℝ) : Set ℤ :=
  {m | ∃ Δ ∈ Δs, ∃ y₀ u : ℝ, CCarryProgression β Δ b η y₀ u ∧
    m = ccarryOrderDiff (ccarryR β Δ) b y₀ u}

/-- Paper: c:carry-ideal. `R = ccarryR β Δ` is a locally constant digit increment on an open
domain: the domain is open, lies in `(0, ∞)` and is dense there; each certificate gives the value
of `R`; `R` is locally constant on the domain; and every original pair colour
`s_β(x+Δ) − s_β(x)` occurs at points of the domain arbitrarily close to the right of `x`. -/
def CCarryIncrementFunction (β Δ : ℝ) : Prop :=
  IsOpen (ccarryDom β Δ) ∧ ccarryDom β Δ ⊆ Set.Ioi 0 ∧
    Set.Ioi 0 ⊆ closure (ccarryDom β Δ) ∧
    (∀ y r, CCarryCert β Δ y r → ccarryR β Δ y = r) ∧
    (∀ y ∈ ccarryDom β Δ, ∀ᶠ z in nhds y, z ∈ ccarryDom β Δ ∧ ccarryR β Δ z = ccarryR β Δ y) ∧
    ∀ x : ℝ, CCarryPair β Δ x → ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ ccarryDom β Δ, x < y ∧ y < x + ε ∧ ccarryR β Δ y = ccarryIncr β Δ x

/-- Paper: c:carry-ideal (and c:colour-difference), the conclusion for one Pisot number `β`:
(1) the colour differences generate `Dℤ`; (2) for every displacement `Δ ∈ ℤ[1/β]_{>0}` the
function `R` is a locally constant digit increment on an open dense domain; (3) a fixed finite
list `L` of colour differences (data `(Δ, x, y)`) suffices; and for every `b ≥ 2` and `η > 0` the
order-`b` differences `c:colour-difference` of the increments of the displacements of `L`
generate `Dℤ`, and a finite list `L'` of them (data `(Δ, y₀, u)`) suffices. -/
def CCarryIdeal (β : ℝ) : Prop :=
  Ideal.span (ccarryColourSet β) = Ideal.span {(resonanceD β : ℤ)} ∧
    (∀ Δ : ℝ, 0 < Δ → Δ ∈ ZInv β → CCarryIncrementFunction β Δ) ∧
    ∃ L : List (ℝ × ℝ × ℝ),
      (∀ p ∈ L, CCarryPair β p.1 p.2.1 ∧ CCarryPair β p.1 p.2.2) ∧
      Ideal.span {m | ∃ p ∈ L, m = ccarryColour β p.1 p.2.1 p.2.2} =
        Ideal.span {(resonanceD β : ℤ)} ∧
      ∀ b : ℕ, 2 ≤ b → ∀ η : ℝ, 0 < η →
        Ideal.span (ccarryDiffSet β (L.map Prod.fst) b η) = Ideal.span {(resonanceD β : ℤ)} ∧
        ∃ L' : List (ℝ × ℝ × ℝ),
          (∀ q ∈ L', q.1 ∈ L.map Prod.fst ∧ CCarryProgression β q.1 b η q.2.1 q.2.2) ∧
          Ideal.span {m | ∃ q ∈ L', m = ccarryOrderDiff (ccarryR β q.1) b q.2.1 q.2.2} =
            Ideal.span {(resonanceD β : ℤ)}

/-- Paper: c:carry-ideal (with c:colour-difference), as a proposition: under Barge's weak
finiteness, the conclusion `CCarryIdeal β` holds for every Pisot number `β`. -/
def CCarryIdealStatement : Prop :=
  WeakFiniteness → ∀ β : ℝ, IsPisot β → CCarryIdeal β

end GelfondSarnak.PisotNumeration
