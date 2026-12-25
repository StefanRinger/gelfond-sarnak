import GelfondSarnak.PisotNumeration.CSampLocalHyp
import GelfondSarnak.PisotNumeration.CCubeStatement

/-!
# Statements of the lower elimination and the local
theorem

Paper, Appendix `pisot.tex`, Section `c:pisot-lower`:

* Lemma `c:pisot-lower-elimination` ("Discarding the lower windows"), with the affine
  condition `c:pisot-affine` and the central readout `c:pisot-lower-elimination`, in case (P) with
  scalar retained digit characters (`CLocLowerElimStatement`);
* Theorem `c:pisot-local` ("Four-test local theorem for Pisot words"), case (P), scalar digit
  characters (`CLocLocalStatement`), whose hypotheses are exactly `PisotLocalHypotheses`.

This file contains only definitions.

## Conventions (as in `CSampLocalHyp.lean`)

* Digits are the greedy digits `e_i(v/c) = digitAt β (v/c) i`, `i ≥ 0`.
* The word of `x` on the `n` places below `h` is `e_{h−1}(x) ⋯ e_{h−n}(x)`, high first
  (`clocWord`), as in the codings The lower window `[h − W, h)`, `h = rW`,
  `A_1 < r ≤ H`, is `clocWord β (v/c) (r W) W`; the central block `[0, A_1 W)` is
  `clocWord β (v/c) (A_1 W) (A_1 W)`; the retained window `[K, K + W)` is
  `clocWord β (v/c) (K + W) W`.
* The lower factor of one copy of an argument `v` in group `i` (`clocLowerValue`) is the
  product of
  - an arbitrary function, bounded by one, of the word of every discarded window of group `i`
    (all lower windows, except the retained window `h = K + W` in the distinguished group);
  - the central factor: an arbitrary bounded function of the central words of finitely many
    fixed translates `v + τ_a` and of the integer remainder `R_L(v)` of `c:pisot-lower-elimination`;
  - in the distinguished group only, the retained digit character `e(θ ∑_{K ≤ i < K+W} e_i(v/c))`.
  Arbitrary per copy: the conjugations of the cube vertices are absorbed (the conjugate of such a
  factor is a factor of the same kind with `−θ`).
* The data measure of the lemma is a finite family of configurations `ω ∈ Ω` with nonnegative
  masses: velocities `v_i` of the groups and, for every copy `κ`, its argument `t ↦ v_κ(t)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-! ### Words, the integer remainder and the lower factors -/

/-- The word `e_{h−1}(x) ⋯ e_{h−n}(x)` of the `n` greedy digits of `x` below the place `h`,
high first. -/
def clocWord (x : ℝ) (h n : ℕ) : List ℕ :=
  (List.range n).map fun j => digitAt β x (h - 1 - j)

/-- Paper: c:pisot-lower-elimination (the real expression)
`D_1 (v − ∑_{i ≥ L} Tr(cβ^i) e_i(v/c))`; the digits vanish from `topPlace` on. -/
def clocRemReal (c : Fld β) (D₁ L : ℕ) (v : ℝ) : ℝ :=
  (D₁ : ℝ) * (v - ∑ i ∈ Finset.Ico L (topPlace β (v / (c : ℝ))),
    ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ) * (digitAt β (v / (c : ℝ)) i : ℝ))

/-- Paper: c:pisot-lower-elimination. `R_L(v) = D_1 (v − ∑_{i ≥ L} Tr(cβ^i) e_i(v/c)) ∈ ℤ`
(for integers `v ≥ 0` and `D_1 c ∈ 𝒪` the real expression is an integer; we read it by
rounding). -/
def clocRem (c : Fld β) (D₁ L : ℕ) (v : ℝ) : ℤ := round (clocRemReal β c D₁ L v)

/-- The discarded lower windows `[rW − W, rW)`, `A_1 < r ≤ H`, of group `i`: all lower windows
except the retained window `rW = K + W` of the distinguished group `g₀`. -/
def clocDisc {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) (r : ℕ) : Prop :=
  csampA1 β < r ∧ r ≤ csampH β ε N ∧
    ¬ (i = g₀ ∧ r * csampW β ε N = csampK β ε N + csampW β ε N)

open Classical in
/-- The finite set of the indices `r` of the discarded windows of group `i`. -/
def clocDiscSet {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) : Finset ℕ :=
  (Finset.Ioc (csampA1 β) (csampH β ε N)).filter fun r =>
    ¬ (i = g₀ ∧ r * csampW β ε N = csampK β ε N + csampW β ε N)

/-- The lower factors of one copy: a function `disc r` of the word of every discarded window
`r`, a central function `cent` of the central words of the fixed translates and of the
integer remainder, and the retained frequency `θ` (used only in the distinguished group). -/
structure CLocFactors (nτ : ℕ) where
  disc : ℕ → List ℕ → ℂ
  cent : (Fin nτ → List ℕ) → ℤ → ℂ
  θ : ℝ

/-- The lower factors are bounded by one. -/
def CLocFactors.Bounded {nτ : ℕ} (F : CLocFactors nτ) : Prop :=
  (∀ r w, ‖F.disc r w‖ ≤ 1) ∧ ∀ ws z, ‖F.cent ws z‖ ≤ 1

variable {β}

/-- The lower factor of one copy of an argument `v` in group `i`: the discarded windows, the
central factor (central words `[0, A_1 W)` of `v + τ_a` and the integer remainder `R_L(v)`)
and, in the distinguished group, the retained digit character
`e(θ ∑_{K ≤ i < K+W} e_i(v/c))`. -/
def clocLowerValue (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) (τ : Fin nτ → ℕ)
    (D₁ L : ℕ) (i : Fin ng) (F : CLocFactors nτ) (v : ℝ) : ℂ :=
  (∏ r ∈ clocDiscSet β g₀ ε N i,
      F.disc r (clocWord β (v / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))) *
    F.cent (fun a => clocWord β ((v + (τ a : ℝ)) / (c : ℝ))
        (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)) (clocRem β c D₁ L v) *
    (if i = g₀ then
      eR (F.θ * ((clocWord β (v / (c : ℝ)) (csampK β ε N + csampW β ε N)
        (csampW β ε N)).sum : ℝ))
    else 1)

/-! ### The hypotheses of the lower elimination -/

variable (c : Fld β)

/-- The slope tests (the paragraph preceding Lemma `c:pisot-lower-elimination`) for the
velocities `v_i` of `ng` groups with the distinguished group `g₀`; identical to
`CSampSlopeTests` (`csampSlopeTests_iff`). -/
def CLocSlopeTests {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) : Prop :=
  let Q := csampQ β ε N
  let W := csampW β ε N
  let M₀ := csampM0 β ε N
  let gap := Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))
  let nc : ℤ := (calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)
  (∀ (i : Fin ng) (k : Fin (dimP β - 1) → ℤ), k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      gap ≤ distZ (cupRow (nc • k) (vel i))) ∧
  (∀ (i : Fin ng) (r : ℕ), clocDisc β g₀ ε N i r →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
        gap ≤ distZ (csampRowW β c M₀ (r * W + csampU0 β ε N) k (vel i))) ∧
  (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
      gap ≤ distZ (csampRowW β c M₀ (csampR β ε N) k (vel g₀)) ∧
      gap ≤ distZ (csampRowW β c M₀ (csampRstar β ε N) k (vel g₀))) ∧
  (∀ (i : Fin ng) (r : ℕ), clocDisc β g₀ ε N i r →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (csampRowW β c M₀ (r * W + csampU0 β ε N) k (vel i) +
          csampRowW β c M₀ (csampRstar β ε N) ℓ (vel g₀))) ∧
  (∀ (i : Fin ng) (k : Fin (dimP β - 1) → ℤ), k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (cupRow (nc • k) (vel i) +
          csampRowW β c M₀ (csampRstar β ε N) ℓ (vel g₀)))

/-- `c:pisot-affine` for one copy of an argument `v(t)` with the velocity `v_i`, case (P):
`‖p_b(v(t)/c) − p_b(v(0)/c) − w_b v_i t‖ ≤ N^{-5}` for `|t| ≤ 3T`, `0 ≤ b ≤ M_0`, together
with the integrality `v(t) ∈ ℤ_{≥0}`. -/
def CLocAffine (ε N : ℝ) (vel : Fin (dimP β - 1) → ℝ) (arg : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) →
    (∃ n : ℕ, arg t = n) ∧
    ∀ b : ℕ, b ≤ csampM0 β ε N → ∀ m : Fin (dimP β),
      distZ (csampPt β (c : ℝ) b (arg t) m - csampPt β (c : ℝ) b (arg 0) m -
          csampWv β c (csampM0 β ε N) b vel m * t) ≤ N ^ (-5 : ℝ)

variable {c}

/-- The Fourier condition of the domination: a probability on the torus whose nonconstant
character means through `Q^{η_*}` are at most `C_F Q^{-5}` (as `CSampFourierGood`). -/
def CLocFourierGood (CF ε N : ℝ) (ν : Measure (UnitAddTorus (Fin (dimP β)))) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
      ‖∫ x, mFourier k x ∂ν‖ ≤ CF * csampQ β ε N ^ (-5 : ℝ)

variable (c)

/-- The hypotheses of Lemma `c:pisot-lower-elimination` (case (P)) for a finite data measure
`mass` on configurations `ω ∈ Ω` (velocities `vel ω` of the groups and arguments `arg ω κ` of
the copies `κ`, of group `grp κ`, with the distinguished copy `κ₀` in the distinguished group):
bounded mass; on data of positive mass the slope tests and, for every copy, integrality and
`c:pisot-affine`; and, for every non-distinguished copy of the distinguished group, the law of
its offset `α_*(v_κ(0) − v_{κ₀}(0))` at `R_*` (`α_* = q_{R_*}`) is dominated on Borel events by
`C_dom` times a Fourier-good probability plus `C₁ Q^{-1}`. -/
structure CLocLowerHyp {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (κ₀ : Cp) (massBound Cdom C₁ CF ε N : ℝ) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ) (arg : Ω → Cp → ℤ → ℝ) : Prop where
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_le : ∑ ω, mass ω ≤ massBound
  slope : ∀ ω, 0 < mass ω → CLocSlopeTests c g₀ ε N (vel ω)
  affine : ∀ ω, 0 < mass ω → ∀ κ, CLocAffine c ε N (vel ω (grp κ)) (arg ω κ)
  offset : ∀ κ, grp κ = g₀ → κ ≠ κ₀ →
    ∃ ν : Measure (UnitAddTorus (Fin (dimP β))), CLocFourierGood CF ε N ν ∧
      ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
        ∑ ω, mass ω * S.indicator 1
            (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N) (arg ω κ 0 - arg ω κ₀ 0))) ≤
          Cdom * (ν S).toReal + C₁ * (csampQ β ε N) ^ (-1 : ℝ)

/-- The integrated absolute lower mean `∑_ω mass(ω) |𝔼_{t ∈ [T]} ∏_κ F_κ(v_κ(t))|`. -/
def clocLowerMean {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ) (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng) (F : Cp → CLocFactors nτ)
    {Ω : Type} [Fintype Ω] (mass : Ω → ℝ) (arg : Ω → Cp → ℤ → ℝ) : ℝ :=
  ∑ ω, mass ω * ‖cupMean (csampT β ε N) fun t =>
    ∏ κ, clocLowerValue c g₀ ε N τ D₁ L (grp κ) (F κ) (arg ω κ t)‖

variable (β)

/-- Paper: c:pisot-lower-elimination (with c:pisot-affine and c:pisot-lower-elimination), case (P),
scalar retained digit characters. For `c ∈ ℚ(β)`, `c > 0`, there is `ε₀ > 0` such that for every
`0 < ε < ε₀`, every fixed shape (groups `g ∈ {1,2}` with the distinguished group `g₀`, a finite
set of copies with their groups and the distinguished copy `κ₀ ∈ g₀`, the fixed translates `τ`
of the central factor, the denominator `D_1` with `D_1 c ∈ 𝒪`, and the constants of the mass
and of the domination) there are `C, c₁ > 0, N₀` such that for `N ≥ N₀`, every `L ≤ A_1 W`,
every data measure satisfying the hypotheses (`CLocLowerHyp`) and all lower factors bounded by
one, the integrated absolute lower mean is at most `C Q^{-c₁ ‖D θ_{κ₀}‖²}`. -/
def CLocLowerElimStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
        (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
      ∀ (nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
      ∀ (massBound Cdom C₁ CF : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            CLocLowerHyp c g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
            ∀ F : Cp → CLocFactors nτ, (∀ κ, (F κ).Bounded) →
              clocLowerMean c g₀ ε N τ D₁ L grp F mass arg ≤
                C * csampQ β ε N ^ (-(c₁ * distZ ((resonanceD β : ℝ) * (F κ₀).θ) ^ 2))

/-! ### The local theorem -/

variable {β}

/-- The number `m − H` of upper labels `b = (r + 1)W`, `H < r ≤ m`, of one group. -/
def clocUpperCount (sh : CSampLocalShape β) (ε N : ℝ) : ℕ :=
  csampUpperCount β sh.Lstar ε N - csampH β ε N

/-- The upper label `(i, k)` is `b = (r + 1)W` with `r = H + 1 + k` in group `i`. -/
def clocUpperB (ε N : ℝ) (k : ℕ) : ℕ := (csampH β ε N + 1 + k + 1) * csampW β ε N

/-- The upper coordinate `q_b(1) = β^{-b} ω_c` of the label `(i, k)`. -/
def clocUpperV (ε N : ℝ) {ng n : ℕ} (b : Fin ng × Fin n) : Fin (dimP β) → ℝ :=
  csampPt β (c : ℝ) (clocUpperB (β := β) ε N b.2) 1

variable (β)

/-- Paper: c:pisot-local (Theorem "Four-test local theorem for Pisot words"), case (P),
scalar digit characters. Fix `c ∈ ℚ(β)`, `c > 0`, the shape `sh` (degree `s`, groups, copies,
root exponent, `L_* > 2 + ν^{-1}`, the constants of the tests), the twist degree `d₀`, and the
fixed translates `τ` and the denominator `D_1` (`D_1 c ∈ 𝒪`) of the central factor. For
sufficiently small fixed `ε > 0` there are `C, c₄ > 0, N₀` such that for `N ≥ N₀`, every data
measure satisfying the four tests (`PisotLocalHypotheses`), every real polynomial twist of
degree `≤ d₀`, arbitrary bounded grid functions of denominator `⌈Q^{10}⌉` at the upper
coordinates `q_b(z) = β^{-b} z ω_c`, `b = (r + 1)W`, `H < r ≤ m` (per group and copy), and
arbitrary lower factors bounded by one (`clocLowerValue`, with `L ≤ A_1 W`), the integrated
absolute `(x,t)`-mean of the product is `O(Q^{-c₄ ‖D θ_{j_*}‖²})`, where `θ_{j_*}` is the
retained frequency of the distinguished copy `j_*` of the distinguished group. The twist and
the upper factors may depend on the datum. -/
def CLocLocalStatement : Prop :=
  ∀ c : Fld β, 0 < (c : ℝ) → ∀ (sh : CSampLocalShape β) (d₀ nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ),
    1 ≤ D₁ → IsIntegral ℤ ((D₁ : Fld β) * c) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c₄ N₀ : ℝ), 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : CSampLocalData sh, PisotLocalHypotheses c sh ε N data →
        ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS →
            (Fin (dimP β) → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → CLocFactors nτ, (∀ i j, (F i j).Bounded) →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (clocUpperV c ε N) (f ι)
                (fun i j => clocLowerValue c sh.g₀ ε N τ D₁ L i (F i j))‖ ≤
            C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) * (F sh.g₀ sh.jstar).θ) ^ 2))

end GelfondSarnak.PisotNumeration
