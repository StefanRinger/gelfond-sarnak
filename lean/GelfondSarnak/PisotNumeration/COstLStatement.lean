import GelfondSarnak.PisotNumeration.COstCStatement
import GelfondSarnak.PisotNumeration.CUpStatement

/-!
# The four-test Ostrowski local estimate: statements

Paper, Appendix `pisot.tex`, Theorem `c:ostrowski-local` ("Four-test Ostrowski local
estimate"), with its general retained-cube interface `c:ostrowski-lower-bound`.

This file contains only definitions:

* the scale `Q = N^ε`, `H = ⌈log_Q N⌉ = ⌈1/ε⌉`, `m = ⌈L_* log_Q N⌉ = ⌈L_*/ε⌉`, the indices
  `h_r` (first index with `q_{h_r} ≥ Q^r`), `T = ⌈Q^{10000}⌉` (as in c:ostrowski-directions);
* the lower words `[h_{r−1}, h_r)`, `1 ≤ r ≤ H` (`h_0 = 0`), read from the circle point `α v`;
  for integers `v ≥ 0` these are the Ostrowski digits of `v` (`cost_circDigit_alpha`);
* the lower factor of one copy (`costlLowerValue`): arbitrary bounded functions of the discarded
  lower words (all words `[h_{r−1}, h_r)`, `2 ≤ r ≤ H`, and, in the groups `i ≠ g`, also the first
  word `[0, h_1)`), times, in the distinguished group `g`, the retained first-prefix character
  `e(θ Z_{h_1}(α v))`;
* `OstrowskiLocalHypotheses`: the four tests of the theorem for a finite data measure;
* `COstLocalStatement`: Theorem `c:ostrowski-local`;
* `COstLLowerHyp`, `COstLowerElimStatement`: the lower elimination of the proof (data measure on
  configurations of copies, as produced by `c:upper-tree`);
* `COstLowerBoundStatement`: the estimate `c:ostrowski-lower-bound`
  `𝓛^{2^J} ≪ σ + σ^{−2J} 𝒜(c)` for one configuration, without `c:ostrowski-density`.

## Deviations from the paper (generalizations)

* The retained frequency is arbitrary per group and copy (`θ_{ij}`); the paper's
  `(−1)^{i−1} θ_j` is a special case, and only the distinguished group `g` carries a retained
  character (in the other groups the first window is discarded, so its character is one of the
  arbitrary bounded functions of the first word).
* The lower words and first-prefix characters are read at `α v` for real arguments `v`; for
  integers `v ≥ 0` this is the paper's reading.
* The number `ng` of groups and the distinguished group `g₀` are arbitrary (the paper has
  `g ∈ {1, 2}`, `g` the last group).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

/-! ### The scale -/

/-- `Q = N^ε`. -/
def costlQ (ε N : ℝ) : ℝ := N ^ ε

/-- `H = ⌈log_Q N⌉`, which is `⌈1/ε⌉` for `Q = N^ε`, `N > 1`. -/
def costlH (ε : ℝ) : ℕ := ⌈1 / ε⌉₊

/-- The number of upper labels `m = ⌈L_* log_Q N⌉`, which is `⌈L_*/ε⌉` for `Q = N^ε`, `N > 1`. -/
def costlM (Lstar ε : ℝ) : ℕ := ⌈Lstar / ε⌉₊

/-- `h_r`, the first index with `q_{h_r} ≥ Q^r` (so `h_0 = 0`). -/
def costlh (a : ℕ → ℕ) (ε N : ℝ) (r : ℕ) : ℕ := costcFirst a (costlQ ε N ^ r)

/-- `T = ⌈Q^{10000}⌉`. -/
def costlT (ε N : ℝ) : ℕ := costcT (costlQ ε N)

/-! ### Words, discarded windows and lower factors -/

/-- The word `d_{lo}(x) ⋯ d_{hi−1}(x)` of the circle digits of `x` on `[lo, hi)`. -/
def costlWord (a : ℕ → ℕ) (lo hi : ℕ) (x : ℝ) : List ℕ :=
  (List.range (hi - lo)).map fun j => circDigit a (lo + j) x

/-- The lower window `[h_{r−1}, h_r)` of the circle point `x` (`r ≥ 1`). -/
def costlWin (a : ℕ → ℕ) (ε N : ℝ) (r : ℕ) (x : ℝ) : List ℕ :=
  costlWord a (costlh a ε N (r - 1)) (costlh a ε N r) x

/-- The discarded windows `r` of group `i`: `2 ≤ r ≤ H`, and also the first window `r = 1`
when `i` is not the distinguished group. -/
def costlDisc {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) (i : Fin ng) : Finset ℕ :=
  (Icc 1 (costlH ε)).filter fun r => ¬ (i = g₀ ∧ r = 1)

/-- The slots of the lower elimination: the discarded windows `(i, r)` of all groups. -/
def costlSlots {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) : Finset (Fin ng × ℕ) :=
  (univ ×ˢ Icc 1 (costlH ε)).filter fun s => ¬ (s.1 = g₀ ∧ s.2 = 1)

/-- The number `J` of directions of the lower elimination (one per slot). -/
def costlJ {ng : ℕ} (g₀ : Fin ng) (ε : ℝ) : ℕ := (costlSlots g₀ ε).card

/-- The lower factors of one copy: a function `disc r` of the word of every discarded window
`r` and the retained frequency `θ` (used only in the distinguished group). -/
structure COstLFactors where
  disc : ℕ → List ℕ → ℂ
  θ : ℝ

/-- The lower factors are bounded by one. -/
def COstLFactors.Bounded (F : COstLFactors) : Prop := ∀ r w, ‖F.disc r w‖ ≤ 1

/-- The lower factor of one copy of an argument `v` in group `i`: the discarded windows and, in
the distinguished group, the retained first-prefix character `e(θ Z_{h_1}(α v))`. -/
def costlLowerValue (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    (F : COstLFactors) (v : ℝ) : ℂ :=
  (∏ r ∈ costlDisc g₀ ε i, F.disc r (costlWin a ε N r (alpha a * v))) *
    (if i = g₀ then eR (F.θ * (costcZ a (costlh a ε N 1) (alpha a * v) : ℝ)) else 1)

/-! ### The lower elimination -/

/-- Test 2 for one argument `t ↦ v(t)` with velocity `v_i`:
`‖α(v(t) − v(0)) − t v_i‖ ≤ N^{-4}` for `|t| ≤ 3T`. -/
def COstLAffine (a : ℕ → ℕ) (ε N vel : ℝ) (arg : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (costlT ε N : ℝ) →
    distZ (alpha a * (arg t - arg 0) - t * vel) ≤ N ^ (-4 : ℝ)

/-- The hypotheses of the lower elimination for a finite data measure `mass` on configurations
`ω ∈ Ω` (velocities `vel ω` of the groups and arguments `arg ω κ` of the copies `κ`, of group
`grp κ`, with the distinguished copy `κ₀` in the distinguished group): bounded mass; on data of
positive mass the direction tests of c:ostrowski-directions and test 2 for every copy; and, for
every other copy of the distinguished group, arc bounds `O(|I| + Q^{-3})` for its offset
`α(v_κ(0) − v_{κ₀}(0))` (test 4). -/
structure COstLLowerHyp (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (κ₀ : Cp) (massBound C₁ ε N : ℝ) {Ω : Type} [Fintype Ω]
    (mass : Ω → ℝ) (vel : Ω → Fin ng → ℝ) (arg : Ω → Cp → ℤ → ℝ) : Prop where
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_le : ∑ ω, mass ω ≤ massBound
  dir : ∀ ω, 0 < mass ω → DirTests a (costlQ ε N) (costlH ε) (vel ω) g₀
  affine : ∀ ω, 0 < mass ω → ∀ κ, COstLAffine a ε N (vel ω (grp κ)) (arg ω κ)
  offset : ∀ κ, grp κ = g₀ → κ ≠ κ₀ → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
    ∑ ω, mass ω * (if Int.fract (alpha a * (arg ω κ 0 - arg ω κ₀ 0) - b) < ℓ then 1 else 0) ≤
      C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ))

/-- The integrated absolute lower mean `∑_ω mass(ω) |𝔼_{t ∈ [T]} ∏_κ F_κ(v_κ(t))|`. -/
def costlLowerMean (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {Cp : Type} [Fintype Cp]
    (grp : Cp → Fin ng) (F : Cp → COstLFactors) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (arg : Ω → Cp → ℤ → ℝ) : ℝ :=
  ∑ ω, mass ω * ‖cupMean (costlT ε N) fun t =>
    ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg ω κ t)‖

/-- The lower elimination of the proof of c:ostrowski-local (under c:ostrowski-density): for
sufficiently small `ε`, every shape of copies and all constants of the mass and the arc bounds,
the integrated absolute lower mean is `O(Q^{-c ‖d_α θ_{κ₀}‖²})`. -/
def COstLowerElimStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ) (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp] (grp : Cp → Fin ng)
        (κ₀ : Cp), grp κ₀ = g₀ → ∀ (massBound C₁ : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            COstLLowerHyp a g₀ grp κ₀ massBound C₁ ε N mass vel arg →
            ∀ F : Cp → COstLFactors, (∀ κ, (F κ).Bounded) →
              costlLowerMean a g₀ ε N grp F mass arg ≤
                C * costlQ ε N ^ (-(c₁ * distZ ((dAlpha a A : ℝ) * (F κ₀).θ) ^ 2))

/-- Paper: c:ostrowski-lower-bound. Without c:ostrowski-density: for one configuration of
copies satisfying the direction tests and test 2, and every enumeration `e : Fin r → Cp` of the
copies of the distinguished group with `e 0 = κ₀`, the last lower elimination, with the fixed
number `J` of directions (one per discarded window), satisfies
`𝓛^{2^J} ≤ C (σ + σ^{−2J} 𝒜(c))` for `Q^{-1/10} ≤ σ ≤ 1`, where `𝒜(c)` is the retained
first-window cube of c:ostrowski-cube (cube dimension `J + 1`) with the offsets
`c_j = α(v_{e j}(0) − v_{κ₀}(0))` and the frequencies `θ_{e j}`. -/
def COstLowerBoundStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (ng : ℕ) (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp] (grp : Cp → Fin ng)
      (κ₀ : Cp), ∃ (C N₀ : ℝ), ∀ N : ℝ, N₀ ≤ N →
      ∀ (vel : Fin ng → ℝ) (arg : Cp → ℤ → ℝ),
        DirTests a (costlQ ε N) (costlH ε) vel g₀ →
        (∀ κ, COstLAffine a ε N (vel (grp κ)) (arg κ)) →
        ∀ F : Cp → COstLFactors, (∀ κ, (F κ).Bounded) →
        ∀ (r : ℕ) (hr : 1 ≤ r) (e : Fin r → Cp), Function.Injective e →
          (∀ j, grp (e j) = g₀) → (∀ κ, grp κ = g₀ → ∃ j, e j = κ) → e ⟨0, hr⟩ = κ₀ →
        ∀ σ : ℝ, costlQ ε N ^ (-(1 / 10) : ℝ) ≤ σ → σ ≤ 1 →
          ‖cupMean (costlT ε N) (fun t =>
              ∏ κ, costlLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
            C * (σ + σ ^ (-(2 * (costlJ g₀ ε : ℤ))) *
              costcCubeA a (costlh a ε N 1) (fun j => (F (e j)).θ)
                (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε))

/-! ### The local theorem -/

/-- The fixed shape of c:ostrowski-local: degree `s ≥ 1`, `ng` groups with the distinguished
group `g₀` (the paper's `g`), `|S| = nS` copies with the distinguished copy `j_*`, the root
exponent `0 < υ ≤ 1/10` of c:upper-root, `L_* > 2`, and the constants hidden in the paper's
`O(·)`: the data mass bound, the failure mass `O(Q^{-1})` of test 3 and the arc constant of
test 4. -/
structure COstLShape where
  s : ℕ
  s_pos : 1 ≤ s
  ng : ℕ
  g₀ : Fin ng
  nS : ℕ
  jstar : Fin nS
  υ : ℝ
  υ_pos : 0 < υ
  υ_le : υ ≤ 1 / 10
  Lstar : ℝ
  Lstar_gt : 2 < Lstar
  massBound : ℝ
  slopeBound : ℝ
  C₁ : ℝ

/-- One datum: degree-`s` polynomials `R_ij` with common leading coefficient `C_i` in group `i`,
the integer step `u_0 > 0` and the velocities `v_i` (points of `𝕋`, as reals). -/
structure COstLDatum (sh : COstLShape) where
  P : Fin sh.ng → Fin sh.nS → Polynomial ℝ
  lead : Fin sh.ng → ℝ
  degree_eq : ∀ i j, (P i j).natDegree = sh.s
  lead_eq : ∀ i j, (P i j).leadingCoeff = lead i
  step : ℕ
  step_pos : 1 ≤ step
  vel : Fin sh.ng → ℝ

/-- A finite nonnegative measure on data ("data of bounded mass"). -/
structure COstLData (sh : COstLShape) where
  count : ℕ
  mass : Fin count → ℝ
  mass_nonneg : ∀ ι, 0 ≤ mass ι
  datum : Fin count → COstLDatum sh

variable (a : ℕ → ℕ) (sh : COstLShape) (ε N : ℝ)

/-- The number `m − H` of upper labels `H < r ≤ m` of one group. -/
def costlUpperCount : ℕ := costlM sh.Lstar ε - costlH ε

/-- The upper coordinate `P_{h_r}(1) = b_{h_r}` of the label `(i, k)`, `r = H + 1 + k`. -/
def costlUpperV {n : ℕ} (b : Fin sh.ng × Fin n) : Fin 2 → ℝ :=
  bvec a (costlh a ε N (costlH ε + 1 + b.2))

/-- Test 1, c:upper-root at the upper coordinates: `‖C_i (k·b_{h_r}) + l α C_g‖ ≥ N^{-1/2}` for
`H < r ≤ m`, `|k|, |l| ≤ N^υ`, `l ≠ 0`. -/
def COstLRootTest (D : COstLDatum sh) : Prop :=
  ∀ (i : Fin sh.ng) (r : ℕ), costlH ε < r → r ≤ costlM sh.Lstar ε →
    CUpRootTest sh.s 1 N sh.υ (fun m => D.lead i * bvec a (costlh a ε N r) m)
      (fun _ : Fin 1 => D.lead sh.g₀ * alpha a)

/-- Test 2: `‖α(R_ij(z + u_0 t) − R_ij(z)) − t v_i‖ ≤ N^{-4}` for all integers `|z| ≤ 2N²`,
`|t| ≤ 3T`. -/
def COstLAffineTest (D : COstLDatum sh) : Prop :=
  ∀ (i : Fin sh.ng) (j : Fin sh.nS) (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
    |(t : ℝ)| ≤ 3 * (costlT ε N : ℝ) →
      distZ (alpha a * ((D.P i j).eval ((z : ℝ) + (D.step : ℝ) * t) - (D.P i j).eval (z : ℝ)) -
        t * D.vel i) ≤ N ^ (-4 : ℝ)

/-- The original (unconditioned) mass of the arc `{y : {y − b} < ℓ}` under the law of the offset
`α(R_gj(x) − R_gj_*(x))`, with the data measure and a uniform `x ∈ [⌊N²⌋]`. -/
def costlOffsetMass (data : COstLData sh) (j : Fin sh.nS) (b ℓ : ℝ) : ℝ :=
  ∑ ι : Fin data.count, data.mass ι *
    cupRealMean ⌊N ^ 2⌋₊ (fun x => if Int.fract (alpha a *
      (((data.datum ι).P sh.g₀ j).eval (x : ℝ) - ((data.datum ι).P sh.g₀ sh.jstar).eval (x : ℝ)) -
        b) < ℓ then 1 else 0)

/-- Paper: c:ostrowski-local, the four tests for one finite data measure at the scale `N`:
bounded mass; on every datum of positive mass test 1 (c:upper-root) and test 2; the tests of
c:ostrowski-directions (test 3) outside a data set of mass at most `slopeBound · Q^{-1}`; and
test 4: for `j ≠ j_*` the original offsets have mass `≤ C₁ (|I| + Q^{-3})` on every arc `I`.
The lower and upper factors and the twist are not data of the hypotheses: the theorem allows
arbitrary ones. -/
structure OstrowskiLocalHypotheses (data : COstLData sh) : Prop where
  mass_le : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound
  root : ∀ ι, 0 < data.mass ι → COstLRootTest a sh ε N (data.datum ι)
  affine : ∀ ι, 0 < data.mass ι → COstLAffineTest a sh ε N (data.datum ι)
  dir : ∃ bad : Finset (Fin data.count),
    ∑ ι ∈ bad, data.mass ι ≤ sh.slopeBound * costlQ ε N ^ (-1 : ℝ) ∧
    ∀ ι, 0 < data.mass ι → ι ∉ bad →
      DirTests a (costlQ ε N) (costlH ε) (data.datum ι).vel sh.g₀
  offset : ∀ j : Fin sh.nS, j ≠ sh.jstar → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
    costlOffsetMass a sh N data j b ℓ ≤ sh.C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ))

/-- Paper: c:ostrowski-local (Theorem "Four-test Ostrowski local estimate"). Assume
c:ostrowski-density. Fix the shape `sh` (degree `s`, groups, copies, `j_*`, `L_* > 2`, the
constants of the tests) and the twist degree `d₀`. For sufficiently small fixed `ε > 0` there
are `C, c > 0, N₀` such that for `N ≥ N₀`, every data measure satisfying the four tests, every
real polynomial twist of degree `≤ d₀`, arbitrary bounded grid functions of denominator
`⌈Q^5⌉` at `P_{h_r}(v)`, `H < r ≤ m` (per group and copy), and arbitrary bounded functions of
the discarded lower words with the retained first-prefix characters, the integrated absolute
`(x,t)`-mean of the product with the twist is `O(Q^{-c ‖d_α θ_{j_*}‖²})`, `θ_{j_*}` the retained
frequency of the distinguished copy of the distinguished group. The twist and the upper factors
may depend on the datum. -/
def COstLocalStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A → ∀ (sh : COstLShape) (d₀ : ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c N₀ : ℝ), 0 < c ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : COstLData sh, OstrowskiLocalHypotheses a sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS →
            (Fin 2 → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → COstLFactors, (∀ i j, (F i j).Bounded) →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
                (fun i j => costlLowerValue a sh.g₀ ε N i (F i j))‖ ≤
            C * costlQ ε N ^ (-(c * distZ ((dAlpha a A : ℝ) * (F sh.g₀ sh.jstar).θ) ^ 2))

end GelfondSarnak.PisotNumeration.COst
