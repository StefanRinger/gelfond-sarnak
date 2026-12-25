import GelfondSarnak.PisotNumeration.CNegLowHyp
import GelfondSarnak.PisotNumeration.CFLocStatement

/-!
# A retained window on the negative side: statements

Paper, Appendix `pisot.tex`, Section `c:full-finite-state`, Lemma `c:negative-window`
("A retained window on the negative side"): in case (B) (`e_i(v)`, `i ∈ ℤ`, `c = 1`) the centred
finite-state conclusion of Theorem `c:pisot-local` (with Lemma `c:pisot-lower-elimination` in the
centred finite-state case and Theorem `c:matrix-cube`) remains valid when the retained window is

`[K_-, K_- + W)`, `K_- = −W ⌈log_Q N/(5ν)⌉`, `R_{*,-} = K_- + ⌊W/2⌋`, `R_- = K_- + 2W`.

All other ordinary windows on both sides are discarded.

This file contains only definitions.

## Conventions

* `m_- = ⌈log_Q N/(5ν)⌉` (`cxfnwM`), `|K_-| = W m_-` (`cxfnwK`). The retained window is the
  negative window `[−(r+1)W, −rW)` with `r = m_- − 1` (`cxfnwR`); its word (high first) is the
  word of `v β^{|K_-|}` on `[0, W)` (`cxfnwWord`, equal to `cnegNegWord β v (m_- − 1) W`).
* Heights are signed; a negative height `−j` is written by its depth `j : ℕ` as:
  the torus point `p_{−j}(z) = (−β^j z, 0)` is `cnegPt β j z` and `w_{−j} = N_β^{M₀} A^j B` is
  `cnegW β M₀ j`. The top level of the retained cube is `R_- = K_- + 2W`, of depth
  `|K_-| − 2W` (`cxfnwTop`); the target level is `R_{*,-}`, of depth `|K_-| − ⌊W/2⌋`
  (`cxfnwStar`).
* The discarded windows (`cxfnwLowerValue`): all positive windows `[rW − W, rW)`, `A_1 < r ≤ H`,
  of every group (`cxfnwPosSet`), all negative windows `[−(r+1)W, −rW)`, `A_1 ≤ r < H_-`, of
  every group except the retained one in the distinguished group (`cxfnwNegSet`), and the
  central block `[−A_1 W, A_1 W)` of finitely many fixed translates `v + τ_a`.
* The retained factor of a copy of the distinguished group is an optional transition entry of a
  fixed low-first machine `Nm` with a frame `Fr` (`c:frames`), read on the letters (low first)
  of the retained window, exactly as in `CFLocStatement.lean`; the distinguished copy carries a
  centred entry (`c:frame-projection`).
* The slope tests (`CXFnwSlopeTests`) are those of `c:pisot-separation` with the new target
  `R_{*,-}`: besides the central rows and all rows of the discarded windows, the rows of
  `w_{R_-} v_g`, `w_{R_{*,-}} v_g` and the mixed rows `k w_{h+u_0} v_i + ℓ w_{R_{*,-}} v_g` of
  every discarded window on both sides ("new nonzero mixed rows on opposite sides") and of the
  central block.

## Deviations

* As, the central factor does not read the integer remainder; it reads the
  central words of fixed translates `v + τ_a` (as in the case-(P) centred statement).
* The paper's lemma states the whole local theorem and its arithmetic realization; the
  arithmetic realization (the sampling, with the root and slope tests at the negative height)
  is in `PisotNumeration/CXFnbFinal.lean`; the nonvanishing of the new rows is `CXFnwSepOppStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory UnitAddTorus Matrix

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-! ### The negative retained window -/

/-- Paper, c:negative-window: `m_- = ⌈log_Q N/(5ν)⌉`. -/
def cxfnwM (ε N : ℝ) : ℕ := ⌈Real.logb (csampQ β ε N) N / (5 * csampNu β)⌉₊

/-- Paper, c:negative-window: `|K_-| = W m_-`, `K_- = −W ⌈log_Q N/(5ν)⌉`. -/
def cxfnwK (ε N : ℝ) : ℕ := csampW β ε N * cxfnwM β ε N

/-- The index `r = m_- − 1` of the retained window `[K_-, K_- + W) = [−(r+1)W, −rW)`. -/
def cxfnwR (ε N : ℝ) : ℕ := cxfnwM β ε N - 1

/-- The depth `|K_-| − 2W` of the top level `R_- = K_- + 2W` of the retained cube. -/
def cxfnwTop (ε N : ℝ) : ℕ := cxfnwK β ε N - 2 * csampW β ε N

/-- The depth `|K_-| − ⌊W/2⌋` of the target level `R_{*,-} = K_- + ⌊W/2⌋`. -/
def cxfnwStar (ε N : ℝ) : ℕ := cxfnwK β ε N - csampW β ε N / 2

/-- The word `e_{K_-+W−1}(v) ⋯ e_{K_-}(v)` of the retained window, high first: the word of
`v β^{|K_-|}` on `[0, W)`. -/
def cxfnwWord (ε N v : ℝ) : List ℕ :=
  clocWord β (v * β ^ cxfnwK β ε N) (csampW β ε N) (csampW β ε N)

/-- The positive discarded windows `[rW − W, rW)`, `A_1 < r ≤ H` (all of them, every group). -/
def cxfnwPosSet (ε N : ℝ) : Finset ℕ := Finset.Ioc (csampA1 β) (csampH β ε N)

open Classical in
/-- The negative discarded windows `[−(r+1)W, −rW)`, `A_1 ≤ r < H_-`, of group `i`: all of them
except the retained window `r = m_- − 1` of the distinguished group. -/
def cxfnwNegSet {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) : Finset ℕ :=
  (cnegNegSet β ε N).filter fun r => ¬ (i = g₀ ∧ r = cxfnwR β ε N)

/-! ### The lower factors -/

/-- The lower factors of one copy with a negative retained window: a function `disc r` of the
word of every positive discarded window, a function `ndisc r` of the word of every negative
discarded window, a central function `cent` of the central words `[−A_1 W, A_1 W)` of the fixed
translates, and an optional transition entry `ent` on the retained window (used only in the
distinguished group; `none` is the factor `1`). -/
structure CXFnwFactors (nτ : ℕ) (Q : Type) where
  disc : ℕ → List ℕ → ℂ
  ndisc : ℕ → List ℕ → ℂ
  cent : (Fin nτ → List ℕ) → ℂ
  ent : Option (CMatEntry Q)

/-- The discarded and central functions are bounded by one. -/
def CXFnwFactors.Bounded {nτ : ℕ} {Q : Type} (F : CXFnwFactors nτ Q) : Prop :=
  (∀ r w, ‖F.disc r w‖ ≤ 1) ∧ (∀ r w, ‖F.ndisc r w‖ ≤ 1) ∧ ∀ ws, ‖F.cent ws‖ ≤ 1

variable {β} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The retained entry factor of an argument `v`: the value of the optional transition entry on
the letters (low first) of the negative retained window `[K_-, K_- + W)` of `v`. -/
def cxfnwEntry (Fr : PisotFrame Nm β) (ε N : ℝ) (E : Option (CMatEntry Q)) (v : ℝ) : ℂ :=
  ((cmatFactor Fr E (cmatLetters β (cxfnwWord β ε N v)) : ℝ) : ℂ)

/-- The lower factor of one copy of an argument `v` in group `i` with the negative retained
window: the positive and negative discarded windows, the central factor of the translates and,
in the distinguished group, the retained transition entry. -/
def cxfnwLowerValue (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (i : Fin ng) (F : CXFnwFactors nτ Q) (v : ℝ) : ℂ :=
  (∏ r ∈ cxfnwPosSet β ε N, F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))) *
    (∏ r ∈ cxfnwNegSet β g₀ ε N i, F.ndisc r (cnegNegWord β v r (csampW β ε N))) *
    F.cent (fun a => cnegCentWord β ε N (v + (τ a : ℝ))) *
    (if i = g₀ then cxfnwEntry Fr ε N F.ent v else 1)

/-- The integrated absolute lower mean `∑_ω mass(ω) |𝔼_{t ∈ [T]} ∏_κ F_κ(v_κ(t))|` with the
negative retained window. -/
def cxfnwLowerMean (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (F : Cp → CXFnwFactors nτ Q) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (arg : Ω → Cp → ℤ → ℝ) : ℝ :=
  ∑ ω, mass ω * ‖cupMean (csampT β ε N) fun t =>
    ∏ κ, cxfnwLowerValue Fr g₀ ε N τ (grp κ) (F κ) (arg ω κ t)‖

/-! ### The tests -/

variable (β) in
/-- The slope tests with the negative target `R_{*,-}` (Paper, the slope tests after
c:pisot-separation, as modified in the proof of c:negative-window): the following integral
forms in the velocities have distance at least `Q^{-10dF_1}` from `ℤ`:
(a) all nonzero rows of `w_c v_i` through `Q^{F_1}`;
(b) all nonzero rows of `w_{h+u_0} v_i` through `Q^{200d}` for every positive window
  (`h = rW`, `A_1 < r ≤ H`) and every negative window (`h = −rW`, `A_1 ≤ r < H_-`);
(c) all nonzero rows of `w_{R_-} v_g` and `w_{R_{*,-}} v_g` through `Q^{200d}`;
(d) the mixed rows `k w_{h+u_0} v_i + ℓ w_{R_{*,-}} v_g` for every positive discarded window
  (opposite sides) and every negative discarded window (same side), `k` in the range of
  c:pisot-separation (2) and `0 < |ℓ| ≤ Q^{η_*}`;
(e) the mixed rows `k w_c v_i + ℓ w_{R_{*,-}} v_g`, `0 < |k| ≤ Q^{F_1}`, `0 < |ℓ| ≤ Q^{η_*}`. -/
def CXFnwSlopeTests {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (vel : Fin ng → Fin (dimP β - 1) → ℝ) : Prop :=
  let Q := csampQ β ε N
  let W := csampW β ε N
  let M₀ := csampM0 β ε N
  let gap := Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))
  let nc : ℤ := (calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)
  (∀ (i : Fin ng) (k : Fin (dimP β - 1) → ℤ), k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      gap ≤ distZ (cupRow (nc • k) (vel i))) ∧
  (∀ (i : Fin ng) (r : ℕ), r ∈ cxfnwPosSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
        gap ≤ distZ (csampRowW β (1 : Fld β) M₀ (r * W + csampU0 β ε N) k (vel i))) ∧
  (∀ (i : Fin ng) (r : ℕ), r ∈ cnegNegSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
        gap ≤ distZ (cnegRowW β M₀ (r * W - csampU0 β ε N) k (vel i))) ∧
  (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
      gap ≤ distZ (cnegRowW β M₀ (cxfnwTop β ε N) k (vel g₀)) ∧
      gap ≤ distZ (cnegRowW β M₀ (cxfnwStar β ε N) k (vel g₀))) ∧
  (∀ (i : Fin ng) (r : ℕ), r ∈ cxfnwPosSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (csampRowW β (1 : Fld β) M₀ (r * W + csampU0 β ε N) k (vel i) +
          cnegRowW β M₀ (cxfnwStar β ε N) ℓ (vel g₀))) ∧
  (∀ (i : Fin ng) (r : ℕ), r ∈ cxfnwNegSet β g₀ ε N i →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (cnegRowW β M₀ (r * W - csampU0 β ε N) k (vel i) +
          cnegRowW β M₀ (cxfnwStar β ε N) ℓ (vel g₀))) ∧
  (∀ (i : Fin ng) (k : Fin (dimP β - 1) → ℤ), k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (cupRow (nc • k) (vel i) + cnegRowW β M₀ (cxfnwStar β ε N) ℓ (vel g₀)))

/-- The hypotheses of Lemma `c:pisot-lower-elimination` with the negative retained window
(Paper, c:negative-window, "Lower elimination"): bounded mass; on data of positive mass the
slope tests with the negative target, integrality and `c:pisot-affine` for `−H_- W ≤ b ≤ M_0`;
and, for every non-distinguished copy of the distinguished group, the law of its offset
`α_*(v_κ(0) − v_{κ₀}(0))` at the negative target level `R_{*,-}` is dominated on Borel events
by `C_dom` times a Fourier-good probability plus `C₁ Q^{-1}`. -/
structure CXFnwLowerHyp {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
    (κ₀ : Cp) (massBound Cdom C₁ CF ε N : ℝ) {Ω : Type} [Fintype Ω] (mass : Ω → ℝ)
    (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ) (arg : Ω → Cp → ℤ → ℝ) : Prop where
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_le : ∑ ω, mass ω ≤ massBound
  slope : ∀ ω, 0 < mass ω → CXFnwSlopeTests β g₀ ε N (vel ω)
  affine : ∀ ω, 0 < mass ω → ∀ κ, CLocAffine (1 : Fld β) ε N (vel ω (grp κ)) (arg ω κ)
  naffine : ∀ ω, 0 < mass ω → ∀ κ, CNegAffineV β ε N (vel ω (grp κ)) (arg ω κ)
  offset : ∀ κ, grp κ = g₀ → κ ≠ κ₀ →
    ∃ ν : Measure (UnitAddTorus (Fin (dimP β))), CLocFourierGood CF ε N ν ∧
      ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
        ∑ ω, mass ω * S.indicator 1
            (ctorProj (cnegPt β (cxfnwStar β ε N) (arg ω κ 0 - arg ω κ₀ 0))) ≤
          Cdom * (ν S).toReal + C₁ * (csampQ β ε N) ^ (-1 : ℝ)

/-! ### The lower elimination -/

variable (β) in
/-- Paper: c:negative-window ("Lower elimination"), i.e. Lemma c:pisot-lower-elimination in
the centred finite-state case with the negative retained window `[K_-, K_- + W)`, case (B)
(`c = 1`). For a fixed low-first machine `Nm` on the digits with a frame `Fr` there is
`ε₀ > 0` such that for every `0 < ε < ε₀` and every fixed shape (groups `g ∈ {1,2}` with the
distinguished group `g₀`, a finite set of copies with their groups and the distinguished copy
`κ₀ ∈ g₀`, the fixed translates `τ` of the central factor, and the constants of the mass and of
the domination) there are `C, c₁ > 0, N₀` such that for `N ≥ N₀`, every data measure satisfying
`CXFnwLowerHyp`, all discarded and central functions bounded by one, and admissible retained
entries (`CMatOptOK`, for the copies of `g₀`) with a centred entry at `κ₀`, the integrated
absolute lower mean is at most `C Q^{-c₁}`. -/
def CXFnwLowerElimStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (ng : ℕ), (ng = 1 ∨ ng = 2) → ∀ (g₀ : Fin ng) (Cp : Type) [Fintype Cp] [DecidableEq Cp]
        (grp : Cp → Fin ng) (κ₀ : Cp), grp κ₀ = g₀ →
      ∀ (nτ : ℕ) (τ : Fin nτ → ℕ) (massBound Cdom C₁ CF : ℝ),
        ∃ (C c₁ N₀ : ℝ), 0 < c₁ ∧ ∀ N : ℝ, N₀ ≤ N →
          ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (vel : Ω → Fin ng → Fin (dimP β - 1) → ℝ)
            (arg : Ω → Cp → ℤ → ℝ),
            CXFnwLowerHyp g₀ grp κ₀ massBound Cdom C₁ CF ε N mass vel arg →
            ∀ F : Cp → CXFnwFactors nτ Q, (∀ κ, (F κ).Bounded) →
            (∀ κ, grp κ = g₀ → CMatOptOK (β := β) Nm (F κ).ent) →
            ∀ E₀ : CMatEntry Q, (F κ₀).ent = some E₀ → E₀.centred = true →
              cxfnwLowerMean Fr g₀ ε N τ grp F mass arg ≤ C * csampQ β ε N ^ (-c₁)

/-- Paper: c:negative-window (lower elimination), as a proposition over all nonintegral
Pisot numbers, with Barge's weak finiteness as the only hypothesis. -/
def CXFnwLowerElimTheorem : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    CXFnwLowerElimStatement β

/-! ### The local theorem with the negative retained window -/

variable (sh : CSampLocalShape β) (ε N : ℝ)

/-- Test 1, `c:upper-root` with the negative target: at every positive upper label
`b = (r+1)W`, `H < r ≤ m`, and every negative upper label `b = −(r−1)W`, `H_- ≤ r ≤ m`, with the
physical target lift `α_* = β^{-R_{*,-}} ω` and `R_0 = 1`:
`‖k q_b(C_i) + ℓ α_*(C_g)‖ ≥ N^{-1/2}` for `|k| ≤ N^υ`, `0 < |ℓ| ≤ N^υ`. -/
def CXFnwRootTest (D : CSampLocalDatum sh) : Prop :=
  (∀ (i : Fin sh.ng) (r : ℕ), csampH β ε N < r → r ≤ csampUpperCount β sh.Lstar ε N →
    CUpRootTest sh.s 1 N sh.υ
      (fun m => D.lead i * csampPt β ((1 : Fld β) : ℝ) ((r + 1) * csampW β ε N) 1 m)
      (fun m => D.lead sh.g₀ * cnegPt β (cxfnwStar β ε N) 1 m)) ∧
  ∀ (i : Fin sh.ng) (r : ℕ), cnegHm β ε N ≤ r → r ≤ csampUpperCount β sh.Lstar ε N →
    CUpRootTest sh.s 1 N sh.υ (fun m => D.lead i * cnegUpV β ((r - 1) * csampW β ε N) m)
      (fun m => D.lead sh.g₀ * cnegPt β (cxfnwStar β ε N) 1 m)

/-- The original (unconditioned) mass of an event `S` under the law of the offset
`α_*(P_gj(x) − P_gj_*(x)) mod ℤ^d` at the negative target level. -/
def cxfnwOffsetMass (data : CSampLocalData sh) (j : Fin sh.nS)
    (S : Set (UnitAddTorus (Fin (dimP β)))) : ℝ :=
  ∑ ι : Fin data.count, data.mass ι *
    cupRealMean ⌊N ^ 2⌋₊ (fun x => S.indicator 1
      (ctorProj (cnegPt β (cxfnwStar β ε N)
        (((data.datum ι).P sh.g₀ j).eval (x : ℝ) -
          ((data.datum ι).P sh.g₀ sh.jstar).eval (x : ℝ)))))

/-- Paper: c:negative-window: the hypotheses of the four-test local theorem with the negative
retained window: bounded mass; on every datum of positive weight the root test with the
negative target and the integrality and affine tests at all heights `−H_- W ≤ b ≤ M_0`; the
slope tests with the negative target outside a data set of mass at most `slopeBound · Q^{-1}`;
and the original offset domination at the negative target level. -/
structure CXFnwLocalHyp (data : CSampLocalData sh) : Prop where
  mass_le : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound
  root : ∀ ι, 0 < data.mass ι → CXFnwRootTest sh ε N (data.datum ι)
  affine : ∀ ι, 0 < data.mass ι → CSampAffineTest (1 : Fld β) sh ε N (data.datum ι)
  naffine : ∀ ι, 0 < data.mass ι → CNegAffineTest sh ε N (data.datum ι)
  slope : ∃ bad : Finset (Fin data.count),
    ∑ ι ∈ bad, data.mass ι ≤ sh.slopeBound * (csampQ β ε N) ^ (-1 : ℝ) ∧
    ∀ ι, 0 < data.mass ι → ι ∉ bad → CXFnwSlopeTests β sh.g₀ ε N (data.datum ι).vel
  offset : ∀ j : Fin sh.nS, j ≠ sh.jstar →
    ∃ ν : Measure (UnitAddTorus (Fin (dimP β))), CSampFourierGood sh ε N ν ∧
      ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
        cxfnwOffsetMass sh ε N data j S ≤
          sh.Cdom * (ν S).toReal + sh.C₁ * (csampQ β ε N) ^ (-1 : ℝ)

variable (β) in
/-- Paper: c:negative-window, the centred finite-state conclusion of Theorem c:pisot-local
with the negative retained window `[K_-, K_- + W)`, case (B). Fix a low-first machine `Nm` on
the digits with a frame `Fr`, the shape `sh`, the twist degree `d₀` and the fixed translates
`τ` of the central factor. For sufficiently small fixed `ε > 0` there are `C, c₄ > 0, N₀` such
that for `N ≥ N₀`, every data measure satisfying `CXFnwLocalHyp`, every real polynomial twist of
degree `≤ d₀`, arbitrary bounded grid functions of denominator `⌈Q^{10}⌉` at the positive and
negative upper coordinates, arbitrary discarded and central lower functions bounded by one, and
admissible transition entries on the retained window of the distinguished group whose entry at
the distinguished copy `j_*` is centred, the integrated absolute `(x,t)`-mean of the product is
`O(Q^{-c₄})`. -/
def CXFnwLocalStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ (sh : CSampLocalShape β) (d₀ nτ : ℕ) (τ : Fin nτ → ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c₄ N₀ : ℝ), 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : CSampLocalData sh, CXFnwLocalHyp sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι)
                (fun i j => cxfnwLowerValue Fr sh.g₀ ε N τ i (F i j))‖ ≤
            C * csampQ β ε N ^ (-c₄)

/-- Paper: c:negative-window (the centred local theorem), as a proposition over all
nonintegral Pisot numbers, with Barge's weak finiteness as the only hypothesis. -/
def CXFnwLocalTheorem : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    CXFnwLocalStatement β

/-! ### The form used by the comparison -/


/-- A local representation of `Y^{-1} ∑_{y ∈ J} G(y)` with the negative retained window
(Paper, c:negative-window, "its arithmetic realization": the data of c:arithmetic-sampling
satisfying the tests of `CXFnwLocalHyp`, grid functions at the positive and negative upper
coordinates) with arbitrary lower values `Fl`. -/
def CXFnwLocalRep (sh : CSampLocalShape β) (ε N : ℝ) (k : ℕ)
    (Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, CXFnwLocalHyp sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι) Fl‖ ≤ err

variable (β) in
/-- Paper: c:negative-window, the local saving in one box (the analogue of
`cfcmp_box_of_rep` for the negative retained window): for a fixed machine, frame, shape, lower
translates and twist degree, every local representation with centred finite-state lower values
on the negative retained window gives `|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c₄} + err)`. -/
def CXFnwBoxOfRepStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β),
  ∀ (sh : CSampLocalShape β) (k nτ : ℕ) (τ : Fin nτ → ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
        ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
          CXFnwLocalRep sh ε N k (fun i j => cxfnwLowerValue Fr sh.g₀ ε N τ i (F i j))
            Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err)

/-! ### The new nonzero rows (c:negative-window, "Nonzero lower rows") -/

variable (β) in
/-- Paper, c:negative-window, "for opposite sides": at one scale `(ε, N)`, for every positive
discarded window `r` (read at `b = rW + u_0`), every `k` in the anisotropic range of
c:pisot-separation (2) and every `0 < |ℓ| ≤ Q^{η_*}`, the mixed row
`k w_b + ℓ w_{R_{*,-}}` is nonzero. -/
def CXFnwSepOppAtScale (ε N : ℝ) : Prop :=
  ∀ r ∈ cxfnwPosSet β ε N, ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
    ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
      k ᵥ* calgW (1 : Fld β) (csampM0 β ε N) (r * csampW β ε N + csampU0 β ε N) +
        ℓ ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N) ≠ 0

/-- Paper, c:negative-window, the opposite-side mixed rows: for every nonintegral Pisot number
of case (B) (`d ≥ 3` or `N_β > 1`), for small `ε` and large `N`. -/
def CXFnwSepOppStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CXFnwSepOppAtScale β ε N

end GelfondSarnak.PisotNumeration
