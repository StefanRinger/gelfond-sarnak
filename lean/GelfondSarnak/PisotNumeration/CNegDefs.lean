import GelfondSarnak.PisotNumeration.CCharSampling
import GelfondSarnak.PisotNumeration.CNegStatement

/-!
# Case (B): the negative coordinates, the four tests and the statements

Paper, Appendix `pisot.tex`, case (B) (`e_i(v)`, `i ∈ ℤ`, `c = 1`) of Section `c:pisot-lower`
(parameter block before Lemma `c:pisot-separation`), Theorem `c:pisot-local` and Proposition
`c:arithmetic-sampling`. This file contains only definitions.

## Negative heights (case (B), `c = 1`)

* `H_- = ⌈ν^{-1} log_Q N⌉ + 3` (`cnegHm`).
* The torus point of an input `z` at the negative height `-j` is
  `p_{-j}(z) = β^j z ω_1 = (−β^j z, 0)` in lattice coordinates (`cnegPt`); modulo `ℤ^d` and at
  integer inputs it is `z A^j q₀`, `q₀ = (0, 1')` (`cnegQ0`), which is the negative upper
  coordinate `q_{-j}(z) = (0, z A_s^j 1')` of Theorem `c:pisot-local` (`cnegUpV`).
* `w_{-j} = N_β^{M_0} A^j B` (`cnegW`, integral for all `j ≥ 0`), the matrix of the affine
  condition `c:pisot-affine` at the height `-j`.
* The negative lower windows are `[h − W, h)`, `h = −rW`, `A_1 ≤ r < H_-` (`cnegNegSet`); the
  word of `v` on `[−(r+1)W, −rW)` is the word of `v β^{(r+1)W}` on `[0, W)` (`cnegNegWord`), read
  at the height `h + u_0 = −rW + u_0`. The central block is `[−A_1 W, A_1 W)` (`cnegCentWord`).
* The negative upper labels are `b = −(r−1)W`, `H_- ≤ r ≤ m` (`cnegUpperCount` labels per
  group, the label `k` is `r = H_- + k`).

## The four tests in case (B)

`CNegLocalHyp` consists of the case-(P) hypotheses with `c = 1` (`PisotLocalHypotheses 1`: mass,
root test at the positive labels, integrality and `c:pisot-affine` for `0 ≤ b ≤ M_0`, the slope
tests of case (P) outside mass `O(Q^{-1})`, offset domination) and the additional case-(B)
tests: the root test `c:upper-root` at the negative labels, `c:pisot-affine` at the negative
heights `−H_- W ≤ b < 0`, and the slope tests of the negative discarded windows (all rows of
`w_{h+u_0} v_i` through `Q^{200d}` and the mixed rows of `c:pisot-separation` (2)) outside a
second data set of mass `O(Q^{-1})`.

## Deviations

* The central factor reads only the central word of `v` (no fixed translates and no integer
  remainder; these are not used for the scores of case (B)).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic MeasureTheory UnitAddTorus Matrix

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-! ### Negative heights -/

/-- Paper, c:pisot-lower (case (B)): `H_- = ⌈ν^{-1} log_Q N⌉ + 3`. -/
def cnegHm (ε N : ℝ) : ℕ := ⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ + 3

/-- The torus point `p_{-j}(z) = β^j z ω_1 = (−β^j z, 0)` at the negative height `−j`
(lattice coordinates; read modulo `ℤ^d`). -/
def cnegPt (j : ℕ) (z : ℝ) : Fin (dimP β) → ℝ := physPoint β (-(z * β ^ j))

/-- Paper, c:pisot-lower (case (B)): `w_{-j} = N_β^{M₀} A^j B` (`c = 1`). -/
def cnegW (M₀ j : ℕ) : Matrix (Fin (dimP β)) (Fin (dimP β - 1)) ℤ :=
  ((calgNβ β : ℤ) ^ M₀) • (calgA β ^ j * calgB (1 : Fld β))

/-- The vector `w_{-j} v`. -/
def cnegWv (M₀ j : ℕ) (v : Fin (dimP β - 1) → ℝ) : Fin (dimP β) → ℝ :=
  ((cnegW β M₀ j).map (fun z : ℤ => (z : ℝ))).mulVec v

/-- The value `(k w_{-j}) · v` of the row `k w_{-j}` at the velocity `v`. -/
def cnegRowW (M₀ j : ℕ) (k : Fin (dimP β) → ℤ) (v : Fin (dimP β - 1) → ℝ) : ℝ :=
  cupRow (k ᵥ* cnegW β M₀ j) v

/-- The point `q₀ = (0, 1') = (−1, 0) + 1` in lattice coordinates. -/
def cnegQ0 : Fin (dimP β) → ℝ :=
  fun m => physPoint β (-1) m + if m = calgIdx0 β then 1 else 0

/-- The negative upper coordinate vector `q_{-j}(1) = A^j q₀ = (0, A_s^j 1')`. -/
def cnegUpV (j : ℕ) : Fin (dimP β) → ℝ :=
  ((calgA β ^ j).map (fun z : ℤ => (z : ℝ))).mulVec (cnegQ0 β)

/-! ### Negative windows and the central block -/

/-- The negative discarded windows `[−(r+1)W, −rW)`, `A_1 ≤ r < H_-`. -/
def cnegNegSet (ε N : ℝ) : Finset ℕ := Finset.Ico (csampA1 β) (cnegHm β ε N)

/-- The word `e_{−rW−1}(v) ⋯ e_{−(r+1)W}(v)` of `v` on `[−(r+1)W, −rW)`, high first: the word
of `v β^{(r+1)W}` on `[0, W)`. -/
def cnegNegWord (v : ℝ) (r W : ℕ) : List ℕ := clocWord β (v * β ^ ((r + 1) * W)) W W

/-- The central word of `v` on `[−A_1 W, A_1 W)`, high first. -/
def cnegCentWord (ε N v : ℝ) : List ℕ :=
  clocWord β (v * β ^ (csampA1 β * csampW β ε N)) (2 * (csampA1 β * csampW β ε N))
    (2 * (csampA1 β * csampW β ε N))

/-- The lower factors of one copy in case (B): a function `disc r` of the word of every
positive discarded window `r`, a function `ndisc r` of the word of every negative discarded
window `r`, a central function `cent` of the central word on `[−A_1 W, A_1 W)`, and the retained
frequency `θ`. -/
structure CNegFactors where
  disc : ℕ → List ℕ → ℂ
  ndisc : ℕ → List ℕ → ℂ
  cent : List ℕ → ℂ
  θ : ℝ

/-- The lower factors are bounded by one. -/
def CNegFactors.Bounded (F : CNegFactors) : Prop :=
  (∀ r w, ‖F.disc r w‖ ≤ 1) ∧ (∀ r w, ‖F.ndisc r w‖ ≤ 1) ∧ ∀ w, ‖F.cent w‖ ≤ 1

/-- The lower factor of one copy of an argument `v` in group `i`, case (B): the positive and
negative discarded windows, the central word on `[−A_1 W, A_1 W)` and, in the distinguished
group, the retained digit character `e(θ ∑_{K ≤ i < K+W} e_i(v))`. -/
def cnegLowerValue {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) (F : CNegFactors) (v : ℝ) : ℂ :=
  (∏ r ∈ clocDiscSet β g₀ ε N i, F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))) *
    (∏ r ∈ cnegNegSet β ε N, F.ndisc r (cnegNegWord β v r (csampW β ε N))) *
    F.cent (cnegCentWord β ε N v) *
    (if i = g₀ then
      eR (F.θ * ((clocWord β v (csampK β ε N + csampW β ε N) (csampW β ε N)).sum : ℝ))
    else 1)

variable {β}

/-! ### The additional tests of case (B) -/

variable (sh : CSampLocalShape β) (ε N : ℝ)

/-- The number `m + 1 − H_-` of negative upper labels `b = −(r−1)W`, `H_- ≤ r ≤ m`, of one
group. -/
def cnegUpperCount : ℕ := csampUpperCount β sh.Lstar ε N + 1 - cnegHm β ε N

/-- Test 1, `c:upper-root` at every negative upper label `b = −(r−1)W`, `H_- ≤ r ≤ m`, with
`R_0 = 1`: `‖k q_b(C_i) + ℓ α_*(C_g)‖ ≥ N^{-1/2}` for `|k| ≤ N^υ`, `0 < |ℓ| ≤ N^υ`. -/
def CNegRootTest (D : CSampLocalDatum sh) : Prop :=
  ∀ (i : Fin sh.ng) (r : ℕ), cnegHm β ε N ≤ r → r ≤ csampUpperCount β sh.Lstar ε N →
    CUpRootTest sh.s 1 N sh.υ (fun m => D.lead i * cnegUpV β ((r - 1) * csampW β ε N) m)
      (fun m => D.lead sh.g₀ * csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1 m)

/-- Test 2 at the negative heights: for all integers `|z| ≤ 2N²`, `|t| ≤ 3T`,
`‖p_{-j}(v(t)) − p_{-j}(v(0)) − w_{-j} v_i t‖ ≤ N^{-5}` for `0 ≤ j ≤ H_- W`, with
`v(t) = P_ij(z + d_st t)`. -/
def CNegAffineTest (D : CSampLocalDatum sh) : Prop :=
  ∀ (i : Fin sh.ng) (j : Fin sh.nS) (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
    |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) →
      ∀ jj : ℕ, jj ≤ cnegHm β ε N * csampW β ε N → ∀ m : Fin (dimP β),
        distZ (cnegPt β jj ((D.P i j).eval ((z : ℝ) + (D.step : ℝ) * t)) m -
            cnegPt β jj ((D.P i j).eval (z : ℝ)) m -
            cnegWv β (csampM0 β ε N) jj (D.vel i) m * t) ≤ N ^ (-5 : ℝ)

/-- Test 3 for the negative discarded windows `h = −rW`, `r ∈ [A_1, H_-)` (read at the height
`h + u_0`, i.e. `j = rW − u_0`): all nonzero rows of `w_{h+u_0} v_i` through `Q^{200d}`, and the
mixed rows `k w_{h+u_0} v_i + ℓ w_{R_*} v_g` of `c:pisot-separation` (2), have distance at least
`Q^{-10dF_1}` from `ℤ`. -/
def CNegSlopeTests (D : CSampLocalDatum sh) : Prop :=
  let Q := csampQ β ε N
  let W := csampW β ε N
  let M₀ := csampM0 β ε N
  let gap := Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))
  (∀ (i : Fin sh.ng) (r : ℕ), r ∈ cnegNegSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
        gap ≤ distZ (cnegRowW β M₀ (r * W - csampU0 β ε N) k (D.vel i))) ∧
  (∀ (i : Fin sh.ng) (r : ℕ), r ∈ cnegNegSet β ε N →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (cnegRowW β M₀ (r * W - csampU0 β ε N) k (D.vel i) +
          csampRowW β (1 : Fld β) M₀ (csampRstar β ε N) ℓ (D.vel sh.g₀)))

/-- Paper: c:pisot-local, case (B): the hypotheses of the four-test local theorem. The
case-(P) hypotheses with `c = 1` (positive coordinates) and the additional tests at the
negative coordinates: the root test at the negative upper labels, `c:pisot-affine` at the
negative heights, and the negative slope tests outside a data set of mass
`slopeBound · Q^{-1}`. -/
structure CNegLocalHyp (data : CSampLocalData sh) : Prop where
  pos : PisotLocalHypotheses (1 : Fld β) sh ε N data
  root : ∀ ι, 0 < data.mass ι → CNegRootTest sh ε N (data.datum ι)
  affine : ∀ ι, 0 < data.mass ι → CNegAffineTest sh ε N (data.datum ι)
  slope : ∃ bad : Finset (Fin data.count),
    ∑ ι ∈ bad, data.mass ι ≤ sh.slopeBound * (csampQ β ε N) ^ (-1 : ℝ) ∧
    ∀ ι, 0 < data.mass ι → ι ∉ bad → CNegSlopeTests sh ε N (data.datum ι)

/-! ### The upper coordinates and the local theorem in case (B) -/

variable {sh}

/-- The upper coordinates of case (B): the positive labels `b = (r+1)W`, `H < r ≤ m` (as in
case (P), `c = 1`), and the negative labels `b = −(r−1)W`, `r = H_- + k`. -/
def cnegUpperV {ng n n' : ℕ} : Fin ng × (Fin n ⊕ Fin n') → Fin (dimP β) → ℝ
  | (i, Sum.inl k) => clocUpperV (1 : Fld β) ε N (i, k)
  | (_, Sum.inr k) => cnegUpV β ((cnegHm β ε N + k - 1) * csampW β ε N)

/-- The label type of the upper coordinates of case (B). -/
abbrev CNegUpperLabel (sh : CSampLocalShape β) (ε N : ℝ) : Type :=
  Fin sh.ng × (Fin (clocUpperCount sh ε N) ⊕ Fin (cnegUpperCount sh ε N))

variable (β)

/-- Paper: c:pisot-local (Theorem "Four-test local theorem for Pisot words"), case (B),
scalar digit characters. Fix the shape `sh` and the twist degree `d₀`. For sufficiently small
fixed `ε > 0` there are `C, c₄ > 0, N₀` such that for `N ≥ N₀`, every data measure satisfying
the four tests of case (B) (`CNegLocalHyp`), every real polynomial twist of degree `≤ d₀`,
arbitrary bounded grid functions of denominator `⌈Q^{10}⌉` at the positive and negative upper
coordinates, and arbitrary lower factors bounded by one (positive and negative discarded
windows, the central block `[−A_1 W, A_1 W)`), the integrated absolute `(x,t)`-mean of the
product is `O(Q^{-c₄ ‖D θ_{j_*}‖²})`. -/
def CNegLocalStatement : Prop :=
  ∀ (sh : CSampLocalShape β) (d₀ : ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c₄ N₀ : ℝ), 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : CSampLocalData sh, CNegLocalHyp sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → CNegFactors, (∀ i j, (F i j).Bounded) →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι)
                (fun i j => cnegLowerValue β sh.g₀ ε N i (F i j))‖ ≤
            C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) * (F sh.g₀ sh.jstar).θ) ^ 2))

/-! ### The arithmetic sampling in case (B) -/

omit [Fact (IsIntegral ℤ β)] in
/-- The sequence `f(n) = e(Q_0(n) + ∑_{j ∈ S} θ_j z(P(n+j) + b_j))` for an integer score `z`. -/
def cnegF (z : ℤ → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q : Polynomial ℝ) (n : ℕ) : ℂ :=
  eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (z (intEval P (n + j) + b j) : ℝ))

/-- The lower factors of one copy with frequency `ϑ` in case (B): the digit characters
`e(ϑ · (digit sum))` of every positive and negative discarded window and of the central block,
and the retained frequency `ϑ`. -/
def cnegLower (ϑ : ℝ) : CNegFactors where
  disc _ w := eR (ϑ * (w.sum : ℝ))
  ndisc _ w := eR (ϑ * (w.sum : ℝ))
  cent w := eR (ϑ * (w.sum : ℝ))
  θ := ϑ

variable {β}

/-- Paper: c:arithmetic-sampling, case (B), "admit the local representation of Theorem
c:pisot-local": as `CCharLocalRep`, with the four tests of case (B), grid functions at the
positive and negative upper coordinates and the actual lower words of case (B). -/
def CNegLocalRep (sh : CSampLocalShape β) (ε N : ℝ) (k : ℕ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ data : CSampLocalData sh, CNegLocalHyp sh ε N data ∧
    ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
    ∃ f : Fin data.count → CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ,
      (∀ ι b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f ι b j) ∧
        ∀ y, ‖f ι b j y‖ ≤ 1) ∧
    ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ ι, (data.mass ι : ℂ) * term ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
              (data.datum ι).P Prod.fst (cnegUpperV ε N) (f ι)
              (fun i j => cnegLowerValue β sh.g₀ ε N i (cnegLower (ccharSign i * θ (en j))))‖ ≤ err

variable (β)

/-- Paper: c:arithmetic-sampling (Proposition "Arithmetic realization of the local tests"),
case (B), for the full preperiod score `z_λ` (`ccharPreperiodScore`), in the form used by the
proof of c:pisot-character: the quantifiers of `CArithSamplingStatement` (Type I boxes, and
Type II boxes outside a power-small set of pairs with power-small average error), with the
local representation of case (B). -/
def CNegSamplingStatement : Prop :=
  ∀ lam : ℝ → ℤ, lam 0 = 0 →
  ∀ P : Polynomial ℚ, IntegerValued P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ (υ Lstar slopeBound Cdom C₁ CF : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 < cerr ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      CNegLocalRep
        (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar slopeBound Cdom C₁ CF
          hυ hL)
        ε ((X / m₁) ^ ζ₁) k θ (ccharEnum S) (X / m₁)
        (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) J.indices
        (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            CNegLocalRep
              (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar slopeBound Cdom
                C₁ CF hυ hL)
              ε ((Y : ℝ) ^ ζ₂) k θ (ccharEnum S) Y
              (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
                (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂))

end GelfondSarnak.PisotNumeration
