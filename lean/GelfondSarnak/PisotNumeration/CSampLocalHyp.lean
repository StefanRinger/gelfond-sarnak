import GelfondSarnak.PisotNumeration.CAlgSep
import GelfondSarnak.PisotNumeration.CTorStatement
import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.PisotNumeration.Interface

/-!
# The hypotheses of the four-test local theorem (case (P))

Paper, Appendix `pisot.tex`, Theorem `c:pisot-local` ("Four-test local theorem for Pisot
words"), in case (P), with the parameter block of Section `c:pisot-lower` (before
Lemma `c:pisot-separation`), the slope tests (after Lemma `c:pisot-separation`), the affine
form `c:pisot-affine` and the domination hypothesis of Lemma `c:pisot-lower-elimination`, and
the root test `c:upper-root` of Lemma `c:upper-tree`.

This file only fixes definitions; it contains no estimate. It is the interface between the
arithmetic sampling (`c:arithmetic-sampling`, which produces data satisfying
`PisotLocalHypotheses`) and the local theorem (which proves the local saving from
`PisotLocalHypotheses`).

## Conventions

* `d = dimP β`; points of `V = ℝ × E ≅ ℝ^d` are written in the lattice coordinates of
  `Pisot/Torus.lean`, in which `physPoint β t` is the physical point `(t, 0)` and the
  lattice `ℒ` is `ℤ^d`. Multiplication by `β^{-b}` fixes the physical line, so
  `q_b(z) = β^{-b} z ω_c = physPoint β (−z/(c β^b))` (`csampPt`), `ω_c = (−1/c, 0)`, and
  at a real input `v ≥ 0` this is also the torus point `p_b(v/c) = (−β^{-b} v/c, 0) mod ℒ`
  (`c:code-formula`). The target coordinate is `α_*(z) = β^{-R_*} z ω_c = csampPt R_* z`.
* `w_b = N_β^{M_0} A^{-b} B` is the integral matrix `calgW c M₀ b`, and
  `w_c = N_β^{M_0 − b_0} I_{d−1}`, so the row `k w_c` is `N_β^{M_0−b_0} k`.
* A distance `‖·‖` of a vector to the lattice is the maximum over coordinates of the distance
  to `ℤ` (`distZ`); sizes `|k|` of integral rows are sup norms `‖k‖`.
* The data measure is a finite nonnegative measure: finitely many data with weights
  (`CSampLocalData`), as produced by the weighted translation `c:weighted-translation`.
  The tests are required on data of positive weight.
* `ρ = max_{σ ≠ id} |σ(β)|` (`csampRho`), `ν = log_β(1/ρ)` (`csampNu`), and the fixed
  exponents `η_* = ν/(100d)`, `A_1 = ⌈10^5 (d+1)^2/ν⌉`, `B_1 = 100(d+1)A_1`,
  `F_1 = 10^4 (d+1) B_1`, `F_2 = 10^4 (d+1) F_1` of the paper.
* For `ε > 0` and `N`: `W = ⌊ε log_β N⌋`, `Q = β^W`, `H = ⌈log_Q N⌉`, `M_0 = (H+2)W`,
  `u_0 = ⌊W/10⌋`, `K = W⌈(log_Q N)/5⌉`, `R = K + 2W`, `R_* = K + ⌊W/2⌋`, `b_0 = (A_1+1)W`,
  `T = ⌈Q^{F_2}⌉`, and the number of upper labels `m = ⌈L_* log_Q N⌉`.
* Lower windows `[h − W, h)`, `h = rW`, `A_1 < r ≤ H`; the retained window `[K, K+W)` is the
  window `h = K + W` of the distinguished group `g`; every other window of every group is
  discarded. Upper labels `b = (r+1)W`, `H < r ≤ m`.

The paper's group count `g ∈ {1, 2}` is `ng`, and its distinguished group (the group `g`)
is `g₀ : Fin ng`, the last group. The copies `j ∈ S` are `Fin nS`, the distinguished copy
`j_*` is fixed before the data are drawn.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-! ### Fixed exponents of Section `c:pisot-lower` -/

/-- `ρ = max_{γ ≠ β} |γ|`, the largest modulus of a nonphysical conjugate. -/
def csampRho : ℝ := ⨆ σ : {σ : Emb β // σ ≠ realEmb β}, ‖σ.1 (gen β)‖

/-- Paper, c:pisot-lower: `ν = log_β(1/ρ)`. -/
def csampNu : ℝ := Real.logb β (1 / csampRho β)

/-- Paper, c:pisot-lower: `η_* = ν/(100d)`. -/
def csampEtaStar : ℝ := csampNu β / (100 * dimP β)

/-- Paper, c:pisot-lower: `A_1 = ⌈10^5 (d+1)^2/ν⌉`. -/
def csampA1 : ℕ := ⌈(10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 / csampNu β⌉₊

/-- Paper, c:pisot-lower: `B_1 = 100(d+1)A_1`. -/
def csampB1 : ℕ := 100 * (dimP β + 1) * csampA1 β

/-- Paper, c:pisot-lower: `F_1 = 10^4 (d+1) B_1`. -/
def csampF1 : ℕ := 10 ^ 4 * (dimP β + 1) * csampB1 β

/-- Paper, c:pisot-lower: `F_2 = 10^4 (d+1) F_1`. -/
def csampF2 : ℕ := 10 ^ 4 * (dimP β + 1) * csampF1 β

/-! ### Scale-dependent parameters -/

/-- `W = ⌊ε log_β N⌋`. -/
def csampW (ε N : ℝ) : ℕ := ⌊ε * Real.logb β N⌋₊

/-- `Q = β^W`. -/
def csampQ (ε N : ℝ) : ℝ := β ^ csampW β ε N

/-- `H = ⌈log_Q N⌉`. -/
def csampH (ε N : ℝ) : ℕ := ⌈Real.logb (csampQ β ε N) N⌉₊

/-- `M_0 = (H + 2)W`. -/
def csampM0 (ε N : ℝ) : ℕ := (csampH β ε N + 2) * csampW β ε N

/-- `u_0 = ⌊W/10⌋`. -/
def csampU0 (ε N : ℝ) : ℕ := csampW β ε N / 10

/-- `K = W ⌈(log_Q N)/5⌉`. -/
def csampK (ε N : ℝ) : ℕ := csampW β ε N * ⌈Real.logb (csampQ β ε N) N / 5⌉₊

/-- `R = K + 2W`. -/
def csampR (ε N : ℝ) : ℕ := csampK β ε N + 2 * csampW β ε N

/-- `R_* = K + ⌊W/2⌋`. -/
def csampRstar (ε N : ℝ) : ℕ := csampK β ε N + csampW β ε N / 2

/-- `b_0 = (A_1 + 1)W`. -/
def csampB0 (ε N : ℝ) : ℕ := (csampA1 β + 1) * csampW β ε N

/-- `T = ⌈Q^{F_2}⌉`. -/
def csampT (ε N : ℝ) : ℕ := ⌈csampQ β ε N ^ csampF2 β⌉₊

/-- The number of upper labels, `m = ⌈L_* log_Q N⌉` (Theorem c:pisot-local). -/
def csampUpperCount (Lstar ε N : ℝ) : ℕ := ⌈Lstar * Real.logb (csampQ β ε N) N⌉₊

/-! ### Coordinates -/

/-- The coordinate `q_b(z) = β^{-b} z ω_c = (−z/(cβ^b), 0)` in lattice coordinates; at an
input `v ≥ 0` it is the torus point `p_b(v/c)` (modulo `ℤ^d`). -/
def csampPt (c : ℝ) (b : ℕ) (z : ℝ) : Fin (dimP β) → ℝ :=
  physPoint β (-(z / c) / β ^ b)

/-- The vector `w_b v`, `v ∈ ℝ^{d−1}`, for the integral matrix `w_b = calgW c M₀ b`. -/
def csampWv (c : Fld β) (M₀ b : ℕ) (v : Fin (dimP β - 1) → ℝ) : Fin (dimP β) → ℝ :=
  ((calgW c M₀ b).map (fun z : ℤ => (z : ℝ))).mulVec v

/-- The value `(k w_b) · v` of the row `k w_b` at the velocity `v`. -/
def csampRowW (c : Fld β) (M₀ b : ℕ) (k : Fin (dimP β) → ℤ) (v : Fin (dimP β - 1) → ℝ) : ℝ :=
  cupRow (k ᵥ* calgW c M₀ b) v

/-! ### The shape, the data and the measure -/

/-- The fixed shape of the local theorem: degree `s ≥ 1`, `g ∈ {1,2}` groups with the
distinguished (last) group `g₀`, `|S| = nS` copies with the distinguished copy `j_*`, the
root exponent `0 < υ ≤ 1/10` of `c:upper-root`, the height budget `L_* > 2 + ν^{-1}`, and the
fixed constants hidden in the paper's `O(·)`: the data mass bound, the slope-failure mass
`O(Q^{-1})`, and the domination constants of Lemma `c:pisot-lower-elimination` (a bounded
multiple `C_dom`, character means `O(Q^{-5})` with constant `C_F`, additive `O(Q^{-1})` with
constant `C₁`). -/
structure CSampLocalShape where
  s : ℕ
  s_pos : 1 ≤ s
  ng : ℕ
  ng_mem : ng = 1 ∨ ng = 2
  g₀ : Fin ng
  g₀_last : g₀.val + 1 = ng
  nS : ℕ
  jstar : Fin nS
  υ : ℝ
  υ_pos : 0 < υ
  υ_le : υ ≤ 1 / 10
  Lstar : ℝ
  Lstar_gt : 2 + 1 / csampNu β < Lstar
  massBound : ℝ
  slopeBound : ℝ
  Cdom : ℝ
  C₁ : ℝ
  CF : ℝ

variable {β}

/-- One datum of the local theorem: polynomials `P_ij` of degree `s` with the common leading
coefficient `C_i` in group `i`, the integer step `d_st > 0`, and the velocity `v_i ∈ ℝ^{d−1}`
(read modulo one) of each group. -/
structure CSampLocalDatum (sh : CSampLocalShape β) where
  P : Fin sh.ng → Fin sh.nS → Polynomial ℝ
  lead : Fin sh.ng → ℝ
  degree_eq : ∀ i j, (P i j).natDegree = sh.s
  lead_eq : ∀ i j, (P i j).leadingCoeff = lead i
  step : ℕ
  step_pos : 1 ≤ step
  vel : Fin sh.ng → Fin (dimP β - 1) → ℝ

/-- A finite nonnegative measure on data ("a measure of bounded mass on these data and
velocities"). -/
structure CSampLocalData (sh : CSampLocalShape β) where
  count : ℕ
  mass : Fin count → ℝ
  mass_nonneg : ∀ ι, 0 ≤ mass ι
  datum : Fin count → CSampLocalDatum sh

/-! ### The four tests -/

variable (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ)

/-- Test 1, `c:upper-root` at every upper label `b = (r+1)W`, `H < r ≤ m`, with `R_0 = 1`:
`‖k q_b(C_i) + ℓ α_*(C_g)‖ ≥ N^{-1/2}` for `|k| ≤ N^υ`, `0 < |ℓ| ≤ N^υ`. -/
def CSampRootTest (D : CSampLocalDatum sh) : Prop :=
  ∀ (i : Fin sh.ng) (r : ℕ), csampH β ε N < r → r ≤ csampUpperCount β sh.Lstar ε N →
    CUpRootTest sh.s 1 N sh.υ
      (fun m => D.lead i * csampPt β (c : ℝ) ((r + 1) * csampW β ε N) 1 m)
      (fun m => D.lead sh.g₀ * csampPt β (c : ℝ) (csampRstar β ε N) 1 m)

/-- Test 2: for all integers `|z| ≤ 2N²`, `|t| ≤ 3T` the arguments `v(t) = P_ij(z + d_st t)`
are nonnegative integers, and `c:pisot-affine` holds with the velocity `v_i` of the group:
`‖p_b(v(t)/c) − p_b(v(0)/c) − w_b v_i t‖ ≤ N^{-5}` for `0 ≤ b ≤ M_0` (case (P)). -/
def CSampAffineTest (D : CSampLocalDatum sh) : Prop :=
  ∀ (i : Fin sh.ng) (j : Fin sh.nS) (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
    |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) →
      (∃ n : ℕ, (D.P i j).eval ((z : ℝ) + (D.step : ℝ) * t) = n) ∧
      ∀ b : ℕ, b ≤ csampM0 β ε N → ∀ m : Fin (dimP β),
        distZ (csampPt β (c : ℝ) b ((D.P i j).eval ((z : ℝ) + (D.step : ℝ) * t)) m -
            csampPt β (c : ℝ) b ((D.P i j).eval (z : ℝ)) m -
            csampWv β c (csampM0 β ε N) b (D.vel i) m * t) ≤ N ^ (-5 : ℝ)

/-- The discarded lower windows `[h − W, h)`, `h = rW`, `A_1 < r ≤ H`, of group `i`: all of
them, except the retained window `h = K + W` of the distinguished group. -/
def CSampDiscarded (i : Fin sh.ng) (r : ℕ) : Prop :=
  csampA1 β < r ∧ r ≤ csampH β ε N ∧
    ¬ (i = sh.g₀ ∧ r * csampW β ε N = csampK β ε N + csampW β ε N)

/-- The anisotropic frequency range of Lemma `c:pisot-separation` (2): `k ≠ 0` integral with
`|ξ(k)| ≤ Q^{7/5}` and `|ξ(k)^σ| ≤ Q^{2η_*}` at the other embeddings. -/
def CSampSepRange (k : Fin (dimP β) → ℤ) : Prop :=
  k ≠ 0 ∧ |((calgXi β k : Fld β) : ℝ)| ≤ csampQ β ε N ^ (7 / 5 : ℝ) ∧
    ∀ σ : Emb β, σ ≠ realEmb β →
      ‖σ (calgXi β k)‖ ≤ csampQ β ε N ^ (2 * csampEtaStar β)

/-- Test 3, the slope tests (the paragraph preceding Lemma `c:pisot-lower-elimination`): the
following integral forms in the velocities have distance at least `Q^{-10dF_1}` from `ℤ`:
(a) all nonzero rows of `w_c v_i` through `Q^{F_1}`;
(b) all nonzero rows of `w_{h+u_0} v_i` (every discarded window of group `i`), `w_R v_g` and
`w_{R_*} v_g` through `Q^{200d}`;
(c) the mixed rows `k w_{h+u_0} v_i + ℓ w_{R_*} v_g` for every discarded window, `k` in the
range of `c:pisot-separation` (2) and `0 < |ℓ| ≤ Q^{η_*}`;
(d) the mixed rows `k w_c v_i + ℓ w_{R_*} v_g`, `0 < |k| ≤ Q^{F_1}`, `0 < |ℓ| ≤ Q^{η_*}`. -/
def CSampSlopeTests (D : CSampLocalDatum sh) : Prop :=
  let Q := csampQ β ε N
  let W := csampW β ε N
  let M₀ := csampM0 β ε N
  let gap := Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))
  let nc : ℤ := (calgNβ β : ℤ) ^ (M₀ - csampB0 β ε N)
  (∀ (i : Fin sh.ng) (k : Fin (dimP β - 1) → ℤ), k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      gap ≤ distZ (cupRow (nc • k) (D.vel i))) ∧
  (∀ (i : Fin sh.ng) (r : ℕ), CSampDiscarded sh ε N i r →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
        gap ≤ distZ (csampRowW β c M₀ (r * W + csampU0 β ε N) k (D.vel i))) ∧
  (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ (200 * dimP β) →
      gap ≤ distZ (csampRowW β c M₀ (csampR β ε N) k (D.vel sh.g₀)) ∧
      gap ≤ distZ (csampRowW β c M₀ (csampRstar β ε N) k (D.vel sh.g₀))) ∧
  (∀ (i : Fin sh.ng) (r : ℕ), CSampDiscarded sh ε N i r →
      ∀ k : Fin (dimP β) → ℤ, CSampSepRange ε N k →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (csampRowW β c M₀ (r * W + csampU0 β ε N) k (D.vel i) +
          csampRowW β c M₀ (csampRstar β ε N) ℓ (D.vel sh.g₀))) ∧
  (∀ (i : Fin sh.ng) (k : Fin (dimP β - 1) → ℤ), k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ csampF1 β →
      ∀ ℓ : Fin (dimP β) → ℤ, ℓ ≠ 0 → (‖ℓ‖ : ℝ) ≤ Q ^ csampEtaStar β →
        gap ≤ distZ (cupRow (nc • k) (D.vel i) +
          csampRowW β c M₀ (csampRstar β ε N) ℓ (D.vel sh.g₀)))

/-- The Fourier condition of the domination in Lemma `c:pisot-lower-elimination`: a
probability on the torus whose nonconstant character means through `Q^{η_*}` are at most
`C_F Q^{-5}`. -/
def CSampFourierGood (ν : Measure (UnitAddTorus (Fin (dimP β)))) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampEtaStar β →
      ‖∫ x, mFourier k x ∂ν‖ ≤ sh.CF * csampQ β ε N ^ (-5 : ℝ)

/-- The original (unconditioned) mass of an event `S` under the law of the offset
`α_*(P_gj(x) − P_gj_*(x)) mod ℤ^d`, with the data measure and a uniform `x ∈ [⌊N²⌋]`. -/
def csampOffsetMass (data : CSampLocalData sh) (j : Fin sh.nS)
    (S : Set (UnitAddTorus (Fin (dimP β)))) : ℝ :=
  ∑ ι : Fin data.count, data.mass ι *
    cupRealMean ⌊N ^ 2⌋₊ (fun x => S.indicator 1
      (ctorProj (csampPt β (c : ℝ) (csampRstar β ε N)
        (((data.datum ι).P sh.g₀ j).eval (x : ℝ) -
          ((data.datum ι).P sh.g₀ sh.jstar).eval (x : ℝ)))))

/-- Test 4, original offset marginals: for `j ≠ j_*` the law of
`α_*(P_gj(x) − P_gj_*(x))` (data measure and uniform `x ∈ [⌊N²⌋]`) is dominated on Borel
events by `C_dom` times a Fourier-good probability, plus `C₁ Q^{-1}`. -/
def CSampOffsetTest (data : CSampLocalData sh) : Prop :=
  ∀ j : Fin sh.nS, j ≠ sh.jstar →
    ∃ ν : Measure (UnitAddTorus (Fin (dimP β))), CSampFourierGood sh ε N ν ∧
      ∀ S : Set (UnitAddTorus (Fin (dimP β))), MeasurableSet S →
        csampOffsetMass c sh ε N data j S ≤
          sh.Cdom * (ν S).toReal + sh.C₁ * (csampQ β ε N) ^ (-1 : ℝ)

/-- Paper: c:pisot-local, case (P): the hypotheses of the four-test local theorem for one
finite data measure at the scale `N` (with `ε`): bounded mass; on every datum of positive
weight the root test (test 1) and the integrality and affine test (test 2); the slope tests
(test 3) outside a data set of mass at most `slopeBound · Q^{-1}`; and the original offset
domination (test 4). The lower and upper factors and the twist are not data of the
hypotheses: the local theorem allows arbitrary ones (bounded functions of the lower words,
digit characters on the retained window, bounded grid functions of denominator `⌈Q^{10}⌉`
at the upper coordinates `q_b`, a real polynomial twist of fixed degree). -/
structure PisotLocalHypotheses (data : CSampLocalData sh) : Prop where
  mass_le : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound
  root : ∀ ι, 0 < data.mass ι → CSampRootTest c sh ε N (data.datum ι)
  affine : ∀ ι, 0 < data.mass ι → CSampAffineTest c sh ε N (data.datum ι)
  slope : ∃ bad : Finset (Fin data.count),
    ∑ ι ∈ bad, data.mass ι ≤ sh.slopeBound * (csampQ β ε N) ^ (-1 : ℝ) ∧
    ∀ ι, 0 < data.mass ι → ι ∉ bad → CSampSlopeTests c sh ε N (data.datum ι)
  offset : CSampOffsetTest c sh ε N data

end GelfondSarnak.PisotNumeration
