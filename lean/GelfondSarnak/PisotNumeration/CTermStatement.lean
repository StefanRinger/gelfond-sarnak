import GelfondSarnak.PisotNumeration.Interface
import GelfondSarnak.Pisot.TableFun
import GelfondSarnak.Pisot.OrbitRep
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Terminal tables with power rates (statements)

Paper, Appendix C, Section `c:terminal` ("Terminal information and rational classes"), for
Theorem C (ii)/(iii), case 1 (genuine greedy digits of `v/c`, `β` a nonintegral Pisot
number, `c ∈ ℚ(β)`, `c > 0`), with polynomial sampling `v = P(n) + b`.

This file fixes the objects of the section and states the four results as propositions:

* `CTermTerminal`: the setup paragraph of `c:terminal`: every marker reads the digits below it
  through its affine chart (the half-open greedy rule, "including inputs on greedy cuts"); at a
  marker of the lower band the remainder plus `jβ^{−l}/c` stays below `c_min`, the high words of
  `(v + j)/c` and `v/c` agree and their lower words are read exactly; consequently the product
  machine (lower words of `(v + j)/c` separately, then the common high word) gives the actual
  cylinder.
* `CTermMarkerFailure`: Lemma `c:marker-failure`: the count `O(XH^{−c₀})` of failures of the
  three low requirements along `P(n) + b`, uniformly in `b ≥ 0`, for large fixed `w` and
  `H ≤ X^{1/(100(A₃+1))}`; the `Λ`-weighted upper limit `O(H^{−c₀})` at fixed `w`; and the
  constancy of the terminal image `U` on `O(H)` intervals of `[X, 2X)` apart from
  `O(XH^{−c₁} + H)` inputs.
* `CTermRayTori`: Lemma `c:ray-tori`: `A^{−R}ω/(cD₀) = (a + Uα)/M` with `M = C_{β,c}D₀N_β^R`
  and integral `a, U` of size `O(β^{2R})`; (c:common-torus) on classes `n ≡ u (mod s!M)`;
  (c:class-torus-law) the limiting law `ν_{r,M}`; and the pull-back of the terminal tables
  `𝒯_{U,t,w}` to functions constant off at most `H^C` affine hyperplanes.
* `CTermTableModes`: Lemma `c:table-modes`: replacement of such tables by their Haar averages on
  the classes modulo `T` in sums with the five standard weights, with the displayed power error,
  and the fixed-`H` variant.

Conventions. Points of `V ≅ ℝ^d` are written in the power-basis coordinates of `Pisot/Torus.lean`
(`physPoint`, `Amul`); "mod `𝓛`" is "mod `ℤ^d`". The torus point at level `R` is
`x_v = p_R(v/(cD₀)) = physPoint(−(v/c)/(D₀β^R))` (`cTermPt`), the convention of
`Pisot.PisotFrame.quotientLift`. A marker at level `l` is tested by `D₀A^{R−l−J₀}x_v ∈ U₀`, i.e.
`dZ(D₀(A^{R−l−J₀}x_v)_k − P_k) < ε` for the box `U₀` with centre `P` and radius `ε`
(`cTermMarkerTest`, the box test `Pisot.boxTest` of Master D). Low-first words are lists of
digits at increasing places (`Pisot.digitsLF`). The reset word is `0^{g₀}z` read low to high,
`z` the return word of the frame. A terminal cut `W₁` is exclusive: the high word consists of
the places `< W₁`; the terminal residue is `t = W₁ mod ord(A₀)` and enters as `A₀^t`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Filter MeasureTheory

open scoped BigOperators Topology

/-! ### Parameters of Section `c:terminal` -/

section Parameters

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Paper: c:terminal. `A₃ = 1000(d + 1)(s + 1)2^s`, `d = [ℚ(β) : ℚ]`, `s = deg P`. -/
def cTermA3 (s : ℕ) : ℕ := 1000 * (dimP β + 1) * (s + 1) * 2 ^ s

/-- Paper: c:terminal. The torus level `R = (A₃ + 1)w`. -/
def cTermR (s w : ℕ) : ℕ := (cTermA3 β s + 1) * w

/-- Paper: c:terminal. The low cut `L = A₃w + ⌊w/3⌋`. -/
def cTermL (s w : ℕ) : ℕ := cTermA3 β s * w + w / 3

/-- Paper: c:terminal. The torus point `x_v = p_R(v/(cD₀))` of the input `v`. -/
def cTermPt (c : ℝ) (D R : ℕ) (v : ℝ) : Fin (dimP β) → ℝ :=
  physPoint β (-((v / c) / ((D : ℝ) * β ^ R)))

/-- `N_β = |N(β)|`, the absolute value of the constant coefficient of the minimal polynomial. -/
def cTermNβ : ℕ := ((minpoly ℤ β).coeff 0).natAbs

end Parameters

/-! ### Markers, the reset and the three low requirements -/

section Requirements

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- A marker box `U₀` (centre `P`, radius `ε` in every coordinate modulo `1`) with its marker
length `J₀` (Lemma `c:marker`). -/
structure CTermBox where
  J₀ : ℕ
  P : Fin (dimP β) → ℝ
  ε : ℝ

/-- Paper: c:terminal. The marker test at the level `l` of a point `x` of level `R`:
`D₀A^{R−l−J₀}x ∈ U₀`. -/
def cTermMarkerTest (B : CTermBox β) (D R l : ℕ) (x : Fin (dimP β) → ℝ) : Prop :=
  boxTest D B.P B.ε (Amul^[R - l - B.J₀] x)

/-- The lower marker band `[A₃w, A₃w + w/5]`. -/
def cTermLowerBand (β : ℝ) [Fact (IsIntegral ℤ β)] (s w : ℕ) : Finset ℕ :=
  Finset.Icc (cTermA3 β s * w) (cTermA3 β s * w + w / 5)

/-- The upper marker band `[A₃w + 3w/4, A₃w + w − J₀]`. -/
def cTermUpperBand (β : ℝ) [Fact (IsIntegral ℤ β)] (J₀ s w : ℕ) : Finset ℕ :=
  (Finset.Icc (cTermA3 β s * w + 3 * w / 4) (cTermA3 β s * w + w)).filter
    fun l => l + J₀ ≤ cTermA3 β s * w + w

/-- The admissible reset starts: `0^{g₀}z` (the word `ρ`, low first) lies in `[L, L + w/5)`. -/
def cTermResetBand (β : ℝ) [Fact (IsIntegral ℤ β)] (n s w : ℕ) : Finset ℕ :=
  (Finset.Icc (cTermL β s w) (cTermL β s w + w / 5)).filter
    fun j => j + n ≤ cTermL β s w + w / 5

/-- The reset word `ρ` occurs in the greedy digits of `y` with lowest place `j`. -/
def cTermResetAt (β : ℝ) (ρ : List ℕ) (y : ℝ) (j : ℕ) : Prop :=
  digitsLF β y j ρ.length = ρ

variable (β) in
/-- Paper: c:terminal and c:marker-failure. The three low requirements for the input `v`
(with greedy digits of `v/c`): a marker in the lower band, a reset `ρ` in `[L, L + w/5)` and a
marker in the upper band. -/
def cTermLowSuccess (B : CTermBox β) (ρ : List ℕ) (c : ℝ) (D s w : ℕ) (v : ℝ) : Prop :=
  (∃ l ∈ cTermLowerBand β s w, cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v)) ∧
  (∃ j ∈ cTermResetBand β ρ.length s w, cTermResetAt β ρ (v / c) j) ∧
  (∃ l ∈ cTermUpperBand β B.J₀ s w,
    cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v))

open Classical in
/-- The end `j₀` of the first reset of the greedy digits of `y` in the reset band (`0` if there
is none). -/
def cTermResetEnd (β : ℝ) [Fact (IsIntegral ℤ β)] (ρ : List ℕ) (s w : ℕ) (y : ℝ) : ℕ :=
  if h : ((cTermResetBand β ρ.length s w).filter (cTermResetAt β ρ y)).Nonempty then
    ((cTermResetBand β ρ.length s w).filter (cTermResetAt β ρ y)).min' h + ρ.length
  else 0

end Requirements

/-! ### Terminal outputs of the product machine (real inputs) -/

section Outputs

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

/-- The lower word of the real input `y` at the cut `L` (places `L − 1, …, 0`, high first). -/
def cTermLowerWord (β : ℝ) (y : ℝ) (L : ℕ) : List (Dig β) := toLetters β (lowerDigits β y L)

/-- The high word of `y` between the cut `L` and the terminal cut `W₁` (places `W₁ − 1, …, L`,
high first). -/
def cTermUpperWord (β : ℝ) (y : ℝ) (L W₁ : ℕ) : List (Dig β) :=
  toLetters β (digitsFromTo β y (W₁ - 1) L)

/-- Paper: c:terminal. The output of the product machine on the input `v/c`: the lower words
of `(v + j)/c`, `j < h₀`, below `L` select a terminal table, which is evaluated at the low-first
state of the common high word of `v/c` up to the terminal cut `W₁`. -/
def cTermFinal (M : Automaton (⌊β⌋₊ + 1) S) {h₀ : ℕ} (tab : TermTable β S h₀) (c : ℝ)
    (L W₁ v : ℕ) : ℂ :=
  tab (fun j => cTermLowerWord β (((v + (j : ℕ) : ℕ) : ℝ) / c) L)
    ((lowFirst M).run (cTermUpperWord β ((v : ℝ) / c) L W₁).reverse id)

/-- The orbit expectation (Lemma `c:frame-projection`) of the product-machine output. -/
def cTermOrbitOut {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) {h₀ : ℕ}
    (tab : TermTable β S h₀) (c : ℝ) (L W₁ v : ℕ) : ℂ :=
  Fr.orbitAvg ((lowFirst M).image Finset.univ (cTermUpperWord β ((v : ℝ) / c) L W₁).reverse)
    (tab fun j => cTermLowerWord β (((v + (j : ℕ) : ℕ) : ℝ) / c) L)
    ((lowFirst M).run (cTermUpperWord β ((v : ℝ) / c) L W₁).reverse id)

/-- The reset word `0^{g₀}z` (low first) of a frame. -/
def cTermRho {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β) : List ℕ :=
  List.replicate (g0 β) 0 ++ Fr.z.map Fin.val

/-- Paper: c:finite-tail, c:marker-failure. The terminal image `U`: the image of `V₀` under
the digits of `y` from the end `j₀` of the first lower reset up to the terminal cut `W₁`. -/
def cTermImage [Fact (IsIntegral ℤ β)] {M : Automaton (⌊β⌋₊ + 1) S}
    (Fr : PisotFrame (lowFirst M) β) (s w W₁ : ℕ) (y : ℝ) : Finset (S → S) :=
  (lowFirst M).image Fr.V0 (toLetters β (digitsLF β y (cTermResetEnd β (cTermRho Fr) s w y)
    (W₁ - cTermResetEnd β (cTermRho Fr) s w y)))

end Outputs

/-! ### The terminal tables `𝒯_{U,t,w}` as functions on `V` -/

section Tables

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

variable (β) in
/-- The data of the terminal construction: the frame of the low-first product machine, the
marker box with its chart offset `t₀` (Lemma `c:marker`: `U₀` is centred at `p(t₀ + v₀β^{−J₀})`),
the input scale `c`, the sampling degree `s` and the cylinder width `h₀`. -/
structure CTermSetup (M : Automaton (⌊β⌋₊ + 1) S) where
  Fr : PisotFrame (lowFirst M) β
  B : CTermBox β
  t₀ : ℝ
  c : ℝ
  s : ℕ
  h₀ : ℕ

namespace CTermSetup

variable {M : Automaton (⌊β⌋₊ + 1) S} (St : CTermSetup β M)

/-- `D₀ = ord Ξ(1)` of the frame. -/
def D0 : ℕ := St.Fr.D0 (Nat.succ_pos _)

/-- The level `R` at the size `w`. -/
def R (w : ℕ) : ℕ := cTermR β St.s w

/-- The point `D₀A^{R−l−J₀}x` tested by the marker at the level `l`. -/
def chartPt (w l : ℕ) (x : Fin (dimP β) → ℝ) : Fin (dimP β) → ℝ :=
  Amul^[St.R w - l - St.B.J₀] x

open Classical in
/-- The first marker of the upper band at the point `x` (if any). -/
def upperSet (w : ℕ) (x : Fin (dimP β) → ℝ) : Finset ℕ :=
  (cTermUpperBand β St.B.J₀ St.s w).filter fun l => cTermMarkerTest St.B St.D0 (St.R w) l x

open Classical in
/-- The markers of the lower band at the point `x`. -/
def lowerSet (w : ℕ) (x : Fin (dimP β) → ℝ) : Finset ℕ :=
  (cTermLowerBand β St.s w).filter fun l => cTermMarkerTest St.B St.D0 (St.R w) l x

/-- The chart remainder at a marker `l`: `r_l = −β^{J₀}(phys(D₀A^{R−l−J₀}x − c) + t₀)`
(Lemma `c:quotient-lift`). -/
def chartR (w l : ℕ) (x : Fin (dimP β) → ℝ) : ℝ :=
  chartRem β St.D0 St.B.P St.B.J₀ St.t₀ (St.chartPt w l x)

/-- The digit at the place `i < l` read by the half-open greedy rule from the chart remainder at
the marker `l`, for the increment `j` (input `(v + j)/c`). -/
def chartDigit (w l : ℕ) (x : Fin (dimP β) → ℝ) (j i : ℕ) : ℕ :=
  dg β (St.chartR w l x + (j : ℝ) / (St.c * β ^ l)) (l - 1 - i)

/-- The low-first digit word at the places `m, …, m + n − 1` read from the chart at `l`. -/
def chartWordLF (w l : ℕ) (x : Fin (dimP β) → ℝ) (m n : ℕ) : List ℕ :=
  (List.range n).map fun i => St.chartDigit w l x 0 (m + i)

open Classical in
/-- The admissible reset starts read from the chart at `l`. -/
def resetSet (w l : ℕ) (x : Fin (dimP β) → ℝ) : Finset ℕ :=
  (cTermResetBand β (cTermRho St.Fr).length St.s w).filter
    fun j => St.chartWordLF w l x j (cTermRho St.Fr).length = cTermRho St.Fr

/-- The table value once the upper marker `l`, the reset end `j₀` and the state are known:
`|K|⁻¹ ∑_k T(f_U k g u)` for the class
`g = A₀^{W₁−j₀} Ξ(∑_{j₀≤i<l} e_iβ^{i−j₀} + β^{l−j₀}Y_l)` (c:finite-tail-formula), with
`A₀^{W₁} = A₀^t` and `Ξ(Y_l)` the chart class of the marker (c:high-lift). -/
def tableAt {h₀ : ℕ} (tab : TermTable β S h₀) (U : Finset (S → S)) (t w l j₀ : ℕ)
    (x : Fin (dimP β) → ℝ) (y : St.Fr.V0) : ℂ :=
  St.Fr.orbitVal U
    (tab fun j => toLetters β ((List.range (cTermL β St.s w)).map fun i =>
      St.chartDigit w l x j (cTermL β St.s w - 1 - i)))
    (St.Fr.A0 (Nat.succ_pos _) ^ t * (St.Fr.A0 (Nat.succ_pos _) ^ j₀)⁻¹ *
      (St.Fr.xi (Nat.succ_pos _) (∑ i ∈ Finset.range (l - j₀),
          (St.chartDigit w l x 0 (j₀ + i) : ℝ) * β ^ i) *
        ((St.Fr.A0 (Nat.succ_pos _) ^ (l - j₀))⁻¹ *
          chartXi St.Fr St.B.J₀ St.t₀ (boxVec St.D0 St.B.P (St.chartPt w l x)) *
          St.Fr.A0 (Nat.succ_pos _) ^ (l - j₀))))
    y

open Classical in
/-- Paper: c:finite-tail. The terminal table `𝒯_{U,t,w}(x)` on `V`: on success (a marker in
the lower band, a marker in the upper band, a consistent chart remainder and a reset read from
it) the orbit value of the terminal output at the class of the high word and the state reached
at the reset; `0` on failure and on inconsistent hypothetical inputs. -/
def table {h₀ : ℕ} (tab : TermTable β S h₀) (U : Finset (S → S)) (t w : ℕ)
    (x : Fin (dimP β) → ℝ) : ℂ :=
  if _hlo : (St.lowerSet w x).Nonempty then
    if hup : (St.upperSet w x).Nonempty then
      if _hcons : 0 ≤ St.chartR w ((St.upperSet w x).min' hup) x ∧
          ∀ j ≤ h₀, St.chartR w ((St.upperSet w x).min' hup) x +
            (j : ℝ) / (St.c * β ^ ((St.upperSet w x).min' hup)) < 1 then
        if hres : (St.resetSet w ((St.upperSet w x).min' hup) x).Nonempty then
          if hst : (lowFirst M).run (toLetters β (St.chartWordLF w ((St.upperSet w x).min' hup) x
              (cTermL β St.s w) ((St.resetSet w ((St.upperSet w x).min' hup) x).min' hres +
                (cTermRho St.Fr).length - cTermL β St.s w))) id ∈ St.Fr.V0 then
            St.tableAt tab U t w ((St.upperSet w x).min' hup)
              ((St.resetSet w ((St.upperSet w x).min' hup) x).min' hres + (cTermRho St.Fr).length)
              x ⟨_, hst⟩
          else 0
        else 0
      else 0
    else 0
  else 0

end CTermSetup

end Tables

/-! ### Affine hyperplane arrangements on the parameter cube -/

section Hyperplanes

/-- The unit cube `[0, 1)^m` of the parameter torus. -/
def cTermCube (m : Type) : Set (m → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

/-- Paper: c:ray-tori. A function on the parameter cube is constant off at most `N` affine
hyperplanes: there are at most `N` nonconstant affine functions `t ↦ a·t + b` such that `f`
takes the same value at any two points of `[0,1)^m` with the same sign pattern (the cells of the
arrangement include their lower-dimensional faces: the half-open convention is built in). -/
def CTermPiecewise {m : Type} [Fintype m] (f : (m → ℝ) → ℂ) (N : ℝ) : Prop :=
  ∃ F : Finset ((m → ℝ) × ℝ), (F.card : ℝ) ≤ N ∧ (∀ p ∈ F, p.1 ≠ 0) ∧
    ∀ t ∈ cTermCube m, ∀ t' ∈ cTermCube m,
      (∀ p ∈ F, SignType.sign (∑ k, p.1 k * t k + p.2) =
        SignType.sign (∑ k, p.1 k * t' k + p.2)) → f t = f t'

/-- The Haar average of a function on the parameter torus: its integral over `[0,1)^m`. -/
def cTermHaar {m : Type} [Fintype m] (f : (m → ℝ) → ℂ) : ℂ := ∫ t in cTermCube m, f t

end Hyperplanes

/-! ### The common torus of `c:ray-tori` -/

section CommonTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The parameter `t_l = αn^l/T mod 1`, `α = (β, …, β^{d−1})`, `1 ≤ l ≤ s`, on
`(𝕋^{d−1})^s`; the pair `(l, p)` stands for the degree `l + 1` and the coordinate `β^{p+1}`. -/
def cTermParam (β : ℝ) [Fact (IsIntegral ℤ β)] (s T n : ℕ) : Fin s × Fin (dimP β - 1) → ℝ :=
  fun lp => Int.fract (β ^ ((lp.2 : ℕ) + 1) * (n : ℝ) ^ ((lp.1 : ℕ) + 1) / T)

/-- (c:common-torus): `x_{j,u}(t) = a(P(u+j)+b_j)/M + Uα(P(j)+b_j)/M + U∑_l a_{jl}t_l` for the
data `a, U, M`, the integers `P(u + j) + b_j`, `P(j) + b_j` and the coefficients `a_{jl}`. -/
def cTermTorusPt {s : ℕ} (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (M : ℕ) (vu vj : ℤ) (A : Fin s → ℤ) (t : Fin s × Fin (dimP β - 1) → ℝ) :
    Fin (dimP β) → ℝ :=
  fun k => (a k : ℝ) * vu / M + (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * vj / M +
    ∑ lp : Fin s × Fin (dimP β - 1), (U k lp.2 : ℝ) * (A lp.1 : ℝ) * t lp

/-- The class law `ν_{r,M} = law(ar/M + Ut)`, `t` Haar on `𝕋^{d−1}`, evaluated on a function of
`V` (periodic modulo `ℤ^d`). -/
def cTermClassLaw (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (M r : ℕ)
    (f : (Fin (dimP β) → ℝ) → ℂ) : ℂ :=
  ∫ t in cTermCube (Fin (dimP β - 1)),
    f fun k => (a k : ℝ) * r / M + ∑ p, (U k p : ℝ) * t p

end CommonTorus

/-! ### The four statements -/

/-- Paper: c:terminal (the setup paragraph of Section `c:terminal`). There are marker data
(Lemma `c:marker`: `J₀`, the box `U₀` centred at `p(t₀ + v₀β^{−J₀})` with radius `ε`, and the
least cap `c_min > 2v₀`) such that, for every fixed width `h₀` and all large `w`, every input
`v ≥ 0`, every `D₀ ≥ 1` and every level:

1. a marker at `l` (tested by `D₀A^{R−l−J₀}x_v ∈ U₀`) forces the lift `Y_l = β^{J₀}(t₀ − ∑c_kβ^k)`
   (`c` the lattice vector of the box), the chart remainder `r_l = chartRem(D₀A^{R−l−J₀}x_v)`
   with `v₀/2 < r_l < 2v₀`, and reads all digits of `v/c` below `l` by the half-open rule;
2. at a marker `l` of the lower band, for every `j < h₀`: `r_l + jβ^{−l}/c < c_min`, the high
   words of `(v + j)/c` and `v/c` agree (all places `≥ l`), and the lower words are read exactly:
   `r_l((v + j)/c) = r_l(v/c) + jβ^{−l}/c`;
3. hence, at the cut `L = A₃w + ⌊w/3⌋`, the product machine reading the lower words of
   `(v + j)/c` separately and then the common high word of `v/c` gives the actual cylinder of any
   high-first automaton that reads greedy digits and ignores high zeros. -/
def CTermTerminal : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → ∀ c : ℝ, 0 < c →
  ∃ (B : CTermBox β) (t₀ v₀ cmin : ℝ), 0 < B.ε ∧ 0 < v₀ ∧ t₀ ∈ ZInv β ∧
    B.P = physPoint β (-(t₀ + v₀ / β ^ B.J₀)) ∧ (∀ a ∈ caps β, cmin ≤ a) ∧ 2 * v₀ < cmin ∧
    ∀ h₀ : ℕ, ∃ w₀ : ℕ, ∀ s w : ℕ, w₀ ≤ w → ∀ D : ℕ, 0 < D → ∀ v : ℕ,
      (∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
        cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v) →
          Yh β ((v : ℝ) / c) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) k : ℝ) *
              β ^ (k : ℕ)) ∧
          rh β ((v : ℝ) / c) l = chartRem β D B.P B.J₀ t₀
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v)) ∧
          v₀ / 2 < rh β ((v : ℝ) / c) l ∧ rh β ((v : ℝ) / c) l < 2 * v₀ ∧
          ∀ i < l, digitAt β ((v : ℝ) / c) i = dg β (chartRem β D B.P B.J₀ t₀
            (Amul^[cTermR β s w - l - B.J₀] (cTermPt β c D (cTermR β s w) v))) (l - 1 - i)) ∧
      (∀ l ∈ cTermLowerBand β s w,
        cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v) →
          ∀ j < h₀, rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l) < cmin ∧
            (∀ i, l ≤ i → digitAt β (((v + j : ℕ) : ℝ) / c) i = digitAt β ((v : ℝ) / c) i) ∧
            rh β (((v + j : ℕ) : ℝ) / c) l = rh β ((v : ℝ) / c) l + (j : ℝ) / (c * β ^ l)) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
          (Φ : (Fin h₀ → ℂ) → ℂ) (word : ℕ → ℂ),
        (∀ u K : ℕ, (u : ℝ) / c < β ^ (K + 1) →
          word u = o (M.run (toLetters β (greedyDigitsAt β ((u : ℝ) / c) K)) M.initial)) →
        ∀ W₁ : ℕ, cTermL β s w ≤ W₁ → topPlace β ((v : ℝ) / c) ≤ W₁ →
          (∃ l ∈ cTermLowerBand β s w,
            cTermMarkerTest B D (cTermR β s w) l (cTermPt β c D (cTermR β s w) v)) →
          Φ (fun j => word (v + j)) =
            cTermFinal M (cylTable M o Φ) c (cTermL β s w) W₁ v)

open Classical in
/-- Paper: c:marker-failure. For `v = P(n) + b`, `b ≥ 0`:

1. the failure of the three low requirements has cardinality `O(XH^{−c₀})` on `n ≤ 2X`,
   uniformly for large fixed `w` and for `H = β^w ≤ X^{1/(100(A₃+1))}`, uniformly in `b`;
2. at fixed `w` its normalized `Λ`-weighted upper limit is `O(H^{−c₀})`, uniformly in `b`;
3. on `X ≤ n < 2X` the terminal image `U` (for any common terminal cut `W₁` above all inputs) is
   constant on `O(H)` intervals, apart from `O(XH^{−c₁} + H)` inputs.

The marker box is arbitrary (positive radius); the reset word is `0^{g₀}z` for the frame. -/
def CTermMarkerFailure : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : ℝ, (∃ x : Fld β, (x : ℝ) = c) → 0 < c →
  ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
    (Fr : PisotFrame (lowFirst M) β) (B : CTermBox β), 0 < B.ε → ∀ D : ℕ, 0 < D →
  ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
    (∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
      ∀ b : ℕ,
        ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
          ¬ cTermLowSuccess β B (cTermRho Fr) c D P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ C * X * (β ^ w) ^ (-c₀)) ∧
    (∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : ℕ,
      ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n =>
          ¬ cTermLowSuccess β B (cTermRho Fr) c D P.natDegree w
            ((intEval P n + b : ℤ) : ℝ)),
        ArithmeticFunction.vonMangoldt n ≤ (C * (β ^ w) ^ (-c₀) + η) * X) ∧
    (∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
      ∀ (b W₁ : ℕ), (∀ n ∈ Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊,
          topPlace β (((intEval P n + b : ℤ) : ℝ) / c) ≤ W₁) →
        ∃ (m : ℕ) (a : ℕ → ℕ) (E : Finset ℕ), (m : ℝ) ≤ C * β ^ w ∧ Monotone a ∧
          a 0 ≤ ⌈X⌉₊ ∧ ⌈2 * X⌉₊ ≤ a m ∧
          ((E.card : ℕ) : ℝ) ≤ C * (X * (β ^ w) ^ (-c₁) + β ^ w) ∧
          ∀ i < m, ∀ n ∈ Finset.Ico (a i) (a (i + 1)), ∀ n' ∈ Finset.Ico (a i) (a (i + 1)),
            n ∈ Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ → n' ∈ Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ → n ∉ E → n' ∉ E →
              cTermImage Fr P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / c) =
                cTermImage Fr P.natDegree w W₁ (((intEval P n' + b : ℤ) : ℝ) / c))

/-- Paper: c:ray-tori. There is a fixed `C_{β,c} ∈ ℤ_{>0}` such that for `M = C_{β,c}D₀N_β^R`
and `T = s!M`:

1. `A^{−R}ω/(cD₀) = (a + Uα)/M`, `ω = (−1, 0)`, `α = (β, …, β^{d−1})`, with integral `a, U`
   whose entries are `O(β^{2R})` (uniformly in `R` and `D₀`);
2. (c:common-torus) if `s!(P(n + j) − P(j)) = ∑_l a_{jl}n^l` (integral `a_{jl}`), then on
   `n ≡ u (mod T)` the coordinate of `P(n + j) + b_j` is `x_{j,u}(t)` modulo `ℤ^d` at
   `t_l = αn^l/T mod 1`;
3. (c:class-torus-law) for the input class `v ≡ r (mod M)` the limiting law of `x_v` is
   `ν_{r,M} = law(ar/M + Ut)`, `t` Haar on `𝕋^{d−1}`: for every continuous `ℤ^d`-periodic `f`,
   the averages of `f(x_{r+Mm})`, `m < N`, tend to `∫ f dν_{r,M}`;
4. the terminal tables pull back to functions constant off at most `H^C` affine hyperplanes of
   the common torus, for a fixed `C` (independent of `w`, the class, the shift, the table, `U`
   and `t`). -/
def CTermRayTori : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : ℝ, (∃ x : Fld β, (x : ℝ) = c) → 0 < c →
  ∃ (Cβc : ℕ) (Csize : ℝ), 0 < Cβc ∧
    (∀ D R : ℕ, 0 < D → ∃ (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) ∧
      (∀ k, |(a k : ℝ)| ≤ Csize * β ^ (2 * R)) ∧ (∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) ∧
      (∀ (P : Polynomial ℚ), IntegerValued P → ∀ j : ℕ, ∃ A : Fin P.natDegree → ℤ,
        (∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + j : ℕ) : ℚ) - P.eval (j : ℚ)) =
          ∑ l : Fin P.natDegree, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) ∧
        ∀ (bj : ℤ) (u n : ℕ),
          n ≡ u [MOD P.natDegree.factorial * (Cβc * D * cTermNβ β ^ R)] →
          ∃ z : Fin (dimP β) → ℤ, ∀ k,
            cTermPt β c D R ((intEval P (n + j) + bj : ℤ) : ℝ) k =
              cTermTorusPt a U (Cβc * D * cTermNβ β ^ R) (intEval P (u + j) + bj)
                (intEval P j + bj) A
                (cTermParam β P.natDegree (P.natDegree.factorial * (Cβc * D * cTermNβ β ^ R)) n) k
                + z k) ∧
      (∀ (r : ℕ) (f : (Fin (dimP β) → ℝ) → ℂ), Continuous f →
        (∀ (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), f (x + fun k => (z k : ℝ)) = f x) →
        Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            f (cTermPt β c D R ((r + (Cβc * D * cTermNβ β ^ R) * m : ℕ) : ℝ)))
          atTop (𝓝 (cTermClassLaw a U (Cβc * D * cTermNβ β ^ R) r f)))) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
      (St : CTermSetup β M), St.c = c → (P : Polynomial ℚ) → IntegerValued P →
      P.natDegree = St.s →
      ∃ C : ℝ, ∀ (w : ℕ), 1 ≤ w → ∀ (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
        (∀ k, physPoint β (-((1 / c) / ((St.D0 : ℝ) * β ^ (St.R w)))) k =
          ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) /
            (Cβc * St.D0 * cTermNβ β ^ (St.R w) : ℕ)) →
        ∀ (A : Fin St.s → ℤ), (∀ n : ℕ, ((St.s.factorial : ℕ) : ℚ) *
            (P.eval (n : ℚ) - P.eval 0) = ∑ l : Fin St.s, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) →
          ∀ (b : ℤ) (u : ℕ) (tab : TermTable β S St.h₀) (V : Finset (S → S)) (t : ℕ),
            CTermPiecewise (fun θ => St.table tab V t w
              (cTermTorusPt a U (Cβc * St.D0 * cTermNβ β ^ (St.R w)) (intEval P u + b)
                (intEval P 0 + b) A θ)) ((β ^ w) ^ C)

/-- Paper: c:table-modes. For each fixed complexity exponent `C`, there are
`C' > 100(s(d−1)+1)C` and `η₀, ε > 0` such that the tables (any functions bounded by one,
constant off at most `H^C` affine hyperplanes on each class modulo `T ≤ H^C`), with
`H ≤ X^ε`, can be replaced in sums with the five standard weights over `I ⊆ [1, X]` by their
Haar averages on each class modulo `T` (keeping the actual weighted progression counts of the
constant modes), with total error `O(X log(2X)(H^{−6C} + H^{(s(d−1)+1)C'}X^{−η₀}))`.
At fixed `H` the nonconstant-mode contribution is `o(X)` and the smoothing error is
`O(H^{−6C})` after division by `X`, without a logarithm. -/
def CTermTableModes : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ s : ℕ, 1 ≤ s → ∀ C : ℕ, 1 ≤ C →
  ∃ (C' : ℕ) (η₀ ε K : ℝ), 100 * (s * (dimP β - 1) + 1) * C < C' ∧ 0 < η₀ ∧ 0 < ε ∧
    (∀ X : ℝ, 2 ≤ X → ∀ H : ℝ, 2 ≤ H → H ≤ X ^ ε → ∀ T : ℕ, 0 < T → (T : ℝ) ≤ H ^ C →
      ∀ f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ u θ, ‖f u θ‖ ≤ 1) →
        (∀ u < T, CTermPiecewise (f u) (H ^ C)) →
        ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), 1 ≤ lower → (upper : ℝ) ≤ X →
          ∑ u ∈ Finset.range T,
            ‖∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
                (weight.value n : ℂ) * f u (cTermParam β s T n) -
              cTermHaar (f u) * ∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
                (weight.value n : ℂ)‖ ≤
            K * X * Real.log (2 * X) *
              (H ^ (-(6 * C : ℝ)) + H ^ (((s * (dimP β - 1) + 1) * C' : ℕ) : ℝ) * X ^ (-η₀))) ∧
    (∀ H : ℝ, 2 ≤ H → ∀ T : ℕ, 0 < T → (T : ℝ) ≤ H ^ C → ∀ η : ℝ, 0 < η →
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        ∀ f : ℕ → (Fin s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ u θ, ‖f u θ‖ ≤ 1) →
          (∀ u < T, CTermPiecewise (f u) (H ^ C)) →
          ∀ (weight : Targets.ArithmeticWeight) (lower upper : ℕ), 1 ≤ lower → (upper : ℝ) ≤ X →
            ∑ u ∈ Finset.range T,
              ‖∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
                  (weight.value n : ℂ) * f u (cTermParam β s T n) -
                cTermHaar (f u) * ∑ n ∈ (Finset.Icc lower upper).filter (fun n => n % T = u),
                  (weight.value n : ℂ)‖ ≤ (K * H ^ (-(6 * C : ℝ)) + η) * X)

end GelfondSarnak.PisotNumeration
