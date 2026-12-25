import GelfondSarnak.PisotNumeration.CTermStatement
import GelfondSarnak.PisotNumeration.CAlgResidue
import GelfondSarnak.PisotNumeration.CRankRead
import GelfondSarnak.PisotNumeration.CQuadStatement
import GelfondSarnak.PisotNumeration.COstRMain
import GelfondSarnak.PisotNumeration.CXStmtConcl
import GelfondSarnak.PisotNumeration.CXStmtSystems
import GelfondSarnak.PisotNumeration.CPrimDefs
import GelfondSarnak.LocalLaws.Statements
import Mathlib.Data.Nat.Fib.Zeckendorf

/-!
# Pisot resonances and residue orbits: statements

Paper, Appendix `pisot.tex`:

* Corollary `c:preperiod-residue` ("The exact residual obstruction"), `CPreperiodResidueStatement`,
  with the companion residue-word laws of Theorem `c:rank-character` (last sentence) and of the
  quadratic scores of Theorem `c:quadratic-character` (`CRankResidueWordStatement`,
  `CQuadResidueWordStatement`);
* Proposition `c:pisot-resonance` ("Explicit positive-digit resonance"),
  `CPisotResonanceStatement`;
* Proposition `c:rank-resonance` ("Rank resonance, including its arithmetic criterion"),
  `CRankResonanceStatement`;
* Proposition `c:ostrowski-resonance` ("The exact Ostrowski resonance"), complete,
  `COstResonanceFullStatement`;
* Corollary `c:quadratic-resonance` ("The retained positive-norm quadratic resonance"),
  `CQuadResonanceStatement`;
* Corollary `c:zeckendorf-prime-letters` ("Prime letters in primitive Zeckendorf-automatic
  words"), `CZeckendorfPrimeLettersStatement`;
* Theorem `c:residue-orbits` ("Fixed residue cylinders on the orbit closure"), in full
  generality, `CResidueOrbitsStatement`.

This file contains only definitions and statements; the proofs are in the other files of `PisotResidues`.

## The common-torus resonance (`ResonanceLaw`)

The three resonance propositions `c:pisot-resonance`, `c:rank-resonance` and
`c:quadratic-resonance` have the same shape. A *reading* (`ResReading`) consists of the scale `c`
of the input `v/c`, the cover modulus `D₀` (the torus point of `v` at level `R` is
`x_v = p_R(v/(cD₀)) = cTermPt β c D₀ R v`, Section `c:terminal`), the modulus `D_z` of the
reading, the reading `Z_{s,w} : ℝ^d → ℤ/D_z` itself (degree `s = deg P`, width `w`, so that
`R = (A₃+1)w`, `A₃ = 1000(d+1)(s+1)2^s`, `H = β^w`), and its success set (a marker was found).
`ResonanceLaw Rd z` asserts for a reading `Rd` and an integer score `z`:

1. `ResTorusReading`: the reading and its success set are functions on the torus
   (`ℤ^d`-periodic);
2. `ResAgrees`: for all large `w`, on success at `x_v`, the reading is `z(v) mod D_z` ("agrees with
   `z_+(v) (mod D)` on success");
3. `ResPiecewise`: on every class of the common torus (c:common-torus), the reading and its
   success indicator are constant off at most `H^C` affine hyperplanes ("a finite
   piecewise-constant reading of `x`"; "All coefficients are volumes of finite unions and
   intersections of polyhedra");
4. `ResFailure`: the marker failures along `P(n) + b` have count `O(XH^{−c₄})` for
   `H ≤ X^{1/(100(A₃+1))}`, uniformly in `b`, and normalized `Λ`-weighted upper limit
   `O(H^{−c₄})` at fixed `w` (proof of c:pisot-resonance, from c:marker-failure);
5. `ResFormula`: (c:pisot-resonance-formula) with `w = ⌊ε log_β X⌋`, the class probabilities
   `H_{w,u}(a)` on the common torus `(𝕋^{d−1})^s` and error `O(X^{1−c₃})` in counts;
6. `ResLimits`: the integer and prime class averages (`1/T`, resp. `1_{(u,T)=1}/φ(T)`) converge
   uniformly in all shifts with error `O(H^{−c₄})`, and the actual integer and prime laws
   converge to these limits with a power error (for primes the proof uses Dirichlet GRH,
   `Unconditional.grhDirichlet`).

The constant `C_{β,c}` of Lemma `c:ray-tori` ("There is a fixed `C_{β,c}`") is existential in
`ResonanceLaw`; `M = C_{β,c}D₀N_β^R`, `T = s!M`, and the integral data `a, U` with
`A^{−R}ω/(cD₀) = (a + Uα)/M` (`ResRep`) are unique for given `M`.

## The readings

All readings use a marker box `B` with chart offset `t₀` (Lemma `c:marker`, in the form of
`CTermTerminal`) and the first marker `l` in the band `[A₃w, R]` (`resMarkers`, "seek the first
marker between `A₃w` and `R`"), the marker test `D₀A^{R−l−J₀}x ∈ U₀` (`cTermMarkerTest`), the
chart remainder `r_l` (`chartRem`) and the lattice vector `c = boxVec` of the box:

* the lower digits `e_i`, `i < l`, are read by greedy iteration from `r_l` with the half-open
  convention (`dg`);
* the lifted high word is `Y_l = β^{J₀}(t₀ − ∑_k c_kβ^k)` (`resHigh`, the form of (c:high-lift)
  used in `CTermTerminal`), and `ev(Y_l)` (`resEv`, evaluation `β ↦ 1`, `calgEv`) is its digit
  sum modulo `D`. The paper writes this as `ev((−r_l, y_l) − DA^{R−l}x̃)`, the lattice vector
  identified with `𝒪`, which gives the high word modulo `D𝒪` (Lemma `c:quotient-lift`). At the
  points `x_v` the expression `Y_l` used here is exactly the high word (`CTermTerminal`), and
  under `ℤ^d`-translation it changes by an element of `D₀ℤ[β]`; modulo `D` it is the same
  reading.

Then `Z_w = ∑_{i<l} e_i + ev(Y_l)` (c:pisot-resonance, `D₀ = D`, `c = 1`),
`Z^G_w = ev(Y_l) + z_G^{low}(round(cβ^l r_l))` with the low contribution set to zero outside the
rank range (c:rank-resonance, `D₀ = D`, `c` from c:rank-trace), and
`W_w = 2(∑_{i<l} e_i + ev(Y_l)) − e_0 (mod 2(a−2))` on the cover `D₀ = 2(a−2)`
(c:quadratic-resonance). All readings are `0` on failure.

## Conventions and deviations from the paper

* Residue laws are stated as weighted counts `∑_{n ∈ I} h(n)(…)` for all five standard weights
  (`ArithmeticWeight`), which contains the paper's integer, prime and `Λ` samples; probabilities
  `Pr_X` are these counts divided by `⌊X⌋` resp. `π(X)`.
* Targets are integers compared by `Int.ModEq` (the paper's residues `a_j`).
* `ResFormula` and `ResLimits` hold for every finite set `S` of positions (the paper inherits
  the quantifiers of c:pisot-character, `|S| = 1` if `s = 1`; the formula itself does not need
  this).
* Negative inputs (finitely many `n`) get score `0`, as for all scores of Main Theorem C.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets GelfondSarnak.Automata
open MeasureTheory Filter Topology

/-! ## Corollary `c:preperiod-residue` -/

section ResidueWord

open Classical in
/-- The weighted residue-word count `∑_{n ∈ I} h(n) ∏_{j∈S} 1_{z(P(n+j)+b_j) ≡ a_j (mod m)}`. -/
def resWordSum (z : ℤ → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (m : ℕ) (a : ℕ → ℤ)
    (wt : ArithmeticWeight) (I : Finset ℕ) : ℝ :=
  ∑ n ∈ I, wt.value n *
    ∏ j ∈ S, (if z (intEval P (n + j) + b j) ≡ a j [ZMOD m] then (1 : ℝ) else 0)

/-- Paper: c:preperiod-residue, the count formula for one score `z` with obstruction `D`:
with `g₀ = (m, D)`, every fixed word of residues has count
`(g₀/m)^{|S|} #{n : z(P(n+j)+b_j) ≡ a_j (mod g₀) (j ∈ S)} + O_m(X^{1−c_m})`, for the five standard
weights (integer starts, prime starts, `Λ` weights, and `μ`, `λ`), uniformly in intervals
`I ⊆ [1, X]`, one arithmetic progression, the shifts `b_j ≥ 0` and the residues `a_j`. -/
def ResidueWordLaw (z : ℤ → ℤ) (D : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ cm C : ℝ, 0 < cm ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
    ∀ (b : ℕ → ℕ) (a : ℕ → ℤ),
      |resWordSum z P S b m a wt (cut.indices ⌊X⌋₊) -
        ((Nat.gcd m D : ℝ) / m) ^ S.card *
          resWordSum z P S b (Nat.gcd m D) a wt (cut.indices ⌊X⌋₊)| ≤ C * X ^ (1 - cm)

/-- The order `𝒪 = ℤ[β]` as a subalgebra of `ℝ`. -/
abbrev resOrder (β : ℝ) : Subalgebra ℤ ℝ := Algebra.adjoin ℤ ({β} : Set ℝ)

/-- `β` as an element of `𝒪 = ℤ[β]`. -/
def resOrderGen (β : ℝ) : resOrder β := ⟨β, Algebra.subset_adjoin (Set.mem_singleton β)⟩

/-- Paper: c:preperiod-residue, last assertion: in case (B), if `ev : 𝒪 → ℤ/Dℤ` sends `β` to
`1`, then `z_λ(v) ≡ v + λ(C(v)) − ev(C(v)) (mod D)` for every integer `v ≥ 0`, where `C(v)` is the
entry state of Lemma `c:preperiod-entry` (`ccharEntryState`, an element of `𝒪`). Also: such an
`ev` exists ("Evaluation at `β = 1` is well defined modulo `f(1)`"). The congruence is stated for
every nonintegral Pisot number and every integer table `λ`; it is a pointwise identity. -/
def CPreperiodCongruence : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (∃ ev : resOrder β →+* ZMod (resonanceD β), ev (resOrderGen β) = 1) ∧
    ∀ ev : resOrder β →+* ZMod (resonanceD β), ev (resOrderGen β) = 1 →
    ∀ (lam : ℝ → ℤ) (v : ℕ), ∃ hC : ccharEntryState β (v : ℝ) ∈ resOrder β,
      ((ccharPreperiodScore β lam v : ℤ) : ZMod (resonanceD β)) =
        (v : ZMod (resonanceD β)) + (lam (ccharEntryState β (v : ℝ)) : ZMod (resonanceD β)) -
          ev ⟨ccharEntryState β (v : ℝ), hC⟩

/-- Paper: c:preperiod-residue (Corollary "The exact residual obstruction"), complete:

1. case (P): the count formula for `z(v) = z_+(v/c)`, `c ∈ ℚ(β)`, `c > 0` (this contains the score
   `z_+(v)` of case (B), which is case (P) with `c = 1`), with the quantifiers of
   c:pisot-character (`PisotRowData`);
2. case (B) (`d ≥ 3` or `N_β > 1`): the count formula for the full preperiod score `z_λ` of
   Lemma `c:preperiod-entry`, every integer table `λ` with `λ(0) = 0`;
3. the congruence `z_λ(v) ≡ v + λ(C(v)) − ev(C(v)) (mod D)` (`CPreperiodCongruence`). -/
def CPreperiodResidueStatement : Prop :=
  (∀ R : PisotRowData,
    ResidueWordLaw (fun v => (pisotScore R.β R.c v : ℤ)) (resonanceD R.β) R.P R.S) ∧
  (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) → ∀ lam : ℝ → ℤ, lam 0 = 0 →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) →
      ResidueWordLaw (ccharPreperiodScore β lam) (resonanceD β) P S) ∧
  CPreperiodCongruence

/-- Paper: c:rank-character, last sentence ("In particular its residue-word law is the formula
of Corollary c:preperiod-residue"): the count formula for the rank score `z_G` under
(c:rank-trace), with `D = |f(1)|` and the quantifiers of c:pisot-character. Needed for
c:rank-resonance. -/
def CRankResidueWordStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (mu : ℝ → ℕ), (∀ y ∈ caps β, 0 < mu y) → ∀ (bstar : ℝ → ℕ → ℤ) (c : Fld β),
    0 < (c : ℝ) → CRankTrace β mu c →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) →
      ResidueWordLaw (crankScore β mu bstar) (resonanceD β) P S

/-- Paper: c:quadratic-character, final paragraph of the proof ("Finally finite Fourier
inversion leaves only the modes factoring through reduction modulo `g = (m, D_F)`"): the count
formula for the quadratic scores `F = Z, S` with `D_F` (`D_S = 2(a−2)` for positive norm). Needed
for c:quadratic-resonance ("the residual law of the full finite sum `S` modulo `2(a−2)`"). -/
def CQuadResidueWordStatement : Prop :=
  ∀ (q : CQuadData) (F : CQuadScore) (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) →
      ResidueWordLaw (cquadScore q.β F) (cquadDF q F) P S

end ResidueWord

/-! ## The common-torus resonance -/

section Resonance

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-resonance, c:rank-resonance, c:quadratic-resonance. A finite residue
reading on the torus: the scale `c` of the input `v/c`, the cover modulus `D₀` (torus point
`x_v = p_R(v/(cD₀))`), the modulus `D_z` of the reading, the reading `Z_{s,w}` (degree `s`,
width `w`) and its success set. -/
structure ResReading where
  /-- The scale `c` (input `v/c`) -/
  c : ℝ
  /-- The cover modulus `D₀` -/
  D₀ : ℕ
  /-- The modulus of the reading -/
  Dz : ℕ
  /-- The reading `Z_{s,w}(x)` -/
  read : ℕ → ℕ → (Fin (dimP β) → ℝ) → ZMod Dz
  /-- The success set of the marker search -/
  succ : ℕ → ℕ → (Fin (dimP β) → ℝ) → Prop

/-- The class modulus `M = C_{β,c}D₀N_β^R` of Lemma `c:ray-tori`. -/
def resM (D₀ Cβc R : ℕ) : ℕ := Cβc * D₀ * cTermNβ β ^ R

/-- The common-torus modulus `T = s!M` of Lemma `c:ray-tori`. -/
def resT (s D₀ Cβc R : ℕ) : ℕ := s.factorial * resM β D₀ Cβc R

/-- Paper: c:ray-tori. The representation `A^{−R}ω/(cD₀) = (a + Uα)/M`, `ω = (−1, 0)`,
`α = (β, …, β^{d−1})`, `M = C_{β,c}D₀N_β^R`, with integral `a, U` (in power-basis coordinates:
`p_R(1/(cD₀)) = (a + Uα)/M`). For given `M` the data `a, U` are unique. -/
def ResRep (c : ℝ) (D₀ Cβc R : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) : Prop :=
  ∀ k, physPoint β (-((1 / c) / ((D₀ : ℝ) * β ^ R))) k =
    ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (resM β D₀ Cβc R : ℕ)

/-- The coefficients `a_{jl}`, `1 ≤ l ≤ s`, of `s!(P(n + j) − P(j)) = ∑_l a_{jl} n^l`
(`COst.rowCoeff`). -/
def resRowA (P : Polynomial ℚ) (j : ℕ) : Fin P.natDegree → ℤ :=
  fun l => COst.rowCoeff P j ((l : ℕ) + 1)

variable {β}

/-- Paper: (c:common-torus). The coordinate `x_{j,u}(t)` of the input `P(n+j) + b_j` on the class
`n ≡ u (mod T)`, as a function of the common torus parameter `t ∈ (𝕋^{d−1})^s`. -/
def resTorusPt (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (b : ℕ → ℕ) (R j u : ℕ)
    (t : Fin P.natDegree × Fin (dimP β - 1) → ℝ) : Fin (dimP β) → ℝ :=
  cTermTorusPt a U (resM β Rd.D₀ Cβc R) (intEval P (u + j) + b j) (intEval P j + b j)
    (resRowA P j) t

open Classical in
/-- Paper: c:pisot-resonance. The class probability
`H_{w,u}(a) = Pr_{t ∈ (𝕋^{d−1})^s}{Z_w(x_{j,u}(t)) ≡ a_j (mod g) (j ∈ S)}`. -/
def resClassProb (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ) : ℝ :=
  (volume {t | t ∈ cTermCube (Fin P.natDegree × Fin (dimP β - 1)) ∧
    ∀ j ∈ S, ((Rd.read P.natDegree w
        (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℤ) ≡ tgt j
      [ZMOD g]}).toReal

/-- Paper: c:pisot-resonance. The integer class average `∑_{u mod T} T^{−1} H_{w,u}(a)`. -/
def resIntLaw (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w : ℕ) : ℝ :=
  ((resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) : ℕ) : ℝ)⁻¹ *
    ∑ u ∈ Finset.range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)),
      resClassProb Rd Cβc a U P S b g tgt w u

/-- Paper: c:pisot-resonance. The prime class average
`∑_{u mod T} 1_{(u,T)=1} φ(T)^{−1} H_{w,u}(a)`. -/
def resPrimeLaw (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w : ℕ) : ℝ :=
  ((Nat.totient (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) : ℕ) : ℝ)⁻¹ *
    ∑ u ∈ (Finset.range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))).filter
        (fun u => Nat.Coprime u (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))),
      resClassProb Rd Cβc a U P S b g tgt w u

/-- The width `w = ⌊ε log_β X⌋`. -/
def resW (β ε X : ℝ) : ℕ := ⌊ε * Real.logb β X⌋₊

/-- The number of primes `p ≤ X`. -/
def resPrimeCount (X : ℝ) : ℕ := ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card

/-- (1) The reading and its success set are functions on the torus `ℝ^d/ℤ^d`. -/
def ResTorusReading (Rd : ResReading β) : Prop :=
  ∀ (s w : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ),
    Rd.read s w (x + fun k => (z k : ℝ)) = Rd.read s w x ∧
      (Rd.succ s w (x + fun k => (z k : ℝ)) ↔ Rd.succ s w x)

/-- (2) Paper: c:pisot-resonance, "agrees with `z_+(v) (mod D)` on success": for all large `w`,
on success at the torus point `x_v = p_R(v/(cD₀))` of an integer `v ≥ 0`, the reading is
`z(v) mod D_z`. -/
def ResAgrees (Rd : ResReading β) (z : ℤ → ℤ) : Prop :=
  ∀ s : ℕ, ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ v : ℕ,
    Rd.succ s w (cTermPt β Rd.c Rd.D₀ (cTermR β s w) v) →
      Rd.read s w (cTermPt β Rd.c Rd.D₀ (cTermR β s w) v) = ((z v : ℤ) : ZMod Rd.Dz)

open Classical in
/-- (3) Paper: c:pisot-resonance ("This is a finite piecewise-constant reading of `x`") and
c:ray-tori ("Terminal tables and finite readings pull back to functions constant off at most
`H^C` affine hyperplanes"): on every class `u` of the common torus, for every position `j` and
all shifts, the reading and the success indicator pulled back along `x_{j,u}` are constant off
at most `H^C` affine hyperplanes of `(𝕋^{d−1})^s`, `H = β^w`. -/
def ResPiecewise (Rd : ResReading β) (Cβc : ℕ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → ∀ j : ℕ, ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w →
    ∀ a U, ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U → ∀ (b : ℕ → ℕ) (u : ℕ),
      CTermPiecewise (fun t => (((Rd.read P.natDegree w
          (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℕ) : ℂ))
        ((β ^ w) ^ C) ∧
      CTermPiecewise (fun t => if Rd.succ P.natDegree w
          (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t) then (1 : ℂ) else 0)
        ((β ^ w) ^ C)

open Classical in
/-- (4) Paper: proof of c:pisot-resonance ("The proof of Lemma c:marker-failure, with just
the first marker test, bounds integer failures by `O(XH^{−c₄})`, uniformly for
`H ≤ X^{1/(100(A₃+1))}` and also for fixed sufficiently large `w`"; at fixed `w` the normalized
`Λ`-weighted upper limit is `O(H^{−c₄})`): marker failures along `v = P(n) + b`, `n ≤ 2X`,
uniformly in `b ≥ 0`. -/
def ResFailure (Rd : ResReading β) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∃ c₄ C : ℝ, 0 < c₄ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
    (∀ X : ℝ, 1 ≤ X → β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) →
      ∀ b : ℕ,
        ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
            (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))).card :
            ℕ) : ℝ) ≤ C * X * (β ^ w) ^ (-c₄)) ∧
    (∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : ℕ,
      ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ Rd.succ P.natDegree w
          (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))),
        ArithmeticFunction.vonMangoldt n ≤ (C * (β ^ w) ^ (-c₄) + η) * X)

open Classical in
/-- The weighted residue count `∑_{lo ≤ n ≤ up} h(n) ∏_{j∈S} 1_{z(P(n+j)+b_j) ≡ a_j (mod g)}`. -/
def resCount (z : ℤ → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (g : ℕ) (tgt : ℕ → ℤ)
    (wt : ArithmeticWeight) (lo up : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc lo up, wt.value n *
    ∏ j ∈ S, (if z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g] then (1 : ℝ) else 0)

/-- (5) Paper: (c:pisot-resonance-formula). For `w = ⌊ε log_β X⌋` with sufficiently small fixed
`ε > 0`, for every divisor `g` of `D_z` and every target word `a_j`, on each of the five weighted
samples (in particular integers and primes) over any interval `[lo, up] ⊆ [1, X]`,
`∑ h(n) ∏_j 1_{z(P(n+j)+b_j) ≡ a_j (g)} = ∑_{u mod T} H_{w,u}(a) ∑_{n ≡ u (T)} h(n) + O(X^{1−c₃})`,
uniformly in the shifts. -/
def ResFormula (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ g : ℕ, 1 ≤ g → g ∣ Rd.Dz →
    ∃ c₃ C : ℝ, 0 < c₃ ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ a U, ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree (resW β ε X)) a U →
      ∀ (wt : ArithmeticWeight) (lo up : ℕ), 1 ≤ lo → (up : ℝ) ≤ X →
      ∀ (b : ℕ → ℕ) (tgt : ℕ → ℤ),
        |resCount z P S b g tgt wt lo up -
          ∑ u ∈ Finset.range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (resW β ε X))),
            resClassProb Rd Cβc a U P S b g tgt (resW β ε X) u *
              ∑ n ∈ (Finset.Icc lo up).filter (fun n =>
                  n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (resW β ε X)) = u),
                wt.value n| ≤ C * X ^ (1 - c₃)

/-- (6) Paper: c:pisot-resonance, "Replacing the class probabilities by `1/T` for integers or by
`1_{(u,T)=1}/φ(T)` for primes defines quantities converging uniformly in all `b_j` as `w → ∞`, with
error `O(H^{−c₄})`. The actual laws converge to those limits with a power error for integers and,
using Dirichlet GRH, a power error for primes." -/
def ResLimits (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, ∀ g : ℕ, 1 ≤ g → g ∣ Rd.Dz →
  ∃ Lint Lpr : (ℕ → ℕ) → (ℕ → ℤ) → ℝ,
    (∃ c₄ C : ℝ, 0 < c₄ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
      ∀ a U, ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U →
      ∀ (b : ℕ → ℕ) (tgt : ℕ → ℤ),
        |resIntLaw Rd Cβc a U P S b g tgt w - Lint b tgt| ≤ C * (β ^ w) ^ (-c₄) ∧
        |resPrimeLaw Rd Cβc a U P S b g tgt w - Lpr b tgt| ≤ C * (β ^ w) ^ (-c₄)) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X → ∀ (b : ℕ → ℕ) (tgt : ℕ → ℤ),
      |resCount z P S b g tgt .unit 1 ⌊X⌋₊ - (⌊X⌋₊ : ℝ) * Lint b tgt| ≤ C * X ^ (1 - c) ∧
      |resCount z P S b g tgt .prime 1 ⌊X⌋₊ - (resPrimeCount X : ℝ) * Lpr b tgt| ≤
        C * X ^ (1 - c))

/-- Paper: the common-torus resonance law of a reading `Rd` for the score `z`
(c:pisot-resonance, c:rank-resonance, c:quadratic-resonance): there is a constant `C_{β,c}` of
Lemma `c:ray-tori` (with the representations `ResRep` at every level) such that the parts
(1)–(6) hold. -/
def ResonanceLaw (Rd : ResReading β) (z : ℤ → ℤ) : Prop :=
  ∃ Cβc : ℕ, 0 < Cβc ∧ (∀ R : ℕ, ∃ a U, ResRep β Rd.c Rd.D₀ Cβc R a U) ∧
    ResTorusReading Rd ∧ ResAgrees Rd z ∧ ResPiecewise Rd Cβc ∧ ResFailure Rd ∧
    ResFormula Rd z Cβc ∧ ResLimits Rd z Cβc

/-- Paper: c:pisot-resonance ("For `P(n) = n` the one-position integer limit is uniform modulo
every fixed modulus") and c:rank-resonance ("At `v = n + b` the integer law is uniform modulo
every fixed modulus"), with the power error supplied by Corollary c:preperiod-residue: for every
`m ≥ 1`, `#{n ≤ X : z(n + b) ≡ r (mod m)} = X/m + O_m(X^{1−c_m})`, uniformly in `b ≥ 0` and `r`. -/
def ResLinearUniform (z : ℤ → ℤ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c C : ℝ, 0 < c ∧ ∀ X : ℝ, 2 ≤ X → ∀ (b : ℕ) (r : ℤ),
    |((((Finset.Icc 1 ⌊X⌋₊).filter fun n => z ((n + b : ℕ) : ℤ) ≡ r [ZMOD m]).card : ℕ) : ℝ) -
      (⌊X⌋₊ : ℝ) / m| ≤ C * X ^ (1 - c)

end Resonance

/-! ## The marker readings -/

section Readings

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-resonance. The marker band "between `A₃w` and `R`": the levels
`A₃w ≤ l ≤ R` at which the test `D₀A^{R−l−J₀}x ∈ U₀` is defined (`l + J₀ ≤ R`). -/
def resBand (B : CTermBox β) (s w : ℕ) : Finset ℕ :=
  (Finset.Icc (cTermA3 β s * w) (cTermR β s w)).filter fun l => l + B.J₀ ≤ cTermR β s w

open Classical in
/-- The markers in the band at the torus point `x` (cover modulus `D₀`). -/
def resMarkers (B : CTermBox β) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) : Finset ℕ :=
  (resBand β B s w).filter fun l => cTermMarkerTest B D₀ (cTermR β s w) l x

/-- The first marker `l` ("seek the first marker"; `0` if there is none). -/
def resFirst (B : CTermBox β) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) : ℕ :=
  if h : (resMarkers β B D₀ s w x).Nonempty then (resMarkers β B D₀ s w x).min' h else 0

/-- The chart point `A^{R−l−J₀}x` at the first marker. -/
def resChartPt (B : CTermBox β) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) : Fin (dimP β) → ℝ :=
  Amul^[cTermR β s w - resFirst β B D₀ s w x - B.J₀] x

/-- The chart remainder `r_l` at the first marker (Lemma `c:quotient-lift`, `chartRem`). -/
def resRem (B : CTermBox β) (t₀ : ℝ) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) : ℝ :=
  chartRem β D₀ B.P B.J₀ t₀ (resChartPt β B D₀ s w x)

/-- The lower digit `e_i`, `i < l`, read from `r_l` by greedy iteration (half-open rule). -/
def resLowDigit (B : CTermBox β) (t₀ : ℝ) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) (i : ℕ) : ℕ :=
  dg β (resRem β B t₀ D₀ s w x) (resFirst β B D₀ s w x - 1 - i)

/-- The lower digit sum `∑_{0 ≤ i < l} e_i`. -/
def resLowSum (B : CTermBox β) (t₀ : ℝ) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) : ℕ :=
  ∑ i ∈ Finset.range (resFirst β B D₀ s w x), resLowDigit β B t₀ D₀ s w x i

/-- The lifted high word `Y_l = β^{J₀}(t₀ − ∑_k c_kβ^k)` at the first marker, `c` the lattice
vector of the marker box (c:high-lift, in the form of `CTermTerminal`). -/
def resHigh (B : CTermBox β) (t₀ : ℝ) (D₀ s w : ℕ) (x : Fin (dimP β) → ℝ) : ℝ :=
  β ^ B.J₀ * (t₀ - ∑ k, (boxVec D₀ B.P (resChartPt β B D₀ s w x) k : ℝ) * β ^ (k : ℕ))

open Classical in
/-- Evaluation `β ↦ 1` (`calgEv`) of a real number of `ℤ[1/β]`, `0` elsewhere. -/
def resEv (y : ℝ) : ZMod (resonanceD β) :=
  if h : y ∈ ZInv β then calgEv β ⟨y, h⟩ else 0

open Classical in
/-- Paper: c:pisot-resonance. The reading
`Z_w(x) = ∑_{0≤i<l} e_i + ev((−r_l, y_l) − DA^{R−l}x̃) (mod D)` at the first marker `l`
(cover `D₀ = D`), `0` on failure. -/
def pisotReadZ (B : CTermBox β) (t₀ : ℝ) (s w : ℕ) (x : Fin (dimP β) → ℝ) :
    ZMod (resonanceD β) :=
  if (resMarkers β B (resonanceD β) s w x).Nonempty then
    (resLowSum β B t₀ (resonanceD β) s w x : ZMod (resonanceD β)) +
      resEv β (resHigh β B t₀ (resonanceD β) s w x)
  else 0

/-- Paper: c:pisot-resonance. The reading of `z_+(v) (mod D)`: `c = 1`, `D₀ = D`. -/
def pisotReading (B : CTermBox β) (t₀ : ℝ) : ResReading β where
  c := 1
  D₀ := resonanceD β
  Dz := resonanceD β
  read := pisotReadZ β B t₀
  succ s w x := (resMarkers β B (resonanceD β) s w x).Nonempty

/-- Paper: c:rank-reading (and the paragraph after it). The low contribution: the score
`b_*(a, b) + ∑_{i<l} d_i` of the length-`l` object of rank `u = round(cβ^l r)` from cap one ("the
nearest integer to the affine value `u_l`, with the upper integer at a tie"), and `0` outside the
rank range `0 ≤ u < G_l` ("On success with an invalid hypothetical rank, keep the lifted high
class and set the low contribution to zero"). -/
def rankResLow (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (l : ℕ) (r : ℝ) : ℤ :=
  if 0 ≤ round (c * β ^ l * r) ∧ round (c * β ^ l * r) < (crankG β mu l : ℤ) then
    crankLowScore β mu bstar l (round (c * β ^ l * r)).toNat
  else 0

open Classical in
/-- Paper: c:rank-resonance. The extended rank-residue reading
`Z^G_w(x) = ev(Y_l) + z_G^{low}(round(cβ^l r_l)) (mod D)` of Lemma `c:rank-reading` with
`M₁ = D`, at the first marker; `0` on failure. -/
def rankReadZ (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (B : CTermBox β) (t₀ : ℝ) (s w : ℕ)
    (x : Fin (dimP β) → ℝ) : ZMod (resonanceD β) :=
  if (resMarkers β B (resonanceD β) s w x).Nonempty then
    (rankResLow β mu bstar c (resFirst β B (resonanceD β) s w x)
        (resRem β B t₀ (resonanceD β) s w x) : ZMod (resonanceD β)) +
      resEv β (resHigh β B t₀ (resonanceD β) s w x)
  else 0

/-- Paper: c:rank-resonance. The reading of `z_G(v) (mod D)`: scale `c` of (c:rank-trace),
`M₁ = D₀ = D`. -/
def rankReading (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (B : CTermBox β) (t₀ : ℝ) :
    ResReading β where
  c := c
  D₀ := resonanceD β
  Dz := resonanceD β
  read := rankReadZ β mu bstar c B t₀
  succ s w x := (resMarkers β B (resonanceD β) s w x).Nonempty

open Classical in
/-- Paper: c:quadratic-resonance. The reading
`W_w(x) = 2Z_w(x) − e_0(x) (mod 2(a−2))` on the cover `D₀ = 2D`: `Z_w = ∑_{i<l} e_i + ev(Y_l)` read
modulo `D` ("the high lift on the larger cover determines the needed high value modulo `a−2`")
and the central digit `e_0` read by the same marker; `0` on failure. -/
def quadReadW (B : CTermBox β) (t₀ : ℝ) (s w : ℕ) (x : Fin (dimP β) → ℝ) :
    ZMod (2 * resonanceD β) :=
  if (resMarkers β B (2 * resonanceD β) s w x).Nonempty then
    ((2 * ((resLowSum β B t₀ (2 * resonanceD β) s w x : ℤ) +
        ((resEv β (resHigh β B t₀ (2 * resonanceD β) s w x)).val : ℤ)) -
      (resLowDigit β B t₀ (2 * resonanceD β) s w x 0 : ℤ) : ℤ) : ZMod (2 * resonanceD β))
  else 0

/-- Paper: c:quadratic-resonance. The reading of `S(v) (mod 2(a−2))`: `c = 1`, `D₀ = 2D`. -/
def quadReading (B : CTermBox β) (t₀ : ℝ) : ResReading β where
  c := 1
  D₀ := 2 * resonanceD β
  Dz := 2 * resonanceD β
  read := quadReadW β B t₀
  succ s w x := (resMarkers β B (2 * resonanceD β) s w x).Nonempty

end Readings

/-! ## Proposition `c:pisot-resonance` -/

/-- Paper: c:pisot-resonance (Proposition "Explicit positive-digit resonance"). For every
nonintegral Pisot number `β` there is a marker (box `U₀`, `J₀`, chart offset `t₀ ∈ ℤ[1/β]`,
Lemma `c:marker`) such that the reading `Z_w` of `z_+(v) (mod D)` (`pisotReading`, `D₀ = D`,
`c = 1`) satisfies the common-torus resonance law `ResonanceLaw` (finite piecewise-constant
reading agreeing with `z_+ (mod D)` on success, marker failures, the formula
(c:pisot-resonance-formula) with error `O(X^{−c₃})`, the uniform limits with error `O(H^{−c₄})`
and the power rates for integers and primes), and for `P(n) = n` the integer law of `z_+` is
uniform modulo every fixed modulus. -/
def CPisotResonanceStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∃ (B : CTermBox β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧
      ResonanceLaw (pisotReading β B t₀) (fun v => (pisotScore β 1 v : ℤ)) ∧
      ResLinearUniform (fun v => (pisotScore β 1 v : ℤ))

/-! ## Proposition `c:rank-resonance` -/

/-- `H₀ = gcd(D, G₁ − 1, …, G_{d−1} − 1)` in the standard convention (`m(a) = 1`, `b_* = 0`); the
definition `LocalLaws.rankH0` is used. -/
abbrev rankH0Std (β : ℝ) [Fact (IsIntegral ℤ β)] : ℕ := LocalLaws.rankH0 β (fun _ => 1)

open Classical in
/-- Paper: c:rank-resonance, the arithmetic criterion. In the standard convention, if
(c:rank-trace) holds from `i₀ = 0`:

1. `H₀ = gcd_{i≥0}(G_i − 1) = gcd(D, G₁ − 1, …, G_{d−1} − 1)`: a natural number divides every
   `G_i − 1` iff it divides `H₀`;
2. `z_G(v) ≡ v (mod H₀)` ("Formula (c:rank-value) gives `z_G(v) ≡ v (mod H₀)`");
3. (c:rank-congruence): if `(gcd(m, D), N_β) = 1` and `g₁ = (m, H₀)`, then at one polynomial input
   `v = P(n) + b`, `Pr_X(z_G(v) ≡ r (mod m)) = (g₁/m) Pr_X(v ≡ r (mod g₁)) + O_m(X^{−c_m})`, stated
   as weighted counts for the five weights over intervals `[lo, up] ⊆ [1, X]`, uniformly in `b, r`
   (the normalized integer/prime form is `LocalLaws.RankCongruenceInput`);
4. "The modulus condition is automatic for units". -/
def CRankCriterionStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ c : Fld β, 0 < (c : ℝ) →
    (∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ)) →
    (∀ g : ℕ, (∀ i : ℕ, (g : ℤ) ∣ (crankG β (fun _ => 1) i : ℤ) - 1) ↔ g ∣ rankH0Std β) ∧
    (∀ v : ℕ, crankScore β (fun _ => 1) (fun _ _ => 0) v ≡ v [ZMOD rankH0Std β]) ∧
    (∀ m : ℕ, 1 ≤ m → Nat.Coprime (Nat.gcd m (resonanceD β)) (calgNβ β) →
      ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' C : ℝ, 0 < c' ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ (wt : ArithmeticWeight) (lo up : ℕ), 1 ≤ lo → (up : ℝ) ≤ X → ∀ (b : ℕ) (r : ℤ),
          |∑ n ∈ Finset.Icc lo up, wt.value n *
              (if crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) ≡ r [ZMOD m]
                then (1 : ℝ) else 0) -
            ((Nat.gcd m (rankH0Std β) : ℝ) / m) * ∑ n ∈ Finset.Icc lo up, wt.value n *
              (if intEval P n + b ≡ r [ZMOD (Nat.gcd m (rankH0Std β))] then (1 : ℝ) else 0)| ≤
            C * X ^ (1 - c')) ∧
    (calgNβ β = 1 → ∀ m : ℕ, Nat.Coprime (Nat.gcd m (resonanceD β)) (calgNβ β))

/-- Paper: c:rank-resonance (Proposition "Rank resonance, including its arithmetic
criterion"), complete:

1. for every rank system of Section `c:ranks` (positive multiplicities, integer terminal table
   `b_*`) under (c:rank-trace), there is a marker such that the extended rank-residue reading
   `Z^G_w` (`rankReading`, `M₁ = D`, scale `c`) satisfies the common-torus resonance law (the exact
   finite residual-law formula with a power error and the convergence assertions of
   c:pisot-resonance), and at `v = n + b` the integer law of `z_G` is uniform modulo every fixed
   modulus;
2. the arithmetic criterion `CRankCriterionStatement`;
3. (c:rank-congruence) in the normalized form `LocalLaws.RankCongruenceInput` (integer or
   prime starts, `Pr_X` normalized by `⌊X⌋` resp. `π(X)`, uniformly in `b ≥ 0`); it follows
   from item 2 and is proved as `rankCongruenceInput_holds`. -/
def CRankResonanceStatement : Prop :=
  (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (mu : ℝ → ℕ), (∀ y ∈ caps β, 0 < mu y) → ∀ (bstar : ℝ → ℕ → ℤ) (c : Fld β),
    0 < (c : ℝ) → CRankTrace β mu c →
      ∃ (B : CTermBox β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv β ∧
        ResonanceLaw (rankReading β mu bstar (c : ℝ) B t₀) (crankScore β mu bstar) ∧
        ResLinearUniform (crankScore β mu bstar)) ∧
  CRankCriterionStatement ∧ LocalLaws.RankCongruenceInput

/-! ## Proposition `c:ostrowski-resonance` -/

/-- Paper: c:ostrowski-resonance, last sentence: "In particular the latter applies when every
partial quotient is divisible by `d_α` [...] If all partial quotients are divisible by `d_α`,
take `j₀ = 0`, `r_* = s_* = 1`": then `j₀ = 0, r_* = s_* = 1` is an admissible choice, and for
`|S| ≤ s` the word law `W_c(w)` is uniform for every `m`. -/
def COstResonanceDivisibleStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), COst.Bounded a A → (∀ i, 1 ≤ i → COst.dAlpha a A ∣ a i) →
    COst.ResChoice a (COst.dAlpha a A) 0 1 1 ∧
    ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ (S : Finset ℕ), S.card ≤ P.natDegree → ∀ (b : ℕ → ℕ) (m : ℕ), 1 ≤ m →
    ∀ (c : ℕ) (w : ℕ → ℤ), COst.Wlaw a A P S b m 0 1 1 c w = (1 / (m : ℝ)) ^ S.card

/-- The partial quotients are purely periodic. -/
def COstPurelyPeriodic (a : ℕ → ℕ) : Prop := ∃ p : ℕ, 1 ≤ p ∧ ∀ i, 1 ≤ i → a (i + p) = a i

/-- Paper: c:ostrowski-resonance, "including purely periodic expansions" (and
c:ostrowski-density, "This holds for every eventually periodic continued fraction", for the purely
periodic ones): for purely periodic bounded partial quotients every partial quotient is
divisible by `d_α`, and (c:ostrowski-density) holds. -/
def COstPeriodicDivisibleStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), COst.Bounded a A → COstPurelyPeriodic a →
    (∀ i, 1 ≤ i → COst.dAlpha a A ∣ a i) ∧ COst.DensityCondition a A

/-- Paper: c:ostrowski-resonance (Proposition "The exact Ostrowski resonance"), complete: the
choice of `j₀, r_*, s_*`, the finite arc readings `C`, `G_c`, the identity
(c:ostrowski-residue-identity), the formula (c:ostrowski-resonance-formula) for the five weights,
uniform in the shifts, with an additional fixed progression, the two uniformity assertions, the
uniform formula, and the divisible and purely periodic cases. All components except the last two
are proved in `PisotNumeration/COst*.lean`. -/
def COstResonanceFullStatement : Prop :=
  COst.COstResidueChoice ∧ COst.COstResidueArcs ∧ COst.COstResidueIdentity ∧
    COst.COstResonanceStatement ∧ COst.COstResonanceUniformOne ∧
    COst.COstResonanceUniformCoprime ∧ COst.COstResonanceUniformLaw ∧
    COstResonanceDivisibleStatement ∧ COstPeriodicDivisibleStatement

/-! ## Corollary `c:quadratic-resonance` -/

/-- Paper: c:quadratic-resonance (Corollary "The retained positive-norm quadratic resonance").
For `β² − aβ + 1 = 0`, `a ≥ 3` (`CQuadData` with `σ = 1`): `D = |f(1)| = a − 2`, and there is a
marker such that the reading `W_w = 2Z_w − e_0 (mod 2(a−2))` on the cover `D₀ = 2(a−2)`
(`quadReading`) satisfies the common-torus resonance law for the full finite sum `S`
(`cquadS`): the exact residual word law modulo every divisor of `2(a−2)` with a power error, its
uniformly convergent limits, and the power rates for integers and (with Dirichlet GRH) primes.
"This formula retains any zero masses; it does not assert positivity of every resonant class or a
local limit law for this full sum." -/
def CQuadResonanceStatement : Prop :=
  ∀ (q : CQuadData) [Fact (IsIntegral ℤ q.β)], q.σ = 1 →
    resonanceD q.β = cquadD q ∧
    ∃ (B : CTermBox q.β) (t₀ : ℝ), 0 < B.ε ∧ t₀ ∈ ZInv q.β ∧
      ResonanceLaw (quadReading q.β B t₀) (cquadS q.β)

/-! ## Corollary `c:zeckendorf-prime-letters` -/

/-- The Zeckendorf word of `v` (highest digit first, no leading zeros): for
`Nat.zeckendorf v = [i₁, i₂, …]` (`v = F_{i₁} + F_{i₂} + ⋯`, `i₁ > i₂ > ⋯ ≥ 2` non-consecutive), the
digits at the Fibonacci indices `i₁, i₁ − 1, …, 2`. -/
def zeckWord (v : ℕ) : List (Fin 2) :=
  match Nat.zeckendorf v with
  | [] => []
  | i :: _ => (List.range (i - 1)).reverse.map fun k => if k + 2 ∈ Nat.zeckendorf v then 1 else 0

/-- `a` is Zeckendorf-automatic: the output of a finite automaton reading the Zeckendorf word in
either direction (`cxstmtRead`). -/
def IsZeckendorfAutomatic (a : ℕ → ℂ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (δ : Fin 2 → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℂ), ∀ v, a v = o (cxstmtRead δ s₀ dir (zeckWord v))

/-- `a` is a coding (letter-to-letter image) of a point of a primitive substitution subshift. -/
def IsPrimitiveCoding (a : ℕ → ℂ) : Prop :=
  ∃ (𝒜 : Type) (_ : Fintype 𝒜) (_ : DecidableEq 𝒜) (τ : 𝒜 → List 𝒜) (v : ℕ → 𝒜) (κ : 𝒜 → ℂ),
    CPrimPrimitive τ ∧ CPrimSubshift τ v ∧ ∀ n, a n = κ (v n)

open Classical in
/-- Paper: c:zeckendorf-prime-letters (Corollary "Prime letters in primitive
Zeckendorf-automatic words"). Let `a` be Zeckendorf-automatic and a coding of a point in a
primitive substitution subshift. Then

1. for every letter `A`, the prime proportion `#{p ≤ X : a(p) = A}/π(X)` converges, with a power
   rate (using Dirichlet GRH), to the finite reduced-class average
   `φ(M₀)^{−1} ∑_{u mod M₀, (u, M₀) = 1} b_{u,M₀}` of Theorem c:finite-state-primes (`cfprmCR` with
   `P(n) = n`, `N = 1`, `R = 0`; "The unit norm makes its modulus independent of the approximation
   depth, so the main term is already a finite class average");
2. every cylinder has all ordinary progression means (c:primitive-means);
3. the fixed-cylinder polynomial prime limits hold uniformly on the orbit closure, with a power
   rate for each fixed cylinder (`CXStmtPartThreeConcl a 1`). -/
def CZeckendorfPrimeLettersStatement : Prop :=
  ∀ a : ℕ → ℂ, IsZeckendorfAutomatic a → IsPrimitiveCoding a →
    (∀ A : ℂ, ∃ M₀ : ℕ, 0 < M₀ ∧
      Tendsto (fun X : ℝ => cfprmPrimeAvg (fun p => if a p = A then (1 : ℂ) else 0) X) atTop
        (𝓝 (cfprmCR (fun v => if a v = A then (1 : ℂ) else 0) Polynomial.X M₀ 1 0 0)) ∧
      ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
        ‖cfprmPrimeAvg (fun p => if a p = A then (1 : ℂ) else 0) X -
          cfprmCR (fun v => if a v = A then (1 : ℂ) else 0) Polynomial.X M₀ 1 0 0‖ ≤
            K * X ^ (-η)) ∧
    (∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ) (M : ℕ), 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl a Φ) M r) ∧
    CXStmtPartThreeConcl a 1

/-! ## Theorem `c:residue-orbits` -/

/-- The sequence `v ↦ x(v) mod m`, as complex values `0, …, m − 1`. -/
def resModSeq (m : ℕ) (x : ℕ → ℤ) (v : ℕ) : ℂ := ((((x v : ℤ) : ZMod m).val : ℕ) : ℂ)

/-- Paper: c:residue-orbits, qualitative clause: "For every continuous `F`, the corresponding
untwisted normalized sums tend uniformly to zero": for `u ∈ {μ, λ}`, every integer-valued `P`
nonnegative on the positive integers and every `F` continuous on `X_a`,
`X^{−1}|∑_{n ∈ I ∩ 𝒫} u(n) F(T^{P(n)}x)| → 0` uniformly in `x ∈ X_a`, intervals and progressions in
`[1, X]`. -/
def ResOrbQualProg (a : ℕ → ℂ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
  ∀ F : (ℕ → ℂ) → ℂ, ContinuousOn F (cfOrbClosure a) →
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cfOrbClosure a,
    ∀ cut : ProgressionCut, cut.upper ≤ X →
      ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * F (cfOrbShift (intEval P n).toNat x)‖ ≤ ε * X

/-- The conclusion of Theorem c:residue-orbits for the sequence `a`: the power estimate for fixed
cylinders (`CXStmtOrbPower`: `u ∈ {μ, λ}`, arbitrary progression, real twist `Q₀` of degree
`≤ k`, uniform in `x ∈ X_a`) and the qualitative clause for continuous `F`. -/
def ResidueOrbitConcl (a : ℕ → ℂ) : Prop := CXStmtOrbPower a ∧ ResOrbQualProg a

/-- Paper: c:residue-orbits for Ostrowski digit sums, the part not covered by Main Theorem C
(ii) (which covers only eventually periodic Ostrowski systems): for bounded partial quotients
with (c:ostrowski-density), not necessarily eventually periodic, the residues `z_α(v) mod m`. -/
def CResidueOrbitsOstStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), COst.Bounded a A → COst.DensityCondition a A →
    ∀ m : ℕ, 2 ≤ m → ResidueOrbitConcl (resModSeq m fun v => (COst.z a v : ℤ))

/-- Paper: c:residue-orbits (Theorem "Fixed residue cylinders on the orbit closure"), in full
generality: the sequence modulo a fixed `m ≥ 2` of

1. `z_+(v)` in any nonintegral Pisot base;
2. a rank sum `z_G` satisfying (c:rank-trace) (positive multiplicities, integer terminal table);
3. `z_α(v)` for bounded partial quotients satisfying (c:ostrowski-density);

satisfies the power estimate for fixed cylinders and the qualitative clause for continuous
observables (`ResidueOrbitConcl`), using Dirichlet GRH (`Unconditional.grhDirichlet`). -/
def CResidueOrbitsStatement : Prop :=
  (∀ β : ℝ, IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) → ∀ m : ℕ, 2 ≤ m →
    ResidueOrbitConcl (resModSeq m fun v => (posDigitSum β v : ℤ))) ∧
  (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (mu : ℝ → ℕ), (∀ y ∈ caps β, 0 < mu y) → ∀ (bstar : ℝ → ℕ → ℤ) (c : Fld β),
    0 < (c : ℝ) → CRankTrace β mu c → ∀ m : ℕ, 2 ≤ m →
      ResidueOrbitConcl (resModSeq m fun v => crankScore β mu bstar v)) ∧
  CResidueOrbitsOstStatement

end GelfondSarnak.PisotResidues
