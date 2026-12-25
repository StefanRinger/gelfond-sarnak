import GelfondSarnak.LocalLaws.MixedStatements
import GelfondSarnak.PisotNumeration.COstXStatement
import GelfondSarnak.Foundation.CharactersCore

/-!
# Mixed character bounds: the internal interfaces of cases Z and Q

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation`, `cllt:mixed-tests` and
`cllt:jointtree`, proof of Theorem `cllt:jointlarge`. This file contains only definitions:
the interfaces between the arithmetic sampling (translation, weight, tests) and the local
estimate (upper elimination by `c:upper-tree`, lower selection), in both cases of the proof.

## Common part

* `MixedFrame`: the upper coordinates of the combined upper elimination (Section
  `cllt:jointtree`, "Use upper coordinates `𝒫_{z,h}(v) = (vφ^{-h}, vφ^{-h-1})`,
  `𝒫_{a,h}(v) = (v/Q_a^h, 0)`"): a finite label type with groups, families (one per digit
  system), normalized logarithmic heights, the coordinate vectors and the grid denominators.
  The frame is kept abstract: the local estimates hold for every frame satisfying the hypotheses
  of `c:upper-tree` (`MixedFrameOK`: the band hypothesis `CUpBandHypothesis` of Table
  `cllt:upper-parameter-table`, "Coordinates" and "Bands and grids", the label count and the
  grid denominators `c_q Q ≤ R ≤ 2Q^{10}`). The band hypothesis for the concrete mixed
  coordinates is verified on the sampling side.
* `MixedShapeConsts`: the fixed constants of the tests (root exponent `υ`, failure mass, arc
  constant, band constants).

## Case Z (`D_z = ‖θ_{j_*}‖`)

* `MixedZShape`: degree, groups, copies (the union of all position sets, "Use the union of the
  position sets, with factor `1` at absent positions"), the Zeckendorf copies `zc` and the
  reference copy `j_*`. Its Ostrowski shape `MixedZShape.ost` (partial quotients `a ≡ 1`,
  `α = 1/φ`: Ostrowski = Zeckendorf) carries the data.
* `MixedLocalHypZ`: the tests of Section `cllt:mixed-tests` for case Z: root tests
  (`cllt:jointroot`, `R_0 = 1`, `ξ = α`) at all upper labels, the affine test of
  `c:ostrowski-local` (error `N^{-4}`), the slope tests (`DirTests`, failure mass `O(Q^{-1})`)
  and the original-offset tests for the Zeckendorf copies `j ≠ j_*`.
* `MixedLowerConst`: "At each ordinary base `q_a` all lower windows are independent of `t`".
* `MixedLocalStatementZ`: the local estimate of case Z ("Offsets and lower averages", case Z):
  `∑ mass |(x,t)-mean| ≪ Q^{-c ‖θ_{j_*}‖²}`, `Q = N^ε`, for arbitrary upper grid factors,
  twists, Zeckendorf lower factors (the `COst` lower windows with the retained first-prefix
  character) and ordinary lower factors constant in `t`.
* `MixedCharLocalRepZ`, `MixedSamplingStatementZ`: the representation of every Type I box sum
  and of the Type II correlations outside few pairs (`cllt:jointtrans`), error power-small.

## Case Q (`D_q = ‖(q − 1)α‖`, `r = 1`, `S_z = S_1 = {0}`)

* the parameters `Q = q^{⌊ε log_q N⌋}` (`mixedQRadix`), `[a]^+ = Q^{⌈a log_Q N⌉}`
  (`mixedQExp`), `R_0`, `T_* = Q^{h_*}`, `M_b = Q^{H_1}` of Section `cllt:mixed-translation`,
  case Q, and `A_* = 10(s+5)`;
* `MixedLocalHypQ`: root tests (`cllt:jointroot`, `R_0`, `ξ = 1/T_*`), the affine relation of
  the Zeckendorf lower inputs `‖φ(P_{i0}(z+dt) − P_{i0}(z))‖ ≤ N^{-2A_*}`, the exact congruence
  `cllt:jointlow` with integral slopes `Ω_i(x)` and the slope tests of `b:sp-lowerdraw`
  (failure mass `O(Q^{-1})`);
* `MixedQZeckSmooth`: the smoothed Zeckendorf lower function ("convolution with the normalized
  interval of radius `N^{-A_*}`": modulus `≤ 1`, Lipschitz constant `≤ 2N^{A_*}` in the circle
  coordinate `φv`);
* `MixedLocalStatementQ`: the local estimate of case Q, `≪ Q^{-c ‖(q−1)α‖²}`;
* `MixedCharLocalRepQ`, `MixedSamplingStatementQ`.

## Conventions

* Copies are enumerated by `ccharEnum`; group `i` carries the sign `ccharSign i` (the second
  group of Type II is conjugated); the reference group `g₀` is the last group.
* In both cases the twist is a real polynomial in `(x,t)` of total degree at most the twist
  degree, the inner length is `T = ⌈Q^{10000}⌉` and the outer variable runs over `[⌊N²⌋]`.
* Deviation from the paper: the Zeckendorf windows of case Z are those of `COst` (`costlh`,
  first index with `q_h ≥ Q^r`) instead of the windows of equal length.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

/-! ## 1. Common part -/

/-- The partial quotients `a_i = 1` of `1/φ = [0; 1, 1, …]`: the Ostrowski numeration of
`1/φ` is the Zeckendorf numeration (`q_j = F_{j+1}`). -/
def mixedZeckA : ℕ → ℕ := fun _ => 1

/-- The positions of all digit systems: `S_z ∪ ⋃_a S_a` (Section `cllt:jointtree`, "Use the
union of the position sets, with factor `1` at absent positions"). -/
def mixedPositions {r : ℕ} (Sz : Finset ℕ) (S : Fin r → Finset ℕ) : Finset ℕ :=
  Sz ∪ Finset.univ.biUnion S

/-- The copies carrying a Zeckendorf digit (positions in `S_z`). -/
def mixedZc {r : ℕ} (Sz : Finset ℕ) (S : Fin r → Finset ℕ) :
    Finset (Fin (mixedPositions Sz S).card) :=
  Finset.univ.filter fun j => ccharEnum (mixedPositions Sz S) j ∈ Sz

/-- Paper: `cllt:jointtree`, upper coordinates. An upper frame for `ng` groups and `nfam`
families: labels, their group and family, the normalized logarithmic height (`log_N` of the
endpoint scale), the coordinate vector `v_b` (`q_b(z) = z • v_b`) and the grid denominator. -/
structure MixedFrame (ng nfam : ℕ) where
  L : Type
  [instFintype : Fintype L]
  [instNonempty : Nonempty L]
  grp : L → Fin ng
  fam : L → Fin nfam
  ht : L → ℝ
  v : L → Fin 2 → ℝ
  R : L → ℕ

attribute [instance] MixedFrame.instFintype MixedFrame.instNonempty

/-- Paper: Table `cllt:upper-parameter-table`, rows "Coordinates", "Bands and grids",
"Position and height sets": the hypotheses of `c:upper-tree` on the frame at the scale `N`
with `Q`: the band hypothesis with constants `C₀`, `C_A` and height bound `L_b`, at most
`4L_b/ε + 40` labels, and grid denominators `c_grid Q ≤ R ≤ 2Q^{10}`. -/
structure MixedFrameOK {ng nfam : ℕ} (fr : MixedFrame ng nfam) (N Q ε C₀ CA cgrid Lb : ℝ) :
    Prop where
  band : CUpBandHypothesis fr.grp fr.fam fr.ht fr.v N Q C₀ CA Lb
  card : (Fintype.card fr.L : ℝ) ≤ 4 * Lb / ε + 40
  grid : ∀ b, cgrid * Q ≤ (fr.R b : ℝ) ∧ (fr.R b : ℝ) ≤ 2 * Q ^ 10

/-- Upper factors for a frame: grid functions of the label's denominator, of modulus at most
one, per label and copy. -/
def MixedUpperOK {ng nfam nS : ℕ} (fr : MixedFrame ng nfam)
    (f : fr.L → Fin nS → (Fin 2 → ℝ) → ℂ) : Prop :=
  ∀ b j, CUpGridFunction 2 (fr.R b) (f b j) ∧ ∀ y, ‖f b j y‖ ≤ 1

/-- The fixed constants of the local shapes (chosen by the sampling before `ε`): the root
exponent `0 < υ ≤ 1/10` of `c:upper-root`, the failure mass constant of the slope tests, the
arc constant of the offset tests, and the band data of the frame (number of families, `C₀`,
`C_A`, `c_grid`, height bound `L_b`). -/
structure MixedShapeConsts where
  υ : ℝ
  υ_pos : 0 < υ
  υ_le : υ ≤ 1 / 10
  slopeBound : ℝ
  C₁ : ℝ
  nfam : ℕ
  C₀ : ℝ
  C₀_nonneg : 0 ≤ C₀
  CA : ℝ
  CA_nonneg : 0 ≤ CA
  cgrid : ℝ
  cgrid_pos : 0 < cgrid
  Lb : ℝ
  Lb_pos : 0 < Lb

/-! ## 2. Case Z -/

/-- Paper: `cllt:mixed-translation`, case Z. The shape of the local estimate: degree
`s ≥ 1`, `ng` groups with the reference group `g₀`, `nS` copies (the union of the position
sets), the Zeckendorf copies `zc` and the reference copy `j_* ∈ zc`, the data mass bound and
the constants. -/
structure MixedZShape where
  s : ℕ
  s_pos : 1 ≤ s
  ng : ℕ
  g₀ : Fin ng
  nS : ℕ
  zc : Finset (Fin nS)
  jstar : Fin nS
  jstar_mem : jstar ∈ zc
  massBound : ℝ
  cs : MixedShapeConsts

/-- The Ostrowski shape of a case-Z shape (the data of `c:ostrowski-local`; the height budget
`L_*` of `COst` is not used, since the upper labels are those of the frame). -/
def MixedZShape.ost (sh : MixedZShape) : COstLShape where
  s := sh.s
  s_pos := sh.s_pos
  ng := sh.ng
  g₀ := sh.g₀
  nS := sh.nS
  jstar := sh.jstar
  υ := sh.cs.υ
  υ_pos := sh.cs.υ_pos
  υ_le := sh.cs.υ_le
  Lstar := 3
  Lstar_gt := by norm_num
  massBound := sh.massBound
  slopeBound := sh.cs.slopeBound
  C₁ := sh.cs.C₁

/-- Paper: `cllt:mixed-tests`, case Z: the tests for one finite data measure at the scale
`N`, `Q = N^ε`, with the upper frame `fr`:

* bounded mass;
* root tests `cllt:jointroot` (`R_0 = 1`, `ξ = α = 1/φ`) at every upper label, on data of
  positive mass;
* the affine test of `c:ostrowski-local` (`‖α(R_ij(z + dt) − R_ij(z)) − t v_i‖ ≤ N^{-4}`) for
  every copy;
* the slope tests (`c:ostrowski-directions`) outside a data set of mass
  `≤ slopeBound · Q^{-1}`;
* the original-offset tests for the Zeckendorf copies `j ≠ j_*` ("For `j ≠ j_*` in `S_z` the
  required mass on an arc `I` of the original offset is `O(|I| + Q^{-3})`"). -/
structure MixedLocalHypZ (sh : MixedZShape) (fr : MixedFrame sh.ng sh.cs.nfam) (ε N : ℝ)
    (data : COstLData sh.ost) : Prop where
  mass_le : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound
  root : ∀ ι, 0 < data.mass ι → ∀ b : fr.L,
    CUpRootTest sh.s 1 N sh.cs.υ (fun m => (data.datum ι).lead (fr.grp b) * fr.v b m)
      (fun _ : Fin 1 => (data.datum ι).lead sh.g₀ * alpha mixedZeckA)
  affine : ∀ ι, 0 < data.mass ι → COstLAffineTest mixedZeckA sh.ost ε N (data.datum ι)
  dir : ∃ bad : Finset (Fin data.count),
    ∑ ι ∈ bad, data.mass ι ≤ sh.cs.slopeBound * costlQ ε N ^ (-1 : ℝ) ∧
    ∀ ι, 0 < data.mass ι → ι ∉ bad →
      DirTests mixedZeckA (costlQ ε N) (costlH ε) (data.datum ι).vel sh.g₀
  offset : ∀ j : Fin sh.nS, j ∈ sh.zc → j ≠ sh.jstar → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
    costlOffsetMass mixedZeckA sh.ost N data j b ℓ ≤ sh.cs.C₁ * (ℓ + costlQ ε N ^ (-3 : ℝ))

/-- Paper: `cllt:mixed-tests`, "At each ordinary base `q_a` all lower windows are independent
of `t`": the lower factors `O` are constant along every inner progression `z + dt`,
`|z| ≤ 2N²`, `|t| ≤ 3T`, of one datum. -/
def MixedLowerConst {ng nS : ℕ} (N : ℝ) (T step : ℕ) (P : Fin ng → Fin nS → Polynomial ℝ)
    (O : Fin ng → Fin nS → ℝ → ℂ) : Prop :=
  ∀ i j (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 → |(t : ℝ)| ≤ 3 * (T : ℝ) →
    O i j ((P i j).eval ((z : ℝ) + (step : ℝ) * (t : ℝ))) = O i j ((P i j).eval (z : ℝ))

/-- The lower factor of the copy `(i, j)` in case Z: the Zeckendorf lower windows of `COst`
(all discarded windows and, in the reference group, the retained first-prefix character) at
the Zeckendorf copies, times the ordinary lower factor `O i j`. -/
def mixedZLower (sh : MixedZShape) (ε N : ℝ) (F : Fin sh.ng → Fin sh.nS → COstLFactors)
    (O : Fin sh.ng → Fin sh.nS → ℝ → ℂ) (i : Fin sh.ng) (j : Fin sh.nS) (v : ℝ) : ℂ :=
  (if j ∈ sh.zc then costlLowerValue mixedZeckA sh.g₀ ε N i (F i j) v else 1) * O i j v

/-- Paper: Section `cllt:jointtree`, case Z (Lemma `c:upper-tree` with the root step of
Table `cllt:upper-parameter-table`, then the lower selection of `c:ostrowski-local`, Jensen):
for every shape and twist degree `d₀`, for sufficiently small `ε > 0` there are `C, c > 0, N₀`
such that for `N ≥ N₀`, every upper frame satisfying the hypotheses of `c:upper-tree`, every
data measure satisfying the tests of case Z, all twists of degree `≤ d₀`, all upper grid factors,
all bounded Zeckendorf lower factors and all bounded ordinary lower factors constant in `t`, the
integrated absolute `(x,t)`-mean is `O(Q^{-c ‖θ_{j_*}‖²})`, `Q = N^ε`, where `θ_{j_*}` is the
retained frequency of the reference copy in the reference group. -/
def MixedLocalStatementZ : Prop :=
  ∀ (sh : MixedZShape) (d₀ : ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c N₀ : ℝ), 0 < c ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ fr : MixedFrame sh.ng sh.cs.nfam,
          MixedFrameOK fr N (costlQ ε N) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid sh.cs.Lb →
        ∀ data : COstLData sh.ost, MixedLocalHypZ sh fr ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → fr.L → Fin sh.nS → (Fin 2 → ℝ) → ℂ),
          (∀ ι, MixedUpperOK fr (f ι)) →
        ∀ F : Fin sh.ng → Fin sh.nS → COstLFactors, (∀ i j, (F i j).Bounded) →
        ∀ O : Fin sh.ng → Fin sh.nS → ℝ → ℂ, (∀ i j y, ‖O i j y‖ ≤ 1) →
          (∀ ι, 0 < data.mass ι →
            MixedLowerConst N (costlT ε N) (data.datum ι).step (data.datum ι).P O) →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P fr.grp fr.v (f ι) (mixedZLower sh ε N F O)‖ ≤
            C * costlQ ε N ^ (-(c * distZ (F sh.g₀ sh.jstar).θ ^ 2))

/-- Paper: `cllt:mixed-translation` (eq. `cllt:jointtrans`) and `cllt:mixed-tests`, case Z:
the local representation of a normalized box sum `Y^{-1} ∑_{y ∈ J} G(y)`. There are an upper
frame satisfying the hypotheses of `c:upper-tree`, a data measure satisfying the tests of case Z,
twists of degree `≤ k`, upper grid factors, bounded Zeckendorf lower factors whose reference
frequency has distance `‖ϑ‖` to `ℤ`, bounded ordinary lower factors constant in `t` and terminal
factors of modulus `≤ 1` (the high parts), such that the normalized sum is
`∑_ι mass_ι · term_ι · (x,t)-mean_ι` up to `err`. -/
def MixedCharLocalRepZ (sh : MixedZShape) (ε N : ℝ) (k : ℕ) (ϑ Y : ℝ) (G : ℕ → ℂ)
    (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ fr : MixedFrame sh.ng sh.cs.nfam,
    MixedFrameOK fr N (costlQ ε N) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid sh.cs.Lb ∧
  ∃ data : COstLData sh.ost, MixedLocalHypZ sh fr ε N data ∧
  ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
  ∃ f : Fin data.count → fr.L → Fin sh.nS → (Fin 2 → ℝ) → ℂ, (∀ ι, MixedUpperOK fr (f ι)) ∧
  ∃ F : Fin sh.ng → Fin sh.nS → COstLFactors, (∀ i j, (F i j).Bounded) ∧
    distZ (F sh.g₀ sh.jstar).θ = distZ ϑ ∧
  ∃ O : Fin sh.ng → Fin sh.nS → ℝ → ℂ, (∀ i j y, ‖O i j y‖ ≤ 1) ∧
    (∀ ι, 0 < data.mass ι →
      MixedLowerConst N (costlT ε N) (data.datum ι).step (data.datum ι).P O) ∧
  ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
    ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
        ∑ ι, (data.mass ι : ℂ) * term ι *
          cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
            (data.datum ι).P fr.grp fr.v (f ι) (mixedZLower sh ε N F O)‖ ≤ err

/-- The case-Z shapes used by the sampling: degree `s`, `ng ∈ {1, 2}` groups with the last one
the reference group, `nS` copies, the Zeckendorf copies `zc` together with the reference copy,
data mass bound `2`. -/
def mixedZShapeOf (s : ℕ) (hs : 1 ≤ s) (ng : ℕ) (hng : ng = 1 ∨ ng = 2) (nS : ℕ)
    (zc : Finset (Fin nS)) (jstar : Fin nS) (cs : MixedShapeConsts) : MixedZShape where
  s := s
  s_pos := hs
  ng := ng
  g₀ := ⟨ng - 1, by omega⟩
  nS := nS
  zc := insert jstar zc
  jstar := jstar
  jstar_mem := Finset.mem_insert_self _ _
  massBound := 2
  cs := cs

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z (all fixed ordinary bases
and positions, `s ≥ 2` or `|S_z| = 1`): the cutoff exponent `b ≤ 1/8`, the exponents `ζ_1, ζ_2`
(`N = Y^{ζ_g}`) and the constants of the tests are chosen first; then for every sufficiently
small `ε > 0` there are constants such that for large `X`, all frequencies `θ, α`, all twists
`D` of degree `≤ k` and every reference copy `j_*` with position in `S_z`:

* Type I (`g = 1`): for `1 ≤ m_1 ≤ X^{2b}`, `Y = X/m_1`, `N = Y^{ζ_1}`, every interval
  `J ⊂ [Y, 2Y)`: `Y^{-1} ∑_{y ∈ J} f(m_1 y)` has the local representation with error
  `≤ C Y^{-c}`;
* Type II (`g = 2`): for `M, Y > X^b/2`, `X/4 < MY < 2X`, outside at most `C M² Y^{-c}` pairs
  `(m_1, m_2) ∈ [M, 2M)²`, every `J ⊂ [Y, 2Y)`: `Y^{-1} ∑_{y ∈ J} f(m_1 y) conj f(m_2 y)` has
  the local representation with an error `e(m_1, m_2)` independent of `J`, of sum
  `≤ C M² Y^{-c}` over the pairs.

The reference frequency is `θ_{j_*}`. -/
def MixedSamplingStatementZ : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ (r : ℕ) (q : Fin r → ℕ), (∀ a, 2 ≤ q a) → Function.Injective q →
  ∀ (Sz : Finset ℕ) (S : Fin r → Finset ℕ), Sz.Nonempty → (∀ a, (S a).Nonempty) →
  (2 ≤ P.natDegree ∨ Sz.card = 1) → ∀ k : ℕ,
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ cs : MixedShapeConsts,
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 < cerr ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ k →
  ∀ jstar : Fin (mixedPositions Sz S).card, ccharEnum (mixedPositions Sz S) jstar ∈ Sz →
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      MixedCharLocalRepZ
        (mixedZShapeOf P.natDegree hP1 1 (Or.inl rfl) _ (mixedZc Sz S) jstar cs)
        ε ((X / m₁) ^ ζ₁) k (θ (ccharEnum (mixedPositions Sz S) jstar)) (X / m₁)
        (fun y => mixedPhase P q Sz S θ α D (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            MixedCharLocalRepZ
              (mixedZShapeOf P.natDegree hP1 2 (Or.inr rfl) _ (mixedZc Sz S) jstar cs)
              ε ((Y : ℝ) ^ ζ₂) k (θ (ccharEnum (mixedPositions Sz S) jstar)) Y
              (fun y => mixedPhase P q Sz S θ α D (m₁ * y) *
                conj (mixedPhase P q Sz S θ α D (m₂ * y)))
              J.indices (e m₁ m₂))

/-! ## 3. Case Q -/

/-- Paper: `cllt:mixed-translation`, case Q: `Q = q^{⌊ε log_q N⌋}`. -/
def mixedQRadix (q : ℕ) (ε N : ℝ) : ℕ := q ^ ⌊ε * Real.logb (q : ℝ) N⌋₊

/-- Paper: `cllt:mixed-translation`, case Q: the exponent `⌈a log_Q N⌉` of
`[a]^+ = Q^{⌈a log_Q N⌉}`. -/
def mixedQExp (q : ℕ) (ε N a : ℝ) : ℕ :=
  ⌈a * Real.logb (mixedQRadix q ε N : ℝ) N⌉₊

/-- Paper: `cllt:mixed-translation`, case Q: the root congruence `R_0` (`1` for `s = 1`,
`R_1 = [3/4]^+` for `s ≥ 2`). -/
def mixedQR0 (q s : ℕ) (ε N : ℝ) : ℕ :=
  if s = 1 then 1 else mixedQRadix q ε N ^ mixedQExp q ε N (3 / 4)

/-- Paper: `cllt:mixed-translation`, case Q: the reference height `h_* = log_Q T_*`, where
`T_* = D_0 R`, `R = [1/4]^+` and `D_0 = 1` (`s = 1`) or `D_0 = R_0^s [1/5]^+ / R` (`s ≥ 2`). -/
def mixedQHstar (q s : ℕ) (ε N : ℝ) : ℕ :=
  if s = 1 then mixedQExp q ε N (1 / 4)
  else s * mixedQExp q ε N (3 / 4) + mixedQExp q ε N (1 / 5)

/-- Paper: `cllt:mixed-translation`, case Q: the lower height `H_1 = log_Q M_b`,
`M_b = D_0 R_1`, `R_1 = [3/4]^+`. -/
def mixedQH1 (q s : ℕ) (ε N : ℝ) : ℕ :=
  if s = 1 then mixedQExp q ε N (3 / 4)
  else (s + 1) * mixedQExp q ε N (3 / 4) + mixedQExp q ε N (1 / 5) - mixedQExp q ε N (1 / 4)

/-- `T_* = Q^{h_*}`. -/
def mixedQTstar (q s : ℕ) (ε N : ℝ) : ℕ := mixedQRadix q ε N ^ mixedQHstar q s ε N

/-- `M_b = Q^{H_1}`. -/
def mixedQMb (q s : ℕ) (ε N : ℝ) : ℕ := mixedQRadix q ε N ^ mixedQH1 q s ε N

/-- `T = ⌈Q^{10000}⌉`, the inner length of case Q. -/
def mixedQT (q : ℕ) (ε N : ℝ) : ℕ := costcT (mixedQRadix q ε N : ℝ)

/-- Paper: `cllt:mixed-translation`, case Q: `A_* = 10(s+5)`. -/
def mixedAstar (s : ℕ) : ℝ := 10 * ((s : ℝ) + 5)

/-- Paper: `cllt:mixed-translation`, case Q: the shape (degree, base `q`, groups with the
reference group `g₀`, data mass bound, constants; one position). -/
structure MixedQShape where
  s : ℕ
  s_pos : 1 ≤ s
  q : ℕ
  q_ge : 2 ≤ q
  ng : ℕ
  g₀ : Fin ng
  massBound : ℝ
  cs : MixedShapeConsts

/-- One datum of case Q: the polynomials `P_{i0}` of degree `s` with common leading coefficient
`C_i` in group `i` (one position, `Fin 1`), the step `d`, and the integral slopes `Ω_i(x)` of
`cllt:jointlow` at the outer variable `x`. -/
structure MixedQDatum (sh : MixedQShape) where
  P : Fin sh.ng → Fin 1 → Polynomial ℝ
  lead : Fin sh.ng → ℝ
  degree_eq : ∀ i j, (P i j).natDegree = sh.s
  lead_eq : ∀ i j, (P i j).leadingCoeff = lead i
  step : ℕ
  step_pos : 1 ≤ step
  slope : ℤ → Fin sh.ng → ℤ

/-- A finite nonnegative data measure of case Q. -/
structure MixedQData (sh : MixedQShape) where
  count : ℕ
  mass : Fin count → ℝ
  mass_nonneg : ∀ ι, 0 ≤ mass ι
  datum : Fin count → MixedQDatum sh

open Classical in
/-- The original mass of an event in (datum, outer variable `x ∈ [⌊N²⌋]`). -/
def mixedQEventMass {sh : MixedQShape} (data : MixedQData sh) (N : ℝ)
    (bad : Finset (Fin data.count × ℤ)) : ℝ :=
  ∑ ι, data.mass ι * cupRealMean ⌊N ^ 2⌋₊ (fun x => if (ι, x) ∈ bad then 1 else 0)

/-- Paper: `cllt:mixed-tests`, case Q: the slope tests of `b:sp-lowerdraw` at one outer
variable, with `v_{i,h} = Ω_i(x)/Q^h`, `v_0 = Ω_g(x)/T_*`:
`‖k v_{i,h}‖ ≥ Q^{-40}` (`i = g`, `|h − h_*| ≤ 8`, `1 ≤ |k| ≤ Q^{30}`) and
`‖k v_{i,h} + l v_0‖ ≥ Q^{-50}` (all other pairs `(i, h)`, `1 ≤ |k|, |l| ≤ Q^8`), for
`1 ≤ h ≤ H_1`. -/
def MixedQSlopeTests (sh : MixedQShape) (ε N : ℝ) (Ω : Fin sh.ng → ℤ) : Prop :=
  ∀ (i : Fin sh.ng) (h : ℕ), 1 ≤ h → h ≤ mixedQH1 sh.q sh.s ε N →
    ((i = sh.g₀ ∧ |(h : ℤ) - (mixedQHstar sh.q sh.s ε N : ℤ)| ≤ 8) →
      ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (mixedQRadix sh.q ε N : ℝ) ^ 30 →
        ((mixedQRadix sh.q ε N : ℝ) ^ 40)⁻¹ ≤
          distZ ((k : ℝ) * (Ω i : ℝ) / (mixedQRadix sh.q ε N : ℝ) ^ h)) ∧
    (¬ (i = sh.g₀ ∧ |(h : ℤ) - (mixedQHstar sh.q sh.s ε N : ℤ)| ≤ 8) →
      ∀ k l : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ (mixedQRadix sh.q ε N : ℝ) ^ 8 →
        1 ≤ |(l : ℝ)| → |(l : ℝ)| ≤ (mixedQRadix sh.q ε N : ℝ) ^ 8 →
        ((mixedQRadix sh.q ε N : ℝ) ^ 50)⁻¹ ≤
          distZ ((k : ℝ) * (Ω i : ℝ) / (mixedQRadix sh.q ε N : ℝ) ^ h +
            (l : ℝ) * (Ω sh.g₀ : ℝ) / (mixedQTstar sh.q sh.s ε N : ℝ)))

/-- Paper: `cllt:mixed-tests`, case Q: the tests for one finite data measure at the scale
`N`, `Q = q^{⌊ε log_q N⌋}`, with the upper frame `fr`:

* bounded mass;
* root tests `cllt:jointroot` with the root congruence `R_0` and `ξ = 1/T_*` at every upper
  label, on data of positive mass;
* the Zeckendorf affine relation `‖φ(P_{i0}(z + dt) − P_{i0}(z))‖ ≤ N^{-2A_*}`
  (`|z| ≤ 2N²`, `|t| ≤ 3T`);
* integral values at integers;
* the exact congruence `cllt:jointlow`: `P_{i0}(z + dt) ≡ P_{i0}(z) + Ω_i(x) t (mod M_b)` for
  `z ≡ x (mod R_0)`, `|z| ≤ 2N²`, `|t| ≤ 3T` (zero residual);
* the slope tests of `b:sp-lowerdraw` outside one event of original mass `≤ C Q^{-1}` in
  (datum, `x`). There are no original-offset tests (one position). -/
structure MixedLocalHypQ (sh : MixedQShape) (fr : MixedFrame sh.ng sh.cs.nfam) (ε N : ℝ)
    (data : MixedQData sh) : Prop where
  mass_le : ∑ ι : Fin data.count, data.mass ι ≤ sh.massBound
  root : ∀ ι, 0 < data.mass ι → ∀ b : fr.L,
    CUpRootTest sh.s (mixedQR0 sh.q sh.s ε N) N sh.cs.υ
      (fun m => (data.datum ι).lead (fr.grp b) * fr.v b m)
      (fun _ : Fin 1 => (data.datum ι).lead sh.g₀ / (mixedQTstar sh.q sh.s ε N : ℝ))
  zeck : ∀ ι, 0 < data.mass ι → ∀ i j (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
    |(t : ℝ)| ≤ 3 * (mixedQT sh.q ε N : ℝ) →
      distZ (mixedPhi * (((data.datum ι).P i j).eval ((z : ℝ) + ((data.datum ι).step : ℝ) * t) -
        ((data.datum ι).P i j).eval (z : ℝ))) ≤ N ^ (-(2 * mixedAstar sh.s))
  integral : ∀ ι, 0 < data.mass ι → ∀ i j (z : ℤ), ∃ m : ℤ,
    ((data.datum ι).P i j).eval (z : ℝ) = m
  congr : ∀ ι, 0 < data.mass ι → ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) → ∀ i j (z : ℤ),
    |(z : ℝ)| ≤ 2 * N ^ 2 → z ≡ x [ZMOD (mixedQR0 sh.q sh.s ε N : ℤ)] →
    ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (mixedQT sh.q ε N : ℝ) → ∃ k : ℤ,
      ((data.datum ι).P i j).eval ((z : ℝ) + ((data.datum ι).step : ℝ) * t) =
        ((data.datum ι).P i j).eval (z : ℝ) + ((data.datum ι).slope x i : ℝ) * t +
          (k : ℝ) * (mixedQMb sh.q sh.s ε N : ℝ)
  slope : ∃ bad : Finset (Fin data.count × ℤ),
    mixedQEventMass data N bad ≤ sh.cs.slopeBound * ((mixedQRadix sh.q ε N : ℝ))⁻¹ ∧
    ∀ ι, 0 < data.mass ι → ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) → (ι, x) ∉ bad →
      MixedQSlopeTests sh ε N ((data.datum ι).slope x)

/-- Paper: `cllt:mixed-translation`, case Q, "combine all Zeckendorf lower windows of each
group into one function of the circle coordinate `φv` … replace this function by its
convolution with the normalized interval of radius `N^{-A_*}`. The result has modulus at most
one and Lipschitz constant `≤ 2N^{A_*}`." -/
def MixedQZeckSmooth (s : ℕ) (N : ℝ) {ng : ℕ} (G : Fin ng → ℝ → ℂ) : Prop :=
  ∀ i, ∃ g : ℝ → ℂ, (∀ x, g (x + 1) = g x) ∧ (∀ x, ‖g x‖ ≤ 1) ∧
    (∀ x x', ‖g x - g x'‖ ≤ 2 * N ^ mixedAstar s * |x - x'|) ∧ ∀ v, G i v = g (mixedPhi * v)

/-- The lower factor of group `i` in case Q: the smoothed Zeckendorf lower function times the
ordinary lower windows `u = 1, …, H_1` (digits `[(u−1)W_1, uW_1)`, endpoint scale `Q^u`) with the
signed digit weight `±α`. -/
def mixedQLower (sh : MixedQShape) (ε N α : ℝ) (G : Fin sh.ng → ℝ → ℂ) (i : Fin sh.ng)
    (_j : Fin 1) (v : ℝ) : ℂ :=
  G i v * ∏ u ∈ Finset.Icc 1 (mixedQH1 sh.q sh.s ε N),
    digitWindow sh.q (mixedQRadix sh.q ε N) (fun d => ccharSign i * α * (d : ℝ))
      (v / (mixedQRadix sh.q ε N : ℝ) ^ u)

/-- Paper: Section `cllt:jointtree`, case Q (Lemma `c:upper-tree` with root congruence `R_0`,
the integer-base lower selection with Lemma `b:sp-lowerdraw`, Lemma `a:grid-stability` and
Lemma `b:lem-randomoffsets`, Jensen): for every shape and twist degree `d₀`, for sufficiently
small `ε > 0` there are `C, c > 0, N₀` such that for `N ≥ N₀`, every upper frame satisfying the
hypotheses of `c:upper-tree` (with `Q = q^{⌊ε log_q N⌋}`), every data measure satisfying the
tests of case Q, all twists of degree `≤ d₀`, all upper grid factors, every frequency `α` and
all smoothed Zeckendorf lower functions, the integrated absolute `(x,t)`-mean is
`O(Q^{-c ‖(q−1)α‖²})`. -/
def MixedLocalStatementQ : Prop :=
  ∀ (sh : MixedQShape) (d₀ : ℕ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (C c N₀ : ℝ), 0 < c ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ fr : MixedFrame sh.ng sh.cs.nfam,
          MixedFrameOK fr N (mixedQRadix sh.q ε N : ℝ) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid
            sh.cs.Lb →
        ∀ data : MixedQData sh, MixedLocalHypQ sh fr ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → fr.L → Fin 1 → (Fin 2 → ℝ) → ℂ),
          (∀ ι, MixedUpperOK fr (f ι)) →
        ∀ (α : ℝ) (G : Fin sh.ng → ℝ → ℂ), MixedQZeckSmooth sh.s N G →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P fr.grp fr.v (f ι) (mixedQLower sh ε N α G)‖ ≤
            C * (mixedQRadix sh.q ε N : ℝ) ^ (-(c * distZ (((sh.q : ℝ) - 1) * α) ^ 2))

/-- Paper: `cllt:mixed-translation` (eq. `cllt:jointtrans`) and `cllt:mixed-tests`, case Q:
the local representation of a normalized box sum `Y^{-1} ∑_{y ∈ J} G(y)` with ordinary
frequency `α`: an upper frame, a data measure satisfying the tests of case Q, twists of degree
`≤ k`, upper grid factors, smoothed Zeckendorf lower functions and terminal factors of modulus
`≤ 1`, such that the normalized sum is `∑_ι mass_ι · term_ι · (x,t)-mean_ι` up to `err`. -/
def MixedCharLocalRepQ (sh : MixedQShape) (ε N : ℝ) (k : ℕ) (α Y : ℝ) (G : ℕ → ℂ)
    (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ fr : MixedFrame sh.ng sh.cs.nfam,
    MixedFrameOK fr N (mixedQRadix sh.q ε N : ℝ) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid sh.cs.Lb ∧
  ∃ data : MixedQData sh, MixedLocalHypQ sh fr ε N data ∧
  ∃ tw : Fin data.count → MvPolynomial (Fin 2) ℝ, (∀ ι, (tw ι).totalDegree ≤ k) ∧
  ∃ f : Fin data.count → fr.L → Fin 1 → (Fin 2 → ℝ) → ℂ, (∀ ι, MixedUpperOK fr (f ι)) ∧
  ∃ Gz : Fin sh.ng → ℝ → ℂ, MixedQZeckSmooth sh.s N Gz ∧
  ∃ term : Fin data.count → ℂ, (∀ ι, ‖term ι‖ ≤ 1) ∧
    ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
        ∑ ι, (data.mass ι : ℂ) * term ι *
          cupOriginalMean ⌊N ^ 2⌋₊ (mixedQT sh.q ε N) (data.datum ι).step (tw ι)
            (data.datum ι).P fr.grp fr.v (f ι) (mixedQLower sh ε N α Gz)‖ ≤ err

/-- The case-Q shapes used by the sampling: `ng ∈ {1, 2}` groups with the last one the
reference group, data mass bound `2`. -/
def mixedQShapeOf (s : ℕ) (hs : 1 ≤ s) (q : ℕ) (hq : 2 ≤ q) (ng : ℕ) (hng : ng = 1 ∨ ng = 2)
    (cs : MixedShapeConsts) : MixedQShape where
  s := s
  s_pos := hs
  q := q
  q_ge := hq
  ng := ng
  g₀ := ⟨ng - 1, by omega⟩
  massBound := 2
  cs := cs

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Q (`r = 1`,
`S_z = S_1 = {0}`, every `s ≥ 1`): as `MixedSamplingStatementZ`, for the phase
`f(n) = e(D(n) + θ z(P(n)) + α s_q(P(n)))`, with the ordinary frequency `α`. -/
def MixedSamplingStatementQ : Prop :=
  ∀ P : Polynomial ℚ, IntValuedPos P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ q : ℕ, ∀ hq : 2 ≤ q, ∀ k : ℕ,
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 8 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ cs : MixedShapeConsts,
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 < cerr ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (θ α : ℝ) (D : Polynomial ℝ), D.natDegree ≤ k →
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs)
        ε ((X / m₁) ^ ζ₁) k α (X / m₁)
        (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
          (fun _ _ => α) D (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs)
              ε ((Y : ℝ) ^ ζ₂) k α Y
              (fun y => mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
                  (fun _ _ => α) D (m₁ * y) *
                conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ)
                  (fun _ _ => α) D (m₂ * y)))
              J.indices (e m₁ m₂))

end GelfondSarnak.LocalLaws
