import GelfondSarnak.LocalLaws.BlockStatements
import GelfondSarnak.PisotNumeration.COstSStatement
import GelfondSarnak.PisotNumeration.CNegCharA

/-!
# Transfer with the actual end of the word: statements

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer` ("Transfer with the actual
end of the word"), which proves the first estimate of Theorem `cllt:blockresult` (i).

This file contains only definitions and statements. The chain is

`COstRetLocalStatement` (local theorem with a retained first-window function)
+ `BlockSamplingStatement` (sampling of the block score, with the prescription expansion)
+ `BlockCubeStatement` (Lemma `cllt:blockcube`)
→ `BlockBoxStatement` (Type I and averaged Type II box bounds, as `costx_box_bounds`)
→ `BlockTransferStatement` (Theorem `cllt:blockresult` (i), first estimate, via the generic
transfer `PisotNumeration.cneg_bound_of_box` with `z = blockScore`, `S = {0}`, `D_z = 1`).

## The pieces

* `BlockTransferStatement`: for all data with (cllt:blockspan), `BlockResultIa`.
* `BlockBoxStatement`: the uniform box bounds `CNegBoxBounds` for the integer score
  `z = blockScore m F`, the single position `S = {0}`, resonance integer `D_z = 1` and twist
  degree one ("The twist is zero, or one of the linear twists").
* `COstRFactors`, `costrLowerValue`: the lower factors of `c:ostrowski-local` with the retained
  first-prefix character `e(θ Z_{h_1})` replaced by an arbitrary bounded function `ret` of the
  word on the first window `[0, h_1)` ("Keep the retained factor through the upper elimination
  and lower pairings. Only its modulus bound and `O(Q)` endpoints are used until the final
  cube."). A function of the word on `[0, h_1)` is constant on the cells of level `h_1`, which
  gives the `O(Q)` endpoints.
* `costrCubeA`: the scalar retained cube `𝒜` of one stream (`r = 1`, offset `c_0 = 0`), the
  special case `r = 1` of `costrCubeM`.
* `costrCubeM`: the retained multi-stream cube `𝒜(c)` with `B_c(y) = ∏_j 𝒞^{s_j} R(w(y + c_j))`.
  Even for `nS = 1` the distinguished group carries `2^A` copies at the final cube (the vertices
  `σ ∈ {0,1}^A` of the upper elimination, factors `𝒞^{|σ|} R`, offsets from the draw
  characters), so the final cube is a multi-stream cube integrated over an offset law, as in
  Lemma `c:ostrowski-cube` and Lemma `cllt:blockcube`.
* `COstRetLocalStatement`: Theorem `c:ostrowski-local` for one copy per group (`nS = 1`) and a
  retained function whose integrated multi-stream cubes (every stream count `r ≥ 1`, every
  dimension `1 ≤ J ≤ J(ε)`, every offset law of bounded mass with arc bounds, first stream
  unconjugated) are `≤ C(r, J, M, C₁) Q^{-κ(r,J)Θ}`; conclusion `O(Q^{-cΘ})`. No density
  condition: it enters `c:ostrowski-local` only through the cube.
* `blockRet`: the retained function of the block transfer (Lemma `cllt:blockcube`):
  `e(θ F_∘(w)) b(first m letters, last m letters)` of the word `w` on the Zeckendorf indices
  `[2, h + 1)`, i.e. the Ostrowski circle digits `[1, h)` for `a ≡ 1`.
* `BlockLocalRep`, `BlockSamplingStatement`: Proposition `c:ostrowski-sampling` for `a ≡ 1`,
  `S = {0}` and the block score: after the prescription expansion ("Prescribe the first and last
  `m` letters of each piece and expand in their indicators. The number of prescriptions is
  bounded independently of `X`") the normalized box sums are, up to a power-small error, a sum
  of at most `K` local representations whose distinguished group retains `blockRet` with the
  signed frequency `±θ` and some bounded end function; the discarded windows carry arbitrary
  bounded functions.

## Deviations from the paper

* As in `PisotNumeration.COst.costx_box_bounds`, the box statement carries the exponent `κ` of the
  saving `Z^{-κ ‖θ‖²}` instead of the paper's explicit `ρ`.
* The retained cube hypothesis of `COstRetLocalStatement` is required for all stream counts
  `r ≥ 1` and cube dimensions `1 ≤ J ≤ J(ε)` (the paper uses the constant of `cllt:blockcube`
  "for each of the finitely many direction counts"). A bound for the one-stream cube alone would
  not control the multi-stream final cube of the proof.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic

open scoped ComplexConjugate

/-! ### Top level -/

/-- Paper: Section `cllt:block-transfer`, its conclusion: the first estimate of Theorem
`cllt:blockresult` (i) for all data satisfying (cllt:blockspan). -/
def BlockTransferStatement : Prop :=
  ∀ D : BlockData, BlockSpan D.m D.F → BlockResultIa D

/-- Paper: Section `cllt:block-transfer`, "For `f_*(n) = e(θ f(P(n)))` the Type I interval
sum is `O(Y N^{-ρ})`; the sum over Type II pairs of the maximum interval correlation modulus is
`O(M² Y N^{-ρ})`": the uniform box bounds of `CNegBoxBounds` for the score
`z = blockScore m F`, `S = {0}`, `D_z = 1`, with linear twists. -/
def BlockBoxStatement : Prop :=
  ∀ D : BlockData, BlockSpan D.m D.F →
    ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 ∧
      CNegBoxBounds (blockScore D.m D.F) 1 D.P {0} 1 bexp κ Cb Z₀

/-! ### The local theorem with a retained first-window function -/

/-- The lower factors of one copy: a bounded function `disc r` of the word of every discarded
window `r`, and the retained function `ret` of the word of the first window `[0, h_1)` (used
only in the distinguished group). -/
structure COstRFactors where
  disc : ℕ → List ℕ → ℂ
  ret : List ℕ → ℂ

/-- The lower factors are bounded by one. -/
def COstRFactors.Bounded (F : COstRFactors) : Prop :=
  (∀ r w, ‖F.disc r w‖ ≤ 1) ∧ ∀ w, ‖F.ret w‖ ≤ 1

/-- The lower factor of one copy of an argument `v` in group `i`: the discarded windows and, in
the distinguished group, the retained function of the first window `[0, h_1)` of `α v`. -/
def costrLowerValue (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    (F : COstRFactors) (v : ℝ) : ℂ :=
  (∏ r ∈ costlDisc g₀ ε i, F.disc r (costlWin a ε N r (alpha a * v))) *
    (if i = g₀ then F.ret (costlWin a ε N 1 (alpha a * v)) else 1)

/-- The scalar retained cube of one stream with offset zero:
`𝒜 = ∫_{𝕋^J} |∫_𝕋 ∏_{ξ ∈ {0,1}^J} 𝒞^{|ξ|} R(w_{[0,h)}(y + ξ·z)) dy| dz`. -/
def costrCubeA (a : ℕ → ℕ) (h : ℕ) (R : List ℕ → ℂ) (J : ℕ) : ℝ :=
  ∫ z in Set.pi Set.univ (fun _ : Fin J => Set.Ico (0 : ℝ) 1),
    ‖∫ y in Set.Ico (0 : ℝ) 1, ∏ ξ : Fin J → Bool,
      ccubeConj (ccubeWeight ξ) (R (costlWord a 0 h (y + ∑ l, if ξ l then z l else 0)))‖

/-- The retained multi-stream cube with offsets `c` and conjugation flags `sgn`:
`𝒜(c) = ∫_{𝕋^J} |∫_𝕋 ∏_{ξ ∈ {0,1}^J} 𝒞^{|ξ|} ∏_j 𝒞^{s_j} R(w_{[0,h)}(y + c_j + ξ·z)) dy| dz`. -/
def costrCubeM (a : ℕ → ℕ) (h : ℕ) (R : List ℕ → ℂ) {r : ℕ} (sgn : Fin r → Bool)
    (c : Fin r → ℝ) (J : ℕ) : ℝ :=
  ∫ z in Set.pi Set.univ (fun _ : Fin J => Set.Ico (0 : ℝ) 1),
    ‖∫ y in Set.Ico (0 : ℝ) 1, ∏ ξ : Fin J → Bool, ccubeConj (ccubeWeight ξ)
      (∏ j, ccubeConj (if sgn j then 1 else 0)
        (R (costlWord a 0 h (y + c j + ∑ l, if ξ l then z l else 0))))‖

/-- Paper: Theorem `c:ostrowski-local` with a retained first-window function, for one copy
per group (`nS = 1`, so test 4 has no instances), as used in Section `cllt:block-transfer`:
"In the proof of Theorem `c:ostrowski-local`, keep the retained factor through the upper
elimination and lower pairings. Only its modulus bound and `O(Q)` endpoints are used until the
final cube. [...] The lower selection and last active draw in that theorem, with Lemma
`cllt:blockcube` at the final step, give a local bound `O(Q^{-κ‖θ‖²})`." The final cube is a
hypothesis: if the retained function of the distinguished copy has integrated multi-stream
cubes `≤ C_cube(r,J,M,C₁) Q^{-κ(r,J)Θ}` for all stream counts `r ≥ 1`, dimensions
`1 ≤ J ≤ J(ε)` and offset laws `CubeOffsetLaw r Q M C₁` (first stream unconjugated), the
integrated absolute mean is `O(Q^{-cΘ})`. The four tests,
the twists and the upper grid functions are those of `COstLocalStatement`. -/
def COstRetLocalStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → ∀ (sh : COstLShape), sh.nS = 1 → ∀ d₀ : ℕ,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (κ : ℕ → ℕ → ℝ) (Ccube : ℕ → ℕ → ℝ → ℝ → ℝ), (∀ r J, 0 < κ r J) →
      ∃ (C c N₀ : ℝ), 0 < c ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ data : COstLData sh, OstrowskiLocalHypotheses a sh ε N data →
        ∀ (tw : Fin data.count → MvPolynomial (Fin 2) ℝ), (∀ ι, (tw ι).totalDegree ≤ d₀) →
        ∀ (f : Fin data.count → Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.nS →
            (Fin 2 → ℝ) → ℂ),
          (∀ ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f ι b j) ∧
            ∀ y, ‖f ι b j y‖ ≤ 1) →
        ∀ F : Fin sh.ng → Fin sh.nS → COstRFactors, (∀ i j, (F i j).Bounded) →
        ∀ Θ : ℝ, 0 ≤ Θ →
          (∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → J ≤ costlJ sh.g₀ ε → ∀ (M C₁ : ℝ)
              (sgn : Fin r → Bool), sgn ⟨0, hr⟩ = false →
            ∀ μ : Measure (Fin r → ℝ), CubeOffsetLaw r (costlQ ε N) M C₁ μ →
              ∫ c, costrCubeM a (costlh a ε N 1) (F sh.g₀ sh.jstar).ret sgn c J ∂μ ≤
                Ccube r J M C₁ * costlQ ε N ^ (-(κ r J * Θ))) →
          ∑ ι, data.mass ι *
              ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
                (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
                (fun i j => costrLowerValue a sh.g₀ ε N i (F i j))‖ ≤
            C * costlQ ε N ^ (-(c * Θ))

/-! ### The sampling of the block score -/

/-- Paper: Lemma `cllt:blockcube` read on the first window: for the word `u` of the Ostrowski
circle digits (`a ≡ 1`) on `[0, h)`, with `δ_i = u_{i−1}` the Zeckendorf circle digits
(`fibCircDigit i = circDigit (i − 1)`), the value `e(θ F_∘) b(δ_2 ⋯ δ_{m+1}, δ_{W−m} ⋯ δ_{W−1})`,
`W = h + 1`, `F_∘ = ∑_{i=2}^{W−m} F(δ_i, …, δ_{i+m−1})` (as `blockCubeH m F W θ b`). -/
def blockRet (m : ℕ) (F : (Fin m → ℕ) → ℤ) (h : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (u : List ℕ) : ℂ :=
  eR (θ * ∑ i ∈ Icc 2 (h + 1 - m), (F (fun t => u.getD (i + t - 1) 0) : ℝ)) *
    b (fun t => u.getD (2 + t - 1) 0) (fun t => u.getD (h + 1 - m + t - 1) 0)

/-- Paper: Section `cllt:block-transfer`, the local representation after the prescription
expansion: `Y^{-1} ∑_{y ∈ J} G(y)` is, up to `err`, a sum of at most `K` terms, each a data
average of terminal factors (the high word and the constant phase of the crossing blocks) times
original means of `c:ostrowski-local` (`a ≡ 1`), for data measures satisfying the four tests,
twists of degree `≤ k`, upper grid functions of denominator `⌈Q^5⌉` bounded by one, arbitrary
bounded functions of the discarded windows, and in group `i` the retained function `blockRet`
with frequency `±θ` (sign of the group) and a bounded end function. -/
def BlockLocalRep (sh : COstLShape) (ε N : ℝ) (k : ℕ) (m : ℕ) (F : (Fin m → ℕ) → ℤ) (θ : ℝ)
    (K : ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ) : Prop :=
  ∃ np : ℕ, np ≤ K ∧ ∃ data : Fin np → COstLData sh,
    (∀ p, OstrowskiLocalHypotheses fibOneA sh ε N (data p)) ∧
    ∃ tw : (p : Fin np) → Fin (data p).count → MvPolynomial (Fin 2) ℝ,
      (∀ p ι, (tw p ι).totalDegree ≤ k) ∧
    ∃ f : (p : Fin np) → Fin (data p).count → Fin sh.ng × Fin (costlUpperCount sh ε) →
        Fin sh.nS → (Fin 2 → ℝ) → ℂ,
      (∀ p ι b j, CUpGridFunction 2 ⌈costlQ ε N ^ (5 : ℕ)⌉₊ (f p ι b j) ∧
        ∀ y, ‖f p ι b j y‖ ≤ 1) ∧
    ∃ term : (p : Fin np) → Fin (data p).count → ℂ, (∀ p ι, ‖term p ι‖ ≤ 1) ∧
    ∃ disc : Fin np → Fin sh.ng → ℕ → List ℕ → ℂ, (∀ p i r w, ‖disc p i r w‖ ≤ 1) ∧
    ∃ bend : Fin np → Fin sh.ng → (Fin m → ℕ) → (Fin m → ℕ) → ℂ,
      (∀ p i u u', ‖bend p i u u'‖ ≤ 1) ∧
      ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y -
          ∑ p, ∑ ι, ((data p).mass ι : ℂ) * term p ι *
            cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((data p).datum ι).step (tw p ι)
              ((data p).datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f p ι)
              (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i
                ⟨disc p i, blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bend p i)⟩)‖
        ≤ err

/-- Paper: Proposition `c:ostrowski-sampling` for `a ≡ 1`, the single position `S = {0}` and
the block score, with the prescription expansion of Section `cllt:block-transfer` (quantifiers
as in `COstSamplingStatement`, twist degree one): in every Type I box and, outside a
power-small set of multiplier pairs, in every Type II box, the normalized sums of
`f(n) = e(Q_0(n) + θ_0 f(P(n) + b_0))` (`cnegF (blockScore m F) P {0}`) admit a block local
representation with at most `K` prescriptions; the Type II error is power-small on average over
the pairs. -/
def BlockSamplingStatement : Prop :=
  ∀ (m : ℕ) (F : (Fin m → ℕ) → ℤ), 1 ≤ m →
  ∀ P : Polynomial ℚ, IntegerValued P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ (υ Lstar slopeBound C₁ : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ (K : ℕ) (Cerr cerr X₀ : ℝ), 0 < cerr ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ 1 →
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      BlockLocalRep
        (costsShape P.natDegree hP1 1 (Or.inl rfl) 1 0 υ Lstar slopeBound C₁ hυ hL)
        ε ((X / m₁) ^ ζ₁) 1 m F (θ 0) K (X / m₁)
        (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y)) J.indices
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
            BlockLocalRep
              (costsShape P.natDegree hP1 2 (Or.inr rfl) 1 0 υ Lstar slopeBound C₁ hυ hL)
              ε ((Y : ℝ) ^ ζ₂) 1 m F (θ 0) K Y
              (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) *
                conj (cnegF (blockScore m F) P {0} b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂))

end GelfondSarnak.LocalLaws
