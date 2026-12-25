import GelfondSarnak.PisotNumeration.CCubeWords
import GelfondSarnak.Pisot.Tables

/-!
# The centred finite-state cube: statement

Paper, Appendix `pisot.tex`, Section `c:frames` (Lemma `c:frame-projection`, entry form) and
Theorem `c:matrix-cube`.

**Framework.** As for `c:cube` (`CCubeStatement`): the solenoid is replaced by its top level
`T = K + 2W`, the torus `V = 𝕋^d` (`CTorV β`) with Haar measure; offsets `c_j` and directions
`y_i` are points of `V`, their laws are prescribed at the level `R_* = K + ⌊W/2⌋`, i.e. after
`A^{2W − ⌊W/2⌋}` (`ccubeStarDepth`), exactly by `CCubeOffsetLaw` and `CCubeDirectionLaw`.
The word on `[K, K+W)` of a point `q` is the word of places `K + W − 1, …, K` of a coding of
depth `2W` of `q` (`κ.word.drop W`, high first). As in `CCubeDigitSel`, any measurable selection
`sel` of such a coding word is allowed (`CMatWordSel`); `cmatCan W` is the canonical choice
(the common digits of all codings, `ccubeDig`).

**Machines and entries (`c:frames`, `c:frame-projection`).** A low-first machine `Nm` on the
digit letters `Dig β` and a frame `F : PisotFrame Nm β` (return word `z`, base image
`V₀ = Q·z`, frame group `G`, normal subgroup `K = F.frameK`) are fixed. A *triple* is a type `a`
(a set of caps), an image `U` and a state `u`. Reading a low-first word `w` moves `(a, U, u)` to
`(a·w, U·w, δ_w u)` (`typeAfter`, `Automaton.image`, `Automaton.run`). The *ordinary transition
entry* with input triple `(a, U, u)` and exit triple `(a', U', u')` is
`1[a·w = a', U·w = U', δ_w u = u']`. At a *minimal* exit image `U'` (an image `Q·w` of a legal
word of minimum cardinality `|V₀|`, `CMatMinImage`), the *centred entry* is
`1[a·w = a', U·w = U'] (1[δ_w u = u'] − |K|⁻¹ ∑_{k ∈ K} 1[f_{U'} k f_{U'}⁻¹ δ_w u = u'])`
(Lemma `c:frame-projection`); at a nonminimal exit it is the ordinary entry. Here
`f_{U'} = (δ_{c z}|_{U'})⁻¹` for a path `c` back to the full type; we take `c = 0^{g₀}` (every
nonempty type returns to `a₀` after `g₀` zeros), so `f_{U'} k f_{U'}⁻¹ s = u'` iff
`k (ρ s) = ρ u'` with `ρ = δ_{0^{g₀} z}` (`cmatRho`); the orbit partition does not depend on
the choice of the path because `K` is normal in `G`.

**Admissible entries (`CMatEntryOK`).** As in the paper, triples are those of actual paths: the
input image contains the image `Q·w₀` of a legal low-first word `w₀` whose type is the input
type, the exit type is nonempty (illegal paths vanish), and the states lie in their images. (For
a centred entry whose exit state is outside the exit image the entry would be a `K`-invariant
function of the state and no cancellation could hold.) The other offsets may also carry
the constant factor `1` (`none`), which is used to encode data-dependent direction laws by a
dummy offset (as `clowF_ccubeProd_snoc` does for `c:cube`).

**The bound.** With `F(x) = ∏_j E_j(x + c_j)`, `E_0` centred:
`𝔼 |∫_V ∏_{ω ∈ {0,1}^J} 𝒞^{|ω|} F(x + ω·y) dx| ≤ C Q^{−c}`, `Q = β^W`, uniformly in `W`
(hence `K`), the laws, the lifts and the entries.

Deviation: the paper allows the entries to depend on the data; here they are fixed and the
bound is uniform in them. In the applications (path expansions in `c:finite-state-comparison`)
the entries of each term are fixed.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory

/-- A triple `(a, U, u)` of the low-first machine: a type (a set of caps), an image and a
state. -/
structure CMatTriple (Q : Type) where
  a : Set ℝ
  U : Finset Q
  u : Q

/-- A transition entry: input and exit triples, and whether it is centred. -/
structure CMatEntry (Q : Type) where
  inp : CMatTriple Q
  out : CMatTriple Q
  centred : Bool

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The letters of a high-first digit word, in low-first order. -/
def cmatLetters (β : ℝ) (w : List ℕ) : List (Dig β) := (toLetters β w).reverse

/-- Paper, c:frames: a minimal image, an image `Q·w` of a legal low-first word of the
minimum cardinality `|V₀|`. -/
def CMatMinImage {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) (U : Finset Q) : Prop :=
  (∃ w : List (Dig β), LegalLF β w ∧ Nm.image Finset.univ w = U) ∧ U.card = F.V0.card

/-- The reset word `0^{g₀} z` (low first). -/
def cmatReset {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) : List (Dig β) :=
  List.replicate (g0 β) 0 ++ F.z

theorem cmat_run_reset_mem {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) (s : Q) :
    Nm.run (cmatReset F) s ∈ F.V0 := by
  unfold cmatReset
  rw [Nm.run_append]
  exact F.run_z_mem _

/-- `ρ = δ_{0^{g₀} z} : Q → V₀`; on a minimal image it is the inverse of the frame map
`f_U`. -/
def cmatRho {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) (s : Q) : F.V0 :=
  ⟨Nm.run (cmatReset F) s, cmat_run_reset_mem F s⟩

open Classical in
/-- The `K`-orbit average `|K|⁻¹ ∑_{k ∈ K} 1[f k f⁻¹ s = u']` of Lemma `c:frame-projection`. -/
def cmatCorr {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) (u' s : Q) : ℝ :=
  ((Fintype.card F.frameK : ℕ) : ℝ)⁻¹ *
    ((Finset.univ.filter fun k : F.frameK =>
      (k : Equiv.Perm F.V0) (cmatRho F s) = cmatRho F u').card : ℝ)

open Classical in
/-- Paper, c:frame-projection (entry form): the value of the transition entry `E` on the
low-first word `w`; ordinary, or centred at a minimal exit image. -/
def cmatEntryVal {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) (E : CMatEntry Q)
    (w : List (Dig β)) : ℝ :=
  if typeAfter β E.inp.a (w.map Fin.val) = E.out.a ∧ Nm.image E.inp.U w = E.out.U then
    (if Nm.run w E.inp.u = E.out.u then 1 else 0) -
      (if E.centred = true ∧ CMatMinImage F E.out.U then cmatCorr F E.out.u (Nm.run w E.inp.u)
        else 0)
  else 0

/-- The factor of an optional entry (`none`: the constant `1`). -/
def cmatFactor {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) :
    Option (CMatEntry Q) → List (Dig β) → ℝ
  | none, _ => 1
  | some E, w => cmatEntryVal F E w

/-- Admissible entries: the input image contains the image of a legal low-first word of the
input type, the exit type is nonempty, and the states lie in their images. -/
def CMatEntryOK (Nm : Automaton (⌊β⌋₊ + 1) Q) (E : CMatEntry Q) : Prop :=
  (∃ w₀ : List (Dig β), LegalLF β w₀ ∧ typeOf β (w₀.map Fin.val) = E.inp.a ∧
      Nm.image Finset.univ w₀ ⊆ E.inp.U) ∧ E.out.a.Nonempty ∧ E.inp.u ∈ E.inp.U ∧
    E.out.u ∈ E.out.U

/-- Admissible optional entries. -/
def CMatOptOK (Nm : Automaton (⌊β⌋₊ + 1) Q) : Option (CMatEntry Q) → Prop
  | none => True
  | some E => CMatEntryOK (β := β) Nm E

variable [Fact (IsIntegral ℤ β)]

/-- The canonical word on `[K, K + W)` (high first): the common digits of all codings of depth
`2W` at the places `W, …, 2W − 1` of the coding words. -/
def cmatCan (W : ℕ) (q : CTorV β) : List ℕ :=
  (List.range W).map fun i => ccubeDig (ccubeWords (2 * W) q) (W + i)

variable (β) in
/-- A measurable selection of the word on `[K, K + W)` of some coding of depth `2W`. -/
def CMatWordSel (W : ℕ) (sel : CTorV β → List ℕ) : Prop :=
  (∀ w : List ℕ, MeasurableSet {q | sel q = w}) ∧
    ∀ q : CTorV β, ∃ κ : CTorCoding β q (2 * W), sel q = κ.word.drop W

/-- `F(x) = ∏_j E_j(x + c_j)`. -/
def cmatF {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) {r : ℕ}
    (E : Fin r → Option (CMatEntry Q)) (sel : CTorV β → List ℕ) (c : Fin r → CTorV β)
    (x : CTorV β) : ℂ :=
  ∏ j, ((cmatFactor F (E j) (cmatLetters β (sel (x + c j))) : ℝ) : ℂ)

/-- The cube product `∏_{ω ∈ {0,1}^J} 𝒞^{|ω|} F(x + ω·y)`. -/
def cmatProd {Nm : Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) {r J : ℕ}
    (E : Fin r → Option (CMatEntry Q)) (sel : CTorV β → List ℕ) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (x : CTorV β) : ℂ :=
  ∏ ω : Fin J → Bool, ccubeConj (ccubeWeight ω) (cmatF F E sel c (ccubeVertex x y ω))

variable (β) in
/-- Paper: c:matrix-cube. For a fixed low-first machine `Nm` on the digits with a frame `F`,
`r, J ≥ 1`, `0 < η_* ≤ 1/100` and the constants of the laws, there are `c > 0` and `C` such that
for all `W`, all admissible entries `E_j` with `E_0` centred, all offset laws, direction kernels
and coding selections as in `c:cube`,
`𝔼 |∫_V ∏_ω 𝒞^{|ω|} F(x + ω·y) dx| ≤ C · Q^{−c}`, `Q = β^W`. -/
def CMatCubeStatement : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q)
    (F : PisotFrame Nm β) (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ Cdom C₁ CF M : ℝ, ∃ c C : ℝ, 0 < c ∧
      ∀ (W : ℕ) (E : Fin r → Option (CMatEntry Q)) (E₀ : CMatEntry Q)
        (μ : Measure (Fin r → CTorV β)) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β))
        (sel : CTorV β → List ℕ),
        E ⟨0, hr⟩ = some E₀ → E₀.centred = true → (∀ j, CMatOptOK (β := β) Nm (E j)) →
        CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
        CMatWordSel β W sel →
        ∫ c, ∫ y, ‖∫ x, cmatProd F E sel c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-c)

variable (β) in
/-- `CMatCubeStatement` for the canonical word `cmatCan W` (the form used by the lower
elimination, as `CCubeStatementZs` for `c:cube`). -/
def CMatCubeStatementCan : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q)
    (F : PisotFrame Nm β) (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ Cdom C₁ CF M : ℝ, ∃ c C : ℝ, 0 < c ∧
      ∀ (W : ℕ) (E : Fin r → Option (CMatEntry Q)) (E₀ : CMatEntry Q)
        (μ : Measure (Fin r → CTorV β)) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)),
        E ⟨0, hr⟩ = some E₀ → E₀.centred = true → (∀ j, CMatOptOK (β := β) Nm (E j)) →
        CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
        ∫ c, ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-c)

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:matrix-cube, as a proposition over all nonintegral Pisot numbers, with Barge's
weak finiteness as the only hypothesis. -/
def CMatCubeTheorem : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    CMatCubeStatement β

end GelfondSarnak.PisotNumeration
