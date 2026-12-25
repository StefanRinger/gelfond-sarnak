import GelfondSarnak.Morphic.MovingWindows
import GelfondSarnak.Morphic.Erasure
import GelfondSarnak.Morphic.IncidenceRecurrence
import GelfondSarnak.Morphic.TransferStatements

/-!
# Further clauses of Theorem D and of Appendix `morphic`: statements

This file contains the definitions and statements; the only proof is that the integer shift
preserves the two-sided language subshift (needed to define the shift). The statements are
proved in this directory, see `MorphicSystems/Main.lean`.

Paper sources: `sections/morphic.tex` (master:D), `sections/morphic-erasure.tex` (d:erasure),
`sections/morphic-cylinder-recoding.tex` (d:cylinder-recoding), `sections/morphic-transport.tex`
(d:spectral-transport), `appendices/morphic.tex` (d:main, d:block, d:mobius, d:moving-windows).

Conventions taken over from `GelfondSarnak.Morphic`:
* a morphic word is a `MorphicPresentation` (erasing substitution and output allowed);
* the one-sided orbit closure `X_w` is `P.OrbitClosure ⊆ ℂ^ℕ`, the left shift `T` is
  `P.orbitShift`;
* uniformity "`sup … = o(N)`" is written `∀ ε > 0, ∀ᶠ N, ∀ …, ‖…‖ ≤ ε N`;
* partitions of `[1,N]` into intervals are encoded by their sets of left endpoints
  (`IsIntervalPartitionStarts`, `block`), the supremum over the point on each block by an
  arbitrary choice of one point per block;
* spectral measures are those of `GelfondSarnak.Morphic.Spectral` (forward autocorrelations
  of the Koopman isometry).

New definitions: the two-sided language subshift `TwoSided P ⊆ ℂ^ℤ` with the integer shifts
`twoShift P k`, and the notions needed for the block theorem with a varying weight `b_N`
(uniform, factor and two-sided forms).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

noncomputable section

open Filter Topology MeasureTheory GelfondSarnak.Morphic
open scoped BigOperators ComplexConjugate ENNReal

/-! ## The two-sided language subshift -/

/-- Paper, Appendix `morphic`, `app:morphic`: "Let `X_w` denote either the one-sided orbit
closure of `w` or the two-sided subshift whose finite words occur in `w`, with left shift `T`."
The two-sided subshift: all `x : ℤ → ℂ` every finite word `x_{[m, m+L)}` of which occurs in the
morphic word `w = P.word` (indexed from zero). -/
def twoSidedSet (P : MorphicPresentation) : Set (ℤ → ℂ) :=
  {x | ∀ (m : ℤ) (L : ℕ), ∃ p : ℕ, ∀ i : ℕ, i < L → x (m + i) = P.word (p + i)}

/-- The two-sided subshift as a topological space (subspace of the product `ℂ^ℤ`). -/
abbrev TwoSided (P : MorphicPresentation) : Type := twoSidedSet P

theorem shift_mem_twoSidedSet {P : MorphicPresentation} {x : ℤ → ℂ} (hx : x ∈ twoSidedSet P)
    (k : ℤ) : (fun n => x (n + k)) ∈ twoSidedSet P := by
  intro m L
  obtain ⟨p, hp⟩ := hx (m + k) L
  refine ⟨p, fun i hi => ?_⟩
  show x (m + i + k) = _
  rw [← hp i hi, add_right_comm]

/-- The integer powers `T^k` of the left shift on the two-sided subshift:
`(T^k x)_n = x_{n+k}`, `k ∈ ℤ`. -/
def twoShift (P : MorphicPresentation) (k : ℤ) (x : TwoSided P) : TwoSided P :=
  ⟨fun n => x.1 (n + k), shift_mem_twoSidedSet x.2 k⟩

/-! ## Uniform orthogonality for arrays, on factors and on the two-sided system -/

/-- Paper: master:D with an array `b_N` in place of `g` (last sentence of d:block: "implies
the uniform point, shift, and interval assertion with `b_N` in place of `g` in (master:D)"):
`sup_{x ∈ X_w, s ≥ 0, [lo,hi] ⊆ [1,N]} |∑_{n∈[lo,hi]} b_N(n) F(T^{Dn+s} x)| = o(N)`.
For a fixed weight, `ArrayUniformLinearOrthogonality P D F (fun _ => g)` is
`UniformLinearOrthogonality P D F g`. -/
def ArrayUniformLinearOrthogonality (P : MorphicPresentation) (D : ℕ)
    (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (x : P.OrbitClosure) (s lo hi : ℕ), 1 ≤ lo → hi ≤ N →
    ‖∑ n ∈ Finset.Icc lo hi, b N n * F (P.orbitShift^[D * n + s] x)‖ ≤ ε * N

/-- The same uniform bound for an array `b_N` and an observable on a topological factor
`(Y, S)` (d:block: "The conclusion holds also on continuous factors, and implies the uniform
point, shift, and interval assertion"). -/
def FactorArrayUniformLinearOrthogonality {Y : Type*} [TopologicalSpace Y] (S : Y → Y) (D : ℕ)
    (G : C(Y, ℂ)) (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (y : Y) (s lo hi : ℕ), 1 ≤ lo → hi ≤ N →
    ‖∑ n ∈ Finset.Icc lo hi, b N n * G (S^[D * n + s] y)‖ ≤ ε * N

/-- Paper: d:block-eq on a topological factor `(Y, S)`: for every sequence of partitions of
`[1,N]` into `o(N)` intervals,
`∑_{I=[a_I,b_I]} sup_{y ∈ Y} |∑_{n∈I} b_N(n) G(S^{D(n-a_I)} y)| = o(N)`
(one point chosen separately on each block, uniformly in the choice). -/
def FactorBlockOrthogonality {Y : Type*} [TopologicalSpace Y] (S : Y → Y) (D : ℕ)
    (G : C(Y, ℂ)) (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ starts : ℕ → Finset ℕ, (∀ N, IsIntervalPartitionStarts (starts N) N) →
    Tendsto (fun N : ℕ => ((starts N).card : ℝ) / N) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ y : ℕ → Y,
      ∑ a ∈ starts N, ‖∑ n ∈ block (starts N) N a, b N n * G (S^[D * (n - a)] (y a))‖ ≤ ε * N

/-- Paper: master:D on the two-sided system, with an arbitrary integer shift (master:D:
"It is uniform under an additional nonnegative shift of the orbit; on the two-sided system any
integer shift is allowed"; d:main: "on a two-sided system the added shift may be any integer"):
`sup_{x ∈ X_w^±, s ∈ ℤ, [lo,hi] ⊆ [1,N]} |∑_{n∈[lo,hi]} b_N(n) F(T^{Dn+s} x)| = o(N)`.
Used with `b = fun _ => g` for a fixed weight. -/
def TwoSidedArrayUniformLinearOrthogonality (P : MorphicPresentation) (D : ℕ)
    (F : C(TwoSided P, ℂ)) (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (x : TwoSided P) (s : ℤ) (lo hi : ℕ), 1 ≤ lo → hi ≤ N →
    ‖∑ n ∈ Finset.Icc lo hi, b N n * F (twoShift P (((D * n : ℕ) : ℤ) + s) x)‖ ≤ ε * N

/-- Paper: d:block-eq (and eq:main-morphic-block) on the two-sided system:
`∑_{I=[a_I,b_I]} sup_{x ∈ X_w^±} |∑_{n∈I} b_N(n) F(T^{D(n-a_I)} x)| = o(N)` for every sequence
of partitions of `[1,N]` into `o(N)` intervals. -/
def TwoSidedBlockOrthogonality (P : MorphicPresentation) (D : ℕ) (F : C(TwoSided P, ℂ))
    (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ starts : ℕ → Finset ℕ, (∀ N, IsIntervalPartitionStarts (starts N) N) →
    Tendsto (fun N : ℕ => ((starts N).card : ℝ) / N) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → TwoSided P,
      ∑ a ∈ starts N, ‖∑ n ∈ block (starts N) N a,
          b N n * F (twoShift P ((D * (n - a) : ℕ) : ℤ) (x a))‖ ≤ ε * N

/-- Paper: d:moving-windows on the two-sided system:
`lim_{H→∞} limsup_{N→∞} N⁻¹ ∑_{n ≤ N} sup_x |H⁻¹ ∑_{j<H} b_N(n+j) F(T^{Dj} x)| = 0`,
the supremum at each start expressed by an arbitrary choice of one point per start (as in
`Morphic.MovingWindows`). -/
def TwoSidedMovingWindows (P : MorphicPresentation) (D : ℕ) (F : C(TwoSided P, ℂ))
    (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → TwoSided P,
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * ∑ j ∈ Finset.range H,
        b N (n + j) * F (twoShift P ((D * j : ℕ) : ℤ) (x n))‖ ≤ ε

/-! ## `d:main` and `master:D` -/

/-- Paper: d:main and master:D, the two-sided clauses: for every morphic word, fixed `D ≥ 1`
and fixed bounded progression-aperiodic multiplicative `u`, (i)
`sup_{x ∈ X_w^±, s ∈ ℤ, I ⊆ [1,N]} |∑_{n∈I} u(n) F(T^{Dn+s} x)| = o(N)` for every
`F ∈ C(X_w^±)`, and (ii) the same (with nonnegative shifts, which suffice since every point of
the factor is admissible) on every continuous shift-commuting factor of `(X_w^±, T)`. -/
def TwoSidedMainStatement : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ u : ℕ → ℂ,
    CoprimeMultiplicative u → ProgressionAperiodic u →
    (∀ F : C(TwoSided P, ℂ), TwoSidedArrayUniformLinearOrthogonality P D F (fun _ => u)) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(TwoSided P, Y)),
      Function.Surjective φ → (∀ x, φ (twoShift P 1 x) = S (φ x)) →
      ∀ G : C(Y, ℂ), FactorUniformLinearOrthogonality S D G u)

/-- Paper: d:main (Theorem "Uniform linear orthogonality", `appendices/morphic.tex`), complete:
"For every morphic word as above, every fixed `D ≥ 1`, every `F ∈ C(X_w)`, and every fixed
bounded progression-aperiodic multiplicative function `g`,
`sup_{x∈X_w, I⊆[1,N]} |∑_{n∈I} g(n)F(T^{Dn}x)| = o(N)`. Here and below intervals have integer
endpoints. The assertion holds on every continuous shift-commuting factor. An arbitrary
nonnegative shift can be added to `Dn`, uniformly; on a two-sided system the added shift may be
any integer."
Both readings of `X_w` (one-sided orbit closure, two-sided language subshift) are included. -/
def MainStatement : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ u : ℕ → ℂ,
    CoprimeMultiplicative u → ProgressionAperiodic u →
    (∀ F : C(P.OrbitClosure, ℂ), UniformLinearOrthogonality P D F u) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(P.OrbitClosure, Y)),
      Function.Surjective φ → (∀ x, φ (P.orbitShift x) = S (φ x)) →
      ∀ G : C(Y, ℂ), FactorUniformLinearOrthogonality S D G u) ∧
    (∀ F : C(TwoSided P, ℂ), TwoSidedArrayUniformLinearOrthogonality P D F (fun _ => u)) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(TwoSided P, Y)),
      Function.Surjective φ → (∀ x, φ (twoShift P 1 x) = S (φ x)) →
      ∀ G : C(Y, ℂ), FactorUniformLinearOrthogonality S D G u)

/-- Paper: master:D (Theorem D, "Morphic orbit orthogonality"), complete: "Let `w` be any morphic
word, let `D ≥ 1` be fixed, and let `F ∈ C(X_w)` be fixed. Every fixed bounded multiplicative
function `u` satisfying (eq:main-aperiodicity) obeys
`sup_{x∈X_w} sup_{I⊆[1,N]} |∑_{n∈I} u(n)F(T^{Dn}x)| = o(N)`. The intervals have integer endpoints
and the error scale is `N`. The conclusion holds on every continuous shift-commuting factor. It
is uniform under an additional nonnegative shift of the orbit; on the two-sided system any
integer shift is allowed. For `u = μ` or `u = λ`, a stronger conclusion holds. For every sequence
of partitions `𝓘_N` of `[1,N]` into `o(N)` intervals,
`∑_{I=[a_I,b_I]∈𝓘_N} sup_{x∈X_w} |∑_{n∈I} u(n)F(T^{D(n-a_I)}x)| = o(N)`. The point can be chosen
separately on each interval." ("The corresponding two-sided language system may be used instead":
the block form is stated on both systems.) The one-sided part without the two-sided clauses is
`MainTheorems.masterD`. -/
def MasterDStatement : Prop :=
  MainStatement ∧
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    (∀ F : C(P.OrbitClosure, ℂ),
      BlockOrthogonality P D F (fun _ => mobiusC) ∧ BlockOrthogonality P D F (fun _ => liouvilleC)) ∧
    (∀ F : C(TwoSided P, ℂ),
      TwoSidedBlockOrthogonality P D F (fun _ => mobiusC) ∧
        TwoSidedBlockOrthogonality P D F (fun _ => liouvilleC))

/-! ## `d:block`, `d:mobius`, `d:moving-windows` -/

/-- The conclusions of Paper: d:block for a fixed presentation `P`, speed `D` and array `b`:
"For every fixed `D ≥ 1`, `F ∈ C(X_w)`, and every sequence of partitions `𝓘_N` of `[1,N]` into
`J_N = o(N)` intervals, `∑_{I=[a_I,b_I]∈𝓘_N} sup_{x∈X_w} |∑_{n∈I} b_N(n)F(T^{D(n-a_I)}x)| = o(N)`.
The conclusion holds also on continuous factors, and implies the uniform point, shift, and
interval assertion with `b_N` in place of `g` in (master:D)."
Four parts: the one-sided system, its continuous shift-commuting factors, the two-sided system
(integer shifts), and the factors of the two-sided system; on each, the block form and the
uniform point/shift/interval form. -/
def BlockConclusion (P : MorphicPresentation) (D : ℕ) (b : ℕ → ℕ → ℂ) : Prop :=
  (∀ F : C(P.OrbitClosure, ℂ),
    BlockOrthogonality P D F b ∧ ArrayUniformLinearOrthogonality P D F b) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(P.OrbitClosure, Y)),
    Function.Surjective φ → (∀ x, φ (P.orbitShift x) = S (φ x)) →
    ∀ G : C(Y, ℂ), FactorBlockOrthogonality S D G b ∧ FactorArrayUniformLinearOrthogonality S D G b) ∧
  (∀ F : C(TwoSided P, ℂ),
    TwoSidedBlockOrthogonality P D F b ∧ TwoSidedArrayUniformLinearOrthogonality P D F b) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(TwoSided P, Y)),
    Function.Surjective φ → (∀ x, φ (twoShift P 1 x) = S (φ x)) →
    ∀ G : C(Y, ℂ), FactorBlockOrthogonality S D G b ∧ FactorArrayUniformLinearOrthogonality S D G b)

/-- Paper: d:block (Theorem "Sublinear numbers of changes of point", `appendices/morphic.tex`),
unconditional and complete: "Let `b_N : ℕ → ℂ` be multiplicative functions with
`sup_{N,n} |b_N(n)| ≤ C < ∞`. Suppose that, for every fixed integer `h ≥ 1`,
`∑_{n=1}^N b_N(n+h) conj(b_N(n)) = o(N)`. [conclusions: `BlockConclusion`]" -/
def BlockStatement : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (b : ℕ → ℕ → ℂ) (C : ℝ),
    (∀ N n, ‖b N n‖ ≤ C) → (∀ N, CoprimeMultiplicative (b N)) → TwoPointCondition b →
    BlockConclusion P D b

/-- Paper: d:mobius (Corollary "Möbius and Liouville", `appendices/morphic.tex`), unconditional:
"Theorem d:block applies to `b_N = μ` and to `b_N = λ`. In particular every complex-valued
morphic sequence `m` satisfies `∑_{n≤N} μ(n)m(n) = o(N)`." The second part in both conventional
indexings `m(n) = w(n)` and `m(n) = w(n-1)` (proof of d:mobius), and also for `λ`. -/
def MobiusStatement : Prop :=
  (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    BlockConclusion P D (fun _ => mobiusC) ∧ BlockConclusion P D (fun _ => liouvilleC)) ∧
  ∀ P : MorphicPresentation,
    SequenceOrthogonal mobiusC P.word ∧ SequenceOrthogonal mobiusC (fun n => P.word (n - 1)) ∧
      SequenceOrthogonal liouvilleC P.word ∧
      SequenceOrthogonal liouvilleC (fun n => P.word (n - 1))

/-- Paper: d:moving-windows (Corollary "Moving windows", `appendices/morphic.tex`),
unconditional: "Under the hypotheses of Theorem d:block, `lim_{H→∞} limsup_{N→∞} N⁻¹
∑_{n=1}^N sup_x |H⁻¹ ∑_{j=0}^{H-1} b_N(n+j)F(T^{Dj}x)| = 0`." On the one-sided system
(`Morphic.MovingWindows`) and on the two-sided system. -/
def MovingWindowsStatement : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (b : ℕ → ℕ → ℂ) (C : ℝ),
    (∀ N n, ‖b N n‖ ≤ C) → (∀ N, CoprimeMultiplicative (b N)) → TwoPointCondition b →
    (∀ F : C(P.OrbitClosure, ℂ), MovingWindows P D F b) ∧
    (∀ F : C(TwoSided P, ℂ), TwoSidedMovingWindows P D F b)

/-! ## `d:erasure` -/

/-- Two letters lie in the same strongly connected component of the incidence graph of `σ`
(mutual reachability by directed paths of positive length, `MorphicPresentation.Reaches`). For
`c = a` this says that `a` lies on a directed cycle, i.e. its component is recurrent. -/
def SameComponent (Q : MorphicPresentation) (a c : Q.Letter) : Prop :=
  Q.Reaches a c ∧ Q.Reaches c a

open Classical in
/-- The first active child of `a` (Paper, proof of d:erasure: "The first occurrence from a
recurrent component in the image of one of its letters defines a finite self-map"; proof of
d:return-space: "Let `χ(a)` be the first active child of `σ(a)`"): the first letter of `σ(a)`
lying in the strongly connected component of `a`, if any. -/
def firstActiveChild (Q : MorphicPresentation) (a : Q.Letter) : Option Q.Letter :=
  (Q.subst a).find? fun c => decide (SameComponent Q a c)

/-- The eigenvalues of the row incidence matrix `M_{ac} = #{occurrences of c in σ(a)}`
(`MorphicPresentation.incidence`), i.e. its spectrum as a complex matrix. -/
def incidenceEigenvalues (Q : MorphicPresentation) : Set ℂ :=
  spectrum ℂ (Q.incidence.map (Int.cast : ℤ → ℂ))

/-- Paper: d:erasure (Lemma "Nonerasing presentation with output slots",
`sections/morphic-erasure.tex`), complete: "There are a nonerasing substitution `σ` on a finite
alphabet `𝒜`, a nonerasing output morphism `π`, and a prolongable letter `a_*` such that
`w = π(σ^∞(a_*))`. After taking a power, every recurrent strongly connected component has a
strictly positive diagonal incidence block; the other components are transient singletons. One
may simultaneously arrange that the first active-child map in each recurrent component is
idempotent and that no two distinct nonzero eigenvalues of the incidence matrix have a root of
unity as ratio."
The presentation `Q` is the one obtained after taking the power; a letter `a` with
`Q.Reaches a a` is a letter of a recurrent component. -/
def ErasureStatement : Prop :=
  ∀ P : MorphicPresentation, ∃ Q : MorphicPresentation,
    Q.Nonerasing ∧ Q.word = P.word ∧
    -- recurrent components: strictly positive diagonal incidence blocks
    (∀ a c : Q.Letter, SameComponent Q a c → 0 < Q.incidence a c) ∧
    -- the other components are transient singletons
    (∀ a : Q.Letter, ¬ Q.Reaches a a → ∀ c : Q.Letter, ¬ SameComponent Q a c) ∧
    -- the first active-child map of every recurrent component is defined and idempotent
    (∀ a : Q.Letter, Q.Reaches a a →
      ∃ c, firstActiveChild Q a = some c ∧ firstActiveChild Q c = some c) ∧
    -- no root-of-unity ratio of two distinct nonzero eigenvalues
    (∀ ζ ∈ incidenceEigenvalues Q, ∀ η ∈ incidenceEigenvalues Q, ζ ≠ 0 → η ≠ 0 → ζ ≠ η →
      ∀ n : ℕ, 0 < n → (ζ / η) ^ n ≠ 1)

/-! ## `d:cylinder-recoding` -/

/-- The complete substituted output length `|π σ^j (a)|` of a letter. -/
def completeLength (Q : MorphicPresentation) (j : ℕ) (a : Q.Letter) : ℕ :=
  ((Q.letterIter j a).flatMap Q.out).length

/-- A polynomial upper bound of degree `d` for all complete output lengths:
`|π σ^j(a)| ≤ C (j+1)^d` for every level `j` and letter `a`. -/
def PolyLengthBound (Q : MorphicPresentation) (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (j : ℕ) (a : Q.Letter), (completeLength Q j a : ℝ) ≤ C * ((j : ℝ) + 1) ^ d

/-- Paper: d:cylinder-recoding (Lemma "Cylinders and position residues",
`sections/morphic-cylinder-recoding.tex`), cylinder part: "Starting from a nonerasing presentation,
any fixed forward cylinder observation can be presented as a numerical morphic word by a
nonerasing substitution and output morphism. Its complete substituted output lengths are exactly
those of the first source letter in the corresponding tuple. [...] Consequently a polynomial upper
bound for complete output lengths remains polynomial under both operations, of the same degree."
The observation is a table `f` of the forward output window of width `L`; the new letters are
source tuples (`tup` is injective), the tuple of the new prolongable letter starts with `a_*`. -/
def CylinderLengthsStatement : Prop :=
  ∀ P : MorphicPresentation, P.Nonerasing → ∀ (L : ℕ) (f : (Fin L → ℂ) → ℂ),
    ∃ P' : MorphicPresentation, P'.Nonerasing ∧
      (∀ n, P'.word n = f fun i => P.word (n + i)) ∧
      (∃ (k : ℕ) (tup : P'.Letter → Fin (k + 1) → P.Letter), Function.Injective tup ∧
        tup P'.start 0 = P.start ∧
        ∀ (j : ℕ) (a : P'.Letter), completeLength P' j a = completeLength P j (tup a 0)) ∧
      ∀ d : ℕ, PolyLengthBound P d → PolyLengthBound P' d

/-- Paper: d:cylinder-recoding, residue part: "Absolute output position modulo a fixed integer
can also be recorded by a finite alphabet enlargement, after absorbing a fixed initial level and
taking a fixed power. Consequently a polynomial upper bound for complete output lengths remains
polynomial under both operations, of the same degree." (Proof: "Underlying words and lengths are
unchanged; the level change `j ↦ b+ej` preserves each polynomial upper bound and its degree.")
The new output at position `n` is an arbitrary function `Φ (n mod q) (w(n))` of the residue and
the old output; the new letters are pairs (letter, residue) (`lab` is injective), and the complete
lengths are those of the underlying letter at level `b + e j`. -/
def ResidueLengthsStatement : Prop :=
  ∀ P : MorphicPresentation, P.Nonerasing → ∀ q : ℕ, 1 ≤ q → ∀ Φ : ℕ → ℂ → ℂ,
    ∃ (b e : ℕ), 1 ≤ e ∧ ∃ P' : MorphicPresentation, P'.Nonerasing ∧
      (∀ n, P'.word n = Φ (n % q) (P.word n)) ∧
      (∃ lab : P'.Letter → P.Letter × Fin q, Function.Injective lab ∧ (lab P'.start).1 = P.start ∧
        ∀ (j : ℕ) (a : P'.Letter), completeLength P' j a = completeLength P (b + e * j) (lab a).1) ∧
      ∀ d : ℕ, PolyLengthBound P d → PolyLengthBound P' d

/-- Paper: d:cylinder-recoding, both operations with the length clauses (the combined existence
form used for d:logphase is `Morphic.CylinderRecoding`, proved as
`Morphic.cylinderRecoding_holds`). -/
def CylinderRecodingFullStatement : Prop :=
  CylinderLengthsStatement ∧ ResidueLengthsStatement

/-! ## `d:spectral-transport` -/

section SpectralTypes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite measure on `𝕋` is pure point when it is carried by a countable set. -/
def IsPurePointMeasure (σ : Measure Circle1) : Prop :=
  ∃ A : Set Circle1, A.Countable ∧ σ Aᶜ = 0

/-- A measure on `𝕋` is continuous when it has no atoms. -/
def IsContinuousMeasure (σ : Measure Circle1) : Prop :=
  ∀ t : Circle1, σ {t} = 0

/-- `v` has pure point spectral measure for `U`. -/
def HasPurePointSpectrum (U : H →ₗᵢ[ℂ] H) (v : H) : Prop :=
  ∃ σ : Measure Circle1, IsSpectralMeasure U v σ ∧ IsPurePointMeasure σ

/-- `v` has singular continuous spectral measure for `U`. -/
def HasSingularContinuousSpectrum (U : H →ₗᵢ[ℂ] H) (v : H) : Prop :=
  ∃ σ : Measure Circle1, IsSpectralMeasure U v σ ∧ σ ⟂ₘ (volume : Measure Circle1) ∧
    IsContinuousMeasure σ

/-- The four spectral types (absolutely continuous, singular, pure point, singular continuous)
of `v` for `U` pass to `v'` for `U'`. -/
def SpectralTypesPreserved {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H →ₗᵢ[ℂ] H) (v : H) (U' : H' →ₗᵢ[ℂ] H') (v' : H') : Prop :=
  (HasACSpectrum U v → HasACSpectrum U' v') ∧
  (HasSingularSpectrum U v → HasSingularSpectrum U' v') ∧
  (HasPurePointSpectrum U v → HasPurePointSpectrum U' v') ∧
  (HasSingularContinuousSpectrum U v → HasSingularContinuousSpectrum U' v')

end SpectralTypes

/-- Paper: d:spectral-transport (Lemma "Change of measure and power",
`sections/morphic-transport.tex`), main inequality: "Let `T` be invertible, let `ν` be a
`T`-invariant probability, and let `ξ` be a `T^a`-invariant probability, where `a ≥ 1`. If
`ξ ≤ Kν`, then, for every `F ∈ L²(ν)`, `σ_{F,ξ,T^a} ≤ K(a·)_*σ_{F,ν,T}`, `a· : t ↦ at (mod 1)`."
Stated for every measurable `T` preserving `ν` (invertibility is not needed with the
forward-correlation convention of `Morphic.Spectral`). `F ∈ L²(ξ)` follows from `F ∈ L²(ν)` and
`ξ ≤ Kν`; it is a binder only to name the vector of `L²(ξ)`. -/
def TransportDominationStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (T : Z → Z) (a : ℕ), 1 ≤ a →
    ∀ (ν ξ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
      (hT : MeasurePreserving T ν ν) (hTa : MeasurePreserving (T^[a]) ξ ξ) (K : ℝ≥0∞),
      K ≠ ∞ → ξ ≤ K • ν →
    ∀ (F : Z → ℂ) (hFν : MemLp F 2 ν) (hFξ : MemLp F 2 ξ) (σν σξ : Measure Circle1),
      IsSpectralMeasure (koopman hT) (hFν.toLp F) σν →
      IsSpectralMeasure (koopman hTa) (hFξ.toLp F) σξ →
      σξ ≤ K • σν.map (fun t => a • t)

/-- Paper: d:spectral-transport, second sentence, restriction part: "Consequently absolutely
continuous, singular, pure point, and singular continuous spectral type are preserved under this
restriction": the type of `F` for `T` in `L²(ν)` passes to `F` for `T^a` in `L²(ξ)`. -/
def TransportTypesStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (T : Z → Z) (a : ℕ), 1 ≤ a →
    ∀ (ν ξ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
      (hT : MeasurePreserving T ν ν) (hTa : MeasurePreserving (T^[a]) ξ ξ) (K : ℝ≥0∞),
      K ≠ ∞ → ξ ≤ K • ν →
    ∀ (F : Z → ℂ) (hFν : MemLp F 2 ν) (hFξ : MemLp F 2 ξ),
      SpectralTypesPreserved (koopman hT) (hFν.toLp F) (koopman hTa) (hFξ.toLp F)

/-- Paper: d:spectral-transport, second sentence, factor part: "[the four spectral types] are
preserved [...] under factor pullback" (proof: "Factor pullback preserves autocorrelations
exactly"). For a measure-preserving factor map `π : (Y, η, S) → (Z, ν, T)`, `F ∈ L²(ν)` and
`F ∘ π ∈ L²(η)` have the same types (both directions). -/
def PullbackTypesStatement : Prop :=
  ∀ (Y Z : Type) [MeasurableSpace Y] [MeasurableSpace Z] (S : Y → Y) (T : Z → Z) (π : Y → Z)
    (η : Measure Y) (ν : Measure Z) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (hS : MeasurePreserving S η η) (hT : MeasurePreserving T ν ν),
    MeasurePreserving π η ν → (∀ y, π (S y) = T (π y)) →
    ∀ (F : Z → ℂ) (hF : MemLp F 2 ν) (hFπ : MemLp (F ∘ π) 2 η),
      SpectralTypesPreserved (koopman hT) (hF.toLp F) (koopman hS) (hFπ.toLp (F ∘ π)) ∧
      SpectralTypesPreserved (koopman hS) (hFπ.toLp (F ∘ π)) (koopman hT) (hF.toLp F)

/-- Paper: d:spectral-transport, third sentence: "If `ν` is ergodic and `ξ ≪ ν`, then
automatically `ξ ≤ aν`." (`ν` is `T`-invariant and ergodic, `ξ` is a `T^a`-invariant
probability.) Stated for every measurable `T`, invertible or not. -/
def ErgodicDominationStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (T : Z → Z) (a : ℕ), 1 ≤ a →
    ∀ (ν ξ : Measure Z) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ],
      Ergodic T ν → MeasurePreserving (T^[a]) ξ ξ → ξ ≪ ν → ξ ≤ (a : ℝ≥0∞) • ν

/-- Paper: d:spectral-transport, last sentence, convergence part: "[...] `F 1_{r ≥ 1/m}`
[...] tends to `F` in `L²(ξ)`", `r = dξ/dν`. (The spectral part of the last sentence is
`Morphic.SpectralTransport`, proved as `Morphic.spectralTransport_of`.) Stated without the
invariance and spectral hypotheses, which the convergence does not use. -/
def TruncationL2Statement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (ν ξ : Measure Z) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ], ξ ≪ ν → ∀ F : Z → ℂ, MemLp F 2 ξ →
      Tendsto (fun m : ℕ =>
        eLpNorm ({z | (m : ℝ≥0∞)⁻¹ ≤ ξ.rnDeriv ν z}.indicator F - F) 2 ξ) atTop (𝓝 0)

/-- Paper: d:spectral-transport, all clauses: the inequality, preservation of the four spectral
types under restriction and under factor pullback, the ergodic domination `ξ ≤ aν`, and the last
clause (absolutely continuous `T`-spectrum of `F 1_{r ≥ 1/m}` in `L²(ν)` and convergence to `F` in
`L²(ξ)`). -/
def SpectralTransportFullStatement : Prop :=
  TransportDominationStatement ∧ TransportTypesStatement ∧ PullbackTypesStatement ∧
    ErgodicDominationStatement ∧ SpectralTransport ∧ TruncationL2Statement

end

end GelfondSarnak.MorphicSystems
