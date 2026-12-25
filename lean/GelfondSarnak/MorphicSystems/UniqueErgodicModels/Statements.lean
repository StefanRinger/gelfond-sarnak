import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Defs
import GelfondSarnak.MorphicSystems.Statements

/-!
# The statement of `cor:momo-models`

For the two-sided subshift `X_w` of a morphic word (`MorphicSystems.TwoSided`) and for the two-sided
subshift `X_θ` of an arbitrary substitution (`SubstitutionSubshift`), every ergodic shift-invariant
Borel probability measure `ν` gives a system `(X, B(X), ν, S)` with the properties P1, P2 and P3
relative to `u = μ`, `u = λ`, or any bounded multiplicative `u` with vanishing fixed-lag two-point
correlations. In particular the ergodic averages weighted by `u` tend to zero uniformly in every
uniquely ergodic model.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open MeasureTheory GelfondSarnak.Morphic GelfondSarnak.MorphicSystems

universe v

/-- The weights of `cor:momo-models`: `u = μ`, `u = λ`, or a bounded function, multiplicative on
relatively prime arguments, with `∑_{n ≤ N} u(n+h) conj(u(n)) = o(N)` for every fixed `h ≥ 1`. -/
def AdmissibleWeight (u : ℕ → ℂ) : Prop :=
  u = mobiusC ∨ u = liouvilleC ∨
    (BoundedSeq u ∧ CoprimeMultiplicative u ∧ TwoPointCondition fun _ => u)

/-- The two-sided subshift `X_θ ⊆ A^ℤ` of a substitution `θ` on a finite alphabet `A`: all
two-sided sequences all of whose finite blocks occur in words `θ^t(a)` with `a ∈ A` and `t ≥ 0`.
The substitution may erase letters; it need not be primitive or of constant length. -/
def substitutionSubshift {A : Type} (θ : A → List A) : Set (ℤ → A) :=
  {x | ∀ (m : ℤ) (L : ℕ), ∃ (t : ℕ) (a : A),
    (List.ofFn fun i : Fin L => x (m + (i : ℕ))) <:+: (substWord θ)^[t] [a]}

/-- `X_θ` as a topological space (subspace of the product `A^ℤ`). -/
abbrev SubstitutionSubshift {A : Type} (θ : A → List A) : Type := substitutionSubshift θ

theorem shift_mem_substitutionSubshift {A : Type} {θ : A → List A} {x : ℤ → A}
    (hx : x ∈ substitutionSubshift θ) : (fun n => x (n + 1)) ∈ substitutionSubshift θ := by
  intro m L
  obtain ⟨t, a, h⟩ := hx (m + 1) L
  refine ⟨t, a, ?_⟩
  have e : (fun i : Fin L => x (m + (i : ℕ) + 1)) = fun i : Fin L => x (m + 1 + (i : ℕ)) := by
    funext i
    rw [add_right_comm]
  rwa [e]

/-- The left shift on `X_θ`: `(S x)_n = x_{n+1}`. -/
def substitutionShift {A : Type} (θ : A → List A) (x : SubstitutionSubshift θ) :
    SubstitutionSubshift θ :=
  ⟨fun n => x.1 (n + 1), shift_mem_substitutionSubshift x.2⟩

/-- The conclusions of `cor:momo-models` for a system `(Z, κ, R)` and a weight `u`: the
properties P1, P2, P3 and uniform convergence in all uniquely ergodic models. The models range
over an arbitrary universe. -/
def ModelConclusions {Z : Type} [MeasurableSpace Z] (κ : Measure Z) (R : Z → Z) (u : ℕ → ℂ) :
    Prop :=
  PropertyP1.{0} κ R u ∧ PropertyP2.{v} κ R u ∧ PropertyP3.{v} κ R u ∧
    ModelsConvergeUniformly.{v} κ R u

/-- `cor:momo-models` ("Uniquely ergodic models"): let `X` be the two-sided subshift of a morphic
word, or the two-sided subshift `X_θ` of an arbitrary substitution, with the shift `S`, let `ν` be
an ergodic `S`-invariant Borel probability measure on `X`, and let `u` be an admissible weight.
Then `(X, B(X), ν, S)` has the properties P1, P2 and P3 relative to `u`, and
`sup_{y ∈ Y} |N⁻¹ ∑_{n < N} g(T_Y^n y) u(n)| → 0` for every uniquely ergodic model `(Y, T_Y)` and
every `g ∈ C(Y)`. -/
def UniquelyErgodicModelsStatement : Prop :=
  ∀ u : ℕ → ℂ, AdmissibleWeight u →
    (∀ (P : MorphicPresentation) (ν : Measure (TwoSided P)), IsProbabilityMeasure ν →
      Ergodic (twoShift P 1) ν → ModelConclusions.{v} ν (twoShift P 1) u) ∧
    (∀ (A : Type) [Finite A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
      [BorelSpace A] (θ : A → List A) (ν : Measure (SubstitutionSubshift θ)),
      IsProbabilityMeasure ν → Ergodic (substitutionShift θ) ν →
        ModelConclusions.{v} ν (substitutionShift θ) u)

end GelfondSarnak.UniqueErgodicModels
