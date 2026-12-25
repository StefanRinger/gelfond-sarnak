import GelfondSarnak.PisotNumeration.CXStmtConcl

/-!
# Two-sided language systems and continuous factors

Paper, Main Theorem `master:C` (ii) (`sections/pisot.tex`): "These assertions include the
two-sided language systems and their continuous factors." The argument (written out for the
Bergman machine, `appendices/pisot-laws.tex`) is the occurrence argument: for a two-sided point
and a finite sample the relevant block occurs in `a`, so the sample is a one-sided sample at a
shift; continuous observables follow by uniform cylinder approximation and factors by pullback.

## Objects

* `cxstmtShiftZ m x = (x_{m+i})_{i ∈ ℤ}`, the two-sided shift on `ℤ → ℂ`.
* `cxstmtLangZ a`: the two-sided language system of `a`, the two-sided sequences all of whose
  finite blocks occur in `a`.
* `cxstmtCylZ lo Φ x = Φ(x_{lo}, …, x_{lo+h−1})`: a two-sided cylinder (every locally constant
  function depends on a finite window).
* `cxstmtSlide lo' g x`: the sliding block code with local rule `g` on the window
  `[lo', lo' + h')`; by the Curtis–Hedlund–Lyndon theorem these are the factor maps onto
  subshifts.

## Decisions (documented deviations of scope)

* For a general continuous factor `π : X_a^± → Y` a "fixed cylinder" on `Y` has no meaning;
  the factor clause is therefore qualitative (`CXStmtFactorQualW`). The power clause is stated
  for subshift factors, i.e. for cylinders of sliding block codes (`CXStmtFactorPower`).
* The qualitative clauses take a class of weights `W` (`cxstmtGenWeight` for the positive-digit,
  trace-rank, Ostrowski and quadratic systems, `cxstmtMLWeight` for the full-preperiod
  readings).

## Statements

* `CXStmtTwoPowerZ a`, `CXStmtTwoQualZW W a`: the power estimate and the qualitative clause on
  `X_a^±`, uniform in the two-sided point.
* `CXStmtFactorQualW W a`: the qualitative clause on every continuous factor of `X_a^±`,
  uniform on the image.
* `CXStmtFactorPower a`: the power estimate for cylinders of subshift factors.
* `CXStmtTwoSidedConclW W a`: the conjunction; `CXStmtTwoSidedConcl a` for the general weights.

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets

/-- The two-sided shift `T^m x = (x_{m+i})_{i ∈ ℤ}`. -/
def cxstmtShiftZ (m : ℤ) (x : ℤ → ℂ) : ℤ → ℂ := fun i => x (m + i)

/-- Paper: master:C (ii). The two-sided language system `X_a^±` of `a`: the two-sided
sequences each of whose finite blocks occurs in `a`. -/
def cxstmtLangZ (a : ℕ → ℂ) : Set (ℤ → ℂ) :=
  {x | ∀ (lo : ℤ) (len : ℕ), ∃ n : ℕ, ∀ i < len, x (lo + i) = a (n + i)}

/-- A two-sided cylinder `F(x) = Φ(x_{lo}, …, x_{lo+h−1})`. -/
def cxstmtCylZ (lo : ℤ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (x : ℤ → ℂ) : ℂ :=
  Φ fun j => x (lo + j)

/-- The sliding block code `(πx)_i = g(x_{i+lo'}, …, x_{i+lo'+h'−1})`. -/
def cxstmtSlide (lo' : ℤ) {h' : ℕ} (g : (Fin h' → ℂ) → ℂ) (x : ℤ → ℂ) : ℤ → ℂ :=
  fun i => g fun j => x (i + lo' + j)

/-- Paper: master:C (ii), eq:main-pisot-orbit on the two-sided language system: for every
two-sided cylinder, every integer-valued `P` nonnegative on positive integers and every `k`
there are `η > 0` and `C` with the power bound uniformly in `x ∈ X_a^±`, `u ∈ {μ, λ}`,
progressions and real twists of degree `≤ k`. -/
def CXStmtTwoPowerZ (a : ℕ → ℂ) : Prop :=
  ∀ (lo : ℤ) (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cxstmtLangZ a,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cxstmtCylZ lo Φ (cxstmtShiftZ (intEval P n) x)‖ ≤ C * X ^ (1 - η)

/-- Paper: master:C (ii), the qualitative clause on the two-sided language system, for the
weights in `W`, uniformly in `x ∈ X_a^±` and intervals. -/
def CXStmtTwoQualZW (W : (ℕ → ℂ) → Prop) (a : ℕ → ℂ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ℕ → ℂ, W u →
  ∀ F : (ℤ → ℂ) → ℂ, ContinuousOn F (cxstmtLangZ a) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ cxstmtLangZ a,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (cxstmtShiftZ (intEval P n) x)‖ ≤ ε * X

/-- Paper: master:C (ii), continuous factors (qualitative): for a map `π` continuous on
`X_a^±` intertwining the shift with `T_Y`, and every `F` continuous on the image, the
qualitative clause holds on the factor, uniformly on the image. -/
def CXStmtFactorQualW (W : (ℕ → ℂ) → Prop) (a : ℕ → ℂ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (TY : Y → Y) (π : (ℤ → ℂ) → Y),
    ContinuousOn π (cxstmtLangZ a) →
    (∀ x ∈ cxstmtLangZ a, π (cxstmtShiftZ 1 x) = TY (π x)) →
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ u : ℕ → ℂ, W u →
  ∀ F : Y → ℂ, ContinuousOn F (π '' cxstmtLangZ a) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ y ∈ π '' cxstmtLangZ a,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * F (TY^[(intEval P n).toNat] y)‖ ≤ ε * X

/-- Paper: master:C (ii), subshift factors (power clause): eq:main-pisot-orbit for every
cylinder of every sliding block code image of `X_a^±`, uniformly in the point. -/
def CXStmtFactorPower (a : ℕ → ℂ) : Prop :=
  ∀ (lo' : ℤ) (h' : ℕ) (g : (Fin h' → ℂ) → ℂ) (lo : ℤ) (h : ℕ) (Φ : (Fin h → ℂ) → ℂ),
  ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ,
    ∃ η C : ℝ, 0 < η ∧
      ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cxstmtLangZ a,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            cxstmtCylZ lo Φ (cxstmtSlide lo' g (cxstmtShiftZ (intEval P n) x))‖ ≤
          C * X ^ (1 - η)

/-- Paper: master:C (ii), "These assertions include the two-sided language systems and their
continuous factors", for the weights in `W`. -/
def CXStmtTwoSidedConclW (W : (ℕ → ℂ) → Prop) (a : ℕ → ℂ) : Prop :=
  CXStmtTwoPowerZ a ∧ CXStmtTwoQualZW W a ∧ CXStmtFactorQualW W a ∧ CXStmtFactorPower a

/-- The two-sided and factor clauses for the general weights. -/
def CXStmtTwoSidedConcl (a : ℕ → ℂ) : Prop := CXStmtTwoSidedConclW cxstmtGenWeight a

end GelfondSarnak.PisotNumeration
