import GelfondSarnak.Targets.Common
import GelfondSarnak.GRH.Targets
import GelfondSarnak.Spectral.Statements
import GelfondSarnak.Spectral.TorusPhases
import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.Arithmetic.TransferInterface
import GelfondSarnak.Fourier.ArcGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Statements

This file contains the statements, formulated after the paper. Each `…Statement` is proved
without hypotheses by a theorem `…_holds`.

* `GrowingModuliStatement`: Corollary `b:cor-growing-moduli`
  (`sections/integer.tex`, proof `appendices/integer-laws.tex`), in three parts
  (uniform counts, least starts, integer-valued polynomials).
  `UniformModuliErrorStatement` is the displayed modulus-uniform error
  Paper: `b:cons-uniform-moduli` (`sections/integer-fourier-mainterms.tex`), the
  intermediate statement from which the corollary is deduced.
* `LogProgressionsStatement`: Logarithmic ranges (`appendices/tools.tex`).
* `PowerPhaseSingleStatement`: Paper: `b:power-phase-single`
  (`appendices/integer-laws.tex`).
* `PowerPhaseCylindersStatement` and `PowerResidueArcsStatement`: the two parts of
  Paper: `b:power-phase-cylinders` (`appendices/integer-laws.tex`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace GelfondSarnak.Supplements

open Targets

/-! ## Corollary `b:cor-growing-moduli`: growing output moduli -/

/-- Paper: `b:cor-growing-moduli`. `n` is a start of the residue word `word` of length `ℓ` in
the sequence `s_q(⌊F(n)⌋) mod m`: `n ≥ 1`, the digital arguments `⌊F(n + j)⌋`, `j < ℓ`, are
nonnegative (the convention of `Targets.jointWordCount`), and
`s_q(⌊F(n + j)⌋) ≡ word j (mod m)` for every `j < ℓ`. -/
def IsGrowingWordStart (input : AdmissibleInput) (q m ℓ : ℕ) (word : Fin ℓ → ZMod m)
    (n : ℕ) : Prop :=
  1 ≤ n ∧ (∀ j : Fin ℓ, nonnegativeArgument input.eval (n + j.val)) ∧
    ∀ j : Fin ℓ, (floorDigitSum q input.eval (n + j.val) : ZMod m) = word j

/-- Paper: `b:cor-growing-moduli`. The number of integer starts `n ≤ N`, or of prime starts
`p ≤ N`, of a residue word. For one base this is `Targets.jointWordCount`, with the modulus now
an arbitrary parameter instead of a fixed datum. -/
def growingWordCount (input : AdmissibleInput) (q m ℓ : ℕ) (word : Fin ℓ → ZMod m)
    (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧ IsGrowingWordStart input q m ℓ word n).card

/-- Paper: `b:cor-growing-moduli`, first sentence. Fix `F, q, ℓ` and `A > 0`. There is
`c_A > 0` such that, uniformly over `gcd(m, q-1) = 1` and `2 ≤ m ≤ c_A √(log N / log log N)`,
every word of length `ℓ` has count `N m^{-ℓ} (1 + O((log N)^{-A}))`, and at prime starts count
`π(N) m^{-ℓ} (1 + O((log N)^{-A}))`. The constants and the threshold precede `m` and the word. -/
def GrowingModuliCountsStatement : Prop :=
  ∀ (input : AdmissibleInput) (q : ℕ), 2 ≤ q → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ A : ℝ, 0 < A →
    ∃ (cA C : ℝ) (N₀ : ℕ), 0 < cA ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ m : ℕ, 2 ≤ m → Nat.Coprime m (q - 1) →
        (m : ℝ) ≤ cA * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) →
        ∀ word : Fin ℓ → ZMod m,
          |(growingWordCount input q m ℓ word N false : ℝ) - (N : ℝ) / (m : ℝ) ^ ℓ| ≤
              C * ((N : ℝ) / (m : ℝ) ^ ℓ) * Real.log (N : ℝ) ^ (-A) ∧
          |(growingWordCount input q m ℓ word N true : ℝ) -
              (primeCount N : ℝ) / (m : ℝ) ^ ℓ| ≤
            C * ((primeCount N : ℝ) / (m : ℝ) ^ ℓ) * Real.log (N : ℝ) ^ (-A)

/-- Paper: `b:cor-growing-moduli`, second sentence. Every word of length `ℓ` modulo any `m ≥ 2`
with `gcd(m, q-1) = 1` has an integer start and a prime start at most `exp(C m² log(2m))`, with
`C` depending only on `F, q, ℓ`. -/
def GrowingModuliLeastStartStatement : Prop :=
  ∀ (input : AdmissibleInput) (q : ℕ), 2 ≤ q → ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → Nat.Coprime m (q - 1) → ∀ word : Fin ℓ → ZMod m,
      (∃ n : ℕ, IsGrowingWordStart input q m ℓ word n ∧
          (n : ℝ) ≤ Real.exp (C * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)))) ∧
      (∃ p : ℕ, Nat.Prime p ∧ IsGrowingWordStart input q m ℓ word p ∧
          (p : ℝ) ≤ Real.exp (C * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ))))

/-- Paper: `b:cor-growing-moduli`, last sentence. If `F = P` is an integer-valued polynomial
(here: integer values at all nonnegative integers, as in `sections/integer-residue-density.tex`),
the same bound for an integer start holds for every `m ≥ 2` whenever the congruences
`P(n + j) ≡ a_j (mod gcd(m, q-1))`, `0 ≤ j < ℓ`, are simultaneously solvable (in integers `n`).
The residue `a_j` is the reduction of `word j` modulo `gcd(m, q-1)`. -/
def GrowingModuliIntegerValuedStatement : Prop :=
  ∀ (P : Polynomial ℝ) (degree_at_least_two : 2 ≤ P.natDegree)
    (leading_coefficient_pos : 0 < P.leadingCoeff),
    (∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℝ) = (z : ℝ)) →
    ∀ q : ℕ, 2 ≤ q → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ word : Fin ℓ → ZMod m,
        (∃ n : ℤ, ∀ j : Fin ℓ,
          ((Int.floor (P.eval (((n + (j.val : ℤ) : ℤ) : ℝ))) : ℤ) : ZMod (m.gcd (q - 1))) =
            ZMod.castHom (Nat.gcd_dvd_left m (q - 1)) (ZMod (m.gcd (q - 1))) (word j)) →
        ∃ n : ℕ,
          IsGrowingWordStart (.polynomial P degree_at_least_two leading_coefficient_pos)
            q m ℓ word n ∧
          (n : ℝ) ≤ Real.exp (C * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)))

/-- Paper: `b:cor-growing-moduli`, all three parts. -/
def GrowingModuliStatement : Prop :=
  GrowingModuliCountsStatement ∧ GrowingModuliLeastStartStatement ∧
    GrowingModuliIntegerValuedStatement

/-! ### The modulus-uniform error of the all-moduli formula -/

/-- Paper: `b:thm-all-moduli`, `b:allmod-formula`. The count of prescribed digital residues
`s_q(⌊F(n + j_t)⌋) ≡ a_t (mod m)` at arbitrary positions, for an arbitrary modulus; it agrees
with `Targets.allModuliDigitCount` for the data with this modulus. -/
def positionDigitCount (input : AdmissibleInput) (q m ℓ : ℕ) (position : Fin ℓ → ℕ)
    (word : Fin ℓ → ZMod m) (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧
    (∀ t : Fin ℓ, nonnegativeArgument input.eval (n + position t)) ∧
    ∀ t : Fin ℓ, (floorDigitSum q input.eval (n + position t) : ZMod m) = word t).card

/-- Paper: `b:allmod-formula`. The actual count of input floors in the gcd residue classes,
with the same nonnegativity cutoff (`Targets.allModuliInputCount`). -/
def positionInputCount (input : AdmissibleInput) (q m ℓ : ℕ) (position : Fin ℓ → ℕ)
    (word : Fin ℓ → ZMod m) (N : ℕ) (primeStarts : Bool) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    (primeStarts = true → Nat.Prime n) ∧
    (∀ t : Fin ℓ, nonnegativeArgument input.eval (n + position t)) ∧
    ∀ t : Fin ℓ, ((Int.floor (input.eval ((n + position t : ℕ) : ℝ)) : ℤ) :
        ZMod (m.gcd (q - 1))) =
      ZMod.castHom (Nat.gcd_dvd_left m (q - 1)) (ZMod (m.gcd (q - 1))) (word t)).card

/-- Paper: `b:cons-uniform-moduli` (intermediate statement for `b:cor-growing-moduli`).
For fixed `F, q` and positions, the error in `b:allmod-formula` is at most
`C N (log 2N)^{C_*} exp(-c (d/m)² log N)`, `d = gcd(m, q-1)`, for all `N ≥ 2`, with `c, C, C_*`
independent of `m` and of the residues; for weight one the logarithmic factor is omitted. -/
def UniformModuliErrorStatement : Prop :=
  ∀ (input : AdmissibleInput) (q : ℕ), 2 ≤ q → ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∀ position : Fin ℓ → ℕ, Function.Injective position →
    ∃ c C Cstar : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ Cstar ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ m : ℕ, 2 ≤ m → ∀ word : Fin ℓ → ZMod m,
        |(positionDigitCount input q m ℓ position word N false : ℝ) -
            (((m.gcd (q - 1) : ℕ) : ℝ) / (m : ℝ)) ^ ℓ *
              (positionInputCount input q m ℓ position word N false : ℝ)| ≤
          C * (N : ℝ) *
            Real.exp (-c * ((((m.gcd (q - 1) : ℕ) : ℝ) / (m : ℝ)) ^ 2 * Real.log (N : ℝ))) ∧
        |(positionDigitCount input q m ℓ position word N true : ℝ) -
            (((m.gcd (q - 1) : ℕ) : ℝ) / (m : ℝ)) ^ ℓ *
              (positionInputCount input q m ℓ position word N true : ℝ)| ≤
          C * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ Cstar *
            Real.exp (-c * ((((m.gcd (q - 1) : ℕ) : ℝ) / (m : ℝ)) ^ 2 * Real.log (N : ℝ)))

/-! ## Logarithmic ranges -/

/-- Logarithmic ranges. For every fixed `A, B > 0`, uniformly
for `R ≤ (log 2X)^B`, residues `a`, integer intervals `I ⊆ [1, X]` and `h ∈ {μ, λ, Λ}`,
`∑_{n ∈ I, n ≡ a (R)} h(n) = 1_{h=Λ} 1_{(a,R)=1} |I|/φ(R) + O_{A,B}(X (log 2X)^{-A})`.
The sum and the main term are those of `GRH.ProgressionEstimate` (`a:grh-progression`). -/
def LogProgressionsStatement : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 1 ≤ X → ∀ modulus : ℕ, 1 ≤ modulus →
      (modulus : ℝ) ≤ Real.log (2 * X) ^ B →
      ∀ (residue : ZMod modulus) (lower upper : ℕ), 1 ≤ lower → (upper : ℝ) ≤ X →
        ∀ weight : ArithmeticWeight, GRH.IsProgressionWeight weight →
          ‖GRH.progressionSum weight lower upper modulus residue -
              GRH.progressionMainTerm weight lower upper modulus residue‖ ≤
            C * X * Real.log (2 * X) ^ (-A)

/-! ## Spacing for the first-moment saving -/

open Spectral in
/-- Paper: `e:torus-amplification`, `e:line`. The lacunary spacing `θ^{hg} > 1 + C/c` for the
support `Γ` of the majorant, where `c = min_{k ∈ Γ \ {0}} |k v|` and `C = max_{k ∈ Γ} |k v|` for a
positive right Perron column `v`. It is vacuous when `Γ ⊆ {0}` (constant majorant). -/
def MajorantSpacing {d : ℕ} (θ : ℝ) (h g : ℕ) (v : Fin d → ℝ) (Γ : Finset (Fin d → ℤ)) :
    Prop :=
  ∀ k ∈ Γ, ∀ k' ∈ Γ, k' ≠ 0 →
    |∑ i, (k i : ℝ) * v i| < (θ ^ (h * g) - 1) * |∑ i, (k' i : ℝ) * v i|

/-- The first-moment saving `η₁ = b₀ / (2 (2 - p) log θ)`, where `p = 1/g`,
`b = -log a₀ / (h g)` and `b₀ = min(b, (p/4) log θ)`. -/
def maximalFirstSaving (θ a₀ : ℝ) (h g : ℕ) : ℝ :=
  min (-Real.log a₀ / ((h : ℝ) * (g : ℝ))) ((1 / (g : ℝ)) / 4 * Real.log θ) /
    (2 * (2 - 1 / (g : ℝ)) * Real.log θ)

open Spectral in

/-! ## `b:power-phase-single` and `b:power-phase-cylinders` -/

/-- Paper: `b:power-phase-single` (Single shifted powers). Fix a nonintegral `c > 1`. There is
`δ > 0` depending only on `c` such that for every real shift `j`:
`|∑_{n ∈ I ∩ ℤ} e(α (n + j)^c)| ≪_{c,j} X^{1-δ}` uniformly for `X^{-1/5} ≤ |α| ≤ X^{1/5}` and
intervals `I ⊆ [X, 2X)`, and for every fixed `α ≠ 0`,
`|∑_{p ∈ I} e(α (p + j)^c)| ≪_{c,j,α} X^{1-δ} / log X`. The integers of an interval
`I ⊆ [X, 2X)` are an `Arithmetic.SummationInterval X`; `(n + j)^c` is `Real.rpow`. -/
def PowerPhaseSingleStatement : Prop :=
  ∀ c : ℝ, 1 < c → (∀ z : ℤ, c ≠ (z : ℝ)) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℝ,
      (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ α : ℝ, X ^ (-(1 / 5 : ℝ)) ≤ |α| → |α| ≤ X ^ (1 / 5 : ℝ) →
        ∀ I : Arithmetic.SummationInterval X,
          ‖∑ n ∈ I.indices, e (α * ((n : ℝ) + j) ^ c)‖ ≤ C * X ^ (1 - δ)) ∧
      ∀ α : ℝ, α ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
        ∀ I : Arithmetic.SummationInterval X,
          ‖∑ p ∈ I.indices.filter Nat.Prime, e (α * ((p : ℝ) + j) ^ c)‖ ≤
            C * X ^ (1 - δ) / Real.log X

/-- Paper: `b:power-phase-cylinders`. The digit level `L_X = ⌊(log_q X)/10⌋`. -/
def cylinderLevel (q : ℕ) (X : ℝ) : ℕ := ⌊Real.logb (q : ℝ) X / 10⌋₊

/-- Paper: `b:power-phase-cylinders`. The integers `n` with `X ≤ n < 2X`. -/
def dyadicIndices (X : ℝ) : Finset ℕ :=
  (Finset.range ⌈2 * X⌉₊).filter fun n => X ≤ (n : ℝ)

/-- The number of indices `n ∈ S` whose point `phase n (mod 1)` lies in the arc `A`. -/
def arcCount (S : Finset ℕ) (phase : ℕ → ℝ) (A : ArcSet) : ℕ := by
  classical
  exact (S.filter fun n => ((phase n : ℝ) : UnitAddCircle) ∈ A.carrier).card

/-- Paper: `b:power-phase-cylinders`, first two sentences. Fix `q ≥ 2`, an input `F` (a real
polynomial of degree at least two with positive leading coefficient, or `λ x^c` with `λ > 0`
and nonintegral `c > 1`: exactly `Targets.AdmissibleInput`) and a real shift `j`. For some
`κ > 0` the points `F(n + j)/q^{L_X} (mod 1)`, `X ≤ n < 2X`, have discrepancy `O(X^{-κ})`, and
on every subinterval of `[X, 2X)` the error normalized by `X` is `O(X^{-κ})`, with the number of
its integer points in the main term. Arcs have arbitrary endpoint conventions (`ArcSet`). -/
def PowerPhaseCylindersStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ (input : AdmissibleInput) (j : ℝ),
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (∀ A : ArcSet,
        |(arcCount (dyadicIndices X)
              (fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X) A : ℝ) /
            ((dyadicIndices X).card : ℝ) - A.length| ≤ C * X ^ (-κ)) ∧
      ∀ (I : Arithmetic.SummationInterval X) (A : ArcSet),
        |(arcCount I.indices
              (fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X) A : ℝ) -
            A.length * (I.indices.card : ℝ)| ≤ C * X ^ (1 - κ)

/-- Paper: `b:power-phase-cylinders`, power case with a fixed modulus. For `F(x) = λ x^c`,
every fixed positive integer `R` and real shift `j`:
`#{n ∈ I : F(n + j)/R mod 1 ∈ A} = |A| #(I ∩ ℤ) + o(X)` and
`#{p ∈ I : F(p + j)/R mod 1 ∈ A} = |A| #{p ∈ I} + o(X / log X)`, uniformly over intervals
`I ⊆ [X, 2X)` and arcs `A`. -/
def PowerResidueArcsStatement : Prop :=
  ∀ (scale c : ℝ) (scale_pos : 0 < scale) (exponent_gt_one : 1 < c)
    (exponent_not_integer : ∀ z : ℤ, c ≠ (z : ℝ)) (j : ℝ) (R : ℕ), 1 ≤ R →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (I : Arithmetic.SummationInterval X) (A : ArcSet),
        |(arcCount I.indices (fun n =>
              (AdmissibleInput.power scale c scale_pos exponent_gt_one
                exponent_not_integer).eval ((n : ℝ) + j) / (R : ℝ)) A : ℝ) -
            A.length * (I.indices.card : ℝ)| ≤ ε * X ∧
        |(arcCount (I.indices.filter Nat.Prime) (fun n =>
              (AdmissibleInput.power scale c scale_pos exponent_gt_one
                exponent_not_integer).eval ((n : ℝ) + j) / (R : ℝ)) A : ℝ) -
            A.length * ((I.indices.filter Nat.Prime).card : ℝ)| ≤ ε * X / Real.log X

/-- Paper: `b:power-phase-cylinders` (Corollary), both parts. -/
def PowerCylindersCorollaryStatement : Prop :=
  PowerPhaseCylindersStatement ∧ PowerResidueArcsStatement

end GelfondSarnak.Supplements
