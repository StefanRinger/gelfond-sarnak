import GelfondSarnak.SpectralGap.CertMain
import Mathlib.Tactic.DeriveEncodable

/-!
# Effective savings: the finite certificate and its exact rational check

Paper: e:effective. This file contains only computable definitions.

A certificate `EffCert` consists of finitely many integers and rationals. It describes

* a level `h` and a trigonometric majorant `G` of `‖B_h‖_F / s`, given as a finite list of terms
  `r cos (2π (k · z + φ))` with rational amplitudes `r ≥ 0`, rational phases `φ` and integral rows
  `k`; here `s` is a rational lower bound of `θ^{h/2}`, checked on powers through
  `s^(2j) ≤ min_i |σ^{hj}(i)| ≤ θ^{hj}`;
* a kind for every term. `perron` and `eigen` terms are lacunary along the orbit of the base and
  average out. `free` terms are bounded pointwise by a supremum, `zero` terms are constant along the
  orbit. The check demands that the free and zero terms together stay below `1 - κ` everywhere.

`effCheck` verifies all of this by exact rational arithmetic on a finite grid with explicit
Lipschitz errors; cosines, square roots and `π` enter only through the outward rational enclosures
of `CertNumeric`. The savings and constants (`EffCert.gamma`, `EffCert.rate`, `EffCert.const`)
are explicit rational functions of the certificate. `effSearch` enumerates all certificates.

One certificate format serves both classes of the theorem. The full torus and every positive
integral output column are the two kinds of base (`EffBase`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {d : ℕ}

/-! ### Certificate data -/

/-- Paper: e:effective. How a frequency of the majorant is treated along the orbit. -/
inductive EffKind where
  /-- bounded by the supremum over the whole torus -/
  | free
  /-- `k M = b k`, and the frequency vanishes on the base after one step -/
  | zero (b : ℤ)
  /-- The transported row becomes strictly of one sign and then grows by a factor three -/
  | perron
  /-- `k M = b k` with a growing power of `b` -/
  | eigen (b : ℤ)
  deriving DecidableEq, Encodable

/-- Paper: e:effective. One term `amp * cos (2π (freq · z + shift))` of the majorant. -/
structure EffTerm (d : ℕ) where
  freq : Fin d → ℤ
  amp : ℚ
  shift : ℚ
  kind : EffKind
  deriving Encodable

/-- Paper: e:effective. A finite certificate. `B` is a primitivity exponent, `h` the level,
`s` the lower bound of `θ^{h/2}` tested at the exponent `j`, `kappa` the margin, `N` and `P` the
grid size and the precision, `n` the start and `h * g` the step of the lacunary test. -/
structure EffCert (d : ℕ) where
  B : ℕ
  h : ℕ
  N : ℕ
  P : ℕ
  n : ℕ
  g : ℕ
  j : ℕ
  s : ℚ
  kappa : ℚ
  terms : List (EffTerm d)
  deriving Encodable

/-- Paper: e:effective. The base of the estimates: the full letter torus, or the line of an
integral output column `u`. -/
inductive EffBase (d : ℕ) where
  | torus
  | line (u : Fin d → ℕ)

/-- The frequencies which are trivial on the base. -/
def EffBase.kills : EffBase d → (Fin d → ℤ) → Bool
  | .torus, k => decide (∀ i, k i = 0)
  | .line u, k => decide ((∑ i, k i * (u i : ℤ)) = 0)

/-- The output column of a line is positive. -/
def EffBase.Positive : EffBase d → Prop
  | .torus => True
  | .line u => ∀ i, 0 < u i

/-! ### Transported rows -/

/-- A memoized copy of an integral row. -/
def effMemo (k : Fin d → ℤ) : Fin d → ℤ :=
  let l := List.ofFn k
  fun a => l.getD a 0

/-- The transported row `k M`. -/
def effStep (σ : Substitution (Fin d)) (k : Fin d → ℤ) : Fin d → ℤ :=
  effMemo fun j => ∑ i, k i * (incidenceMatrix σ i j : ℤ)

/-- The transported row `k M^n`. -/
def effRow (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) : Fin d → ℤ :=
  (effStep σ)^[n] k

/-- `Σ_i |σ^n(i)|`, the sum of the entries of `M^n`. -/
def effLen (σ : Substitution (Fin d)) (n : ℕ) : ℕ := (certLengths σ n).sum

/-! ### The check -/

/-- Paper: e:effective. The exponent `B` makes every incidence entry positive and every image of
length at least two. -/
def effAux (σ : Substitution (Fin d)) (B : ℕ) : Bool :=
  decide (0 < d ∧ 1 ≤ B ∧ (∀ c i, i ∈ iterateSubstitution σ B c) ∧
    ∀ c, 2 ≤ (iterateSubstitution σ B c).length)

/-- Paper: e:effective. The kind of a frequency is verified by exact integer arithmetic. `G` is
the step of the lacunary test. -/
def effKindOK (σ : Substitution (Fin d)) (base : EffBase d) (n G : ℕ) (k : Fin d → ℤ) :
    EffKind → Bool
  | .free => true
  | .zero b => decide ((∀ i, effStep σ k i = b * k i) ∧ (b = 0 ∨ base.kills k = true))
  | .perron =>
      let r := effRow σ n k
      let r' := effRow σ G r
      decide ((∀ i, 0 < r i ∧ 3 * r i ≤ r' i) ∨ (∀ i, r i < 0 ∧ r' i ≤ 3 * r i))
  | .eigen b => decide ((∀ i, effStep σ k i = b * k i) ∧ 3 ≤ |b| ^ G ∧ base.kills k = false)

/-- The rational phase `freq · (m / N) + shift` of a term at a grid point. -/
def EffTerm.phaseAt (t : EffTerm d) (N : ℕ) (m : Fin d → Fin N) : ℚ :=
  ((∑ a, t.freq a * ((m a : ℕ) : ℤ) : ℤ) : ℚ) / N + t.shift

/-- A rational lower bound of a term at a grid point. -/
def EffTerm.lower (t : EffTerm d) (N P : ℕ) (m : Fin d → Fin N) : ℚ :=
  -(t.amp * certCosUp (t.phaseAt N m + 1 / 2) P)

/-- A rational upper bound of the nonlacunary part of a term at a grid point. -/
def EffTerm.meanUp (t : EffTerm d) (N P : ℕ) (m : Fin d → Fin N) : ℚ :=
  match t.kind with
  | .free => t.amp * certCosUp (t.phaseAt N m) P
  | .zero _ => t.amp * certCosUp t.shift P
  | _ => 0

/-- `Σ r |k|₁`, the Lipschitz constant of the majorant up to `2π`. -/
def EffCert.lip (c : EffCert d) : ℚ :=
  (c.terms.map fun t => t.amp * ((∑ a, (t.freq a).natAbs : ℕ) : ℚ)).sum

/-- The sum of the amplitudes. -/
def EffCert.ampSum (c : EffCert d) : ℚ := (c.terms.map fun t => t.amp).sum

/-- Paper: e:effective. The exact rational check of a certificate on a base. -/
def effCheck (σ : Substitution (Fin d)) (base : EffBase d) (c : EffCert d) : Bool :=
  effAux σ c.B &&
  decide (1 ≤ c.h ∧ 1 ≤ c.N ∧ 1 ≤ c.n ∧ 1 ≤ c.g ∧ 1 ≤ c.j ∧ 0 < c.s ∧ 0 < c.kappa) &&
  (c.terms.all fun t => decide (0 ≤ t.amp) && effKindOK σ base c.n (c.h * c.g) t.freq t.kind) &&
  decide (∀ i : Fin d, c.s ^ (2 * c.j) ≤ (((certLengths σ (c.h * c.j)).getD i.val 0 : ℕ) : ℚ)) &&
  decide (∀ m : Fin d → Fin c.N,
    certSqrtUp (certGridSq σ c.h c.N c.P m) c.P / c.s +
        4 * ((certLipCount σ c.h : ℚ) / c.s + c.lip) / c.N ≤
      (c.terms.map fun t => t.lower c.N c.P m).sum) &&
  decide (∀ m : Fin d → Fin c.N,
    (c.terms.map fun t => t.meanUp c.N c.P m).sum + 4 * c.lip / c.N ≤ 1 - c.kappa)

/-! ### Savings and constants -/

/-- Paper: e:effective. The rational saving of the simultaneous products. -/
def EffCert.gamma (c : EffCert d) : ℚ := min (c.kappa / c.h) (1 / (8 * c.B))

/-- The admissible deviation of one lacunary partial sum. -/
def EffCert.nu (c : EffCert d) : ℚ := c.gamma / (2 * ((c.terms.length + 1 : ℕ) : ℚ) * c.g)

/-- The exponential moment parameter of the deviation bound. -/
def EffCert.slope (c : EffCert d) : ℚ :=
  min (1 / (1 + c.ampSum)) (c.nu / (2 * (1 + c.ampSum) ^ 2))

/-- Paper: e:effective. The rational exponential rate of the exceptional sets. -/
def EffCert.rate (c : EffCert d) : ℚ := c.slope * c.nu / 4

/-- A bound for all matrix products of length at most `n + h`. -/
def EffCert.short (σ : Substitution (Fin d)) (c : EffCert d) : ℕ :=
  1 + ∑ r ∈ Finset.range (c.n + c.h + 1), effLen σ r

/-- Paper: e:effective. The rational constant of the simultaneous products. -/
def EffCert.const (σ : Substitution (Fin d)) (c : EffCert d) : ℚ :=
  ((c.terms.length + 1 : ℕ) : ℚ) * (6 / c.rate ^ 2) + (c.short σ : ℚ) ^ 2

/-- Paper: e:effective. The rational data returned for a word output: the savings `epsilon` and
`delta`, the constant of the exceptional sets, the width constants, and the moment constants
`moment s₀ l`, valid for all orders `s ≤ s₀ < 2`. -/
structure EffWord where
  epsilon : ℚ
  delta : ℚ
  exceptional : ℚ
  width : ℕ → ℚ
  moment : ℚ → ℕ → ℚ

/-! ### The search -/

/-- Paper: e:effective. One step of the enumeration of all certificates. -/
def effSearch (σ : Substitution (Fin d)) (base : EffBase d) (n : ℕ) : Bool :=
  match (Encodable.decode n : Option (EffCert d)) with
  | some c => effCheck σ base c
  | none => false

end GelfondSarnak.Spectral
