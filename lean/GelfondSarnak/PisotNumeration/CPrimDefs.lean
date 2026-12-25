import GelfondSarnak.Morphic.Words
import GelfondSarnak.Automata.ProgressionMeans

/-!
# Primitive progression means: definitions (`c:primitive-means`)

Paper, Section `sec:pisot`, Lemma `c:primitive-means` ("Primitive progression means"):
let `τ` be a primitive substitution and `π : 𝒜^* → ℬ^*` a word morphism, possibly erasing
letters, which is not empty on every letter. For any one-sided point `v` of the substitution
subshift put `w = π(v)`. Then `w` is infinite, every fixed cylinder applied to `T^n w` has an
ordinary mean on every fixed arithmetic progression, and these averages have a uniform Cauchy
property over the orbit closure.

This file fixes the objects of the statement.

* `cprimPow τ n a = τ^n(a)`; `CPrimPrimitive τ`: some power `τ^k`, `k ≥ 1`, has every letter in
  every image.
* `CPrimLanguage τ u`: `u` is a factor of some `τ^n(a)`; `CPrimSubshift τ v`: every finite factor
  of the one-sided sequence `v` lies in the language (the one-sided substitution subshift).
* `cprimOutPrefix π v m = π(v_0 ⋯ v_{m-1})`; `CPrimIsOutput π v w`: `w : ℕ → ℬ` is the infinite
  word `π(v)` (it extends every output prefix).
* `CPrimInOrbitClosure w x`: every finite prefix of `x` is a factor of `w`, i.e. `x` lies in the
  orbit closure of `w` for the product topology of the discrete alphabet.
* `cprimCyl h F x n = F(x_n, …, x_{n+h-1})`, a cylinder of width `h` applied to `T^n x`.

The progression means are the actual progression means of `Automata.progressionMean`
(division by the actual number of terms `#{0 ≤ n < Y : n ≡ r (mod M)}`), exactly the
`b_{r,M}` of `c:finite-state-primes`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Morphic GelfondSarnak.Automata Filter Topology

/-- `τ^n(a)`, the `n`-th iterate of the substitution on one letter. -/
def cprimPow {A : Type*} (τ : A → List A) (n : ℕ) (a : A) : List A := (substWord τ)^[n] [a]

/-- Paper: c:primitive-means. A substitution is primitive when some power `τ^k`, `k ≥ 1`,
contains every letter in the image of every letter. -/
def CPrimPrimitive {A : Type*} (τ : A → List A) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ a b : A, b ∈ cprimPow τ k a

/-- The language of `τ`: the factors of the words `τ^n(a)`. -/
def CPrimLanguage {A : Type*} (τ : A → List A) (u : List A) : Prop :=
  ∃ (n : ℕ) (a : A), u <:+: cprimPow τ n a

/-- The factor `v_i ⋯ v_{i+m-1}` of a one-sided sequence. -/
def cprimFactor {α : Type*} (v : ℕ → α) (i m : ℕ) : List α := (List.range m).map fun j => v (i + j)

/-- Paper: c:primitive-means. `v` is a one-sided point of the substitution subshift: every
finite factor of `v` lies in the language of `τ`. -/
def CPrimSubshift {A : Type*} (τ : A → List A) (v : ℕ → A) : Prop :=
  ∀ i m : ℕ, CPrimLanguage τ (cprimFactor v i m)

/-- The output prefix `π(v_0 ⋯ v_{m-1})`. -/
def cprimOutPrefix {A B : Type*} (π : A → List B) (v : ℕ → A) (m : ℕ) : List B :=
  (cprimFactor v 0 m).flatMap π

/-- `w = π(v)`: the sequence `w` extends every output prefix `π(v_0 ⋯ v_{m-1})`. -/
def CPrimIsOutput {A B : Type*} (π : A → List B) (v : ℕ → A) (w : ℕ → B) : Prop :=
  ∀ (m i : ℕ) (hi : i < (cprimOutPrefix π v m).length), w i = (cprimOutPrefix π v m)[i]

/-- `x` lies in the orbit closure of `w`: every finite prefix of `x` is a factor of `w`. -/
def CPrimInOrbitClosure {B : Type*} (w x : ℕ → B) : Prop :=
  ∀ Y : ℕ, ∃ n₀ : ℕ, ∀ i < Y, x i = w (n₀ + i)

/-- The cylinder `F` of width `h` applied to `T^n x`. -/
def cprimCyl {B : Type*} (h : ℕ) (F : (Fin h → B) → ℂ) (x : ℕ → B) (n : ℕ) : ℂ :=
  F fun i => x (n + i)

/-- Paper: c:primitive-means (statement). For a primitive substitution `τ` and a word morphism
`π`, possibly erasing, not empty on every letter, and every one-sided point `v` of the
substitution subshift: `w = π(v)` is infinite (the output prefixes have unbounded lengths and
`π(v)` exists); for every `w = π(v)`, every cylinder `F` and every modulus `M ≥ 1`, the ordinary
progression means `b_{r,M} = lim_Y (∑_{0 ≤ n < Y, n ≡ r (M)} F(T^n w)) / #{0 ≤ n < Y : n ≡ r (M)}`
exist for every class `r`; and the progression averages are uniformly Cauchy over the orbit
closure of `w` (for each point `x` of the orbit closure the class `r` refers to `x` itself, so
the class is adjusted under a shift). -/
def PrimitiveProgressionMeans : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (B : Type) (τ : A → List A), CPrimPrimitive τ →
    ∀ π : A → List B, (∃ a, π a ≠ []) → ∀ v : ℕ → A, CPrimSubshift τ v →
      Tendsto (fun m => (cprimOutPrefix π v m).length) atTop atTop ∧
      (∃ w, CPrimIsOutput π v w) ∧
      ∀ w, CPrimIsOutput π v w → ∀ (h : ℕ) (F : (Fin h → B) → ℂ) (M : ℕ), 1 ≤ M →
        (∀ r : ZMod M, HasProgressionMean (cprimCyl h F w) M r) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ x : ℕ → B, CPrimInOrbitClosure w x →
          ∀ (r : ZMod M) (Y Y' : ℕ), Y₀ ≤ Y → Y₀ ≤ Y' →
            ‖progressionMean (cprimCyl h F x) M r Y -
              progressionMean (cprimCyl h F x) M r Y'‖ ≤ ε

end GelfondSarnak.PisotNumeration
