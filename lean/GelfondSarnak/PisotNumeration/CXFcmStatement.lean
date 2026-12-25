import GelfondSarnak.PisotNumeration.CXFscDefs
import GelfondSarnak.Pisot.FrameXi
import GelfondSarnak.Targets.Common
import GelfondSarnak.Pisot.Represent

/-!
# The centred comparison of the complete preperiod: statement

Paper, Appendix `pisot.tex`, Section `c:full-finite-state`, proof of Theorem `c:full-automata`
(case `d ≥ 3` or `N_β > 1`), equation (c:full-centred): the analogue of Proposition
`c:finite-state-comparison` for full-preperiod readings,
`∑_n u(n) e(Q₀(n)) (a(P(n)+b) − ā(P(n)+b)) = O(X^{1−η₁})`, `ā = o T̄_+ T̄_− e_in`,
"uniformly in shifts, intervals, progressions and twists".

## The full reading and its two halves

A full-preperiod reading is (after `cxfsc_isFull_high` and `cxfsc_word_split_machine`) a
high-first machine `M` on the digits with a radix step `rad` and an output `o` (state, entry
state): `a(v) = o(M.run(e_{−1} ⋯ e_{−j(v)})(rad(M.run(e_{M(v)−1} ⋯ e_0)(s₀))), C(v))`
(`cxfcmOut`). In the low-first transformation machine `lowFirst M` (Section `c:frames`) the
complete word is read from the first entry upwards: the negative word `T_−` (low first,
`cxfcmNegLF`), the radix, the positive word `T_+` (low first up to the padded terminal cut,
`cxfcmPosLF`, `cxfcmCut`).

The terminal orbit projections (Lemma `c:frame-projection`) are taken for two frames `FrP`,
`FrN` of `lowFirst M` (the normal subgroups `K_+`, `K_−`); at the negative image, whose exit type
is arbitrary, the frame map is `f_U = (δ_{u_−}|_U)^{−1}` for the closing path `u_− = 0^{g₀}z`
(`cxfcmClose`, `cxfcmBack`, `cxfcmCloseAvg`). The projected output is
`ā = o T̄_+ T̄_− e_in` (`cxfcmProj`): the positive orbit expectation of the negative terminal
projection `cxfcmNegTab`.

These objects are literally those of `cxftbNegLFAt`, `cxftbNegLF`, `cxftbCut`,
`cxftbPosLF`, `cxftbBack`, `cxftbClose`, `cxftbCloseAvg`, `cxftbOut`, `cxftbNegTab`,
`cxftbProjAt`, `cxftbProj` in `CXFtbStatement.lean`; they are repeated here because that file
was not committed when this one was written. Each identification is `rfl`.

## The statement

`CXFcmStatement`: for every nonintegral Pisot number with `d ≥ 3` or `N_β > 1`, every machine
`M` ignoring high zeros (`M.step 0 M.initial = M.initial`), all frames `FrP, FrN`, every radix
step and every output bounded by one, every nonconstant integer-valued `P` with positive leading
coefficient (nonnegative on the positive integers) and every twist degree `k`, there are
`η > 0` and `C` with
`|∑_{n ∈ I ∩ 𝒫, n ≤ X} h(n) e(Q₀(n)) (a − ā)((P(n))_+ + b)| ≤ C X^{1−η}`
for `X ≥ 2`, the five standard weights `h`, every shift `b ≥ 0`, every interval and progression
in `[1, X]` (`ProgressionCut`), and every real twist `Q₀` of degree `≤ k`.

## Remarks

* The paper states (c:full-centred) for `u ∈ {μ, λ}`; the weight transfer gives all five
  standard weights, which is what is stated here (`PisotNumeration/CXFasMain.lean` uses only `μ`
  and `λ`). The continuous clause of `c:full-automata` for `μ` and `λ` follows from the
  power estimate by cylinder approximation, so no `o(X)` clause is needed.
* A constant `P` is excluded, as in `c:finite-state-comparison` (it is treated by
  `a:polynomial-twist` in `c:full-automata`).
* The case `d = 2`, `N_β = 1` is not covered (it is the quadratic-unit branch of
  `c:full-automata`).

This file contains only definitions.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-! ### Words of the complete preperiod -/

section Words

variable (β : ℝ)

/-- The negative digits at the places `−(m + n), …, −(m + 1)`, low first, as letters:
`e_{−(m+n)}(v), …, e_{−(m+1)}(v)` (`cxftbNegLFAt`). -/
def cxfcmNegLFAt (v m n : ℕ) : List (Dig β) :=
  toLetters β ((List.range n).map fun i => ccharNegDigit β (v : ℝ) (m + n - 1 - i))

/-- Paper, c:full-automata: the complete negative word of `v`, low first, from the first entry
to just below zero: `e_{−j(v)}(v), …, e_{−1}(v)` (`cxftbNegLF`). -/
def cxfcmNegLF (v : ℕ) : List (Dig β) := cxfcmNegLFAt β v 0 (ccharEntryIndex β (v : ℝ))

/-- The canonical padded terminal cut `M(v) + g₀ + |S → S|` of the positive word
(`cxftbCut`). -/
def cxfcmCut (S : Type) [Fintype S] [DecidableEq S] (v : ℕ) : ℕ :=
  topPlace β (v : ℝ) + g0 β + Fintype.card (S → S)

/-- Paper, c:full-automata: the positive word of `v`, low first, at the places
`0, …, W − 1` (padded by high zeros above the leading place) (`cxftbPosLF`). -/
def cxfcmPosLF (v W : ℕ) : List (Dig β) := toLetters β (digitsLF β (v : ℝ) 0 W)

/-- The argument `(P(n))_+ + b` of the comparison. -/
def cxfcmArg (P : Polynomial ℚ) (b n : ℕ) : ℕ := (intEval P n).toNat + b

end Words

/-! ### The orbit projection through a closing path -/

section Close

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The inverse of `δ_u` on the image `U` (the identity off its range) (`cxftbBack`). -/
def cxfcmBack (N : Automaton q Q) (U : Finset Q) (u : List (Fin q)) (y : Q) : Q :=
  if h : ∃ x ∈ U, N.run u x = y then h.choose else y

/-- The closing path `u = 0^{g₀}z` of a frame (`cxftbClose`). -/
def cxfcmClose {N : Automaton q Q} (F : PisotFrame N β) (hq : 0 < q) : List (Fin q) :=
  zeros hq (g0 β) ++ F.z

open Classical in
/-- Paper, Lemma `c:frame-projection` at an image `U` of arbitrary exit type, with the frame
map `f_U = (δ_u|_U)^{−1}` for the closing path `u`: the orbit expectation at `U·u` transported
back through the bijection `δ_u|_U` (the table itself when `δ_u` is not injective on `U`)
(`cxftbCloseAvg`). -/
def cxfcmCloseAvg {N : Automaton q Q} (F : PisotFrame N β) (U : Finset Q) (u : List (Fin q))
    (tab : Q → ℂ) (x : Q) : ℂ :=
  if Set.InjOn (N.run u) (U : Set Q) then
    F.orbitAvg (N.image U u) (fun y => tab (cxfcmBack N U u y)) (N.run u x)
  else tab x

end Close

/-! ### The actual and the projected output -/

section Output

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

variable (M : Automaton (⌊β⌋₊ + 1) S) in
/-- Paper, c:full-automata: the full-preperiod output `a(v)` of the high-first digit machine
`M` with radix step `rad` and output `o` (state, entry state): the positive word, the radix,
the negative word down to the first entry, and `C(v)` (`cxftbOut`). -/
def cxfcmOut (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) : ℂ :=
  o (M.run (toLetters β ((List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ))))
      (rad (M.run (toLetters β (creadWord β (v : ℝ))) M.initial)))
    (ccharEntryState β (v : ℝ))

variable {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper, c:full-automata: the negative terminal projection `T̄_−` as a table on the positive
low-first states `T`: the orbit projection (`FrN`, closing path `0^{g₀}z`) at the image of the
negative word of the table `L ↦ o(L(rad(T s₀)), C(v))`, evaluated at the low-first state `L_−(v)`
of the negative word (`cxftbNegTab`). -/
def cxfcmNegTab (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ)
    (T : S → S) : ℂ :=
  cxfcmCloseAvg FrN ((lowFirst M).image Finset.univ (cxfcmNegLF β v))
    (cxfcmClose FrN (Nat.succ_pos _))
    (fun L => o (L (rad (T M.initial))) (ccharEntryState β (v : ℝ)))
    ((lowFirst M).run (cxfcmNegLF β v) id)

/-- Paper, c:full-automata: the projected output `ā = o T̄_+ T̄_− e_in` at a terminal cut `W`
of the positive word (`cxftbProjAt`). -/
def cxfcmProjAt (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (W v : ℕ) : ℂ :=
  FrP.orbitAvg ((lowFirst M).image Finset.univ (cxfcmPosLF β v W)) (cxfcmNegTab FrN rad o v)
    ((lowFirst M).run (cxfcmPosLF β v W) id)

/-- Paper, c:full-automata: the projected output `ā(v) = o T̄_+ T̄_− e_in` at the canonical
terminal cut (`cxftbProj`). -/
def cxfcmProj (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) : ℂ :=
  cxfcmProjAt FrP FrN rad o (cxfcmCut β S v) v

/-- The comparison summand `e(Q₀(n)) (a − ā)((P(n))_+ + b)` at `n`. -/
def cxfcmSummand (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (P : Polynomial ℚ) (b : ℕ) (Q₀ : Polynomial ℝ) (n : ℕ) : ℂ :=
  eR (Q₀.eval (n : ℝ)) *
    (cxfcmOut M rad o (cxfcmArg P b n) - cxfcmProj FrP FrN rad o (cxfcmArg P b n))

end Output

/-! ### The statement -/

/-- Paper: c:full-automata, equation (c:full-centred) (the centred comparison of the complete
preperiod, the analogue of c:finite-state-comparison), case `d ≥ 3` or `N_β > 1`. For a
nonintegral Pisot number `β`, a high-first digit machine `M` ignoring high zeros, frames
`FrP, FrN` of `lowFirst M`, a radix step `rad` and an output `o` bounded by one, a nonconstant
integer-valued `P` with positive leading coefficient, nonnegative on the positive integers, and a
twist degree `k`, there are `η > 0` and `C` such that for `X ≥ 2`, every weight among the five
standard weights, every shift `b ≥ 0`, every interval and progression in `[1, X]` and every real
twist `Q₀` of degree `≤ k`,
`|∑_{n} h(n) e(Q₀(n)) (a − ā)((P(n))_+ + b)| ≤ C X^{1−η}`, `ā = o T̄_+ T̄_− e_in`.
Hypotheses: Barge's weak finiteness and the fixed-linear-form Subspace Theorem (through
`c:small-coefficients` and `c:negative-frequency`); no GRH. -/
def CXFcmStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ), (∀ s x, ‖o s x‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ, ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ (w : ArithmeticWeight) (b : ℕ) (cut : ProgressionCut), cut.upper ≤ X →
    ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
      ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cxfcmSummand FrP FrN rad o P b Q₀ n‖ ≤
        C * X ^ (1 - η)

end GelfondSarnak.PisotNumeration
