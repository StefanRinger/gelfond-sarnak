import GelfondSarnak.PisotNumeration.CXFscBridge
import GelfondSarnak.PisotNumeration.CFOrbTTable
import GelfondSarnak.PisotNumeration.CNegStatement
import LambertDigits.PrimeInputs.Transcendence.Assumptions

/-!
# Finite data and quantitative tables of the complete preperiod (statements)

Paper, Appendix `pisot.tex`, Section `c:full-finite-state`, proof of Theorem
`c:full-automata`, the paragraphs "Finite data for the projected output" and "Quantitative
evaluation of the tables" (case `d ≥ 3` or `N_β > 1`), with (c:negative-quotient-value), and the
terminal-table lemmas they extend: `c:frame-quotient`, `c:frame-projection`, `c:finite-tail`,
`c:marker-failure`, `c:ray-tori`, `c:table-modes`.

## The full reading and its two halves

A full-preperiod reading is, after `cxfsc_isFull_high`, a high-first machine `δ` on
the full alphabet; with `M = cxfscDigitMachine δ s₀` (its digit part) and `rad = δ none` (its
radix step) the output is (`cxfsc_word_split_machine`)
`a(v) = o(M.run(e_{−1} ⋯ e_{−j(v)})(rad(M.run(e_{M(v)−1} ⋯ e_0)(s₀))), C(v))` (`cxftbOut`).
In the low-first transformation machine `lowFirst M` (states `S → S`, Section `c:frames`) the
complete word is read from the first entry upwards: first the negative word `T_−` (low first
`e_{−j(v)}, …, e_{−1}`, `cxftbNegLF`) from the identity, then the radix, then the positive word
`T_+` (low first `e_0, …, e_{W−1}` up to a padded terminal cut `W`, `cxftbPosLF`, `cxftbCut`).
"In low-to-high order write `a(v) = ∑_q o T_+(v)e_q e_q^t T_−(v)e_in`."

## The terminal orbit projections `T̄_±`

* `T̄_+` is the orbit expectation of Lemma `c:frame-projection` (`PisotFrame.orbitAvg`) at the
  image of the padded positive word, for a frame `FrP` of `lowFirst M` (the subgroup `K_+`).
* `T̄_−` is the orbit projection at the image `U` of the negative word, for a frame `FrN` (the
  subgroup `K_−`). The negative word ends at the radix with an arbitrary exit type `a_−`; the
  paper's frame map at such an image is `f_U = (δ_{c_a z}|_U)^{−1}`. Every reachable type returns
  to `a₀` after `g₀` zeros (Section `c:frames`), so we take the closing path
  `u_− = c_{a_−}z = 0^{g₀}z` (`cxftbClose`): the projection at `U` averages over
  `f_U K f_U^{−1}`, i.e. it is the orbit expectation at `U·u_−` transported back through the
  bijection `δ_{u_−}|_U` (`cxftbBack`, `cxftbCloseAvg`).
* The projected output `ā = o T̄_+ T̄_− e_in` (`cxftbProj`): the positive orbit expectation of
  the table `T ↦ T̄_−[L ↦ o(L(rad(T s₀)), C(v))](L_−(v))` (`cxftbNegTab`), where `L_−(v)` is the
  low-first state of the negative word. The entry-state table belongs to the lower terminal data.

## Statements

* `CXFtbNegValue`: (c:negative-quotient-value): the word between `−m` and the radix has value
  `β^m r_0(v) − r_{−m}(v)` (and the general window form).
* `CXFtbNegFrame`: the evaluation of the projected negative transition after a negative reset
  ending at `l = −m`: `A_{0,−}^{m+|u_−|} Ξ_−(β^m r_0 − r_{−m} + β^m val_β(u_−))` at the state of
  the reset ("Thus Lemma `c:frame-quotient` evaluates the projected transition by …").
* `CXFtbPosFrame`: the positive half: after a reset `0^{g₀}z` of the positive word ending at
  `j₀`, the projected output is the orbit value at the terminal image of the class
  (c:finite-tail-formula) `A_{0,+}^{W−j₀} Ξ_+(∑_{j₀≤i<l} e_iβ^{i−j₀} + β^{l−j₀}Y_l)` for every
  `l ≥ j₀` (the upper word gives the final image and `W mod ord A_{0,+}`, the central cover
  gives `Y_l` modulo `D₀𝒪` by (c:high-lift)).
* `CXFtbFiniteTail`: the table identification: on a positive reset and a negative reset (with
  the first entry below it) the projected output is the double orbit value of the two classes
  at the two reset states, the negative table evaluated at the transported states.
* `CXFtbOrbitSum`: the dyadic estimate of the paragraph "Quantitative evaluation of the
  tables": for `u ∈ {μ, λ}`, the twisted sums of `ā(P(n) + b)` over intervals and progressions
  are `O(X^{1−η})`, uniformly in the shift `b` (from Barge's weak finiteness, Dirichlet GRH
  through `a:polynomial-twist`, and `c:negative-frequency` for the negative rows).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-! ### Words of the complete preperiod -/

section Words

variable (β : ℝ)

/-- The negative digits at the places `−(m + n), …, −(m + 1)`, low first, as letters:
`e_{−(m+n)}(v), …, e_{−(m+1)}(v)`. -/
def cxftbNegLFAt (v m n : ℕ) : List (Dig β) :=
  toLetters β ((List.range n).map fun i => ccharNegDigit β (v : ℝ) (m + n - 1 - i))

/-- Paper, c:full-automata: the complete negative word of `v`, low first, from the first entry
to just below zero: `e_{−j(v)}(v), …, e_{−1}(v)`. -/
def cxftbNegLF (v : ℕ) : List (Dig β) := cxftbNegLFAt β v 0 (ccharEntryIndex β (v : ℝ))

/-- The canonical padded terminal cut `M(v) + g₀ + |S → S|` of the positive word. -/
def cxftbCut (S : Type) [Fintype S] [DecidableEq S] (v : ℕ) : ℕ :=
  topPlace β (v : ℝ) + g0 β + Fintype.card (S → S)

/-- Paper, c:full-automata: the positive word of `v`, low first, at the places
`0, …, W − 1` (padded by high zeros above the leading place). -/
def cxftbPosLF (v W : ℕ) : List (Dig β) := toLetters β (digitsLF β (v : ℝ) 0 W)

end Words

/-! ### The orbit projection through a closing path -/

section Close

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The inverse of `δ_u` on the image `U` (the identity off its range). -/
def cxftbBack (N : Automaton q Q) (U : Finset Q) (u : List (Fin q)) (y : Q) : Q :=
  if h : ∃ x ∈ U, N.run u x = y then h.choose else y

/-- The closing path `u = 0^{g₀}z` of a frame: it takes every reachable type back to `a₀` and
ends in the return word `z`. -/
def cxftbClose {N : Automaton q Q} (F : PisotFrame N β) (hq : 0 < q) : List (Fin q) :=
  zeros hq (g0 β) ++ F.z

open Classical in
/-- Paper, Lemma `c:frame-projection` at an image `U` of arbitrary exit type, with the frame
map `f_U = (δ_u|_U)^{−1}` of Section `c:frames` for the closing path `u`: the average of the
table over `f_U K f_U^{−1} x`, i.e. the orbit expectation at `U·u` transported back through the
bijection `δ_u|_U` (the table itself when `δ_u` is not injective on `U`). -/
def cxftbCloseAvg {N : Automaton q Q} (F : PisotFrame N β) (U : Finset Q) (u : List (Fin q))
    (tab : Q → ℂ) (x : Q) : ℂ :=
  if Set.InjOn (N.run u) (U : Set Q) then
    F.orbitAvg (N.image U u) (fun y => tab (cxftbBack N U u y)) (N.run u x)
  else tab x

end Close

/-! ### The actual and the projected output -/

section Output

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

variable (M : Automaton (⌊β⌋₊ + 1) S) in
/-- Paper, c:full-automata (`cxfsc_word_split_machine`): the full-preperiod output of the
high-first digit machine `M` with radix step `rad` and output `o` (state, entry state): the
positive word, the radix, the negative word down to the first entry, and `C(v)`. -/
def cxftbOut (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) : ℂ :=
  o (M.run (toLetters β ((List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ))))
      (rad (M.run (toLetters β (creadWord β (v : ℝ))) M.initial)))
    (ccharEntryState β (v : ℝ))

variable {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper, c:full-automata: the negative terminal projection `T̄_−` as a table on the positive
low-first states `T`: the orbit projection (`FrN`, closing path `0^{g₀}z`) at the image of the
negative word of the table `L ↦ o(L(rad(T s₀)), C(v))`, evaluated at the low-first state `L_−(v)`
of the negative word. -/
def cxftbNegTab (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ)
    (T : S → S) : ℂ :=
  cxftbCloseAvg FrN ((lowFirst M).image Finset.univ (cxftbNegLF β v))
    (cxftbClose FrN (Nat.succ_pos _))
    (fun L => o (L (rad (T M.initial))) (ccharEntryState β (v : ℝ)))
    ((lowFirst M).run (cxftbNegLF β v) id)

/-- Paper, c:full-automata: the projected output `ā = o T̄_+ T̄_− e_in` at a terminal cut `W`
of the positive word. -/
def cxftbProjAt (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (W v : ℕ) : ℂ :=
  FrP.orbitAvg ((lowFirst M).image Finset.univ (cxftbPosLF β v W)) (cxftbNegTab FrN rad o v)
    ((lowFirst M).run (cxftbPosLF β v W) id)

/-- Paper, c:full-automata: the projected output `ā(v) = o T̄_+ T̄_− e_in` at the canonical
terminal cut. -/
def cxftbProj (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) : ℂ :=
  cxftbProjAt FrP FrN rad o (cxftbCut β S v) v

end Output

/-! ### The statements -/

/-- Paper: c:negative-quotient-value. For every `v ≥ 0` and depths `m, n`, the word of `v` at
the places `−(m + n), …, −(m + 1)` has value `β^n r_{−m}(v) − r_{−(m+n)}(v)`; for `m = 0` and
`l = −n` this is `∑_{l≤i<0} e_i(v)β^{i−l} = β^{−l}r_0(v) − r_l(v)`. -/
def CXFtbNegValue : Prop :=
  ∀ (β : ℝ), 1 < β → ∀ v m n : ℕ,
    valLF β (cxftbNegLFAt β v m n) =
      β ^ n * ccharRemNeg β (v : ℝ) m - ccharRemNeg β (v : ℝ) (m + n)

/-- Paper: c:full-automata ("Thus Lemma `c:frame-quotient` evaluates the projected transition
by `A_{0,−}^{−l+|u_−|} Ξ_−(β^{−l}r_0 − r_l + β^{−l} val_β(u_−))`"), with
(c:negative-quotient-value). Let the reset `0^{g₀}z` of the frame occupy the negative places
`−(m + |ρ|), …, −(m + 1)` of `v`, above the first entry. Then for every positive state `T` the
negative terminal projection is the orbit value at `V₀` of the class
`A_{0,−}^{m+|u_−|} Ξ_−(β^m r_0(v) − r_{−m}(v) + β^m val_β(u_−))` at the reset state (the
low-first state of the negative word from the entry to the reset, which lies in `V₀`), the table
being read at the states transported back to the exit image `V₀·w` of the word `w` above the
reset. -/
def CXFtbNegFrame : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S)
    (Fr : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v m : ℕ),
    m + (cTermRho Fr).length ≤ ccharEntryIndex β (v : ℝ) →
    cxftbNegLFAt β v m (cTermRho Fr).length = toLetters β (cTermRho Fr) →
    ∃ hy : (lowFirst M).run (cxftbNegLFAt β v m (ccharEntryIndex β (v : ℝ) - m)) id ∈ Fr.V0,
    ∀ T : S → S,
      cxftbNegTab Fr rad o v T =
        Fr.orbitVal Fr.V0
          (fun L => o (cxftbBack (lowFirst M) ((lowFirst M).image Fr.V0 (cxftbNegLFAt β v 0 m))
              (cxftbClose Fr (Nat.succ_pos _)) L (rad (T M.initial))) (ccharEntryState β (v : ℝ)))
          (Fr.A0 (Nat.succ_pos _) ^ (m + (cxftbClose Fr (Nat.succ_pos _)).length) *
            Fr.xi (Nat.succ_pos _) (β ^ m * ccharRemNeg β (v : ℝ) 0 - ccharRemNeg β (v : ℝ) m +
              β ^ m * valLF β (cxftbClose Fr (Nat.succ_pos _))))
          ⟨_, hy⟩

/-- Paper: c:full-automata ("For the positive half the central reset determines its incoming
frame and state for each radix state. The upper word gives its final minimal image and length
modulo `ord(A_{0,+})`; the central cover gives its high value modulo `D₀𝒪`. Equations
(c:high-lift), (c:finite-tail-formula) and (c:quotient-formula) evaluate the projected
transition."), Lemma `c:finite-tail` with `c = 1`. On a reset `0^{g₀}z` of the positive word of
`v` starting at `j`, `g₀` places below the leading place, the projected output at every terminal
cut `W ≥ cxftbCut` equals the orbit value at the terminal image `V₀·w` (`w` the word from the
reset end `j₀` to `W`) of the class
`A_{0,+}^{W} A_{0,+}^{−j₀} Ξ_+(∑_{j₀≤i<l} e_iβ^{i−j₀}) · A_{0,+}^{−(l−j₀)} Ξ_+(Y_l) A_{0,+}^{l−j₀}`,
for every `l ≥ j₀`, at the reset state, of the negative terminal table `cxftbNegTab`. In
particular `cxftbProjAt` does not depend on the cut `W ≥ cxftbCut`. -/
def CXFtbPosFrame : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v j : ℕ),
    cTermResetAt β (cTermRho FrP) (v : ℝ) j →
    j + (cTermRho FrP).length + g0 β ≤ topPlace β (v : ℝ) →
    ∃ hy : (lowFirst M).run (toLetters β (digitsLF β (v : ℝ) 0 (j + (cTermRho FrP).length))) id ∈
      FrP.V0,
    ∀ W : ℕ, cxftbCut β S v ≤ W → ∀ l : ℕ, j + (cTermRho FrP).length ≤ l →
      cxftbProjAt FrP FrN rad o W v = cxftbProj FrP FrN rad o v ∧
      cxftbProj FrP FrN rad o v =
        FrP.orbitVal ((lowFirst M).image FrP.V0 (toLetters β (digitsLF β (v : ℝ)
            (j + (cTermRho FrP).length) (W - (j + (cTermRho FrP).length)))))
          (cxftbNegTab FrN rad o v)
          (FrP.A0 (Nat.succ_pos _) ^ W * (FrP.A0 (Nat.succ_pos _) ^ (j + (cTermRho FrP).length))⁻¹ *
            (FrP.xi (Nat.succ_pos _) (∑ i ∈ Finset.range (l - (j + (cTermRho FrP).length)),
                (digitAt β (v : ℝ) (j + (cTermRho FrP).length + i) : ℝ) * β ^ i) *
              ((FrP.A0 (Nat.succ_pos _) ^ (l - (j + (cTermRho FrP).length)))⁻¹ *
                FrP.xi (Nat.succ_pos _) (Yh β (v : ℝ) l) *
                FrP.A0 (Nat.succ_pos _) ^ (l - (j + (cTermRho FrP).length)))))
          ⟨_, hy⟩

/-- Paper: c:full-automata, paragraph "Finite data for the projected output" (the table
identification, at the level of the digits): on a positive reset `0^{g₀}z` at `[j, j₀)`
(`g₀` places below the leading place) and a negative reset at the places
`−(m + |ρ|), …, −(m + 1)` above the first entry, the projected output `ā(v)` is the orbit value
(`FrP`) at the terminal image `V₀·w_+` of the positive class at the positive reset state of the
table `T ↦` orbit value (`FrN`) at `V₀` of the negative class
`A_{0,−}^{m+|u_−|} Ξ_−(β^m r_0 − r_{−m} + β^m val_β(u_−))` at the negative reset state of
`L ↦ o(f(L)(rad(T s₀)), C(v))`, `f` the transport back to the exit image `V₀·w_−`. All data are
finite: the two images, the two reset states, `W`, `m`, the class of the positive high value and
the class of `β^m r_0 − r_{−m}` (no inverse of `β` modulo `D₀` occurs). -/
def CXFtbFiniteTail : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v j m : ℕ),
    cTermResetAt β (cTermRho FrP) (v : ℝ) j →
    j + (cTermRho FrP).length + g0 β ≤ topPlace β (v : ℝ) →
    m + (cTermRho FrN).length ≤ ccharEntryIndex β (v : ℝ) →
    cxftbNegLFAt β v m (cTermRho FrN).length = toLetters β (cTermRho FrN) →
    ∃ (hyP : (lowFirst M).run (toLetters β (digitsLF β (v : ℝ) 0 (j + (cTermRho FrP).length)))
        id ∈ FrP.V0)
      (hyN : (lowFirst M).run (cxftbNegLFAt β v m (ccharEntryIndex β (v : ℝ) - m)) id ∈ FrN.V0),
    ∀ W : ℕ, cxftbCut β S v ≤ W →
      cxftbProj FrP FrN rad o v =
        FrP.orbitVal ((lowFirst M).image FrP.V0 (toLetters β (digitsLF β (v : ℝ)
            (j + (cTermRho FrP).length) (W - (j + (cTermRho FrP).length)))))
          (fun T => FrN.orbitVal FrN.V0
            (fun L => o (cxftbBack (lowFirst M) ((lowFirst M).image FrN.V0 (cxftbNegLFAt β v 0 m))
                (cxftbClose FrN (Nat.succ_pos _)) L (rad (T M.initial)))
              (ccharEntryState β (v : ℝ)))
            (FrN.A0 (Nat.succ_pos _) ^ (m + (cxftbClose FrN (Nat.succ_pos _)).length) *
              FrN.xi (Nat.succ_pos _) (β ^ m * ccharRemNeg β (v : ℝ) 0 - ccharRemNeg β (v : ℝ) m +
                β ^ m * valLF β (cxftbClose FrN (Nat.succ_pos _))))
            ⟨_, hyN⟩)
          (FrP.A0 (Nat.succ_pos _) ^ (W - (j + (cTermRho FrP).length)) *
            FrP.xi (Nat.succ_pos _) (Yh β (v : ℝ) (j + (cTermRho FrP).length)))
          ⟨_, hyP⟩

/-- Paper: c:full-automata, case (B) (`d ≥ 3` or `N_β > 1`), the dyadic estimate for the
projected output (paragraphs "Finite data for the projected output" and "Quantitative evaluation
of the tables": resets and marker failures on both sides, the frozen upper word, the negative
terminal grid and the frozen index, Lemma `c:ray-tori` through the finite negative band, product
Fejér kernels in the central torus and the negative coordinate, `a:polynomial-twist` for every
mode): for a nonconstant integer-valued `P ≥ 0` with positive leading coefficient and
`u ∈ {μ, λ}`, the twisted sums `∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) ā(P(n) + b)` are `O(X^{1−η})`,
uniformly in the shift `b ≥ 0`, intervals, progressions and twists of degree `≤ k`. Hypotheses:
Barge's weak finiteness, Dirichlet GRH, and `c:negative-frequency` (the consequence of the
fixed-linear-form Subspace Theorem). -/
def CXFtbOrbitSum : Prop :=
  WeakFiniteness → LambertDigits.PrimeInputs.Transcendence.GRHDirichlet → CNegativeFrequency →
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < cTermNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ), (∀ s x, ‖o s x‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∀ k : ℕ, ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
    ∀ (b : ℕ) (cut : ProgressionCut), cut.upper ≤ X →
    ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
      ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          cxftbProj FrP FrN rad o ((intEval P n).toNat + b)‖ ≤ C * X ^ (1 - η)

end GelfondSarnak.PisotNumeration
