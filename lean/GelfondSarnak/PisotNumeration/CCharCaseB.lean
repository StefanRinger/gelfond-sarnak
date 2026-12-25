import GelfondSarnak.PisotNumeration.CCharMain
import GelfondSarnak.PisotNumeration.CAlgMatrix

/-!
# The statement of Theorem `c:pisot-character` in case (B)

Paper, Appendix `pisot.tex`, Lemma `c:preperiod-entry` ("The finite preperiod and its entry
state") and Theorem `c:pisot-character` in case (B) (`d ≥ 3` or `N_β > 1`), the second row of
Table `tab:numeration-scores` (full preperiod score `z_λ`). This file only states case (B)
(`CCharCaseBStatement`); its proof in the paper needs the fixed-linear-form Subspace Theorem
(through `c:small-coefficients` / `c:negative-frequency`) and is not given here.

The variant `z_+(v)` of case (B) is case (P) with `c = 1`; it is proved from
`cchar_caseP_of` (`cchar_caseB_zplus`).

## Definitions (Lemma `c:preperiod-entry`)

For an integer `v ≥ 0` with greedy digits `e_i(v)`, `i ≥ 0` (`digitAt`), the greedy remainder at
height `0` is `r_0(v) = T_β^{t+1}(v/β^{t+1})`, `t = topPlace β v` (the iteration that produces
the digits `digitAt`), the remainders at negative heights are `r_{-j}(v) = T_β^j(r_0(v))`, and
the negative digits are `e_{-(i+1)}(v) = ⌊β r_{-i}(v)⌋`. The entry index `j(v)` is the least
`j ≥ 0` for which `r_{-j}(v)` is a periodic point of `T_β`, the entry state is
`C(v) = r_{-j(v)}(v)`, and for an integer table `λ` on entry states with `λ(0) = 0`,
`z_λ(v) = ∑_{i ≥ -j(v)} e_i(v) + λ(C(v))`. The table is a function on all reals; only its values
on the (finite) set of entry states matter. Negative inputs get the score `0` ("initially
negative inputs are omitted").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Targets

/-- The greedy remainder `r_0(x)` at height `0`. -/
def ccharRem0 (β x : ℝ) : ℝ :=
  (betaMap β)^[topPlace β x + 1] (x / β ^ (topPlace β x + 1))

/-- The greedy remainder `r_{-j}(x) = T_β^j(r_0(x))`. -/
def ccharRemNeg (β x : ℝ) (j : ℕ) : ℝ := (betaMap β)^[j] (ccharRem0 β x)

/-- The negative greedy digit `e_{-(i+1)}(x) = ⌊β r_{-i}(x)⌋`. -/
def ccharNegDigit (β x : ℝ) (i : ℕ) : ℕ := ⌊β * ccharRemNeg β x i⌋₊

/-- Paper: c:preperiod-entry. The entry index `j(x)`: the least `j ≥ 0` such that `r_{-j}(x)`
is periodic under `T_β`. -/
def ccharEntryIndex (β x : ℝ) : ℕ :=
  sInf {j : ℕ | ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] (ccharRemNeg β x j) = ccharRemNeg β x j}

/-- Paper: c:preperiod-entry. The entry state `C(x) = r_{-j(x)}(x)`. -/
def ccharEntryState (β x : ℝ) : ℝ := ccharRemNeg β x (ccharEntryIndex β x)

/-- Paper: c:preperiod-entry. The full preperiod score
`z_λ(v) = ∑_{i ≥ -j(v)} e_i(v) + λ(C(v))` (zero for negative inputs). -/
def ccharPreperiodScore (β : ℝ) (lam : ℝ → ℤ) (v : ℤ) : ℤ :=
  if 0 ≤ v then
    (posDigitSum β (v : ℝ) : ℤ) +
      (∑ i ∈ Finset.range (ccharEntryIndex β (v : ℝ)), (ccharNegDigit β (v : ℝ) i : ℤ)) +
      lam (ccharEntryState β (v : ℝ))
  else 0

/-- The estimate eq:main-pisot-character for an arbitrary integer score `z` and resonance
integer `D_z` (the same quantifiers as `PisotCharacterBound`). -/
def CCharScoreBound (z : ℤ → ℤ) (Dz : ℕ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ (w : ArithmeticWeight) (cut : ProgressionCut),
      1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q : Polynomial ℝ), Q.natDegree ≤ k →
        ∀ j₀ ∈ S,
          ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) *
              eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (z (intEval P (n + j) + b j) : ℝ))‖ ≤
            C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * distZ ((Dz : ℝ) * θ j₀) ^ 2))

/-- `PisotCharacterBound` is the score bound for `z = pisotScore β c`. -/
theorem cchar_pisotCharacterBound_iff (β c : ℝ) (P : Polynomial ℚ) (S : Finset ℕ) (k : ℕ) :
    PisotCharacterBound β c P S k ↔
      CCharScoreBound (fun v => (pisotScore β c v : ℤ)) (resonanceD β) P S k := by
  unfold PisotCharacterBound CCharScoreBound
  simp only [Int.cast_natCast]

/-- Paper: c:pisot-character, case (B) (`d ≥ 3` or `N_β > 1`; the second row of
tab:numeration-scores): for a nonintegral Pisot number, every integer table `λ` on entry states
with `λ(0) = 0`, every integer-valued `P` of degree `s ≥ 1` with positive leading coefficient,
every finite nonempty `S` (a singleton if `s = 1`) and every twist degree `k`, the full
preperiod score `z_λ` satisfies c:pisot-character-bound with `D = |f_β(1)|`. The paper's
proof uses the fixed-linear-form Subspace Theorem; the statement is proved as `caseB_holds`
(`CNegUFinal.lean`) from Barge's weak finiteness and c:small-coefficients. -/
def CCharCaseBStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
    ∀ lam : ℝ → ℤ, lam 0 = 0 →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBound (ccharPreperiodScore β lam) (resonanceD β) P S k

/-- Paper: c:pisot-character, case (B) with the score `z_+(v)`: this is case (P) with `c = 1`
(no Subspace Theorem needed). -/
theorem cchar_caseB_zplus
    (hLoc : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CLocLocalStatement β)
    (hSamp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CArithSamplingStatement β)
    (β : ℝ) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    PisotCharacterBound β 1 P S k :=
  cchar_caseP hLoc hSamp
    { β := β, pisot := hP, nonintegral := fun m h => hint m h.symm, c := 1,
      c_mem := ⟨1, by simp⟩, c_pos := one_pos, P := P, P_int := hPint, P_deg := hP1,
      P_lead := hlead, S := S, S_nonempty := hS, S_linear := hS1 } k

end GelfondSarnak.PisotNumeration
