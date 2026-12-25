import GelfondSarnak.MainTheorems.PaperPisot.OmittedInputs
import GelfondSarnak.PisotOrbits.MasterC
import GelfondSarnak.PisotOrbits.CaseBUniform
import GelfondSarnak.PisotNumeration.COstXMain
import GelfondSarnak.PisotResidues.PreperiodResidue

/-!
# The scalar character estimates of `master:C` (i)

`master:C` (i) and Theorems `c:pisot-character`, `c:rank-character`, `c:ostrowski-character`
and `c:quadratic-character`, for the rows of Table `tab:numeration-scores` as printed: a score
whose argument `P(n + j) + b_j` is negative is set to zero (the convention stated before
`master:C`), and the full preperiod score `z_λ` carries an arbitrary integer table `λ` on the
entry states. The same estimates hold when the initially negative inputs are omitted from the
sums instead.

* `preperiodScore_tableShift`: subtracting `λ(0)` from the table changes the full preperiod
  score `z_λ` by the constant `λ(0)` on the nonnegative integers.
* `caseBAllTables`: Theorem `c:pisot-character`, case (B), for every integer table `λ`, with
  the exponent chosen before `λ` (the proved form `PisotOrbits.CCharCaseBUniformStatement` has
  `λ(0) = 0`; a constant in `λ` only contributes a factor of modulus one).
* `CPisotCharacterCaseBStatement`, `CPisotCharacterCaseBOmitStatement`: the same as
  statements, the second with the initially negative inputs omitted.
* `CPreperiodResiduePaperStatement`: Corollary `c:preperiod-residue` for every entry table.
* `MasterCPartOnePaper`: `master:C` (i), every row of Table `tab:numeration-scores`;
  `masterCPartOnePaper_holds`.
* `MasterCPartOneOmitted`: the same rows with the initially negative inputs omitted;
  `masterCPartOneOmitted_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.PaperPisot

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotOrbits GelfondSarnak.Targets

/-! ## Arbitrary entry tables -/

/-- Subtracting `λ(0)` from the entry table changes `z_λ` by `λ(0)` on the nonnegative
integers. -/
theorem preperiodScore_tableShift (β : ℝ) (lam : ℝ → ℤ) (v : ℤ) (hv : 0 ≤ v) :
    ccharPreperiodScore β lam v = ccharPreperiodScore β (fun x => lam x - lam 0) v + lam 0 := by
  simp only [ccharPreperiodScore, hv, ↓reduceIte]
  ring

/-- Paper: Theorem `c:pisot-character`, case (B) (`d ≥ 3` or `N_β > 1`), for the full preperiod
score `z_λ` of Lemma `c:preperiod-entry` with an arbitrary integer table `λ` on the entry
states: there is one exponent `c₂ > 0` for all tables `λ` ("The exponent is independent of the
entry table `λ`"); the constant may depend on `λ`. -/
theorem caseBAllTables (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (hint : ∀ n : ℤ, (n : ℝ) ≠ β) (hB : 3 ≤ dimP β ∨ 1 < calgNβ β) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ lam : ℝ → ℤ,
      CCharScoreBoundAt (ccharPreperiodScore β lam) (resonanceD β) P S k c₂ := by
  obtain ⟨c₂, hc₂, H⟩ := cCharCaseBUniform_holds β hP hint hB P hPint hP1 hlead S hS hS1 k
  refine ⟨min c₂ 1, lt_min hc₂ one_pos, fun lam => ?_⟩
  exact charScoreBoundAt_of_shift (lam 0) (preperiodScore_tableShift β lam) hPint hP1 hlead
    (H (fun x => lam x - lam 0) (sub_self _))

/-- `caseBAllTables` with the initially negative inputs omitted. -/
theorem caseBAllTablesOmit (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (hint : ∀ n : ℤ, (n : ℝ) ≠ β) (hB : 3 ≤ dimP β ∨ 1 < calgNβ β) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ lam : ℝ → ℤ,
      CCharScoreBoundOmitAt (ccharPreperiodScore β lam) (resonanceD β) P S k c₂ := by
  obtain ⟨c₂, hc₂, H⟩ := caseBAllTables β hP hint hB P hPint hP1 hlead S hS hS1 k
  exact ⟨min c₂ 1, lt_min hc₂ one_pos,
    fun lam => charScoreBoundOmitAt_of_at hPint hP1 hlead (H lam)⟩

/-- Paper: Theorem `c:pisot-character`, case (B) (`d ≥ 3` or `N_β > 1`), for the full preperiod
score `z_λ` with an arbitrary integer table `λ` on the entry states: one exponent `c₂ > 0` for
all tables `λ` ("The exponent is independent of the entry table `λ`"). -/
def CPisotCharacterCaseBStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ lam : ℝ → ℤ,
      CCharScoreBoundAt (ccharPreperiodScore β lam) (resonanceD β) P S k c₂

theorem cPisotCharacterCaseB_holds : CPisotCharacterCaseBStatement :=
  fun β _ hP hint hB P hPint hP1 hlead S hS hS1 k =>
    caseBAllTables β hP hint hB P hPint hP1 hlead S hS hS1 k

/-- `CPisotCharacterCaseBStatement` with the initially negative inputs omitted. -/
def CPisotCharacterCaseBOmitStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ lam : ℝ → ℤ,
      CCharScoreBoundOmitAt (ccharPreperiodScore β lam) (resonanceD β) P S k c₂

theorem cPisotCharacterCaseBOmit_holds : CPisotCharacterCaseBOmitStatement :=
  fun β _ hP hint hB P hPint hP1 hlead S hS hS1 k =>
    caseBAllTablesOmit β hP hint hB P hPint hP1 hlead S hS hS1 k

/-! ## The rows of Table `tab:numeration-scores` -/

/-- Paper: `master:C` (i), first row ("Nonintegral Pisot `β` | Genuine digits at `i ≥ 0`"), and
Theorem `c:pisot-character`, case (P), for `z(v) = z_+(v/c)` with `c ∈ ℚ(β)`, `c > 0`
(`c = 1` is the row of the table), the initially negative inputs omitted. -/
def CRowGenuineOmitStatement : Prop :=
  ∀ (D : PisotRowData) (k : ℕ),
    CCharScoreBoundOmit (fun v => (pisotScore D.β D.c v : ℤ)) (resonanceD D.β) D.P D.S k

/-- Paper: `master:C` (i), second row ("Pisot of degree at least three, or `N_β > 1` | Full
preperiod score"), for every integer table `λ` on the entry states, the initially negative
inputs omitted. -/
def CRowPreperiodOmitStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) → ∀ lam : ℝ → ℤ,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBoundOmit (ccharPreperiodScore β lam) (resonanceD β) P S k

/-- Paper: `master:C` (i), the two quadratic-unit rows ("Entire finite expansion", `D_z = a`
for `β² − aβ − 1 = 0` and `D_z = 2(a − 2)` for `β² − aβ + 1 = 0`), and Theorem
`c:quadratic-character` for both scores `F = Z, S`, the initially negative inputs omitted. -/
def CRowQuadraticOmitStatement : Prop :=
  ∀ (q : CQuadData) (F : CQuadScore) (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) → ∀ k : ℕ,
      CCharScoreBoundOmit (cquadScore q.β F) (cquadDF q F) P J k

/-- Paper: `master:C` (i), the trace-rank row, and Theorem `c:rank-character`, the initially
negative inputs omitted. -/
def CRowRankOmitStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    ∀ (m : ℝ → ℕ), (∀ a ∈ caps β, 0 < m a) → ∀ (bstar : ℝ → ℕ → ℤ) (c : Fld β),
    0 < (c : ℝ) → CRankTrace β m c →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBoundOmit (crankScore β m bstar) (resonanceD β) P S k

/-- Paper: `master:C` (i), the Ostrowski row, and Theorem `c:ostrowski-character`, the
initially negative inputs omitted. -/
def CRowOstrowskiOmitStatement : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), COst.Bounded a A → COst.DensityCondition a A →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBoundOmit (COst.costxScore a) (COst.dAlpha a A) P S k

/-- The same rows, with the initially negative inputs omitted from the sums. -/
def MasterCPartOneOmitted : Prop :=
  CRowGenuineOmitStatement ∧ CRowPreperiodOmitStatement ∧ CRowQuadraticOmitStatement ∧
    CRowRankOmitStatement ∧ CRowOstrowskiOmitStatement

theorem cRowGenuineOmit_holds : CRowGenuineOmitStatement := fun D k =>
  charScoreBoundOmit_of_bound D.P_int D.P_deg D.P_lead
    ((cchar_pisotCharacterBound_iff D.β D.c D.P D.S k).1 (masterCRowOneStatement_holds D k))

theorem cRowPreperiodOmit_holds : CRowPreperiodOmitStatement := by
  intro β _ hP hint hB lam P hPint hP1 hlead S hS hS1 k
  obtain ⟨c₂, hc₂, H⟩ := caseBAllTablesOmit β hP hint hB P hPint hP1 hlead S hS hS1 k
  exact ⟨c₂, hc₂, H lam⟩

theorem cRowQuadraticOmit_holds : CRowQuadraticOmitStatement := by
  intro q F P hPint hP1 hlead J hJ hJ1 k
  exact charScoreBoundOmit_of_bound hPint hP1 hlead
    (cQuadCharacterUncondStatement_holds q F P hPint hP1 hlead J hJ hJ1 k)

theorem cRowRankOmit_holds : CRowRankOmitStatement := by
  intro β _ hP hint m hm bstar c hc htr P hPint hP1 hlead S hS hS1 k
  exact charScoreBoundOmit_of_bound hPint hP1 hlead
    (cRankCharacterStatement_holds β hP hint m hm bstar c hc htr P hPint hP1 hlead S hS hS1 k)

theorem cRowOstrowskiOmit_holds : CRowOstrowskiOmitStatement := by
  intro a A hb hd P hPint hP1 hlead S hS hS1 k
  exact charScoreBoundOmit_of_bound hPint hP1 hlead
    (ostrowskiCharacter_holds a A hb hd P hPint hP1 hlead S hS hS1 k)

/-- `master:C` (i), all rows, with the initially negative inputs omitted. -/
theorem masterCPartOneOmitted_holds : MasterCPartOneOmitted :=
  ⟨cRowGenuineOmit_holds, cRowPreperiodOmit_holds, cRowQuadraticOmit_holds, cRowRankOmit_holds,
    cRowOstrowskiOmit_holds⟩

/-! ## The rows as printed -/

/-- Paper: `master:C` (i), row "(P), every nonintegral Pisot `β` | `z_+` | `D_β`". -/
def CRowGenuineStatement : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBound (fun v => (pisotScore β 1 v : ℤ)) (resonanceD β) P S k

/-- Paper: `master:C` (i), row "(V), `d ≥ 3` or `N_β > 1` | `z_λ` | `D_β`", for every fixed
integer table `λ` on the entry states. -/
def CRowPreperiodStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) → ∀ lam : ℝ → ℤ,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
      CCharScoreBound (ccharPreperiodScore β lam) (resonanceD β) P S k

/-- Paper: `master:C` (i), rows "(Q), `β² = aβ + 1`, `a ≥ 1` | `S` | `a`" and "(Q),
`β² = aβ − 1`, `a ≥ 3` | `S` | `2(a − 2)`": the complete digit sum `S` of a quadratic unit
`β² − aβ + σ = 0`, with `D_S = a` for `σ = −1` and `D_S = 2(a − 2)` for `σ = 1`. -/
def CRowQuadraticStatement : Prop :=
  ∀ (q : CQuadData) (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree →
    0 < P.leadingCoeff → ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) →
    ∀ k : ℕ, CCharScoreBound (cquadS q.β) (cquadDF q .S) P J k

/-- Paper: `master:C` (i), all rows of Table `tab:numeration-scores`: for each score `z` with
its integer `D_z`, every integer-valued `P` of degree `s ≥ 1` with positive leading
coefficient, every finite nonempty `S` (a singleton if `s = 1`) and every twist degree `k`,
eq:main-pisot-character holds for some `c > 0`, uniformly over intervals `I ⊆ [1, X]`,
progressions, shifts `b_j ≥ 0`, real `θ_j`, real polynomials `Q` of degree at most `k` and the
five weights; a score with negative argument is set to zero. The rank row is
`PisotOrbits.CRankCharacterStatement`, the Ostrowski row `PisotNumeration.COstCharacterStatement`. -/
def MasterCPartOnePaper : Prop :=
  CRowGenuineStatement ∧ CRowPreperiodStatement ∧ CRowQuadraticStatement ∧
    CRankCharacterStatement ∧ COstCharacterStatement

theorem cRowGenuine_holds : CRowGenuineStatement := by
  intro β hP hint P hPint hP1 hlead S hS hS1 k
  exact (cchar_pisotCharacterBound_iff β 1 P S k).1 (masterCRowOneStatement_holds
    ⟨β, hP, hint, 1, ⟨1, by simp⟩, one_pos, P, hPint, hP1, hlead, S, hS, hS1⟩ k)

theorem cRowPreperiod_holds : CRowPreperiodStatement := by
  intro β _ hP hint hB lam P hPint hP1 hlead S hS hS1 k
  obtain ⟨c₂, hc₂, H⟩ := caseBAllTables β hP hint hB P hPint hP1 hlead S hS hS1 k
  exact ⟨c₂, hc₂, H lam⟩

theorem cRowQuadratic_holds : CRowQuadraticStatement := fun q P hPint hP1 hlead J hJ hJ1 k =>
  cQuadCharacterUncondStatement_holds q .S P hPint hP1 hlead J hJ hJ1 k

/-- `master:C` (i), all rows. -/
theorem masterCPartOnePaper_holds : MasterCPartOnePaper :=
  ⟨cRowGenuine_holds, cRowPreperiod_holds, cRowQuadratic_holds, cRankCharacterStatement_holds,
    ostrowskiCharacter_holds⟩

/-! ## Corollary `c:preperiod-residue` for every entry table -/

/-- Paper: Corollary `c:preperiod-residue` ("The exact residual obstruction"): with
`g₀ = (m, D)`, the count formula for every fixed word of residues of the scores of Theorem
`c:pisot-character` (case (P): `z_+(v/c)`; case (B): `z_λ` for every integer entry table `λ`),
for the five weights, intervals and progressions, and the congruence
`z_λ(v) ≡ v + λ(C(v)) − ev(C(v)) (mod D)`. -/
def CPreperiodResiduePaperStatement : Prop :=
  (∀ R : PisotRowData,
    PisotResidues.ResidueWordLaw (fun v => (pisotScore R.β R.c v : ℤ)) (resonanceD R.β) R.P R.S) ∧
  (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) → ∀ lam : ℝ → ℤ,
    ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) →
      PisotResidues.ResidueWordLaw (ccharPreperiodScore β lam) (resonanceD β) P S) ∧
  PisotResidues.CPreperiodCongruence

theorem cPreperiodResiduePaper_holds : CPreperiodResiduePaperStatement :=
  ⟨PisotResidues.cpreperiodResidue_holds.1,
    fun β _ hP hint hB lam P hPint hP1 hlead S hS hS1 =>
      PisotResidues.rw_of_char (cRowPreperiod_holds β hP hint hB lam P hPint hP1 hlead S hS hS1 0),
    PisotResidues.cpreperiodResidue_holds.2.2⟩

end GelfondSarnak.MainTheorems.PaperPisot
