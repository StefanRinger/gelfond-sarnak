import GelfondSarnak.AutomaticOrbits.NormalScales

/-!
# The necessary direction of the normality criterion

Paper: proof of `b:automatic-normality`, necessity ("Suppose a required test fails. …").

The positions part is split by input class:

* `NormPositionsRationalStatement`: polynomial inputs with rational nonconstant coefficients
  ("For rational nonconstant coefficients one class of `n + j mod bR` works, so every start has
  enough positions.");
* `NormPositionsIrrationalStatement`: polynomial inputs with an irrational nonconstant
  coefficient ("clear the higher rational coefficients on progressions … Weyl's bound, uniform in
  lower coefficients, gives density `1/R` in `j`, uniformly in the start");
* `NormPositionsPowerStatement`: power inputs ("For powers use Lemma `b:power-phase-single` at
  each fixed `j` …; a power on a fixed word is its Taylor polynomial in `j` …").

`normNecessary_of_positions` assembles `NormNecessaryStatement` from the three, via
`normal_biased_of_positions` and `normal_not_wordsNormal_of_biased`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Automata GelfondSarnak.Targets
open scoped BigOperators

/-- The requiredness condition of `AutTestRequired` in terms of the modulus `R` and the residue
`c` alone: for a polynomial with rational nonconstant coefficients some integer must have
`⌊P(n)⌋ ≡ c (mod R)`. -/
def NormalResidueRequired (input : AdmissibleInput) (R c : ℕ) : Prop :=
  match input with
  | .polynomial P _ _ => RationalNonconstantCoeffs P →
      ∃ n : ℤ, ⌊P.eval (n : ℝ)⌋ ≡ (c : ℤ) [ZMOD (R : ℤ)]
  | .power _ _ _ _ _ => True

theorem normalResidueRequired_of_autTestRequired {q : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton q S} (F : ResetFrame M) (hq : 2 ≤ q) (input : AdmissibleInput)
    (low : List (Fin q)) (valueClass : ℕ) (h : AutTestRequired F hq input low valueClass) :
    NormalResidueRequired input (normalTestModulus F hq low)
      (normalTestResidue low valueClass) := by
  cases input with
  | polynomial P _ _ => exact h
  | power _ _ _ _ _ => trivial

/-- Paper: proof of `b:automatic-normality`, positions for polynomials with rational nonconstant
coefficients. -/
def NormPositionsRationalStatement : Prop :=
  ∀ (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff),
    RationalNonconstantCoeffs P →
    ∀ (R : ℕ) [NeZero R] (c : ℕ) (b : Bool) (u v : ℝ), 0 < u → u < v → v ≤ 3 / 2 * u →
      (∃ n : ℤ, ⌊P.eval (n : ℝ)⌋ ≡ (c : ℤ) [ZMOD (R : ℤ)]) →
      NormalPositionsStatement (.polynomial P hdeg hlc) R (c : ZMod R) u v b

/-- Paper: proof of `b:automatic-normality`, positions for polynomials with an irrational
nonconstant coefficient. -/
def NormPositionsIrrationalStatement : Prop :=
  ∀ (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff),
    ¬ RationalNonconstantCoeffs P →
    ∀ (R : ℕ) [NeZero R] (c : ℕ) (b : Bool) (u v : ℝ), 0 < u → u < v → v ≤ 3 / 2 * u →
      NormalPositionsStatement (.polynomial P hdeg hlc) R (c : ZMod R) u v b

/-- Paper: proof of `b:automatic-normality`, positions for power inputs. -/
def NormPositionsPowerStatement : Prop :=
  ∀ (scale c : ℝ) (hscale : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)),
    ∀ (R : ℕ) [NeZero R] (r : ℕ) (b : Bool) (u v : ℝ), 0 < u → u < v → v ≤ 3 / 2 * u →
      NormalPositionsStatement (.power scale c hscale hc hnot) R (r : ZMod R) u v b

/-- The positions statement for all required residues. -/
theorem normalPositions_of (hrat : NormPositionsRationalStatement)
    (hirr : NormPositionsIrrationalStatement) (hpow : NormPositionsPowerStatement)
    (input : AdmissibleInput) (R : ℕ) [NeZero R] (c : ℕ) (b : Bool) (u v : ℝ)
    (hu : 0 < u) (huv : u < v) (hv : v ≤ 3 / 2 * u) (hreq : NormalResidueRequired input R c) :
    NormalPositionsStatement input R (c : ZMod R) u v b := by
  cases input with
  | polynomial P hdeg hlc =>
      by_cases hP : RationalNonconstantCoeffs P
      · exact hrat P hdeg hlc hP R c b u v hu huv hv (hreq hP)
      · exact hirr P hdeg hlc hP R c b u v hu huv hv
  | power scale e hscale he hnot => exact hpow scale e hscale he hnot R c b u v hu huv hv

/-- Paper: `b:automatic-normality`, necessity ((ii) ⇒ (i) and (iii) ⇒ (i)), from the three
positions statements. -/
theorem normNecessary_of_positions (hrat : NormPositionsRationalStatement)
    (hirr : NormPositionsIrrationalStatement) (hpow : NormPositionsPowerStatement) :
    NormNecessaryStatement := by
  intro q hq S A _ _ _ M F output _ hzero input b hnormal low hlowne hlow target lengthClass
    valueClass hreq letter
  by_contra hne
  have hR : NeZero (normalTestModulus F hq low) := ⟨(normalTestModulus_pos F hq low).ne'⟩
  have hbias := normal_biased_of_positions F hq output hzero input b low hlowne hlow target
    lengthClass valueClass (fun u v hu huv hv =>
      normalPositions_of hrat hirr hpow input _ _ b u v hu huv hv
        (normalResidueRequired_of_autTestRequired F hq input low valueClass hreq))
  exact normal_not_wordsNormal_of_biased F hq output hzero input b _ letter hne hbias hnormal

end GelfondSarnak.AutomaticOrbits
