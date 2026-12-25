import GelfondSarnak.AutomaticOrbits.AperiodicHolds
import GelfondSarnak.Barge.Main
import GelfondSarnak.MainTheorems.Closing
import GelfondSarnak.MainTheorems.PaperPisot.Clauses
import GelfondSarnak.MainTheorems.PaperPisot.MasterC
import GelfondSarnak.MainTheorems.SmallCoefficients
import GelfondSarnak.Pisot.FiniteTail
import GelfondSarnak.Pisot.Finiteness
import GelfondSarnak.Pisot.FrameExists
import GelfondSarnak.Pisot.FrameXi
import GelfondSarnak.Pisot.QuotientLift
import GelfondSarnak.PisotNumeration.CAperPhase
import GelfondSarnak.PisotNumeration.CCarryIdeal
import GelfondSarnak.PisotNumeration.CCubeKExist
import GelfondSarnak.PisotNumeration.CCubeLFinal
import GelfondSarnak.PisotNumeration.CFCmSFinal
import GelfondSarnak.PisotNumeration.CFCmpProp
import GelfondSarnak.PisotNumeration.CFLocMain
import GelfondSarnak.PisotNumeration.CFOrbTFinal
import GelfondSarnak.PisotNumeration.CLocUnit
import GelfondSarnak.PisotNumeration.CLowFFinal
import GelfondSarnak.PisotNumeration.CMatBasic
import GelfondSarnak.PisotNumeration.CMatKCerts
import GelfondSarnak.PisotNumeration.CMatKFinal
import GelfondSarnak.PisotNumeration.CNegHMain
import GelfondSarnak.PisotNumeration.CNegLowFinal
import GelfondSarnak.PisotNumeration.CNegLowHyp
import GelfondSarnak.PisotNumeration.CNegSAlg
import GelfondSarnak.PisotNumeration.CNegSepSize
import GelfondSarnak.PisotNumeration.CNegTSep
import GelfondSarnak.PisotNumeration.CNegUFinal
import GelfondSarnak.PisotNumeration.COstLBound
import GelfondSarnak.PisotNumeration.COstMLocal
import GelfondSarnak.PisotNumeration.COstMain
import GelfondSarnak.PisotNumeration.CPrimMeans
import GelfondSarnak.PisotNumeration.CQLocLocal
import GelfondSarnak.PisotNumeration.CQLocSampling
import GelfondSarnak.PisotNumeration.CQLowFinal
import GelfondSarnak.PisotNumeration.CQNegKMain
import GelfondSarnak.PisotNumeration.CQuadFinite
import GelfondSarnak.PisotNumeration.CQuadLegal
import GelfondSarnak.PisotNumeration.CQuadLift
import GelfondSarnak.PisotNumeration.CQuadNeg
import GelfondSarnak.PisotNumeration.CQuadPoint
import GelfondSarnak.PisotNumeration.CQuadReflect
import GelfondSarnak.PisotNumeration.CQuadTile
import GelfondSarnak.PisotNumeration.CSepMain
import GelfondSarnak.PisotNumeration.CSmp4Final
import GelfondSarnak.PisotNumeration.CTermMarkerFailure
import GelfondSarnak.PisotNumeration.CTorCoding
import GelfondSarnak.PisotNumeration.CTorMarker
import GelfondSarnak.PisotNumeration.CTorTrialsMain
import GelfondSarnak.PisotNumeration.CTorWindow
import GelfondSarnak.PisotNumeration.CXFnbFinal
import GelfondSarnak.PisotNumeration.CXFncBoxII
import GelfondSarnak.PisotNumeration.CXFnwLocal
import GelfondSarnak.PisotNumeration.CXFnwPLocal
import GelfondSarnak.PisotNumeration.CXFnwPUnit
import GelfondSarnak.PisotNumeration.CXFnwUnit
import GelfondSarnak.PisotNumeration.CXFscFinite
import GelfondSarnak.PisotNumeration.CXFscLength
import GelfondSarnak.PisotNumeration.CXFscMain
import GelfondSarnak.LocalLaws.MixedLargeZMain
import GelfondSarnak.LocalLaws.MixedLawsFinal
import GelfondSarnak.LocalLaws.RankPlltFinal
import GelfondSarnak.PisotResidues.RankTranslate
import GelfondSarnak.PisotResidues.ResWord
import GelfondSarnak.PisotOrbits.CaseBUniform
import GelfondSarnak.PisotOrbits.Criterion
import GelfondSarnak.PisotOrbits.FrameCases
import GelfondSarnak.PisotOrbits.FrameProduct
import GelfondSarnak.PisotOrbits.Irreducible
import GelfondSarnak.PisotOrbits.MasterC
import GelfondSarnak.PisotOrbits.PairTransfer
import GelfondSarnak.PisotOrbits.PisotMorphic
import GelfondSarnak.PisotOrbits.PrimesModulus
import GelfondSarnak.PisotOrbits.QuadFold
import GelfondSarnak.PisotOrbits.TraceAddress

/-!
# Closing forms for the Pisot part of the paper

This file collects, for the numbered statements of Section `pisot.tex` (with its subsections),
Appendix `shared-cost-tools.tex`, Appendix `pisot.tex` and Appendix `pisot-laws.tex`, the final
form of the statement whenever the proved theorem is spread over several declarations or still
carries a premise that is itself proved elsewhere.

* The weak finiteness property of Barge (`Pisot.WeakFiniteness`) is a theorem,
  `Barge.weakFiniteness_holds`. Every statement below that was proved under this property is
  restated here without it.
* The small-coefficient lemma `c:small-coefficients` is a theorem,
  `MainTheorems.cSmallCoefficientsStatement_holds`; it is inserted where an argument consumed it.
* A statement of the paper that is proved in several parts is bundled as a conjunction, in the
  order of the paper.
* The character estimates are stated in the convention of the paper (a score with negative
  argument is set to zero) and with arbitrary entry tables for the full preperiod score;
  they also hold with the initially negative inputs omitted
  (`MainTheorems/PaperPisot/OmittedInputs.lean`, `MainTheorems/PaperPisot/Characters.lean`).
* `master:C` is stated as printed (`MainTheorems/PaperPisot/MasterC.lean`), including the two-sided
  clause for morphic words in an integral base and the prime means of unnormalized cylinders
  (`MainTheorems/PaperPisot/PrimeScaling.lean`).
* The remaining clauses of `c:cap-reset`, `c:quotient-lift`, `c:quadratic-character` and
  `c:quadratic-reflection` are proved in `MainTheorems/PaperPisot/Clauses.lean`.

Every declaration of this file is a one-line consequence of proved theorems. Several bundles
state their parts through `type_of%`, which is the full statement of the cited theorem, so
that the conjunction reads exactly as the cited parts.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.PaperPisot

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotOrbits

/-! ## Section `pisot.tex` and its subsections -/

/-- `master:C`: parts (i), (ii) and (iii) as printed. Part (i) for every row of Table
`tab:numeration-scores`, a score with negative argument set to zero, with an arbitrary integer
entry table; part (ii) including the two-sided language systems and their continuous factors,
and for the morphic words (M) in one Pisot number or an integer `k ≥ 2`; part (iii) for every
fixed cylinder with one modulus constant `M₀`, and for continuous observables. -/
theorem masterC : MasterCPaperStatement :=
  masterCPaper_holds

/-- `c:trace-address`: finite-state conversion of trace addresses, its morphic form, and the
trace criterion with its bound. -/
theorem traceAddress :
    CTraceAddressStatement ∧ CTraceAddressMorphicStatement ∧ CTraceCriterionBoundStatement :=
  ⟨cTraceAddress_holds, cTraceAddressMorphic_holds, cTraceCriterionBound_holds⟩

/-! ## Appendix `shared-cost-tools.tex` -/

/-- `ccost:pair-transfer`: the transfer from averaged pair bounds, and its sufficient form. -/
theorem pairTransfer : CPairTransferStatement ∧ CPairTransferSufficientStatement :=
  ⟨cPairTransfer_holds, cPairTransferSufficient_holds⟩

/-- `ccost:aperiodic-phase`: for a fixed bounded progression-aperiodic multiplicative `u` and a
fixed real polynomial `Q`, `sup_I |∑_{n ∈ I} u(n) e(Q(n))| = o(X)`; second part: uniformly in
the constant term of `Q` and along a fixed progression. -/
theorem aperiodicPhase :
    (type_of% @caper_aperiodic_phase) ∧ (type_of% @caper_aperiodic_phase_progression) :=
  ⟨@caper_aperiodic_phase, @caper_aperiodic_phase_progression⟩

/-- `ccost:fold`: the folding relation between the greedy words of `t` and `t'` for
`β² = aβ + 1`, its converse, the carry transition, and the terminal depth. -/
theorem quadraticFold :
    CFoldFormStatement ∧ CFoldConverseStatement ∧ CFoldTransitionStatement ∧
      CFoldDepthStatement :=
  ⟨cFoldForm_holds, cFoldConverse_holds, cFoldTransition_holds, cFoldDepth_holds⟩

/-! ## Appendix `pisot.tex`: frames, markers and cubes -/

/-- `c:cap-reset`: the reachable caps are finitely many; their minimum `c_min` is positive; the
word `0^{g₀}` takes every cap to `1`; the completion interval of a legal word of length `l` is
the set of points of `[0, 1)` whose greedy expansion begins with the word, of length between
`c_min β^{-l}` and `β^{-l}`; legal words are separated by `g₀` zeros; adding a sufficiently
small finite expansion to each of finitely many finite expansions keeps them finite. -/
theorem capReset : type_of% @capReset_complete :=
  @capReset_complete

/-- `c:simultaneous-finiteness`: for a Pisot number `β` and finitely many nonnegative
`z ∈ ℤ[β^{-1}]`, there are arbitrarily small `t > 0` with `t` and all `z + t` of finite
greedy expansion. -/
theorem simultaneousFiniteness {β : ℝ} (hP : IsPisot β) (zs : List ℝ)
    (hz : ∀ z ∈ zs, z ∈ ZInv β ∧ 0 ≤ z) (ε : ℝ) (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ FinExp β t ∧ ∀ z ∈ zs, FinExp β (z + t) :=
  simultaneousFiniteness_of Barge.weakFiniteness_holds hP zs hz ε hε

/-- `c:solenoid-code`: the coding of the solenoid, together with the existence of codings of
every depth for every torus point. -/
theorem solenoidCode (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) :
    CTorCodeStatement β ∧ ∀ (n : ℕ) (q : CTorV β), (ccubeWords n q).Nonempty :=
  ⟨ctor_code_statement hP, ccubeK_codings_exist hP⟩

/-- `c:marker`: markers on the torus. -/
theorem torusMarker (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) : CTorMarkerStatement β :=
  ctor_marker Barge.weakFiniteness_holds hP

/-- `c:separated-trials`: the exact, approximate, positive and bad-event parts. -/
theorem separatedTrials (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) :
    CTorTrialsExact β ∧ CTorTrialsApprox β ∧ CTorTrialsPositive β ∧ CTorTrialsBad β :=
  ⟨ctor_trials_exact hP, ctor_trials_approx hP, ctor_trials_positive hP, ctor_trials_bad hP⟩

/-- `c:window-reading`: reading of windows from the torus. -/
theorem windowReading (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) :
    CTorWindowStatement β :=
  ctor_window Barge.weakFiniteness_holds hP

/-- `c:carry-ideal`: the carry ideal of a Pisot number. -/
theorem carryIdeal (β : ℝ) (hP : IsPisot β) : CCarryIdeal β :=
  ccarryIdeal_holds Barge.weakFiniteness_holds β hP

/-- `c:cube`: the quantitative cube estimate for a nonintegral Pisot number. -/
theorem pisotCube (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) :
    CCubeStatement β :=
  ccube_theorem Barge.weakFiniteness_holds β hP hβ

/-- `c:frame-quotient`: for a frame of a low-first machine, the matrix `A₀` and the additive
map `Ξ` on `ℤ[β^{-1}]` with `Ξ(βx) = A₀⁻¹ Ξ(x) A₀`, the class formula
`cls_U(w) = A₀^{|w|} Ξ(val w)` at minimal images, and the factorization modulo `D₀`. -/
theorem frameQuotient {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {N : Automata.Automaton q Q} (F : PisotFrame N β) :
    type_of% (F.frameQuotient Barge.weakFiniteness_holds) :=
  F.frameQuotient Barge.weakFiniteness_holds

/-- `c:frame-projection`: at a minimal lower image the centred entries `c(u', x)` sum, after
every legal padded continuation, to the orbit expectation at the later image; every centred
transition entry is bounded by one; after the reset word `z` of the frame, the orbit
expectation depends only on the image and the class of the word read after `z`. -/
theorem frameProjection :
    (type_of% @cfcmp_corr_orbitAvg) ∧ (type_of% @cmat_entryVal_abs_le) ∧
      (type_of% @PisotFrame.orbitAvg_reset) :=
  ⟨@cfcmp_corr_orbitAvg, @cmat_entryVal_abs_le, @PisotFrame.orbitAvg_reset⟩

/-- `c:contact-edges`: a finite set `𝒟` of nonnegative elements of `ℤ[β, β⁻¹]` and, for every
`η > 0`, at most `|Sym(V₀)|` certificates of four words of one length `m_e`, legal from every
reachable cap, with value changes `A_e ∈ ℤ[β]`, `0 < A_e < ηβ^{m_e}`, and `β^{m_e}δ_e`, `δ_e ∈ 𝒟`,
whose comparison values generate a group containing `K`. -/
theorem contactCertificates {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {Nm : Automata.Automaton (⌊β⌋₊ + 1) Q} (F : PisotFrame Nm β) [Fact (IsIntegral ℤ β)] :
    type_of% (cmatK_certs F Barge.weakFiniteness_holds) :=
  cmatK_certs F Barge.weakFiniteness_holds

/-- `c:matrix-cube`: the matrix cube estimate for a nonintegral Pisot number. -/
theorem matrixCube (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) :
    CMatCubeStatement β :=
  cmat_cube_theorem Barge.weakFiniteness_holds β hP hβ

/-- `c:quotient-lift`: for every modulus `D₀ ≥ 1`, at the markers of `c:marker` and for any lift
`x̃` of the torus point, the congruence `(Y_l, Y_l') ≡ (−r_l, y_l) − D₀A^{R−l}x̃ (mod D₀𝓛)`; the marker
chart recovers `Y_l` modulo `D₀𝒪` (hence its class `Ξ(Y_l)`) and the remainder `r_l`. -/
theorem quotientLift : type_of% @quotientLift_atMarker :=
  @quotientLift_atMarker

/-- `c:finite-tail`: the terminal orbit expectation is a finite table of the terminal data. -/
theorem finiteTail : type_of% (cfOrbFiniteTail_holds Barge.weakFiniteness_holds) :=
  cfOrbFiniteTail_holds Barge.weakFiniteness_holds

/-- `c:marker-failure`: the marker failure estimates. -/
theorem markerFailure : type_of% (cTermMarkerFailure_holds Barge.weakFiniteness_holds) :=
  cTermMarkerFailure_holds Barge.weakFiniteness_holds

/-! ## Appendix `pisot.tex`: local theorems and arithmetic sampling -/

/-- `c:pisot-separation`: parts 1 to 3 and the size bound `N^{10A₁}` for all tested rows, for every
nonzero `c` (case (P), and case (B) at positive heights with `c = 1`; part 3 concerns the central
rows and `w_{R_*}` only and is the same in both cases). Case (B) at negative heights: part 1 for
`w_{−j}`, part 2 for `k w_{−j} + ℓ w_{R_*}`, and the size bound for the mixed rows
`N_β^{M₀−b₀}k' + k w_{−j} + ℓ w_b`. -/
theorem pisotSeparation :
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → 2 ≤ dimP β → ∀ c : Fld β, c ≠ 0 →
      CSepStatement β c) ∧ (type_of% @cnegT_sep_part1) ∧ CNegSepTwoStatement ∧
      (type_of% @cneg_mixed_entry) :=
  ⟨fun _ _ hP hd c hc => csep_separation hP hd c hc, @cnegT_sep_part1,
    cNegSepTwoStatement_holds, @cneg_mixed_entry⟩

/-- `c:pisot-lower-elimination`: the scalar and the centred finite-state forms, in case (P)
and in case (B). -/
theorem pisotLowerElimination :
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CLocLowerElimStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFLocLowerElimStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CNegLowerElimStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CXFnwPLowerElimStatement β) :=
  ⟨fun _ _ hP hint => cloc_lowerElim_of_unit (clowF_lowerElim_unit Barge.weakFiniteness_holds
      hP hint),
    cfloc_lowerElim_of_cmatCube cmat_cube_theorem Barge.weakFiniteness_holds,
    fun _ _ hP hint => cneg_lowerElim_of_unit (cnegF_lowerElim_unit Barge.weakFiniteness_holds
      hP hint),
    cxfnwP_lowerElim_theorem Barge.weakFiniteness_holds⟩

/-- `c:pisot-local`: the scalar and the centred finite-state local theorems, in case (P) and in
case (B). -/
theorem pisotLocal :
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CLocLocalStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFLocStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CNegLocalStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CXFcmPosLocalStatement β) :=
  ⟨fun _ _ hP hint => clocLocal_holds Barge.weakFiniteness_holds hP hint,
    cfloc_theorem cmat_cube_theorem Barge.weakFiniteness_holds,
    fun _ _ hP hint => cnegLocal_holds Barge.weakFiniteness_holds hP hint,
    cxfcm_posLocal_holds Barge.weakFiniteness_holds⟩

/-- `c:preperiod-entry`: the entry state is periodic and no earlier remainder is; the entry
states form a finite set; the lower bound `ρ^{j(v)+1} v ≤ 2⌊β⌋/(1 − ρ)` and the converse
estimate for the entry index; existence of a periodic remainder; the conjugate estimate
`|σ(r_{−j}(v)) − v σ(β)^j| ≤ ⌊β⌋/(1 − |σ(β)|)`. -/
theorem preperiodEntry :
    (type_of% @cxfsc_entry_per) ∧ (type_of% @cxfsc_not_per_lt) ∧
      (type_of% @cxfsc_entry_mem) ∧ (type_of% @cxfsc_ESet_finite) ∧
      (type_of% @cxfsc_entry_lower) ∧ (type_of% @cnegS_entry_ge) ∧
      (type_of% @cnegS_exists_periodic) ∧ (type_of% @cnegS_remE_conj) :=
  ⟨@cxfsc_entry_per, @cxfsc_not_per_lt, @cxfsc_entry_mem, @cxfsc_ESet_finite,
    @cxfsc_entry_lower, @cnegS_entry_ge, @cnegS_exists_periodic, @cnegS_remE_conj⟩

/-- `c:arithmetic-sampling`: case (P) for every nonintegral Pisot number, and case (B). -/
theorem arithmeticSampling :
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CArithSamplingStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CNegSamplingStatement β) :=
  ⟨csmp4_arith_sampling Barge.weakFiniteness_holds,
    cneg_sampling Barge.weakFiniteness_holds MainTheorems.cSmallCoefficientsStatement_holds
      cnegSepTwo_holds⟩

/-- `c:pisot-character`: case (P) for `z_+(v/c)`, and case (B) for `z_λ` with one exponent for
all integer entry tables `λ` (the score `z_+(v)` of case (B) is case (P) with `c = 1`). -/
theorem pisotCharacter : MasterCRowOneStatement ∧ CPisotCharacterCaseBStatement :=
  ⟨masterCRowOneStatement_holds, cPisotCharacterCaseB_holds⟩

/-- `c:preperiod-residue`: the count formula for the scores of `c:pisot-character`, with every
integer entry table in case (B), and the congruence for `z_λ` modulo `D`. -/
theorem preperiodResidue : CPreperiodResiduePaperStatement :=
  cPreperiodResiduePaper_holds

/-- `c:rank-reading`: for every modulus `M₁ ≥ 1`, every bound `J` for the translates and all large
`w`, at every marker `l` between `A₃w` and `R`: (a) the rank object of `v + j`, `|j| ≤ J`, has the
high word of `v/c` at the places `≥ l`, and `Y_l` modulo `M₁𝒪` is read from any lift; (b) the integer
`u_l = v − Tr(cβ^lY_l)` satisfies `0 ≤ u_l + j < G_l`, and the rest of the object is the length-`l`
object of rank `u_l + j` from cap one; (c) functions on the torus read `z_G(v)` modulo `D` (for
`M₁ = D`), `z_G(v+j) − z_+(v/c)` and `z_G(v+j) − z_G(v)`. -/
theorem rankReading :
    type_of% @PisotResidues.rank_reading_marker :=
  @PisotResidues.rank_reading_marker

/-- `c:rank-character`: the character bound for rank scores, and the residue-word law. -/
theorem rankCharacter : CRankCharacterStatement ∧ PisotResidues.CRankResidueWordStatement :=
  ⟨cRankCharacterStatement_holds, PisotResidues.crankResidueWord_holds⟩

/-! ## Appendix `pisot.tex`: Ostrowski numeration -/

/-- `c:ostrowski-detection`: circle and two-torus detection, with the Ostrowski expansion. -/
theorem ostrowskiDetection : COst.COstDetection ∧ COst.COstExpansion :=
  ⟨COst.cost_detection, COst.cost_expansion_thm⟩

/-- `c:ostrowski-local`: the four-test local estimate and the general retained-cube bound
`c:ostrowski-lower-bound`. -/
theorem ostrowskiLocal : COst.COstLocalStatement ∧ COst.COstLowerBoundStatement :=
  ⟨COst.costm_local, COst.costl_lowerBound⟩

/-! ## Appendix `pisot.tex`: finite-state orbits and primes -/

/-- `c:finite-state-comparison`: the power estimate and the `o(X)` clause. -/
theorem finiteStateComparison (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (hβ : ∀ m : ℤ, β ≠ m) : CFCmpStatement β ∧ CFCmpQualStatement β :=
  ⟨cfcmp_comparison Barge.weakFiniteness_holds β hP hβ,
    cfcmp_qual_holds Barge.weakFiniteness_holds β hP hβ⟩

/-- `c:finite-state-orbit`: genuine digits (case 1), rank objects (case 2) and regular
trace-address systems (case 3). -/
theorem finiteStateOrbit : CXStmtDigitsTwo ∧ CXStmtRankTwo ∧ CXStmtAddrTwo :=
  ⟨masterCStatement_holds.2.1.1, masterCStatement_holds.2.1.2.2.1,
    masterCStatement_holds.2.1.2.1⟩

/-- `c:finite-state-primes`: the prime limits in the three cases, in the uniform form, with
the literal moduli `M_R = C_{β,c} D₀ N_β^R`. -/
theorem finiteStatePrimes :
    CXStmtDigitsThreeUnif ∧ CXStmtRankThreeUnif ∧ CXStmtAddrThreeUnif ∧
      CFinStatePrimesModulusStatement ∧ CFinStatePrimesModulusLiteralStatement ∧
      CFinStatePrimesModulusRankStatement ∧ CFinStatePrimesModulusAddrStatement :=
  ⟨masterCStatement_holds.2.2.2.1, masterCStatement_holds.2.2.2.2.2.1,
    masterCStatement_holds.2.2.2.2.1, cFinStatePrimesModulus_holds,
    cFinStatePrimesModulusLiteral_holds, cFinStatePrimesModulusRank_holds,
    cFinStatePrimesModulusAddr_holds⟩

/-! ## Appendix `pisot.tex`: quadratic units -/

/-- `c:quadratic-finiteness`, for both norms: finite greedy expansions; the legality rule (every
greedy word is legal, and a finite word is greedy exactly when it is legal); the tiling of the
plane by the lattice translates of the reflected coding rectangles; the coding by legal two-sided
words, with values in the two rectangles, onto, and unique off the countable union `E` of
axis-parallel segments at all heights; for every finite window a refinement of `T` by finitely
many segments whose `δ`-neighbourhood has area `O(δ)`, with constant digits on the remaining boxes;
and the stable projections, a single interval for every digit cell. -/
theorem quadraticFiniteness :
    CQuadFinitenessNegStatement ∧ CQuadFinitenessPosStatement ∧
      CQuadTileLegalityStatement ∧ CQuadTileTilingStatement ∧ CQuadTileCodingStatement ∧
      CQuadTileRefinementStatement ∧ CQuadTileProjectionStatement :=
  ⟨cQuadFinitenessNeg_holds, cQuadFinitenessPos_holds, cQuadRectangleModels_holds⟩

/-- `c:quadratic-reflection`: in both norms `p_{−l}(v) ≡ −σ^l R p_l(v) (mod Γ)` and
`S(v) ≡ v (mod D)`; for positive norm `e_{−i}(v) = e_i(v)`, `S = 2Z − e_0`, and the lowest nonzero
index is `−h` when `h` is the highest. -/
theorem quadraticReflection :
    (type_of% @CQuadData.cquad_pt_reflect) ∧ (type_of% @CQuadData.cquad_reflect) ∧ (type_of% @CQuadData.cquad_S_eq) ∧
      (type_of% @quadraticTerminalDepth) ∧ (type_of% @CQuadData.cquad_S_modD) :=
  ⟨@CQuadData.cquad_pt_reflect, @CQuadData.cquad_reflect, @CQuadData.cquad_S_eq, @quadraticTerminalDepth,
    @CQuadData.cquad_S_modD⟩

/-- `c:quadratic-cube`: the paired quadratic cube for every unit of negative norm. -/
theorem quadraticCube (q : CQuadData) (h : q.σ = -1) : CQNegCubeStatement q :=
  cqn_cube_theorem Barge.weakFiniteness_holds q h

/-- `c:quadratic-local`: the paired local theorem for every unit of negative norm. -/
theorem quadraticLocal (q : CQuadData) (h : q.σ = -1) : CQuadLocalStatement q.β :=
  cqloc_local_of_lowerElim q.isPisot (by rw [q.dimP_eq_two])
    (q.cqloc_lowerElim Barge.weakFiniteness_holds h)

/-- `c:quadratic-sampling`: the paired arithmetic realization for every unit of negative
norm. -/
theorem quadraticSampling (q : CQuadData) (h : q.σ = -1) : CQuadSamplingStatement q.β :=
  q.cqloc_sampling Barge.weakFiniteness_holds h

/-- `c:quadratic-character`: the character bound for `F = Z` and `F = S` in both norms; the
residue-word law of the quadratic scores; for negative norm and `F = S` the main term as the
actual input law modulo `g = (m, a)`; uniformity when `(m, D_F) = 1`. -/
theorem quadraticCharacter :
    CQuadCharacterUncondStatement ∧ PisotResidues.CQuadResidueWordStatement ∧
      CQuadInputLawStatement ∧ CQuadUniformLawStatement :=
  ⟨cQuadCharacterUncondStatement_holds, PisotResidues.cquadResidueWord_holds, cquadInputLaw_holds,
    cquadUniformLaw_holds⟩

/-! ## Appendix `pisot.tex`: complete preperiodic words -/

/-- `c:negative-window`: in case (B) the lower elimination and the local theorem with the
retained window on the negative side, the separation of the opposite-side rows, and the
arithmetic realization. -/
theorem negativeWindow :
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CXFnwLowerElimStatement β) ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CXFnwLocalStatement β) ∧
    CXFnwSepOppStatement ∧
    (∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepN) :=
  ⟨cxfnw_lowerElim_theorem Barge.weakFiniteness_holds,
    cxfnw_local_theorem Barge.weakFiniteness_holds, cxfnwSepOppStatement_holds,
    cxfnb_sampling_neg Barge.weakFiniteness_holds MainTheorems.cSmallCoefficientsStatement_holds
      (cxfnc_boxII_holds MainTheorems.cSmallCoefficientsStatement_holds)⟩

/-- `c:full-shift-coding`: the lengths `M(v)`, `j(v)`, and finite-state closure under fixed
input shifts. -/
theorem fullShiftCoding : CXFscLengthStatement ∧ CXFscShiftCodingStatement :=
  ⟨cxfsc_length_holds, cxfsc_shiftCoding_holds⟩

/-- `c:full-automata`: orbit sums for automata on complete preperiodic words, one-sided and
two-sided. -/
theorem fullAutomata : CXStmtPreTwo ∧ CXStmtTwoSidedPre :=
  ⟨masterCStatement_holds.2.1.2.2.2.2.2.1, masterCStatement_holds.2.1.2.2.2.2.2.2.2.2⟩

/-- `c:ostrowski-automata`: orbit sums and prime limits for automata on Ostrowski digits. -/
theorem ostrowskiAutomata : CXStmtOstTwo ∧ CXStmtOstThreeUnif :=
  ⟨masterCStatement_holds.2.1.2.2.2.1, masterCStatement_holds.2.2.2.2.2.2.1⟩

/-- `c:pisot-morphic`: orbit sums, prime limits, the spectral form, and the irreducible case
for Pisot morphic words. -/
theorem pisotMorphic :
    CPisotMorphicOrbitStatement ∧ CPisotMorphicPrimeStatement ∧
      CPisotMorphicSpectralStatement ∧ CPisotMorphicIrreducibleStatement :=
  ⟨cPisotMorphicOrbit_holds, cPisotMorphicPrime_holds, cPisotMorphicSpectral_holds,
    cPisotMorphicIrreducible_holds⟩

/-! ## Appendix `pisot-laws.tex` -/

/-- `cllt:pllt`: the local limit law for Pisot digit sums along polynomials, and the
replacement of the resonance law. -/
theorem pisotLocalLimit : LocalLaws.PlltStatement ∧ LocalLaws.PlltResonanceReplacementStatement :=
  ⟨LocalLaws.pllt_holds, LocalLaws.plltResonanceReplacement_holds⟩

/-- `cllt:jointlarge`: the mixed character bound, and its last sentence. -/
theorem mixedCharacterBounds :
    LocalLaws.MixedJointLargeStatement ∧ LocalLaws.MixedJointLargeSingleStatement :=
  ⟨LocalLaws.mixedJointLarge_holds, LocalLaws.mixedJointLargeSingle_holds⟩

end GelfondSarnak.MainTheorems.PaperPisot
