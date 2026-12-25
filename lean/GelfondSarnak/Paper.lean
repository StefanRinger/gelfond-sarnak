import GelfondSarnak.Arithmetic.PrimeBounds
import GelfondSarnak.Arithmetic.WeightProgressions
import GelfondSarnak.Arithmetic.WeightTransfer
import GelfondSarnak.ArithmeticTools.LinearMinor
import GelfondSarnak.ArithmeticTools.MasterA
import GelfondSarnak.ArithmeticTools.PrimeMinor
import GelfondSarnak.ArithmeticTools.TwoSlopesScalar
import GelfondSarnak.ArithmeticTools.WeylLog
import GelfondSarnak.Automata.AutomaticProgressions
import GelfondSarnak.Automata.Primitive
import GelfondSarnak.Automata.RationalPolynomialPullback
import GelfondSarnak.Automata.WindowContractionTheorem
import GelfondSarnak.AutomataComparison.PowerComparison
import GelfondSarnak.AutomataComparison.PowerCorollaries
import GelfondSarnak.AutomaticOrbits.CompareFinal
import GelfondSarnak.AutomaticOrbits.Densities.Comparison
import GelfondSarnak.AutomaticOrbits.Densities.NaturalTransfer
import GelfondSarnak.AutomaticOrbits.Densities.PowerSampling
import GelfondSarnak.AutomaticOrbits.Densities.StructuredCells
import GelfondSarnak.AutomaticOrbits.Densities.WeightedCounts
import GelfondSarnak.AutomaticOrbits.Densities.WeightedMeans
import GelfondSarnak.AutomaticOrbits.DilationHolds
import GelfondSarnak.AutomaticOrbits.HighCount
import GelfondSarnak.AutomaticOrbits.MainUnconditional
import GelfondSarnak.AutomaticOrbits.NormalFinal
import GelfondSarnak.AutomaticOrbits.OrbitCylinder
import GelfondSarnak.AutomaticOrbits.OrbitIntConv
import GelfondSarnak.AutomaticOrbits.PrimePrimitive
import GelfondSarnak.Carry.ArcMarginals
import GelfondSarnak.Carry.HaarModels
import GelfondSarnak.Drawing.Lower.Theorem
import GelfondSarnak.Drawing.Upper.Statement
import GelfondSarnak.Foundation.CombinedDefects
import GelfondSarnak.Foundation.CombinedWeights
import GelfondSarnak.Geometry.UpperGrid
import GelfondSarnak.Geometry.UpperTests
import GelfondSarnak.Inverse.Induction
import GelfondSarnak.LocalLaws.BergmanCmp
import GelfondSarnak.LocalLaws.BergmanFinal
import GelfondSarnak.LocalLaws.BergmanRoot
import GelfondSarnak.LocalLaws.BergmanSync
import GelfondSarnak.LocalLaws.BlockCentral
import GelfondSarnak.LocalLaws.BlockCubeFinal
import GelfondSarnak.LocalLaws.BlockExamples
import GelfondSarnak.LocalLaws.BlockModes
import GelfondSarnak.LocalLaws.BlockResultFinal
import GelfondSarnak.LocalLaws.BlockSelD
import GelfondSarnak.LocalLaws.FibAvgBound
import GelfondSarnak.LocalLaws.FibCells
import GelfondSarnak.LocalLaws.FibColorsA
import GelfondSarnak.LocalLaws.FibLoc
import GelfondSarnak.LocalLaws.MixedLLTFinal
import GelfondSarnak.LocalLaws.MixedLawsFinal
import GelfondSarnak.LocalLaws.MixedMinor
import GelfondSarnak.LocalLaws.OstMain
import GelfondSarnak.LocalLaws.OstPeriod
import GelfondSarnak.LocalLaws.OstProblemFive
import GelfondSarnak.LocalLaws.OstWordLog
import GelfondSarnak.LocalLaws.RankMnLaws
import GelfondSarnak.LocalLaws.RankPlltFinal
import GelfondSarnak.LocalLaws.ToolsCentral
import GelfondSarnak.LocalLaws.ToolsCentralLarge
import GelfondSarnak.LocalLaws.ToolsLattice
import GelfondSarnak.LocalLaws.ToolsMarkovEnd
import GelfondSarnak.LocalLaws.ToolsReadoutMain
import GelfondSarnak.LocalLimit.LocalLimitMain
import GelfondSarnak.LocalLimit.NearZero
import GelfondSarnak.LocalLimit.RationalModes
import GelfondSarnak.LocalLimit.SelectedDigits
import GelfondSarnak.MainTheorems.Main
import GelfondSarnak.MainTheorems.PaperInteger
import GelfondSarnak.MainTheorems.PaperMorphicSpectral
import GelfondSarnak.MainTheorems.PaperMorphicSpectral.Components
import GelfondSarnak.MainTheorems.PaperMorphicSpectral.ShortAverages
import GelfondSarnak.MainTheorems.PaperPisot
import GelfondSarnak.MainTheorems.PaperSteps
import GelfondSarnak.MainTheorems.SmallCoefficients
import GelfondSarnak.Morphic.ActiveGaps
import GelfondSarnak.Morphic.ModulusProof
import GelfondSarnak.Morphic.PrimeTransfer
import GelfondSarnak.MorphicSystems.CylinderLengths
import GelfondSarnak.MorphicSystems.ErasureFull
import GelfondSarnak.MorphicSystems.SpectralTransportFull
import GelfondSarnak.MorphicSystems.TwoSidedMain
import GelfondSarnak.MorphicSystems.Unconditional
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Main
import GelfondSarnak.PisotNumeration.CAperKatai
import GelfondSarnak.PisotNumeration.COstCDirMain
import GelfondSarnak.PisotNumeration.COstKRed
import GelfondSarnak.PisotNumeration.COstSFinal
import GelfondSarnak.PisotNumeration.COstXMain
import GelfondSarnak.PisotNumeration.CPrimMeans
import GelfondSarnak.PisotNumeration.CTermRayTori
import GelfondSarnak.PisotNumeration.CTermTableModes
import GelfondSarnak.PisotNumeration.CUpUTreeBody
import GelfondSarnak.PisotResidues.OstFull
import GelfondSarnak.PisotResidues.ResOrbOst
import GelfondSarnak.PisotResidues.ResPisotLaw
import GelfondSarnak.PisotResidues.ResResonance
import GelfondSarnak.PisotResidues.Zeckendorf
import GelfondSarnak.Power.FinitePowerCounting
import GelfondSarnak.Power.OriginalShiftedPowerCounting
import GelfondSarnak.Power.PowerGlobalConclusion
import GelfondSarnak.Power.RetainedArcCounting
import GelfondSarnak.SharpMaximal.Sharp
import GelfondSarnak.Spectral.ExpandingScalarStrictness
import GelfondSarnak.Spectral.OrderedLists
import GelfondSarnak.SpectralGap.GapMain
import GelfondSarnak.SpectralGap.MasterE
import GelfondSarnak.SpectralGap.WitMain
import GelfondSarnak.SpectralGap.WitRadius
import GelfondSarnak.SpectralWords.Degree
import GelfondSarnak.SpectralWords.Extras
import GelfondSarnak.SpectralWords.Line
import GelfondSarnak.SpectralWords.Nonunit
import GelfondSarnak.SpectralWords.WordTransfer
import GelfondSarnak.Stability.WindowStability
import GelfondSarnak.Supplements.GrowingModuli
import GelfondSarnak.Supplements.PowerCylinders
import GelfondSarnak.Supplements.PowerPhaseSingle
import GelfondSarnak.Targets.Theorems
import GelfondSarnak.Transfer.AllInputsWindowTransfer
import GelfondSarnak.Transfer.PolynomialWordCount

/-! # The statements of the paper

Each declaration below refers to one numbered statement of the paper, with its label and
number, in the order of the paper. The last five declarations refer to statements in the text. The
declarations are abbreviations for the proved theorems, so `#check` shows the full formal
statement. The appendix on the formalization contains the same list.
-/

noncomputable section
namespace GelfondSarnak.Paper

/-- `master:A`, Theorem A. -/
abbrev masterA := (@GelfondSarnak.ArithmeticTools.masterAStatement_holds)

/-- `master:B`, Theorem B. -/
abbrev masterB := (@GelfondSarnak.PaperInteger.jointWords)

/-- `b:mb-class`, Lemma 3.2. Stated for every L > 0 and all k | L (paper: L = lcm k_i, zero
frequencies at missing k); explicit constant C = 2^{L+1} u^L (mergingConstant), D = digitDefect;
activity: 0 < carryDefect of the combined weight iff some ||(u^k-1) theta_k|| > 0. -/
abbrev dependentBases := (And.intro (@GelfondSarnak.combined_digitCharacter) (And.intro (@GelfondSarnak.original_defect_le_combined) (@GelfondSarnak.combined_carryDefect_pos_iff)))

/-- `b:digital-estimate`, Theorem 3.3. -/
abbrev digitalEstimate := (And.intro (@GelfondSarnak.MainTheorems.digitalEstimateTheorem) (@GelfondSarnak.MainTheorems.digitalEstimateTheorem_coefficientUniform))

/-- `b:thm-all-moduli`, Theorem 3.4. -/
abbrev allModuli := (@GelfondSarnak.PowerTransfer.allInputs_allModuliConclusion)

/-- `b:cor-digit-normality`, Corollary 3.5. -/
abbrev digitSumNormality := (@GelfondSarnak.PaperInteger.digitSumNormality)

/-- `b:cons-few-words`, Lemma 3.6. Also valid for degree 0; words in ZMod modulus with modulus >= 2
and length >= 1. -/
abbrev fewWords := (@GelfondSarnak.Transfer.polynomialResidueWordFinset_card_le)

/-- `b:cor-growing-moduli`, Corollary 3.7. -/
abbrev growingModuli := (@GelfondSarnak.Supplements.growingModuliStatement_holds)

/-- `b:rudin-shapiro`, Corollary 3.8. -/
abbrev rudinShapiro := (And.intro (@GelfondSarnak.AutomataComparison.allInputs_rudinShapiro_word_power_saving) (@GelfondSarnak.AutomataComparison.allInputs_rudinShapiro_word_frequencies))

/-- `b:thm-llt-statement`, Theorem 3.9. -/
abbrev digitLocalLimit := (@GelfondSarnak.LocalLimit.integerDigitLocalLimit)

/-- `thm:automatic-orbit`, Theorem 3.11. -/
abbrev automaticOrbit := (@GelfondSarnak.PaperInteger.automaticOrbitTuple)

/-- `cor:automatic-rate`, Corollary 3.12. -/
abbrev automaticRate := (@GelfondSarnak.PaperInteger.automaticRateTuple)

/-- `thm:automatic-prime`, Theorem 3.13. -/
abbrev automaticPrime := (And.intro (@GelfondSarnak.AutomaticOrbits.automaticPrime_holds) (@GelfondSarnak.AutomaticOrbits.autPrimitiveCylMeans_holds))

/-- `cor:automatic-prime-rate`, Corollary 3.14. -/
abbrev automaticPrimeRate := (@GelfondSarnak.AutomaticOrbits.automaticPrimeRate_holds)

/-- `b:aperiodic-orbit`, Theorem 3.15. -/
abbrev aperiodicOrbit := (@GelfondSarnak.PaperInteger.aperiodicOrbit)

/-- `cor:adm-densities`, Corollary 3.17. -/
abbrev admissibleDensities := (@GelfondSarnak.AutomaticOrbits.Densities.automatic_power_densities_full)

/-- `master:C`, Theorem C. -/
abbrev masterC := (@GelfondSarnak.MainTheorems.PaperPisot.masterC)

/-- `c:multinacci`, Corollary 4.1. -/
abbrev multinacciDigits := (@GelfondSarnak.LocalLaws.cMultinacci_holds)

/-- `a:markov-moments`, Lemma 4.2. -/
abbrev markovMoments := (@GelfondSarnak.LocalLaws.markovMomentsNonempty_holds)

/-- `a:central-comparison`, Lemma 4.3. -/
abbrev centralComparison := (And.intro (@GelfondSarnak.LocalLaws.centralComparison_holds) (And.intro (@GelfondSarnak.LocalLaws.centralComparisonConsequence_holds) (@GelfondSarnak.LocalLaws.centralComparisonDirectional_holds)))

/-- `a:lattice-inversion`, Lemma 4.4. -/
abbrev latticeInversion := (@GelfondSarnak.LocalLaws.latticeInversion_holds)

/-- `c:primitive-means`, Lemma 4.5. -/
abbrev primitiveProgressionMeans := (@GelfondSarnak.PisotNumeration.primitive_progression_means)

/-- `c:trace-address`, Theorem 4.6. -/
abbrev traceAddress := (@GelfondSarnak.MainTheorems.PaperPisot.traceAddress)

/-- `master:D`, Theorem D. -/
abbrev masterD := (@GelfondSarnak.MorphicSystems.masterD_holds)

/-- `d:block`, Theorem 5.1. -/
abbrev blockOrthogonality := (@GelfondSarnak.MorphicSystems.block_holds)

/-- `d:mobius`, Corollary 5.2. -/
abbrev moebiusLiouville := (@GelfondSarnak.MorphicSystems.mobius_holds)

/-- `d:moving-windows`, Corollary 5.3. -/
abbrev movingWindows := (@GelfondSarnak.MorphicSystems.movingWindows_holds)

/-- `cor:momo-models`, Corollary 5.4. -/
abbrev momoModels := (@GelfondSarnak.UniqueErgodicModels.uniquelyErgodicModels_holds)

/-- `d:erasure`, Lemma 5.5. -/
abbrev erasure := (@GelfondSarnak.MorphicSystems.erasure_holds)

/-- `d:cylinder-recoding`, Lemma 5.6. -/
abbrev cylinderRecoding := (@GelfondSarnak.MorphicSystems.cylinderRecodingFull_holds)

/-- `d:spectral-transport`, Lemma 5.7. The transformation need not be invertible; pullback to a
factor is stated in both directions. -/
abbrev spectralTransport := (@GelfondSarnak.MorphicSystems.spectralTransportFull_holds)

/-- `master:E`, Theorem E. -/
abbrev masterE := (@GelfondSarnak.MainTheorems.MorphicSpectral.strictMoments_singularSpectra)

/-- `e:ordered`, Lemma 6.1. -/
abbrev orderedLists := (@GelfondSarnak.Spectral.orderedLists_nonneg_probability)

/-- `e:degree`, Proposition 6.2. -/
abbrev degreeObstruction := (@GelfondSarnak.SpectralWords.degreeStatement_holds)

/-- `e:nonunit-zero-test`, Lemma 6.3. -/
abbrev zeroTest := (@GelfondSarnak.Spectral.witNonunit_case)

/-- `e:irreducible-nonunit`, Corollary 6.4. -/
abbrev irreducibleNonunit := (@GelfondSarnak.SpectralWords.irreducibleNonunitStatement_holds)

/-- `e:two-tile-cover`, Lemma 6.5. For every K such that all words of level K are longer than H;
empty letter outputs are allowed; the two further words are the two ends. -/
abbrev factorDecomposition := (@GelfondSarnak.MainTheorems.Steps.factorDecomposition)

/-- `e:word-transfer`, Proposition 6.6. -/
abbrev wordTransfer := (@GelfondSarnak.SpectralWords.wordTransferStatement_holds)

/-- `e:maximal-second-sharp`, Corollary 6.7. -/
abbrev maximalSecondSharp := (@GelfondSarnak.SharpMaximal.maximalSecondSharpCorollary_holds)

/-- `e:carrier`, Proposition 6.8. -/
abbrev commonCarrier := (@GelfondSarnak.SpectralWords.carrierStatement_holds)

/-- `a:tent`, Lemma A.1. -/
abbrev tent := (@GelfondSarnak.MainTheorems.Steps.tent)

/-- `a:readout-smoothing`, Lemma A.2. -/
abbrev readoutSmoothing := (And.intro (@GelfondSarnak.LocalLaws.readoutSmoothing_holds) (@GelfondSarnak.LocalLaws.readoutProduct_holds))

/-- `a:grid-stability`, Lemma A.3. -/
abbrev gridStability := (And.intro (@GelfondSarnak.Stability.window_stability) (@GelfondSarnak.Stability.window_stability_translated))

/-- `a:glob-divisor-moments`, Lemma A.4. -/
abbrev divisorMoments := (@GelfondSarnak.PaperInteger.divisorMoments)

/-- `a:glob-prime-bounds`, Lemma A.5. -/
abbrev primeBounds := (@GelfondSarnak.Arithmetic.elementaryPrimeBounds)

/-- `a:l2-bilinear`, Lemma A.6. The cutoff I is an arbitrary set of integers and |f| <= 1 is not
used; rows and columns are the integers in [M,2M) and [Y,2Y); the hypothesis is stated for the
actual cutoff sets J(m1,m2) = {n : m1 n in I, m2 n in I}. -/
abbrev l2Bilinear := (@GelfondSarnak.PaperInteger.l2Bilinear)

/-- `a:weight-transfer`, Proposition A.7. -/
abbrev weightTransfer := (And.intro (@GelfondSarnak.Arithmetic.common_weight_transfer) (@GelfondSarnak.Arithmetic.common_weight_transfer_progressions))

/-- `a:weyl-inverse`, Lemma A.8. -/
abbrev weylInverse := (@GelfondSarnak.simultaneous_inverse)

/-- `a:classical-rational-sum`, Lemma A.9. -/
abbrev rationalApproximationSum := (@GelfondSarnak.PaperInteger.rationalApproximationSum)

/-- `a:classical-weyl-log`, Lemma A.10. -/
abbrev weylLog := (@GelfondSarnak.ArithmeticTools.classicalWeylLogStatement_holds)

/-- `a:classical-prime-minor-leading`, Lemma A.11. -/
abbrev primeMinorLeading := (@GelfondSarnak.ArithmeticTools.classicalPrimeMinorLeadingStatement_holds)

/-- `a:grh-progression`, Lemma A.12. -/
abbrev grhProgression := (@GelfondSarnak.MainTheorems.progressionEstimate)

/-- `a:prime-transfer`, Lemma A.13. -/
abbrev primeTransfer := (@GelfondSarnak.Morphic.prime_transfer)

/-- `a:katai`, Lemma A.14. -/
abbrev katai := (@GelfondSarnak.PisotNumeration.caper_katai)

/-- `a:linear-minor`, Lemma A.15. -/
abbrev linearMinor := (@GelfondSarnak.ArithmeticTools.linearMinorStatement_holds)

/-- `a:polynomial-twist`, Theorem A.16. -/
abbrev polynomialTwist := (@GelfondSarnak.MainTheorems.polynomialTwistEstimate)

/-- `ccost:pair-transfer`, Lemma A.17. -/
abbrev pairTransfer := (@GelfondSarnak.MainTheorems.PaperPisot.pairTransfer)

/-- `ccost:aperiodic-phase`, Lemma A.18. -/
abbrev aperiodicPhase := (@GelfondSarnak.MainTheorems.PaperPisot.aperiodicPhase)

/-- `ccost:fold`, Lemma A.19. -/
abbrev quadraticFold := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticFold)

/-- `b:local-window`, Theorem B.1. -/
abbrev localWindow := (@GelfondSarnak.localWindowTheorem)

/-- `b:sp-upperdraw`, Lemma B.2. -/
abbrev upperDraw := (@GelfondSarnak.Drawing.upper_draw)

/-- `b:sp-lowerdraw`, Lemma B.3. -/
abbrev lowerDraw := (@GelfondSarnak.Drawing.lower_draw)

/-- `b:lem-randomoffsets`, Lemma B.4. Circle and finite-grid versions plus the arc criterion ('It
suffices', constant 2C). Stronger: only q^k | Q is needed, a = n+1 for every n >= 0, any index
j0 may carry the active weight; constant C exp(3 carryRate/8) depends only on n, s, q, w^(0);
zeta = carrySavingExponent = 3g/(8b log q). -/
abbrev randomOffsets := (And.intro (@GelfondSarnak.randomOffsetPowerSaving_circle) (And.intro (@GelfondSarnak.randomOffsetPowerSaving_grid) (@GelfondSarnak.originalMarginalBound_of_arcBound)))

/-- `b:mb-upper`, Lemma B.5. -/
abbrev upperTests := (And.intro (@GelfondSarnak.TestGeometry.eventual_typeI_upper_tests) (And.intro (@GelfondSarnak.TestGeometry.eventual_typeII_grid_upper_failure) (@GelfondSarnak.TestGeometry.actual_upper_tests_of_not_failure)))

/-- `b:sp-analytic`, Lemma B.6. -/
abbrev nearIntegerCounting := (And.intro (@GelfondSarnak.PowerTransfer.eventually_finitePower_near_integer_count) (And.intro (@GelfondSarnak.PowerTransfer.eventually_original_shifted_power_near_integer_count) (@GelfondSarnak.PowerTransfer.eventually_originalRetainedPower_arc_count)))

/-- `b:thm-window-transfer`, Proposition B.8. 'Verified configurations' spelled out as
WindowPreparation (templates, four tests, translations, exceptional pair sets); the retained-
window hypothesis is required only on finite probability spaces. -/
abbrev windowTransfer := (@GelfondSarnak.Transfer.windowTransfer_allInputs)

/-- `b:power-phase-single`, Lemma B.9. -/
abbrev powerPhaseSingle := (@GelfondSarnak.Supplements.powerPhaseSingleStatement_holds)

/-- `b:power-phase-cylinders`, Corollary B.10. -/
abbrev powerPhaseCylinders := (@GelfondSarnak.Supplements.powerCylindersCorollaryStatement_holds)

/-- `b:local-limit-rational-modes`, Lemma B.11. Every M with d | M instead of M = g! lcm(d, q-1);
explicit constant 2; large N. -/
abbrev rationalModes := (@GelfondSarnak.LocalLimit.rational_mode_bound)

/-- `b:local-limit-selected-digits`, Lemma B.12. Every M with d | M; explicit constant 1. -/
abbrev selectedDigits := (@GelfondSarnak.LocalLimit.selected_digits_estimate)

/-- `b:local-limit-near-zero`, Lemma B.13. Every M with d | M. -/
abbrev nearZero := (@GelfondSarnak.LocalLimit.near_zero_char_estimate)

/-- `b:two-slopes`, Lemma B.14. -/
abbrev twoSlopes := (@GelfondSarnak.ArithmeticTools.twoSlopesStatement_holds)

/-- `b:finite-window`, Lemma B.15. Also the degenerate case a = 1 (n = 0); circle and grid via any
Haar model; constants uniform in entering and exiting pairs and conjugations. -/
abbrev finiteWindow := (@GelfondSarnak.Automata.finite_state_window_contraction)

/-- `b:aut-comparison`, Theorem B.16. -/
abbrev automaticComparison := (And.intro (@GelfondSarnak.AutomataComparison.allInputs_automaticComparisonConclusion) (@GelfondSarnak.PaperInteger.automaticWordCounts))

/-- `b:aut-progressions`, Corollary B.17. -/
abbrev automaticProgressions := (@GelfondSarnak.Automata.ResetFrame.automatic_progressions)

/-- `b:automatic-normality`, Theorem B.18. -/
abbrev automaticNormality := (@GelfondSarnak.AutomaticOrbits.automaticNormalityStatement_holds)

/-- `b:adm-absorb`, Lemma B.19. -/
abbrev admissibleAbsorb := (@GelfondSarnak.AutomaticOrbits.Densities.image_of_reset_occurrence)

/-- `b:adm-cells`, Lemma B.20. -/
abbrev digitCells := (And.intro (@GelfondSarnak.AutomaticOrbits.Densities.structuredMass_eq_cellMass) (@GelfondSarnak.AutomaticOrbits.Densities.nonminimal_proportion_tendsto))

/-- `b:adm-samplings`, Lemma B.21. -/
abbrev regularSamplings := (And.intro (@GelfondSarnak.AutomaticOrbits.Densities.integer_powers_regular) (And.intro (@GelfondSarnak.AutomaticOrbits.Densities.prime_powers_regular) (And.intro (@GelfondSarnak.AutomaticOrbits.Densities.letterDefect_mean_zero_powers) (And.intro (@GelfondSarnak.AutomaticOrbits.Densities.letterDefect_mean_zero_prime_powers) (@GelfondSarnak.AutomaticOrbits.Densities.letterDefect_mean_zero)))))

/-- `b:adm-transfer`, Lemma B.22. For every function with values in [0,1] that is approximated by
functions of digit cells, and every regular sampling; the second component gives the hypothesis
for the structured mass. -/
abbrev meanTransfer := (And.intro (@GelfondSarnak.AutomaticOrbits.Densities.natural_comparison) (@GelfondSarnak.AutomaticOrbits.Densities.structuredMass_digitCellApproximable))

/-- `b:adm-weights`, Lemma B.23. No boundedness is needed. -/
abbrev weightedMeans := (@GelfondSarnak.AutomaticOrbits.Densities.mean_tendsto_iff_powerWeight_mean)

/-- `b:aut-primitive-means`, Lemma B.24. -/
abbrev primitiveMeans := (@GelfondSarnak.Automata.Automaton.PrimitivePresentation.progression_means)

/-- `b:z1-cells`, Lemma B.25. -/
abbrev cellSubstitution := (@GelfondSarnak.PaperInteger.centredCellSubstitution)

/-- `b:z1-comparison`, Proposition B.26. -/
abbrev translatedComparison := (@GelfondSarnak.AutomaticOrbits.zOneComparison_holds)

/-- `b:prime-power-root-count`, Lemma B.27. -/
abbrev primePowerRoots := (@GelfondSarnak.MainTheorems.Steps.primePowerRoots)

/-- `b:z1-pull`, Lemma B.28. -/
abbrev lowPullback := (@GelfondSarnak.Automata.rational_polynomial_shifted_pullback)

/-- `b:z1-high`, Lemma B.29. -/
abbrev highCount := (@GelfondSarnak.AutomaticOrbits.zOneHigh_holds)

/-- `b:integer-conversion`, Lemma B.30. -/
abbrev integerConversion := (@GelfondSarnak.AutomaticOrbits.integerConversion_holds)

/-- `b:z1-cylinder`, Lemma B.31. -/
abbrev longCylinder := (@GelfondSarnak.AutomaticOrbits.zOneCylinder_holds)

/-- `b:z1-one-a`, Theorem B.32. -/
abbrev strongMultiplicative := (@GelfondSarnak.AutomaticOrbits.zOneOneA_holds)

/-- `b:fixed-dilation-correlation`, Proposition B.33. -/
abbrev fixedDilation := (@GelfondSarnak.AutomaticOrbits.fixedDilationCorrelation_holds)

/-- `b:rational-affine`, Corollary B.34. -/
abbrev rationalAffine := (@GelfondSarnak.PaperInteger.rationalAffineWords)

/-- `c:cap-reset`, Lemma C.1. -/
abbrev capReset := (@GelfondSarnak.MainTheorems.PaperPisot.capReset)

/-- `c:simultaneous-finiteness`, Lemma C.2. -/
abbrev simultaneousFiniteness := (@GelfondSarnak.MainTheorems.PaperPisot.simultaneousFiniteness)

/-- `c:solenoid-code`, Lemma C.3. -/
abbrev solenoidCode := (@GelfondSarnak.MainTheorems.PaperPisot.solenoidCode)

/-- `c:marker`, Lemma C.4. -/
abbrev torusMarker := (@GelfondSarnak.MainTheorems.PaperPisot.torusMarker)

/-- `c:separated-trials`, Lemma C.5. -/
abbrev separatedTrials := (@GelfondSarnak.MainTheorems.PaperPisot.separatedTrials)

/-- `c:window-reading`, Lemma C.6. -/
abbrev windowReading := (@GelfondSarnak.MainTheorems.PaperPisot.windowReading)

/-- `c:carry-ideal`, Lemma C.7. -/
abbrev carryIdeal := (@GelfondSarnak.MainTheorems.PaperPisot.carryIdeal)

/-- `c:cube`, Theorem C.8. -/
abbrev pisotCube := (@GelfondSarnak.MainTheorems.PaperPisot.pisotCube)

/-- `c:frame-quotient`, Lemma C.9. -/
abbrev frameQuotient := (@GelfondSarnak.MainTheorems.PaperPisot.frameQuotient)

/-- `c:frame-projection`, Lemma C.10. -/
abbrev frameProjection := (@GelfondSarnak.MainTheorems.PaperPisot.frameProjection)

/-- `c:contact-edges`, Lemma C.11. -/
abbrev contactEdges := (@GelfondSarnak.MainTheorems.PaperPisot.contactCertificates)

/-- `c:matrix-cube`, Theorem C.12. -/
abbrev matrixCube := (@GelfondSarnak.MainTheorems.PaperPisot.matrixCube)

/-- `c:quotient-lift`, Lemma C.13. For every modulus D_0 >= 1, not only the order of Xi(1). -/
abbrev quotientLift := (@GelfondSarnak.MainTheorems.PaperPisot.quotientLift)

/-- `c:finite-tail`, Lemma C.14. -/
abbrev finiteTail := (@GelfondSarnak.MainTheorems.PaperPisot.finiteTail)

/-- `c:marker-failure`, Lemma C.15. -/
abbrev markerFailure := (@GelfondSarnak.MainTheorems.PaperPisot.markerFailure)

/-- `c:ray-tori`, Lemma C.16. -/
abbrev rayTori := (@GelfondSarnak.PisotNumeration.cTermRayTori_holds)

/-- `c:table-modes`, Lemma C.17. -/
abbrev tableModes := (@GelfondSarnak.PisotNumeration.cTermTableModes_holds)

/-- `c:upper-tree`, Lemma C.18. -/
abbrev upperTree := (@GelfondSarnak.PisotNumeration.upperTree_holds)

/-- `c:small-coefficients`, Lemma C.19. -/
abbrev smallCoefficients := (@GelfondSarnak.MainTheorems.cSmallCoefficientsStatement_holds)

/-- `c:pisot-separation`, Lemma C.20. -/
abbrev pisotSeparation := (@GelfondSarnak.MainTheorems.PaperPisot.pisotSeparation)

/-- `c:pisot-lower-elimination`, Lemma C.21. -/
abbrev pisotLowerElimination := (@GelfondSarnak.MainTheorems.PaperPisot.pisotLowerElimination)

/-- `c:pisot-local`, Theorem C.22. -/
abbrev pisotLocal := (@GelfondSarnak.MainTheorems.PaperPisot.pisotLocal)

/-- `c:preperiod-entry`, Lemma C.23. -/
abbrev preperiodEntry := (@GelfondSarnak.MainTheorems.PaperPisot.preperiodEntry)

/-- `c:arithmetic-sampling`, Proposition C.24. -/
abbrev arithmeticSampling := (@GelfondSarnak.MainTheorems.PaperPisot.arithmeticSampling)

/-- `c:pisot-character`, Theorem C.25. -/
abbrev pisotCharacter := (@GelfondSarnak.MainTheorems.PaperPisot.pisotCharacter)

/-- `c:preperiod-residue`, Corollary C.26. -/
abbrev preperiodResidue := (@GelfondSarnak.MainTheorems.PaperPisot.preperiodResidue)

/-- `c:pisot-resonance`, Proposition C.27. -/
abbrev pisotResonance := (@GelfondSarnak.PisotResidues.cpisotResonance_holds)

/-- `c:rank-reading`, Lemma C.28. -/
abbrev rankReading := (@GelfondSarnak.MainTheorems.PaperPisot.rankReading)

/-- `c:rank-character`, Theorem C.29. -/
abbrev rankCharacter := (@GelfondSarnak.MainTheorems.PaperPisot.rankCharacter)

/-- `c:rank-resonance`, Proposition C.30. -/
abbrev rankResonance := (@GelfondSarnak.PisotResidues.crankResonance_holds)

/-- `c:ostrowski-detection`, Lemma C.31. -/
abbrev ostrowskiDetection := (@GelfondSarnak.MainTheorems.PaperPisot.ostrowskiDetection)

/-- `c:ostrowski-cube`, Lemma C.32. -/
abbrev ostrowskiCube := (@GelfondSarnak.PisotNumeration.COst.costk_cube)

/-- `c:ostrowski-directions`, Lemma C.33. The probability measure is realized as the uniform measure
on a finite set. -/
abbrev ostrowskiDirections := (@GelfondSarnak.PisotNumeration.COst.costc_directions)

/-- `c:ostrowski-local`, Theorem C.34. -/
abbrev ostrowskiLocal := (@GelfondSarnak.MainTheorems.PaperPisot.ostrowskiLocal)

/-- `c:ostrowski-sampling`, Proposition C.35. -/
abbrev ostrowskiSampling := (@GelfondSarnak.PisotNumeration.COst.costs_sampling)

/-- `c:ostrowski-character`, Theorem C.36. -/
abbrev ostrowskiCharacter := (@GelfondSarnak.PisotNumeration.ostrowskiCharacter_holds)

/-- `c:ostrowski-resonance`, Proposition C.37. -/
abbrev ostrowskiResonance := (@GelfondSarnak.PisotResidues.costResonanceFull_holds)

/-- `c:residue-orbits`, Theorem C.39. -/
abbrev residueOrbits := (@GelfondSarnak.PisotResidues.cresidueOrbits_holds)

/-- `c:finite-state-comparison`, Proposition C.40. -/
abbrev finiteStateComparison := (@GelfondSarnak.MainTheorems.PaperPisot.finiteStateComparison)

/-- `c:finite-state-orbit`, Theorem C.41. -/
abbrev finiteStateOrbit := (@GelfondSarnak.MainTheorems.PaperPisot.finiteStateOrbit)

/-- `c:finite-state-primes`, Theorem C.42. -/
abbrev finiteStatePrimes := (@GelfondSarnak.MainTheorems.PaperPisot.finiteStatePrimes)

/-- `c:quadratic-finiteness`, Lemma C.43. Every point of the plane has a legal coding, and the
stable projection of every digit cell of a fixed window is a single interval. -/
abbrev quadraticFiniteness := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticFiniteness)

/-- `c:quadratic-reflection`, Lemma C.44. -/
abbrev quadraticReflection := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticReflection)

/-- `c:quadratic-cube`, Lemma C.45. -/
abbrev quadraticCube := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticCube)

/-- `c:quadratic-local`, Proposition C.46. -/
abbrev quadraticLocal := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticLocal)

/-- `c:quadratic-sampling`, Proposition C.47. -/
abbrev quadraticSampling := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticSampling)

/-- `c:quadratic-character`, Theorem C.48. -/
abbrev quadraticCharacter := (@GelfondSarnak.MainTheorems.PaperPisot.quadraticCharacter)

/-- `c:negative-window`, Lemma C.49. -/
abbrev negativeWindow := (@GelfondSarnak.MainTheorems.PaperPisot.negativeWindow)

/-- `c:full-shift-coding`, Lemma C.50. -/
abbrev fullShiftCoding := (@GelfondSarnak.MainTheorems.PaperPisot.fullShiftCoding)

/-- `c:full-automata`, Theorem C.51. -/
abbrev fullAutomata := (@GelfondSarnak.MainTheorems.PaperPisot.fullAutomata)

/-- `c:ostrowski-automata`, Corollary C.52. -/
abbrev ostrowskiAutomata := (@GelfondSarnak.MainTheorems.PaperPisot.ostrowskiAutomata)

/-- `c:pisot-morphic`, Corollary C.53. -/
abbrev pisotMorphic := (@GelfondSarnak.MainTheorems.PaperPisot.pisotMorphic)

/-- `c:zeckendorf-prime-letters`, Corollary C.54. -/
abbrev zeckendorfPrimeLetters := (@GelfondSarnak.PisotResidues.czeckendorfPrimeLetters_holds)

/-- `c:quadratic-resonance`, Corollary C.55. -/
abbrev quadraticResonance := (@GelfondSarnak.PisotResidues.cquadResonance_holds)

/-- `cllt:pllt`, Theorem D.1. -/
abbrev pisotLocalLimit := (@GelfondSarnak.MainTheorems.PaperPisot.pisotLocalLimit)

/-- `cllt:multinacci`, Corollary D.2. -/
abbrev multinacciLocalLimit := (@GelfondSarnak.LocalLaws.clltMultinacci_holds)

/-- `cllt:o-llt`, Theorem D.3. -/
abbrev ostrowskiLocalLimit := (@GelfondSarnak.LocalLaws.ostLocalLimit_holds)

/-- `cllt:o-mgf`, Lemma D.4. -/
abbrev ostrowskiWordMoments := (@GelfondSarnak.LocalLaws.ostWordMoments_holds)

/-- `cllt:fibonacci-cells`, Lemma D.5. Sup norm, topological interior, and explicit additional facts
about the cells. -/
abbrev fibonacciCells := (@GelfondSarnak.LocalLaws.fibCellsStatement_holds)

/-- `cllt:fibonacci-localization`, Lemma D.6. Sup-norm neighbourhoods. -/
abbrev fibonacciLocalization := (@GelfondSarnak.LocalLaws.fibLocalizationStatement_holds)

/-- `cllt:fibonacci-colors`, Lemma D.7. -/
abbrev finiteExpansions := (And.intro (@GelfondSarnak.LocalLaws.fibColorsExpansion_holds) (@GelfondSarnak.LocalLaws.fibc_unique))

/-- `cllt:fibonacci-block-averaging`, Lemma D.8. -/
abbrev fibonacciBlockAveraging := (@GelfondSarnak.LocalLaws.fibBlockAveraging_holds)

/-- `cllt:blockresult`, Theorem D.9. -/
abbrev blockScores := (@GelfondSarnak.LocalLaws.blockResult_holds)

/-- `cllt:blockcube`, Lemma D.10. -/
abbrev blockCube := (@GelfondSarnak.LocalLaws.blockCube_holds)

/-- `cllt:blockmodeslemma`, Lemma D.11. -/
abbrev quadraticPolynomialModes := (@GelfondSarnak.LocalLaws.blockModes_holds)

/-- `cllt:blockselected`, Lemma D.12. The prescribed words need not be legal and no span condition
is assumed. -/
abbrev selectedBlocks := (@GelfondSarnak.LocalLaws.blockSelected_holds)

/-- `cllt:blockcentral`, Lemma D.13. No span condition is assumed. -/
abbrev blockCentral := (@GelfondSarnak.LocalLaws.blockCentral_holds)

/-- `cllt:jointLLT`, Theorem D.14. -/
abbrev jointLocalLimit := (@GelfondSarnak.LocalLaws.mixedJointLLT_holds)

/-- `cllt:jointlarge`, Theorem D.15. -/
abbrev mixedCharacterBounds := (@GelfondSarnak.MainTheorems.PaperPisot.mixedCharacterBounds)

/-- `cllt:jointwords`, Corollary D.16. -/
abbrev mixedJointWords := (@GelfondSarnak.LocalLaws.mixedJointWords_holds)

/-- `cllt:sparse`, Lemma D.17. -/
abbrev nearCancellation := (@GelfondSarnak.LocalLaws.mixedSparse_holds)

/-- `cllt:jointminor`, Lemma D.18. -/
abbrev arithmeticModes := (@GelfondSarnak.LocalLaws.mixedArithmeticModes_holds)

/-- `cllt:jointmom`, Lemma D.19. -/
abbrev mixedMoments := (@GelfondSarnak.LocalLaws.mixedMoments_holds)

/-- `cllt:bg`, Theorem D.20. -/
abbrev bergmanDigits := (@GelfondSarnak.LocalLaws.bergmanDigits_holds)

/-- `cllt:bgsync`, Lemma D.21. -/
abbrev bergmanSync := (@GelfondSarnak.LocalLaws.bergmanSync_holds)

/-- `cllt:bgcompare`, Lemma D.22. -/
abbrev bergmanCompare := (@GelfondSarnak.LocalLaws.bergmanCompare_holds)

/-- `d:dominant-component`, Lemma E.1. -/
abbrev dominantComponent := (@GelfondSarnak.MainTheorems.MorphicSpectral.dominantComponent)

/-- `d:bounded-components`, Lemma E.2. -/
abbrev boundedComponents := (@GelfondSarnak.MainTheorems.MorphicSpectral.boundedComponents)

/-- `d:tile-frequencies`, Proposition E.3. -/
abbrev tileFrequencies := (@GelfondSarnak.MainTheorems.MorphicSpectral.tileFrequencies)

/-- `d:tile-centres`, Lemma E.4. -/
abbrev tileCentres := (@GelfondSarnak.MainTheorems.MorphicSpectral.tileCentres)

/-- `d:same-component`, Theorem E.5. -/
abbrev sameComponent := (@GelfondSarnak.MainTheorems.MorphicSpectral.sameComponent)

/-- `d:return-space`, Lemma E.6. -/
abbrev returnSpace := (@GelfondSarnak.MainTheorems.MorphicSpectral.returnSpace_classes)

/-- `d:translation-configurations`, Proposition E.7. -/
abbrev translationConfigurations := (@GelfondSarnak.MainTheorems.MorphicSpectral.translationConfigurations)

/-- `d:prefix-graphs`, Lemma E.8. -/
abbrev prefixGraphs := (@GelfondSarnak.MainTheorems.MorphicSpectral.prefixGraphs)

/-- `d:local-modulus`, Lemma E.9. -/
abbrev localModulus := (@GelfondSarnak.Morphic.localModulus_holds)

/-- `d:neutral-diameters`, Lemma E.10. -/
abbrev neutralDiameters := (@GelfondSarnak.MainTheorems.MorphicSpectral.neutralDiameters)

/-- `d:neutral-multidepth`, Lemma E.11. -/
abbrev neutralMultidepth := (@GelfondSarnak.MainTheorems.MorphicSpectral.neutralMultidepth)

/-- `d:active-gaps`, Lemma E.12. -/
abbrev activeGaps := (@GelfondSarnak.Morphic.MorphicPresentation.activeGaps_of)

/-- `d:return-recoding`, Proposition E.13. -/
abbrev returnRecoding := (@GelfondSarnak.MainTheorems.MorphicSpectral.returnRecoding)

/-- `d:integral-pair`, Lemma E.14. -/
abbrev integralPair := (@GelfondSarnak.MainTheorems.MorphicSpectral.integralPair)

/-- `d:pisot-pair`, Theorem E.15. -/
abbrev pisotPair := (@GelfondSarnak.MainTheorems.MorphicSpectral.pisotPair)

/-- `d:pisot-trial`, Lemma E.16. -/
abbrev pisotTrial := (@GelfondSarnak.MainTheorems.MorphicSpectral.pisotTrial)

/-- `d:low-boundary`, Lemma E.17. -/
abbrev lowBoundary := (@GelfondSarnak.MainTheorems.MorphicSpectral.lowBoundary)

/-- `d:pisot-integer-change`, Proposition E.18. -/
abbrev pisotIntegerChange := (@GelfondSarnak.MainTheorems.MorphicSpectral.pisotIntegerChange)

/-- `d:ac-transfer`, Theorem E.19. -/
abbrev acTransfer := (And.intro (@GelfondSarnak.MorphicSystems.acTransfer_holds) (@GelfondSarnak.MainTheorems.MorphicSpectral.acTransfer_factor))

/-- `d:multiples-marginal`, Lemma E.20. -/
abbrev multiplesMarginal := (@GelfondSarnak.MainTheorems.MorphicSpectral.multiplesMarginal)

/-- `d:weight-spectrum`, Theorem E.21. -/
abbrev weightSpectrum := (@GelfondSarnak.MainTheorems.MorphicSpectral.weightSpectrum)

/-- `d:short-projected`, Lemma E.22. -/
abbrev shortProjected := (@GelfondSarnak.MainTheorems.MorphicSpectral.shortProjected)

/-- `d:short-arcs`, Corollary E.23. -/
abbrev shortArcs := (@GelfondSarnak.MainTheorems.MorphicSpectral.shortArcs)

/-- `d:projected-flatness`, Proposition E.24. -/
abbrev projectedFlatness := (@GelfondSarnak.MainTheorems.MorphicSpectral.projectedFlatnessAtHeight)

/-- `d:height-projection`, Lemma E.25. -/
abbrev heightProjection := (@GelfondSarnak.MainTheorems.MorphicSpectral.heightProjection)

/-- `d:logphase`, Theorem E.26. -/
abbrev logPhase := (And.intro (@GelfondSarnak.MainTheorems.MorphicSpectral.logPhase) (And.intro (@GelfondSarnak.MainTheorems.MorphicSpectral.logPhase_twoSided) (@GelfondSarnak.MainTheorems.MorphicSpectral.logPhase_twoSided_factor)))

/-- `d:log-factors`, Proposition E.27. -/
abbrev logFactors := (@GelfondSarnak.MainTheorems.MorphicSpectral.logFactors)

/-- `d:ordered-lists`, Lemma E.28. The hypothesis of the lemma on complete words of degree at most d
is proved, not assumed. -/
abbrev orderedPhaseLists := (@GelfondSarnak.MainTheorems.MorphicSpectral.orderedLists)

/-- `d:polynomial-phase`, Proposition E.29. -/
abbrev polynomialPhase := (@GelfondSarnak.MainTheorems.MorphicSpectral.polynomialPhase)

/-- `d:exponential-phase`, Lemma E.30. -/
abbrev exponentialPhase := (@GelfondSarnak.MainTheorems.MorphicSpectral.exponentialPhase)

/-- `d:rational-pairing`, Proposition E.31. -/
abbrev rationalPairing := (@GelfondSarnak.MainTheorems.MorphicSpectral.rationalPairing)

/-- `e:pisot`, Theorem F.1. -/
abbrev pisotSubstitutions := (@GelfondSarnak.MainTheorems.MorphicSpectral.pisotSubstitutions)

/-- `e:binary`, Theorem F.2. -/
abbrev binarySubstitutions := (@GelfondSarnak.Spectral.masterE_binary)

/-- `e:period-test`, Theorem F.3. -/
abbrev periodTest := (@GelfondSarnak.Spectral.finiteGap_of_periodTest)

/-- `e:operator`, Lemma F.6. -/
abbrev expandingBlock := (@GelfondSarnak.MainTheorems.MorphicSpectral.expandingBlock_no_constant_norm)

/-- `e:radius`, Lemma F.7. -/
abbrev spectralRadii := (@GelfondSarnak.Spectral.witRadius)

/-- `e:pisot-witness`, Proposition F.8. -/
abbrev pisotFiniteGap := (@GelfondSarnak.MainTheorems.MorphicSpectral.pisotFiniteGap)

/-- `e:torus-amplification`, Proposition F.10. -/
abbrev torusAmplification := (@GelfondSarnak.SpectralWords.torusAmplificationStatement_holds)

/-- `e:line`, Proposition F.11. -/
abbrev outputLine := (@GelfondSarnak.SpectralWords.lineStatement_holds)

/-- `e:maximal-strict`, Theorem F.12. -/
abbrev maximalStrict := (@GelfondSarnak.SpectralWords.maximalStrictStatement_holds)

/-- `e:scalar`, Lemma F.13. -/
abbrev scalarStrictness := (@GelfondSarnak.Spectral.scalar_polynomial_strictness)

/-- `e:uniform-fibres`, Lemma F.14. -/
abbrev uniformFibres := (@GelfondSarnak.MainTheorems.MorphicSpectral.uniformFibres)

/-- `e:effective`, Theorem F.15. -/
abbrev effectiveSavings := (@GelfondSarnak.MainTheorems.masterE_effective)

/-- `cllt:o-linear`, Equation D.15. Mean and variance constants for eventually periodic continued
fractions. -/
abbrev ostrowskiPeriodConstants := (@GelfondSarnak.LocalLaws.ostPeriodConstants_holds)

/-- `cllt:problem-five`, Section D.5. The four analogues of Problem 5 of [DMS] for eventually
periodic continued fractions with d = 1. -/
abbrev ostrowskiProblemFive := (@GelfondSarnak.LocalLaws.ostProblemFive_holds)

/-- `cllt:blockvariance`, Equation D.29. Mean and variance of the Zeckendorf digit sum from the
block formula. -/
abbrev blockOneDigit := (@GelfondSarnak.LocalLaws.blockOneDigit_holds)

/-- `cllt:blockspan`, Equation D.28. Examples for the span condition. -/
abbrev blockSpanExamples := (@GelfondSarnak.LocalLaws.blockSpanExamples_holds)

/-- `cllt:bgmodel`, Section D.24. The analytic Perron root and the constants of the golden-ratio
model. -/
abbrev bergmanPerronRoot := (@GelfondSarnak.LocalLaws.bgModelRoot_holds)

end GelfondSarnak.Paper
