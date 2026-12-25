import GelfondSarnak.Morphic.ProofInputs
import GelfondSarnak.Morphic.TwoPointInputs
import GelfondSarnak.Morphic.TraceAddressMorphic
import GelfondSarnak.Morphic.PisotDigitTableProof
import GelfondSarnak.Pisot.FrameExists
import GelfondSarnak.Pisot.CommonUpper
import GelfondSarnak.Pisot.IntChangeMain
import GelfondSarnak.Pisot.TrialAssembly
import GelfondSarnak.MorphicInputs.PerronPositiveProof
import GelfondSarnak.MorphicInputs.CoveringAbsContProof
import GelfondSarnak.MorphicInputs.BirkhoffProof
import GelfondSarnak.MorphicInputs.HerglotzProof
import GelfondSarnak.MorphicInputs.SpectralDominationProof
import GelfondSarnak.MorphicInputs.ErgodicLiftProof
import GelfondSarnak.MorphicInputs.ErgodicDecompositionProof
import GelfondSarnak.MorphicInputs.LebesgueDecompositionProof
import GelfondSarnak.Morphic.HalaszStep
import GelfondSarnak.Morphic.MRNonPretentious
import GelfondSarnak.Morphic.ZeroFreqRepelled
import GelfondSarnak.Morphic.MRPretAssembly
import GelfondSarnak.Morphic.MajorSqrt
import GelfondSarnak.Morphic.CharWindowSqrt
import GelfondSarnak.Morphic.PrimeWindowCount
import GelfondSarnak.MorphicInputs.OAIMassProof
import GelfondSarnak.Morphic.OAITraceAssembly
import GelfondSarnak.Morphic.OAIMainTermProof
import GelfondSarnak.MorphicInputs.RationalSpectralProof
import GelfondSarnak.Morphic.JointLimits
import GelfondSarnak.Morphic.Invariance
import GelfondSarnak.Morphic.FlatSpectrum
import GelfondSarnak.Morphic.MainExtraction
import GelfondSarnak.Morphic.BlockExtraction
import GelfondSarnak.Morphic.ACReduction
import GelfondSarnak.Morphic.TransferAssembly
import GelfondSarnak.Morphic.MultiplesMarginal
import GelfondSarnak.Morphic.SpectralTransportProof
import GelfondSarnak.Morphic.DensityPowerProof
import GelfondSarnak.Morphic.SameComponentReduction
import GelfondSarnak.Morphic.ErgodicPieces
import GelfondSarnak.Morphic.WeightIntervals
import GelfondSarnak.Morphic.RationalPrimesTagged
import GelfondSarnak.Morphic.SameComponentTagged
import GelfondSarnak.Morphic.Decorated
import GelfondSarnak.Morphic.Components
import GelfondSarnak.Morphic.RationalPrimesProof
import GelfondSarnak.Morphic.SameComponentPairs
import GelfondSarnak.Morphic.CrossType
import GelfondSarnak.Morphic.CopyCount
import GelfondSarnak.Morphic.TileFrequenciesProof
import GelfondSarnak.Morphic.BoundedComponentsProof
import GelfondSarnak.Morphic.TwoSlopesReduction
import GelfondSarnak.Morphic.MobiusInput
import GelfondSarnak.Morphic.WeightGeneral
import GelfondSarnak.Morphic.TwistRestoration
import GelfondSarnak.Morphic.CommonModelAssembly
import GelfondSarnak.Morphic.TwistChoiceProof
import GelfondSarnak.Morphic.ModelHeights
import GelfondSarnak.Morphic.FlatnessReduction
import GelfondSarnak.Morphic.FlatnessAssembly
import GelfondSarnak.Morphic.RawLowerProof
import GelfondSarnak.Morphic.CenteringAssembly
import GelfondSarnak.Morphic.ShortArcsReduction
import GelfondSarnak.Morphic.ShortProjectedArcs
import GelfondSarnak.Morphic.ReturnPisotCase
import GelfondSarnak.Morphic.ReturnTrace
import GelfondSarnak.Morphic.ReturnPerron
import GelfondSarnak.Morphic.ModulusProof
import GelfondSarnak.Morphic.DominantGrowth
import GelfondSarnak.Morphic.ActiveGaps
import GelfondSarnak.Morphic.RecodingMeasure
import GelfondSarnak.Morphic.RecodingPower
import GelfondSarnak.Morphic.ReturnSystemProof
import GelfondSarnak.Morphic.GeometricPairCore
import GelfondSarnak.Morphic.PairArgument
import GelfondSarnak.Morphic.TranslationConfig
import GelfondSarnak.Morphic.ReturnSeparation
import GelfondSarnak.Morphic.ReturnSpectral
import GelfondSarnak.Morphic.NeutralCase
import GelfondSarnak.Morphic.NeutralMultidepthProof
import GelfondSarnak.Morphic.NeutralIteration
import GelfondSarnak.Morphic.NeutralLower
import GelfondSarnak.Morphic.ReturnPrefixError
import GelfondSarnak.Morphic.ReturnJordanReduction
import GelfondSarnak.Morphic.ReturnJordanProof
import GelfondSarnak.Morphic.ExpandingCase
import GelfondSarnak.Automata.SlopeBlockGapProof
import GelfondSarnak.Morphic.MinorShortProof
import GelfondSarnak.Morphic.ZeroFreqLipschitz
import GelfondSarnak.Morphic.RationalPairingProof
import GelfondSarnak.Morphic.HeightProjectionSplit
import GelfondSarnak.Morphic.TwistBranches
import GelfondSarnak.Morphic.TwistZeroSplit
import GelfondSarnak.Morphic.ExtensionShortSplit
import GelfondSarnak.Morphic.WindowHeightSplit
import GelfondSarnak.Morphic.CharWindowProof
import GelfondSarnak.Morphic.TwistNonzeroProof
import GelfondSarnak.Morphic.CylinderRecodingProof
import GelfondSarnak.Morphic.LogFactorsProof
import GelfondSarnak.Morphic.PolyPhaseProof
import GelfondSarnak.Morphic.GrowthTypes
import GelfondSarnak.Morphic.ExpPhaseProof
import GelfondSarnak.Morphic.OrdComplete
import GelfondSarnak.Morphic.TraceInteger
import GelfondSarnak.Morphic.PisotJoining
import GelfondSarnak.Morphic.PisotDigits
import GelfondSarnak.Pisot.OrbitApprox

/-!
# Theorem D from the statements of Appendix E

The concluding proofs of Section `sec:morphic` (proof of `d:main`, proof of
`d:block`) and of Appendix E (`d:mobius`), from the statements of
`GelfondSarnak.Morphic.ProofInputs` and the standard spectral statements, and the assembly
of all proved parts in `master_D`. The only hypothesis of `master_D` is Barge's weak
finiteness property for Pisot numbers, proved as `Barge.weakFiniteness_holds` in
`Barge/Main.lean`; the theorem without hypotheses is `MainTheorems.masterD` in `MainTheorems/Main.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate InnerProductSpace

variable {P : MorphicPresentation}

/-! ### Elementary facts on the arrays -/

theorem coprimeMultiplicative_conj {g : ℕ → ℂ} (hg : CoprimeMultiplicative g) :
    CoprimeMultiplicative (fun n => conj (g n)) := by
  intro m n hm hn hmn
  simp [hg m n hm hn hmn]

open Classical in
theorem fewResets_of_orbit (d : EmpiricalData P) (D : ℕ) (base : ℕ → P.OrbitClosure)
    (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) : d.FewResets D := by
  have hstep : ∀ j n, d.point j (n + 1) = P.sysStep D (d.point j n) := by
    intro j n
    rw [hpt, hpt]
    simp only [MorphicPresentation.sysStep, Prod.mk.injEq, and_true]
    rw [← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm]
  unfold EmpiricalData.FewResets
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 2 with j
  rw [div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ hne
  exact hne (hstep j n)

theorem finiteTags_of_orbit (d : EmpiricalData P) (D : ℕ) (base : ℕ → P.OrbitClosure)
    (hpt : ∀ j n, d.point j n = (P.orbitShift^[D * n] (base j), 0)) : d.FiniteTags := by
  refine (Set.finite_singleton (0 : ℂ)).subset ?_
  rintro _ ⟨⟨j, n⟩, rfl⟩
  simp [hpt]

/-! ### The concluding proof of `d:main` -/

/-- Paper: d:main (Theorem "Uniform linear orthogonality"), proved from the
statements in the hypotheses. For every morphic word, fixed `D ≥ 1`, `F ∈ C(X_w)` and fixed
bounded progression-aperiodic multiplicative `g`,
`sup_{x, s, I ⊆ [1,N]} |∑_{n∈I} g(n) F(T^{Dn+s} x)| = o(N)`. -/
theorem main_orthogonality (hS2 : LebesgueSpectralDecomposition)
    (hExt : MainExtraction) (hInv : JointLimitInvariance)
    (hAC : ACTransfer) (hWS : WeightSpectrumRational) (hRP : RationalPairing)
    (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D) (F : C(P.OrbitClosure, ℂ))
    (g : ℕ → ℂ) (hmult : CoprimeMultiplicative g) (hap : ProgressionAperiodic g) :
    UniformLinearOrthogonality P D F g := by
  by_contra hfail
  obtain ⟨d, base, hN, hlo, hhi, hwin, hpt, hwt, ξ, hξ, hF, hB, hne⟩ :=
    hExt P D F g hD hap.1 hfail
  have hstand : d.Standing := by
    refine ⟨hN, hlo, hhi, hwin, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hap.1
      exact ⟨C, fun j n => by rw [hwt]; simpa using hC n⟩
    · intro j
      have h := coprimeMultiplicative_conj hmult
      intro m n hm hn hmn
      simp only [hwt]
      exact h m n hm hn hmn
  have hres := fewResets_of_orbit d D base hpt
  have htags := finiteTags_of_orbit d D base hpt
  have hJ := hInv P D d hstand hres ξ hξ
  have hR := measurePreserving_sysStep_of_joint hJ
  have hS := measurePreserving_shift2_of_joint hJ
  set Fv : Lp ℂ 2 (ξ.map Prod.fst) := hF.toLp _ with hFv
  set B : Lp ℂ 2 (ξ.map Prod.snd) := hB.toLp coord0 with hBdef
  -- Lebesgue decomposition of the observable for `T^D` on the system marginal.
  obtain ⟨a, s, hFas, ha, hs⟩ := (hS2 _ (koopman hR)).1 Fv
  -- The absolutely continuous part pairs to zero with `B` (d:ac-transfer).
  have h1 : ⟪pullSnd ξ B, pullFst ξ a⟫_ℂ = 0 :=
    hAC P D hD d hstand hres htags ξ hξ hR hB a ha
  -- The weight coordinate: `B = 𝓡B + B_ac` (d:weight-spectrum, interval clause).
  have hBac : HasACSpectrum (koopman hS) (B - rationalProjection (koopman hS) B) :=
    hWS d.N d.lo d.hi d.weight hN hlo hhi hwin hstand.weight_bounded hstand.weight_mult
      (ξ.map Prod.snd) hξ.weightLimit hS hB
  -- Mutual singularity after pullback to the joint system.
  have h2 : ⟪pullSnd ξ (B - rationalProjection (koopman hS) B), pullFst ξ s⟫_ℂ = 0 := by
    have hac' := hBac.of_intertwine (pullSnd ξ) (pullSnd_koopman hS hJ)
    have hs' := hs.of_intertwine (pullFst ξ) (pullFst_koopman hR hJ)
    exact (hS2 _ (koopman hJ)).2 _ _ hac' hs'
  -- The rational part pairs to zero with every system function (d:rational-pairing).
  have h3 : ⟪pullSnd ξ (rationalProjection (koopman hS) B), pullFst ξ s⟫_ℂ = 0 :=
    hRP P D hD g hmult hap d base hstand hpt hwt ξ hξ hS hB s
  apply hne
  have hsplit : pullSnd ξ B = pullSnd ξ (B - rationalProjection (koopman hS) B) +
      pullSnd ξ (rationalProjection (koopman hS) B) := by
    rw [← map_add, sub_add_cancel]
  rw [hFas, map_add, inner_add_right, h1, zero_add, hsplit, inner_add_left, h2, h3,
    add_zero]

/-- Paper: d:main, factor clause. The assertion holds on every continuous
shift-commuting factor `(Y, S)` of `(X_w, T)`. -/
theorem factorOrthogonality_of_main {Y : Type*} [TopologicalSpace Y] (S : Y → Y)
    (φ : C(P.OrbitClosure, Y)) (hsurj : Function.Surjective φ)
    (hcomm : ∀ x, φ (P.orbitShift x) = S (φ x)) (D : ℕ) (G : C(Y, ℂ)) (g : ℕ → ℂ)
    (h : UniformLinearOrthogonality P D (G.comp φ) g) :
    FactorUniformLinearOrthogonality S D G g := by
  intro ε hε
  filter_upwards [h ε hε] with N hN y s a b ha hb
  obtain ⟨x, rfl⟩ := hsurj y
  have hiter : ∀ m, S^[m] (φ x) = φ (P.orbitShift^[m] x) := by
    intro m
    exact ((Function.Semiconj.iterate_right (f := φ) (fun x => hcomm x) m) x).symm
  simpa [hiter] using hN x s a b ha hb

/-! ### The concluding proof of `d:block` -/

theorem card_Icc_one (N : ℕ) : (Finset.Icc 1 N).card = N := by simp

/-- Paper: d:block (Theorem "Sublinear numbers of changes of point"), proved
from the statements in the hypotheses. Multiplicative `b_N` with `sup_{N,n} |b_N(n)| ≤ C`
and fixed-lag two-point correlations `o(N)` satisfy `d:block-eq` for every
sequence of partitions into `o(N)` intervals. -/
theorem block_orthogonality (hS2 : LebesgueSpectralDecomposition)
    (hExt : BlockExtraction) (hInv : JointLimitInvariance) (hFlat : TwoPointFlatSpectrum)
    (hAC : ACTransfer) (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D)
    (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ) (C : ℝ) (hb : ∀ N n, ‖b N n‖ ≤ C)
    (hmult : ∀ N, CoprimeMultiplicative (b N)) (htwo : TwoPointCondition b) :
    BlockOrthogonality P D F b := by
  by_contra hfail
  obtain ⟨d, Ns, hmono, hN, hlo, hhi, hwt, hres, htags, ξ, hξ, hΦ, hB, hne⟩ :=
    hExt P D F b C hD hb hfail
  have hstand : d.Standing := by
    refine ⟨?_, fun j => (hlo j).ge, fun j => by rw [hhi j, hN j], ?_, ?_, ?_⟩
    · rw [show d.N = Ns from funext hN]
      exact hmono.tendsto_atTop
    · refine ⟨1, one_pos, Filter.Eventually.of_forall fun j => ?_⟩
      simp [EmpiricalData.window, hlo, hhi, hN]
    · exact ⟨C, fun j n => by rw [hwt]; simpa using hb (Ns j) n⟩
    · intro j m n hm hn hmn
      simp only [hwt]
      exact coprimeMultiplicative_conj (hmult (Ns j)) m n hm hn hmn
  have hJ := hInv P D d hstand hres ξ hξ
  have hR := measurePreserving_sysStep_of_joint hJ
  have hS := measurePreserving_shift2_of_joint hJ
  set Φ : Lp ℂ 2 (ξ.map Prod.fst) := hΦ.toLp _ with hΦdef
  set B : Lp ℂ 2 (ξ.map Prod.snd) := hB.toLp coord0 with hBdef
  obtain ⟨a, s, hΦas, ha, hs⟩ := (hS2 _ (koopman hR)).1 Φ
  have h1 : ⟪pullSnd ξ B, pullFst ξ a⟫_ℂ = 0 :=
    hAC P D hD d hstand hres htags ξ hξ hR hB a ha
  have hBac : HasACSpectrum (koopman hS) B :=
    hFlat P d b Ns hmono hlo hhi hwt ⟨C, hb⟩ htwo ξ hξ hS hB
  have h2 : ⟪pullSnd ξ B, pullFst ξ s⟫_ℂ = 0 := by
    have hac' := hBac.of_intertwine (pullSnd ξ) (pullSnd_koopman hS hJ)
    have hs' := hs.of_intertwine (pullFst ξ) (pullFst_koopman hR hJ)
    exact (hS2 _ (koopman hJ)).2 _ _ hac' hs'
  apply hne
  rw [hΦas, map_add, inner_add_right, h1, h2, add_zero]

/-! ### `d:mobius` -/

/-- A sequence with `‖S N‖ ≤ ε N` eventually for every `ε > 0` is `o(N)`. -/
theorem tendsto_inv_mul_of_eventually_le {S : ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖S N‖ ≤ ε * N) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * S N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (h (ε / 2) (half_pos hε)).and (eventually_ge_atTop 1) |>.exists_forall_of_atTop
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hle, hN1⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖S N‖ ≤ (N : ℝ)⁻¹ * (ε / 2 * N) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hNpos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The coordinate observable `x ↦ x_0` on the orbit closure. -/
def coordObs (P : MorphicPresentation) : C(P.OrbitClosure, ℂ) :=
  ⟨fun x => x.1 0, (continuous_apply 0).comp continuous_subtype_val⟩

/-- The trivial partition of `[1,N]` into one interval. -/
def singleStart (N : ℕ) : Finset ℕ := if 1 ≤ N then {1} else ∅

theorem singleStart_partition (N : ℕ) : IsIntervalPartitionStarts (singleStart N) N := by
  unfold IsIntervalPartitionStarts singleStart
  split_ifs with h
  · exact ⟨by simp [h], fun _ => by simp⟩
  · exact ⟨by simp, fun h' => absurd h' h⟩

theorem singleStart_sparse :
    Tendsto (fun N : ℕ => ((singleStart N).card : ℝ) / N) atTop (𝓝 0) := by
  have h : ∀ N : ℕ, 1 ≤ N → ((singleStart N).card : ℝ) / N = 1 / N := by
    intro N hN
    simp [singleStart, hN]
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [h N hN]

theorem block_singleStart (N : ℕ) (hN : 1 ≤ N) :
    block (singleStart N) N 1 = Finset.Icc 1 N := by
  simp only [block, nextStart, singleStart, if_pos hN]
  rw [dif_neg (by simp)]
  ext n; simp [Nat.lt_succ_iff]

/-- Block orthogonality with the trivial partition gives ordinary orthogonality
to the coordinate sequence along any starting point. -/
theorem sequenceOrthogonal_of_block {u : ℕ → ℂ} (x₀ : P.OrbitClosure)
    (h : BlockOrthogonality P 1 (coordObs P) (fun _ => u)) :
    SequenceOrthogonal u (fun n => x₀.1 (n - 1)) := by
  unfold SequenceOrthogonal
  apply tendsto_inv_mul_of_eventually_le
  intro ε hε
  filter_upwards [h singleStart singleStart_partition singleStart_sparse ε hε,
    eventually_ge_atTop 1] with N hN hN1
  have := hN (fun _ => x₀)
  simp only [singleStart, if_pos hN1, Finset.sum_singleton] at this
  rw [show ({1} : Finset ℕ) = singleStart N by simp [singleStart, hN1],
    block_singleStart N hN1] at this
  simpa [coordObs, MorphicPresentation.seqShift_iterate, Nat.sub_add_cancel] using this

/-- Paper: d:mobius (Corollary "Möbius and Liouville"). Theorem `d:block`
applies to `b_N = μ` and `b_N = λ`. -/
theorem mobius_liouville_block
    (hFA : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hS2 : LebesgueSpectralDecomposition) (hExt : BlockExtraction)
    (hInv : JointLimitInvariance) (hFlat : TwoPointFlatSpectrum) (hAC : ACTransfer)
    (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D) (F : C(P.OrbitClosure, ℂ)) :
    BlockOrthogonality P D F (fun _ => mobiusC) ∧
      BlockOrthogonality P D F (fun _ => liouvilleC) := by
  constructor
  · refine block_orthogonality hS2 hExt hInv hFlat hAC P D hD F _ 1
      (fun _ n => unitBoundedMultiplicative_mobius.1 n)
      (fun _ m n _ _ hmn => unitBoundedMultiplicative_mobius.2.2 m n hmn)
      (twoPointCondition_mobius_of_fullyActive hFA)
  · refine block_orthogonality hS2 hExt hInv hFlat hAC P D hD F _ 1
      (fun _ n => unitBoundedMultiplicative_liouville.1 n)
      (fun _ m n _ _ hmn => unitBoundedMultiplicative_liouville.2.2 m n hmn)
      (twoPointCondition_liouville_of_fullyActive hFA)

/-- Paper: d:mobius, second sentence. Every complex-valued morphic sequence
`m` satisfies `∑_{n≤N} μ(n) m(n) = o(N)` (and likewise for `λ`), with either
conventional indexing of the word: `m(n) = w(n)` (indexed from zero) or
`m(n) = w(n-1)` (indexed from one). -/
theorem mobius_liouville_sequence
    (hFA : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (hS2 : LebesgueSpectralDecomposition) (hExt : BlockExtraction)
    (hInv : JointLimitInvariance) (hFlat : TwoPointFlatSpectrum) (hAC : ACTransfer)
    (P : MorphicPresentation) :
    SequenceOrthogonal mobiusC P.word ∧ SequenceOrthogonal mobiusC (fun n => P.word (n - 1)) ∧
      SequenceOrthogonal liouvilleC P.word ∧
      SequenceOrthogonal liouvilleC (fun n => P.word (n - 1)) := by
  obtain ⟨hμ, hlam⟩ :=
    mobius_liouville_block hFA hS2 hExt hInv hFlat hAC P 1 le_rfl (coordObs P)
  have hshift : ∀ n : ℕ, 1 ≤ n → (P.orbitShift P.wordPoint).1 (n - 1) = P.word n := by
    intro n hn
    simp [MorphicPresentation.orbitShift, MorphicPresentation.wordPoint,
      MorphicPresentation.seqShift, Nat.sub_add_cancel hn]
  refine ⟨?_, sequenceOrthogonal_of_block P.wordPoint hμ, ?_,
    sequenceOrthogonal_of_block P.wordPoint hlam⟩
  · have := sequenceOrthogonal_of_block (P.orbitShift P.wordPoint) hμ
    refine this.congr fun N => ?_
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hshift n (Finset.mem_Icc.mp hn).1]
  · have := sequenceOrthogonal_of_block (P.orbitShift P.wordPoint) hlam
    refine this.congr fun N => ?_
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hshift n (Finset.mem_Icc.mp hn).1]

/-! ### Theorem D -/

/-- The hypothesis of `d:block` and `d:mobius` (and `d:moving-windows`): Barge's weak finiteness
property for Pisot numbers, `Pisot.WeakFiniteness`. It is proved as `Barge.weakFiniteness_holds`
(`Barge/Main.lean`), and `MorphicSystems.blockMobiusInputs_holds` is the resulting instance.

The other parts of the proof are theorems of this library:

* standard statements (`MorphicInputs/`): `birkhoffPointwise_holds`, `herglotzIsometry_holds`,
  `spectralDomination_holds`, `ergodicLift_holds`, `perronPositive_holds`,
  `coveringAbsCont_holds`;
* `d:pisot-pair` for digit-automatic words: `pisotDigitTable_of`, from the frame
  (`Pisot.pisotFrameExists_holds`, Lemma c:cap-reset), the common upper word
  (`Pisot.commonUpperWord_holds`), the integer change (d:pisot-integer-change)
  (`Pisot.pisotIntegerChange_of`, from Lemma `d:pisot-trial`, `Pisot.pisotTrial_of`) and the
  approximation of the orbit table (`Pisot.orbitTableApprox_of`); the passage from the orbit
  closure to the word is `pisotOrbitTable_of_word`, the spectral argument (d:orbit-table-norm)
  is `pisotPairBound_of`, and the joining identity is `pisotPair_of`;
* `c:trace-address`: `traceAddressInteger_holds` in degree one, `traceAddressPisot_holds` for a
  nonintegral Pisot base;
* `b:two-slopes` in grid form: `Automata.twoSlopesGrid_holds`;
* subsection d:returns, case `ρ ≥ 1`: the Jordan analysis of the return-length recurrence
  (`returnJordan_holds`), the asymptotics (`returnAsymptoticsCore_of`, `returnAsymptotics_of`),
  Lemma d:local-modulus (`localModulus_holds`), the secondary separation
  (`secondarySeparationExpanding_of` for `ρ > 1`; `neutralDiameters_of` and
  `neutralMultidepth_of` for `ρ = 1`; together `secondarySeparation_of`), and
  `returnSeparation_of`;
* the geometric pair bound: `translationConfigurations_of`, `pairConfigurations_of`,
  `geometricPairCore_of`, `geometricMeanBoundDecorated_of`, `geometricPairBound_of_decorated`,
  `returnGeometricCase_of`;
* the return-word recoding d:return-recoding: `returnWordSystemFixed_holds`, `activeGaps_of`,
  `returnRecoding_of`, `returnRecodingGaps_of`, `returnWordSystem_of`,
  `dominantDescendantGrowth_of`, `returnPerronSimple_of`.

`d:weight-spectrum` and `d:rational-pairing` are not needed. The two-point input of `μ` and
`λ` is Theorem E.1 of the companion paper (fully active case),
`fullyActiveCorrelationBound_holds` (`LambertDigits.Distribution.theoremAS_fullyActive`). -/
structure BlockMobiusInputs : Prop where
  weak_finiteness : Pisot.WeakFiniteness

/-- The hypothesis of Theorem D (`master_D`). It is `BlockMobiusInputs`, that is, Barge's weak
finiteness property for Pisot numbers (Barge 2018, Corollary 17), proved as
`Barge.weakFiniteness_holds` in `Barge/Main.lean`.

Theorems of `LambertDigits` used in the proof:

* `LambertDigits.Distribution.theoremAS_fullyActive` (companion paper, Theorem E.1, fully active
  case), for `μ` and `λ`: `twoPointCondition_mobius_of_fullyActive`;
* `PrimeReciprocalInput.qualitative_rough_fourier` and `primeReciprocalInput` (OAI Lemma 12.3 with
  (12.10)), for the centering estimate;
* `residue_indicator_eq_components` (OAI Lemmas 18.2–18.3 with (18.3)–(18.5)), for the major arcs
  of d:short-projected;
* `halasz_general_mean_value` (Halász's theorem), used in `twistMeanSmall_holds` and
  `mrMeanSquareRepelled_of_near`;
* `progression_prime_upper` (upper bound for primes in progressions), used in
  `exists_rvPrimeCount` and `minorShort_holds`.

Statements of the literature which are proved in this library:

* OAI Lemma 11.2 with (10.1)–(10.6): `MorphicInputs.oaiDivisorIntervalMass_holds`;
* OAI Theorem 13.3 in the form used in OAI Section 17: `oaiHighTrace_holds`, by
  `oaiMainTermBound_holds` and `oaiHighTrace_of_mainTerm`; OAI Proposition 10.1 follows by
  `oaiDivisorGraphEstimate_of_highTrace`;
* MRT Lemma C.1 for `f = 1`, uniformly in `1 ≤ |α| ≤ x`: `MorphicInputs.mrtLemmaC1Unit_holds`;
* the pretentious case of Matomäki–Radziwiłł, arXiv:2007.04290v1, Theorem 1.7, in mean square with
  the rate `(log H)^{-1/2}`, for functions close to some `n^{is}` with `|s| < 1` and far from all
  `n^{is}` with `1 ≤ |s| ≤ 2X`: `mrPretentiousNear_holds`;
* standard statements on spectral theory and ergodic theory (`MorphicInputs/`):
  `rationalSpectralSubspace_holds`, `lebesgueSpectralDecomposition_holds`,
  `birkhoffPointwise_holds`, `herglotzIsometry_holds`, `spectralDomination_holds`,
  `ergodicLift_holds`, `finiteErgodicDecompositionStd_holds`, `perronPositive_holds`,
  `coveringAbsCont_holds`.

Parts of the proof of `d:main` besides those listed at `BlockMobiusInputs`:

* `d:rational-pairing`: `rationalPairing_of`, from Theorem d:logphase (`logPhase_of`) and Lemma
  d:height-projection (`heightProjectionJoint_of`). Theorem d:logphase uses Lemma
  d:cylinder-recoding (`cylinderRecoding_holds`) and Proposition d:log-factors (`logFactors_of`),
  with the growth types (d:word-growth-type) (`wordGrowthType_of`), Lemma d:exponential-phase
  (`exponentialPhase_of`), Proposition d:polynomial-phase (`polynomialFactorPhase_of`) and Lemma
  d:ordered-lists (`orderedListPhase_of`). Lemma d:height-projection has the cases `τ ≠ 0`
  (`twistNonzero_of`) and `τ = 0` (`twistZero_of`), the latter from `extensionShortHeight_of`,
  `windowShortHeight_of_sqrt` and `charWindowHeightSqrt_of`;
* `d:weight-spectrum`: `weightSpectrumRational_of` (intervals), `weightSpectrumInitial_of` (the
  general bound from the one-bounded case), `weightSpectrumOneBounded_of` (restoring the twist),
  `oneBoundedCommonModel_of` (the common model at height one), `twistChoice_holds` (the twists with
  (d:unique-twist));
* d:projected-flatness: `projectedFlatnessModel_of`, `projectedFlatnessAtHeight_of`,
  `projectedFlatnessConvergent_of`, with (d:graph-input) (`graphInput_of`), (d:raw-lower)
  (`rawLowerBound_holds`) and the centering estimate (`centeringNegligible_of`);
* d:short-arcs and d:short-projected: `shortArcsCutoff_of`, `shortProjected_of`,
  `shortProjectedMinor_of`, `minorShort_holds`, `shortProjectedMajor_of_sqrt`,
  `rationalShortSqrt_of`, `zeroFreqShortSqrt_of`, `zeroFreqHeightSqrt_holds_near`.

Parts common to `d:main` and `d:block`:

* `d:ac-transfer`: `acTransfer_of`, `acTransferInvariant_of`, `spectralTransport_of`,
  `multiplesMarginal_of`, `densityPower_of`, `finiteErgodicDecomposition_of`,
  `sameComponentRestricted_of`;
* `d:same-component`: `sameComponentX_of`, from the return-length alternative
  (`acPairsVanish_of_periodic`, `returnLengthAlternativeAperiodic_of`, `returnRecodingCase_of`),
  `d:integral-pair` (`integralPair_of`, `integralCentering_of`, `progression_projection`),
  `d:pisot-pair` and `crossTypeOrthogonality_of`;
* the decorated system: `exists_nonerasing_closed` (`d:erasure`), `exists_decorated_factor`
  (`d:components`), `tileFrequencies_of`, `boundedComponents_of`, `finitelyManyErgodic_of`,
  `recurrentCopies_of`, `rationalPrimesDecorated_of`, `rationalPrimesX_of`;
* the extraction steps: `mainExtraction`, `blockExtraction`, `jointLimitInvariance`,
  `twoPointFlatSpectrum`. -/
structure MasterDInputs : Prop extends BlockMobiusInputs

/-- Paper: d:ac-transfer from `BlockMobiusInputs` (assembly of the proved
reductions: `d:spectral-transport`, the finite ergodic decomposition, `d:same-component` on a
component, `d:density-power`, `d:multiples-marginal`). -/
theorem BlockMobiusInputs.acTransfer (h : BlockMobiusInputs) : ACTransfer := by
  have hST : SpectralTransport :=
    spectralTransport_of MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds MorphicInputs.coveringAbsCont_holds
  have hE : FiniteErgodicDecomposition :=
    finiteErgodicDecomposition_of MorphicInputs.finiteErgodicDecompositionStd_holds
      (finitelyManyErgodic_of MorphicInputs.ergodicLift_holds
        (finitelyManyErgodicDecorated_of tileFrequencies_of boundedComponents_of))
  exact acTransfer_of hST
    (acTransferInvariant_of hE
      (sameComponentRestricted_of MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds
        (sameComponent_of (sameComponentX_of MorphicInputs.lebesgueSpectralDecomposition_holds
          (crossTypeOrthogonality_of MorphicInputs.lebesgueSpectralDecomposition_holds MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds
            MorphicInputs.coveringAbsCont_holds)
          (returnLengthAlternative_of (returnLengthAlternativeAperiodic_of MorphicInputs.ergodicLift_holds
            (returnGeometricCase_of MorphicInputs.lebesgueSpectralDecomposition_holds
              (geometricPairBound_of_decorated
                (geometricMeanBoundDecorated_of MorphicInputs.birkhoffPointwise_holds
                  (geometricPairCore_of
                    (pairConfigurations_of (translationConfigurations_of
                      (returnSeparation_of (returnAsymptotics_of (returnAsymptoticsCore_of returnJordan_holds))
                        (secondarySeparation_of (secondarySeparationExpanding_of localModulus_holds)
                          (neutralMultidepth_of (neutralDiameters_of neutralDiameterLower_holds))))))))))
              (returnRecodingCase_of (returnPerronSimple_of MorphicInputs.perronPositive_holds dominantDescendantGrowth_of)
              (returnRecoding_of (returnRecodingGaps_of (returnWordSystem_of returnWordSystemFixed_holds)))))) (integralPair_of (integralCenteredApproximation_of traceAddressInteger_holds
            (automaticCenteredApproximation_of (integralCentering_of Automata.twoSlopesGrid_holds)))) (pisotPair_of_digits traceAddressPisot_holds
            (pisotDigitTable_of Pisot.pisotFrameExists_holds Pisot.commonUpperWord_holds
              (Pisot.pisotIntegerChange_of h.weak_finiteness
                (Pisot.pisotTrial_of h.weak_finiteness))
              (Pisot.orbitTableApprox_of h.weak_finiteness))))))
      (multiplesMarginal_of (densityPower_of hE
        (rationalPrimes_of (rationalPrimesX_of MorphicInputs.ergodicLift_holds
          (rationalPrimesDecorated_of boundedComponents_of
            (recurrentCopies_of tileFrequencies_of)))))))

/-- Paper: `d:block` for `μ` and `λ` and `d:mobius` (Corollary "Möbius and Liouville", both
sentences), from the inputs `BlockMobiusInputs` alone: the block form `d:block-eq` for every
`D ≥ 1`, `F ∈ C(X_w)` and partitions into `o(N)` intervals, and `∑_{n≤N} μ(n) m(n) = o(N)`,
`∑_{n≤N} λ(n) m(n) = o(N)` for every complex morphic sequence `m` in both indexings. -/
theorem block_mobius_D (h : BlockMobiusInputs) :
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ F : C(P.OrbitClosure, ℂ),
      BlockOrthogonality P D F (fun _ => mobiusC) ∧
        BlockOrthogonality P D F (fun _ => liouvilleC)) ∧
    (∀ P : MorphicPresentation,
      SequenceOrthogonal mobiusC P.word ∧ SequenceOrthogonal mobiusC (fun n => P.word (n - 1)) ∧
        SequenceOrthogonal liouvilleC P.word ∧
        SequenceOrthogonal liouvilleC (fun n => P.word (n - 1))) := by
  have hAC : ACTransfer := h.acTransfer
  exact ⟨fun P D hD F => mobius_liouville_block fullyActiveCorrelationBound_holds
      MorphicInputs.lebesgueSpectralDecomposition_holds blockExtraction jointLimitInvariance twoPointFlatSpectrum hAC P D hD F,
    fun P => mobius_liouville_sequence fullyActiveCorrelationBound_holds MorphicInputs.lebesgueSpectralDecomposition_holds
      blockExtraction jointLimitInvariance twoPointFlatSpectrum hAC P⟩

/-- Paper: master:D (Theorem D, "Morphic orbit orthogonality").
(i) For every morphic word `w`, fixed `D ≥ 1`, fixed `F ∈ C(X_w)` and every fixed
bounded multiplicative `u` with vanishing means on all progressions,
`sup_{x ∈ X_w} sup_{I ⊆ [1,N]} |∑_{n∈I} u(n) F(T^{Dn}x)| = o(N)`, uniformly under an
additional nonnegative shift of the orbit.
(ii) The same holds on every continuous shift-commuting factor.
(iii) For `u = μ` and `u = λ` the block form `d:block-eq` holds for every sequence of
partitions of `[1,N]` into `o(N)` intervals, the point chosen separately on each
interval. -/
theorem master_D (h : MasterDInputs) :
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (F : C(P.OrbitClosure, ℂ)) (u : ℕ → ℂ),
      CoprimeMultiplicative u → ProgressionAperiodic u →
        UniformLinearOrthogonality P D F u) ∧
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (Y : Type) [TopologicalSpace Y]
      (S : Y → Y) (φ : C(P.OrbitClosure, Y)), Function.Surjective φ →
      (∀ x, φ (P.orbitShift x) = S (φ x)) → ∀ (G : C(Y, ℂ)) (u : ℕ → ℂ),
      CoprimeMultiplicative u → ProgressionAperiodic u →
        FactorUniformLinearOrthogonality S D G u) ∧
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ F : C(P.OrbitClosure, ℂ),
      BlockOrthogonality P D F (fun _ => mobiusC) ∧
        BlockOrthogonality P D F (fun _ => liouvilleC)) := by
  have hAC : ACTransfer := h.acTransfer
  have hPF : ProjectedFlatnessModel :=
    projectedFlatnessModel_of (projectedFlatnessAtHeight_of
      (projectedFlatnessConvergent_of (oaiDivisorGraphEstimate_of_highTrace oaiHighTrace_holds)
        MorphicInputs.oaiDivisorIntervalMass_holds
        rawLowerBound_holds
        (centeringNegligible_of (shortArcsCutoff_of MorphicInputs.herglotzIsometry_holds
          (shortProjected_of (shortProjectedMajor_of_sqrt (rationalShortSqrt_of
            (zeroFreqShortSqrt_of (zeroFreqHeightSqrt_holds_near
              mrPretentiousNear_holds))
            residueIndicatorComponents_holds))
            (shortProjectedMinor_of (minorShort_holds))))
          qualitativeRoughFourier_holds primeReciprocalInput_holds MorphicInputs.herglotzIsometry_holds)))
  have hWR : WeightSpectrumRational := weightSpectrumRational_of
    (weightSpectrumInitial_of MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds
      (weightSpectrumOneBounded_of MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds
        (oneBoundedCommonModel_of twistChoice_holds hPF)))
    MorphicInputs.rationalSpectralSubspace_holds MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds
  have hmain := main_orthogonality MorphicInputs.lebesgueSpectralDecomposition_holds
    mainExtraction jointLimitInvariance hAC hWR
    (rationalPairing_of (logPhase_of (logFactors_of (wordGrowthType_of MorphicInputs.perronPositive_holds) (exponentialPhase_of MorphicInputs.perronPositive_holds)
      (polynomialFactorPhase_of (orderedListPhase_of MorphicInputs.perronPositive_holds))
      (orderedListPhase_of MorphicInputs.perronPositive_holds)) cylinderRecoding_holds) (heightProjectionJoint_of
      (twistAlternative_of twistChoice_holds
        (twistNonzero_of MorphicInputs.herglotzIsometry_holds MorphicInputs.spectralDomination_holds hPF)
        (twistZero_of (extensionShortHeight_of
          (windowShortHeight_of_sqrt
            (charWindowHeightSqrt_of (zeroFreqHeightSqrt_holds_near
              mrPretentiousNear_holds))
            residueIndicatorComponents_holds))))))
  refine ⟨hmain, ?_, ?_⟩
  · intro P D hD Y _ S φ hsurj hcomm G u hu hap
    exact factorOrthogonality_of_main S φ hsurj hcomm D G u (hmain P D hD (G.comp φ) u hu hap)
  · intro P D hD F
    exact mobius_liouville_block fullyActiveCorrelationBound_holds
      MorphicInputs.lebesgueSpectralDecomposition_holds blockExtraction jointLimitInvariance twoPointFlatSpectrum
      hAC P D hD F

end

end GelfondSarnak.Morphic
