import GelfondSarnak.ArithmeticTools.TwoSlopesHaar
import GelfondSarnak.ArithmeticTools.TwoSlopesDecay

/-!
# Automaton labels of two slopes and the reduction to the block gap

Paper, proof of Lemma `b:two-slopes`. The labels are `F_0` (reference, slope `c`, offset `0`,
centred), the other labels `F_j` of slope `c` and the labels `F'_j` of slope `d`. They form the
foreign family `{j // j ≠ selected} ⊕ Fin J'` of the multi-slope pipeline of
`TwoSlopesFramed.lean`. This file proves:

* the finite two-slope cell cube of the actual automaton entries is the tracked entry cube of the
  label family, with the incoming images and arbitrary initial carries;
* the Haar window correlation is controlled by the raw entry bound;
* from the data of a strict block gap (`TSGapData`) for the label profile the conclusion
  `AutomatonTwoSlopesBound` follows, with the literal marginal hypothesis on `β_j`
  (`j ≠ selected`), nothing on `β'`, and the bound linear in `max 1 C`.

The block gap itself (paper paragraphs "Control words" to "Isolating the reference vertex") is
constructed in `TwoSlopesGap*.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators
open GelfondSarnak.Automata

/-- Equality of finite input moduli leaves the tracked entry average unchanged. -/
theorem tsEntryAverage_cast_modulus' {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] {M : Automaton q S} (F : ResetFrame M)
    {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
    {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
    (σ : SlopeProfile O) {a R T : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (hRT : R = T) (state : TSEntryConfig F Ff σ a) (D : O → Fin R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsEntryAverage F Ff σ hq centered length state (fun o => Fin.cast hRT (D o)) outgoing
        outgoingf =
      tsEntryAverage F Ff σ hq centered length state D outgoing outgoingf := by
  subst T
  rfl

/-! ### The label family -/

/-- The foreign labels: the other labels of slope `c` and the labels of slope `d`. -/
abbrev TSLabel (J J' : ℕ) (selected : Fin J) : Type := {j : Fin J // j ≠ selected} ⊕ Fin J'

section LabelFamily

variable {q J J' : ℕ}

/-- The state types of the foreign labels. -/
def tsLabelStates (S : Fin J → Type) (S' : Fin J' → Type) (selected : Fin J) :
    TSLabel J J' selected → Type
  | Sum.inl j => S j.val
  | Sum.inr j => S' j

instance tsLabelStates.instFintype (S : Fin J → Type) [∀ j, Fintype (S j)]
    (S' : Fin J' → Type) [∀ j, Fintype (S' j)] (selected : Fin J) :
    ∀ o, Fintype (tsLabelStates S S' selected o)
  | Sum.inl j => (inferInstance : Fintype (S j.val))
  | Sum.inr j => (inferInstance : Fintype (S' j))

instance tsLabelStates.instDecidableEq (S : Fin J → Type) [∀ j, DecidableEq (S j)]
    (S' : Fin J' → Type) [∀ j, DecidableEq (S' j)] (selected : Fin J) :
    ∀ o, DecidableEq (tsLabelStates S S' selected o)
  | Sum.inl j => (inferInstance : DecidableEq (S j.val))
  | Sum.inr j => (inferInstance : DecidableEq (S' j))

variable {S : Fin J → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (F : ∀ j, ResetFrame (M j))
  {S' : Fin J' → Type} [∀ j, Fintype (S' j)] [∀ j, DecidableEq (S' j)]
  {M' : ∀ j, Automaton q (S' j)} (F' : ∀ j, ResetFrame (M' j)) (selected : Fin J)

/-- The automata of the foreign labels. -/
def tsLabelAutomaton (M : ∀ j, Automaton q (S j)) (M' : ∀ j, Automaton q (S' j))
    (selected : Fin J) : ∀ o, Automaton q (tsLabelStates S S' selected o)
  | Sum.inl j => M j.val
  | Sum.inr j => M' j

/-- The reset frames of the foreign labels. -/
def tsLabelFrame : ∀ o, ResetFrame (tsLabelAutomaton M M' selected o)
  | Sum.inl j => F j.val
  | Sum.inr j => F' j

/-- Tracked image/state pairs of the foreign labels. -/
def tsLabelImage (image : ∀ j, Automaton.ImageState (S := S j))
    (image' : ∀ j, Automaton.ImageState (S := S' j)) :
    ∀ o, Automaton.ImageState (S := tsLabelStates S S' selected o)
  | Sum.inl j => image j.val
  | Sum.inr j => image' j

/-- The slope profile: reference slope `c`, other labels of slope `c`, labels of slope `d`. -/
def tsLabelProfile (c d : ℕ) (hdc : d ≤ c) : SlopeProfile (TSLabel J J' selected) where
  main := c
  foreign := Sum.elim (fun _ => c) (fun _ => d)
  foreign_le := by
    rintro (j | j)
    · exact le_rfl
    · exact hdc

/-- The incoming tracked configuration: the literal incoming pairs at every vertex and arbitrary
initial carries. -/
def tsIncomingConfig {a : ℕ} (c d : ℕ) (hdc : d ≤ c)
    (incoming : ∀ j, Automaton.ImageState (S := S j))
    (incoming' : ∀ j, Automaton.ImageState (S := S' j))
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c) :
    TSEntryConfig (F selected) (tsLabelFrame F F' selected) (tsLabelProfile selected c d hdc) a :=
  ((fun _ => incoming selected), (fun o _ => tsLabelImage selected incoming incoming' o),
    r selected, Sum.elim (fun j => r j.val) r')

/-- Actual image histories make the incoming configuration reachable. -/
theorem tsIncomingConfig_reachable {a : ℕ} (c d : ℕ) (hdc : d ≤ c)
    (incoming : ∀ j, Automaton.ImageState (S := S j))
    (incoming' : ∀ j, Automaton.ImageState (S := S' j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (history' : ∀ j, ∃ word, (M' j).image Finset.univ word = (incoming' j).val.1)
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c) :
    TSEntryConfig.Reachable (F selected) (tsLabelFrame F F' selected)
      (tsLabelProfile selected c d hdc)
      (tsIncomingConfig F F' selected c d hdc incoming incoming' r r') := by
  refine ⟨fun _ => history selected, ?_⟩
  rintro (j | j) _
  · exact history j.val
  · exact history' j

/-- Paper, proof of `b:two-slopes`, "Cells and carries": the finite two-slope cell cube of the
actual automaton entries is the tracked entry cube of the label family. -/
theorem tsCellCube_eq_tsEntryCube {a : ℕ} (hq : 2 ≤ q) (c d : ℕ) (hdc : d ≤ c)
    (centered : Fin J → Bool) (hcentered : centered selected = true) (parity : Fin J → ℕ)
    (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (centered' : Fin J' → Bool) (parity' : Fin J' → ℕ)
    (incoming' outgoing' : ∀ j, Automaton.ImageState (S := S' j)) (length : ℕ)
    (D : Fin J → Fin (q ^ length)) (D' : Fin J' → Fin (q ^ length))
    (hD : (D selected).val = 0)
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c)
    (u : CarryInput a (q ^ length)) :
    tsCellCube (q ^ length) c d
        (fun j => (F j).windowEntryTable hq (centered j) (parity j) (incoming j) (outgoing j)
          length)
        (fun j => (F' j).windowEntryTable hq (centered' j) (parity' j) (incoming' j)
          (outgoing' j) length)
        u D D' (fun j ω => (r j ω).val) (fun j ω => (r' j ω).val) =
      tsEntryCube (F selected) (tsLabelFrame F F' selected) (tsLabelProfile selected c d hdc) hq
        (Sum.elim (fun j => centered j.val) centered') length
        (tsIncomingConfig F F' selected c d hdc incoming incoming' r r')
        (tsOffsets selected D D') u (outgoing selected)
        (tsLabelImage selected outgoing outgoing') := by
  simp only [tsCellCube, Local.conjugatePow_mul, Local.conjugatePow_prod,
    ResetFrame.windowEntryTable_eq_wordEntry, ResetFrame.conjugatePow_wordEntry,
    fixedLSDWord_mod_eq]
  simp_rw [prod_eq_selected_mul_prod_ne selected]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [tsEntryCube, Fintype.prod_sum_type, mul_assoc]
  congr 1
  · apply Finset.prod_congr rfl
    intro ω _
    simp only [hcentered, hD]
    rfl
  congr 1
  · rw [Finset.prod_comm]
    exact Finset.prod_congr (by ext; simp) (fun _ _ => Finset.prod_congr rfl (fun _ _ => rfl))
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl (fun _ _ => Finset.prod_congr rfl (fun _ _ => rfl))

/-- The complete finite two-slope cell average is the tracked entry average. -/
theorem tsCellAverage_eq_tsEntryAverage {a : ℕ} (hq : 2 ≤ q) (c d : ℕ) (hdc : d ≤ c)
    (centered : Fin J → Bool) (hcentered : centered selected = true) (parity : Fin J → ℕ)
    (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (centered' : Fin J' → Bool) (parity' : Fin J' → ℕ)
    (incoming' outgoing' : ∀ j, Automaton.ImageState (S := S' j)) (length : ℕ)
    (D : Fin J → Fin (q ^ length)) (D' : Fin J' → Fin (q ^ length))
    (hD : (D selected).val = 0)
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c) :
    tsCellAverage (q ^ length) c d
        (fun j => (F j).windowEntryTable hq (centered j) (parity j) (incoming j) (outgoing j)
          length)
        (fun j => (F' j).windowEntryTable hq (centered' j) (parity' j) (incoming' j)
          (outgoing' j) length)
        D D' (fun j ω => (r j ω).val) (fun j ω => (r' j ω).val) =
      tsEntryAverage (F selected) (tsLabelFrame F F' selected) (tsLabelProfile selected c d hdc)
        hq (Sum.elim (fun j => centered j.val) centered') length
        (tsIncomingConfig F F' selected c d hdc incoming incoming' r r')
        (tsOffsets selected D D') (outgoing selected)
        (tsLabelImage selected outgoing outgoing') := by
  simp only [tsCellAverage, tsEntryAverage, card_carryInput,
    tsCellCube_eq_tsEntryCube F F' selected hq c d hdc centered hcentered parity incoming
      outgoing centered' parity' incoming' outgoing' length D D' hD r r']

/-- Paper, proof of `b:two-slopes`: a bound on the tracked entry averages at the incoming
configurations with arbitrary initial carries gives the Haar window correlation of the actual
two-slope product. -/
theorem twoSlopeCorrelation_le_of_entryBound
    {Group : Type*} [AddCommGroup Group] [MeasurableSpace Group]
    [MeasurableAdd Group] [MeasurableAdd₂ Group] {n : ℕ}
    (measure : Measure Group) [IsProbabilityMeasure measure] [IsAddLeftInvariant measure]
    (hq : 2 ≤ q) (c d : ℕ) (hdc : d ≤ c)
    (centered : Fin J → Bool) (hcentered : centered selected = true) (parity : Fin J → ℕ)
    (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (centered' : Fin J' → Bool) (parity' : Fin J' → ℕ)
    (incoming' outgoing' : ∀ j, Automaton.ImageState (S := S' j)) (length : ℕ)
    (embedding : Group →+ UnitAddCircle) (hmeasurable : Measurable embedding)
    (β : Fin J → ℝ) (β' : Fin J' → ℝ) (hβ : β selected = 0)
    (shift : Fin (q ^ length) → Group)
    (hshift : ∀ u, embedding (shift u) =
      (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hentry : ∀ (r : Fin J → CubeVertex (n + 1) → SlopeCarry (n + 1) c)
      (r' : Fin J' → CubeVertex (n + 1) → SlopeCarry (n + 1) c),
      Real.sqrt ‖tsEntryAverage (F selected) (tsLabelFrame F F' selected)
        (tsLabelProfile selected c d hdc) hq (Sum.elim (fun j => centered j.val) centered') length
        (tsIncomingConfig F F' selected c d hdc incoming incoming' r r')
        (tsOffsets selected (windowOffsetResidues (pow_pos (by omega : 0 < q) length) β)
          (windowOffsetResidues (pow_pos (by omega : 0 < q) length) β'))
        (outgoing selected) (tsLabelImage selected outgoing outgoing')‖ ≤ bound) :
    functionWindowCorrelation measure
      (twoSlopeProduct embedding (q ^ length) c d
        (fun j => (F j).windowEntryTable hq (centered j) (parity j) (incoming j) (outgoing j)
          length)
        (fun j => (F' j).windowEntryTable hq (centered' j) (parity' j) (incoming' j)
          (outgoing' j) length) β β') n ≤ bound := by
  have hQ : 0 < q ^ length := pow_pos (by omega) length
  apply twoSlopeCorrelation_le_of_cellBound measure hQ embedding hmeasurable c d hdc
    _ _ (fun j k => (F j).norm_windowEntryTable_le_one hq _ _ _ _ _ k)
    (fun j k => (F' j).norm_windowEntryTable_le_one hq _ _ _ _ _ k) β β' shift hshift
    bound hbound
  intro r r' hr hr'
  have h := hentry (fun j ω => ⟨r j ω, Nat.lt_succ_of_le (hr j ω)⟩)
    (fun j ω => ⟨r' j ω, Nat.lt_succ_of_le (hr' j ω)⟩)
  rw [← tsCellAverage_eq_tsEntryAverage F F' selected hq c d hdc centered hcentered parity
    incoming outgoing centered' parity' incoming' outgoing' length _ _
    (by simp [windowOffsetResidues, windowReadout, hβ])] at h
  exact h

end LabelFamily

/-! ### From the block gap to `AutomatonTwoSlopesBound` -/

section Assembly

universe u v

variable {q J J' : ℕ}
  {S : Fin J → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (F : ∀ j, ResetFrame (M j))
  {S' : Fin J' → Type} [∀ j, Fintype (S' j)] [∀ j, DecidableEq (S' j)]
  {M' : ∀ j, Automaton q (S' j)} (F' : ∀ j, ResetFrame (M' j)) (selected : Fin J)

/-- Paper, proof of `b:two-slopes`, "Iteration" and final estimate: the data of a strict block
gap for the label profile with slopes `c, d` prime to `q` give the conclusion of the lemma for
these slopes, with constants depending only on the gap data. -/
theorem automatonTwoSlopesBound_of_gapData (hq : 2 ≤ q) (n c d : ℕ) (hdc : d ≤ c)
    (hcop : Nat.Coprime c q) (hcopd : Nat.Coprime d q)
    (data : TSGapData selected (F selected) (tsLabelFrame F F' selected)
      (tsLabelProfile selected c d hdc) hq (n + 1)) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ AutomatonTwoSlopesBound.{u, v} hq F F' selected n c d ζ K := by
  have hcopf : ∀ o, Nat.Coprime ((tsLabelProfile (J' := J') selected c d hdc).foreign o) q := by
    rintro (j | j)
    · exact hcop
    · exact hcopd
  obtain ⟨g, kappa, K, hg, hsg, _hg1, hkappa, hK, hraw⟩ :=
    TSGapData.exists_rawEntry_moment_bound selected (F selected) (tsLabelFrame F F' selected)
      (tsLabelProfile selected c d hdc) data hcop hcopf
  refine ⟨halfWindowSaving q data.blockLength kappa g, K + Real.exp (3 * g / 8),
    halfWindowSaving_pos hq data.blockLength_pos hkappa hg, add_pos hK (Real.exp_pos _), ?_⟩
  intro length centered hcentered parity incoming outgoing history centered' parity' incoming'
    outgoing' history' Group _ _ _ _ measure _ _ embedding hmeasurable shift hshift Ω _ P _ E
    β β' hβ hβm C hC
  have hQ : 0 < q ^ length := pow_pos (by omega) length
  let Dw (ω : Ω) : Fin J → Fin (q ^ length) := windowOffsetResidues hQ (β ω)
  let Dc (ω : Ω) (j : Fin J) : Fin (q ^ (length / 2) * q ^ (length - length / 2)) :=
    Fin.cast (windowPowerSplit q length) (Dw ω j)
  let majorant (ω : Ω) : ℝ := K * ((q : ℝ) ^ length) ^ (-kappa) +
    automataOffsetMomentMajorant (m := halfWindowBlockCount length data.blockLength)
      (pow_pos (by omega : 0 < q) data.blockLength) selected data.bad
      (fun j => (finLowHighEquiv (q ^ (length / 2)) (q ^ (length - length / 2))
        (pow_pos (by omega : 0 < q) (length / 2)) (Dc ω j)).2) g
  have hpoint (ω : Ω) : functionWindowCorrelation measure
      (twoSlopeProduct embedding (q ^ length) c d
        (fun j => (F j).windowEntryTable hq (centered j) (parity j) (incoming j) (outgoing j)
          length)
        (fun j => (F' j).windowEntryTable hq (centered' j) (parity' j) (incoming' j)
          (outgoing' j) length) (β ω) (β' ω)) n ≤ majorant ω := by
    apply twoSlopeCorrelation_le_of_entryBound F F' selected measure hq c d hdc centered
      hcentered parity incoming outgoing centered' parity' incoming' outgoing' length embedding
      hmeasurable (β ω) (β' ω) (hβ ω) shift hshift
    · exact add_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _))
        (automataOffsetMomentMajorant_nonneg _ _ _ _ _)
    intro r r'
    have h := hraw length (Dc ω)
      (fun o => Fin.cast (windowPowerSplit q length)
        (windowOffsetResidues hQ (β' ω) o))
      (Sum.elim (fun j => centered j.val) centered')
      (tsIncomingConfig F F' selected c d hdc incoming incoming' r r')
      (tsIncomingConfig_reachable F F' selected c d hdc incoming incoming' history history' r r')
      (outgoing selected) (tsLabelImage selected outgoing outgoing')
    have hcast : tsOffsets selected (Dc ω)
        (fun o => Fin.cast (windowPowerSplit q length) (windowOffsetResidues hQ (β' ω) o)) =
        fun o => Fin.cast (windowPowerSplit q length)
          (tsOffsets selected (Dw ω) (windowOffsetResidues hQ (β' ω)) o) := by
      funext o
      rcases o with j | j <;> rfl
    rw [hcast, tsEntryAverage_cast_modulus' (F selected) (tsLabelFrame F F' selected)
      (tsLabelProfile selected c d hdc) hq _ length (windowPowerSplit q length)] at h
    exact h
  have hDm (j : Fin J) (hj : j ≠ selected) : Measurable (fun ω => Dc ω j) :=
    (measurable_of_finite (Fin.cast (windowPowerSplit q length))).comp
      (measurable_windowOffsetResidues_of hQ β j (hβm j))
  have hb (j : Fin J) (hj : j ≠ selected) :
      OriginalMarginalBound P E (fun ω => Dc ω j) (max 1 C) :=
    originalMarginalBound_finCast P E (windowPowerSplit q length) (fun ω => Dw ω j) _
      (originalMarginalBound_mono_constant P E (fun ω => Dw ω j) (le_max_right 1 C) (hC j hj))
  have hint := integral_halfWindow_original_majorant P E hq data.blockLength_pos length selected
    data.bad Dc hDm (max 1 C) (le_max_left 1 C) hb g hg.le hsg data.bad_fraction kappa K hK.le
  have hmajint : Integrable majorant (P.restrict E) := by
    apply (integrable_const _).add
    apply integrable_automataOffsetMomentMajorant
    intro j hj
    exact (measurable_of_finite _).comp ((measurable_of_finite _).comp (hDm j hj))
  calc (∫ ω in E, functionWindowCorrelation measure _ n ∂P) ≤ ∫ ω in E, majorant ω ∂P :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => functionWindowCorrelation_nonneg _ _ _)
          hmajint (Filter.Eventually.of_forall hpoint)
    _ ≤ _ := by simpa only [mul_assoc] using hint

end Assembly

end GelfondSarnak.ArithmeticTools
