import GelfondSarnak.ArithmeticTools.TwoSlopesScalarPipeline

/-!
# From the scalar block gap to `ScalarTwoSlopesBound`

Paper, proof of Lemma `b:two-slopes`, scalar case: "The same result holds if all entries are
scalar digit characters and `F_0` is active." The finite two-slope cell cube of digit characters
is the scalar phase `e(θ_ν)` of the label family `{j ≠ selected} ⊕ Fin J'` at the incoming
carries; the cell average is the scalar backward operator applied to the constant row `1`. With a
strict scalar block gap the moment majorant of `Automata/WindowMomentPower.lean` gives the bound
`max(1,C)·K·Q^{-ζ}`. "In the scalar case omit the entry term": the low half of the digits is only
a continuation of norm at most one, with no reset error.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate
open GelfondSarnak.Automata

section LabelFamily

variable {q J J' : ℕ} (selected : Fin J)

/-- The incoming scalar configuration of the label family: arbitrary initial carries. -/
def tsScalarIncoming {a : ℕ} (c d : ℕ) (hdc : d ≤ c)
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c) :
    TSScalarConfig (tsTwoProfile selected (Fin J') c d hdc) a :=
  (r selected, Sum.elim (fun j => r j.val) r')

/-- Paper, proof of `b:two-slopes`, "Cells and carries", scalar case: the finite two-slope cell
cube of digit characters is the scalar phase of the label family. -/
theorem tsCellCube_eq_scalarPhase {a : ℕ} (hq : 2 ≤ q) (c d : ℕ) (hdc : d ≤ c)
    (w : Fin J → ℕ → ℝ) (w' : Fin J' → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (hw' : ∀ j, w' j 0 = 0)
    (length : ℕ) (D : Fin J → Fin (q ^ length)) (D' : Fin J' → Fin (q ^ length))
    (hD : (D selected).val = 0)
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c)
    (u : CarryInput a (q ^ length)) :
    tsCellCube (q ^ length) c d (fun j => digitCharacter q (w j))
        (fun j => digitCharacter q (w' j)) u D D' (fun j ω => (r j ω).val)
        (fun j ω => (r' j ω).val) =
      e (tsScalarPhase (tsTwoProfile selected (Fin J') c d hdc) hq (w selected)
        (Sum.elim (fun j => w j.val) w') length (tsScalarIncoming selected c d hdc r r')
        (tsOffsets selected D D') u) := by
  have hW : ∀ (v : ℕ → ℝ), v 0 = 0 → ∀ (e' x rr : ℕ) (ω : CubeVertex a),
      weightedDigitSum q v (slopeTotal e' u.1.val (fun i => (u.2 i).val) x rr ω % q ^ length) =
        tsWordWeight v (tsWord hq length e' u x rr ω) := by
    intro v hv e' x rr ω
    rw [tsWord, tsWordWeight_fixedLSDWord hq v hv]
  have hWj : ∀ (j : Fin J) (e' x rr : ℕ) (ω : CubeVertex a),
      weightedDigitSum q (w j) (slopeTotal e' u.1.val (fun i => (u.2 i).val) x rr ω % q ^ length) =
        tsWordWeight (w j) (tsWord hq length e' u x rr ω) := fun j => hW (w j) (hw j)
  have hWj' : ∀ (j : Fin J') (e' x rr : ℕ) (ω : CubeVertex a),
      weightedDigitSum q (w' j)
          (slopeTotal e' u.1.val (fun i => (u.2 i).val) x rr ω % q ^ length) =
        tsWordWeight (w' j) (tsWord hq length e' u x rr ω) := fun j => hW (w' j) (hw' j)
  unfold tsCellCube tsScalarPhase
  simp only [digitCharacter, ← e_sum, ← e_add, conjugatePow_e]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ selected, Fintype.sum_sum_type]
  simp only [hWj, hWj', hD, tsScalarIncoming, tsOffsets, tsTwoProfile, Sum.elim_inl,
    Sum.elim_inr]
  ring

/-- The complete finite two-slope cell average of digit characters is the scalar backward
operator applied to the constant row `1` at the incoming carries. -/
theorem tsCellAverage_eq_scalarOperator {a : ℕ} (hq : 2 ≤ q) (c d : ℕ) (hdc : d ≤ c)
    (w : Fin J → ℕ → ℝ) (w' : Fin J' → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (hw' : ∀ j, w' j 0 = 0)
    (length : ℕ) (D : Fin J → Fin (q ^ length)) (D' : Fin J' → Fin (q ^ length))
    (hD : (D selected).val = 0)
    (r : Fin J → CubeVertex a → SlopeCarry a c) (r' : Fin J' → CubeVertex a → SlopeCarry a c) :
    tsCellAverage (q ^ length) c d (fun j => digitCharacter q (w j))
        (fun j => digitCharacter q (w' j)) D D' (fun j ω => (r j ω).val)
        (fun j ω => (r' j ω).val) =
      tsScalarOperator (tsTwoProfile selected (Fin J') c d hdc) hq (w selected)
        (Sum.elim (fun j => w j.val) w') length (pow_pos (by omega : 0 < q) length)
        (tsOffsets selected D D') (fun _ => 1) (tsScalarIncoming selected c d hdc r r') := by
  rw [tsScalarOperator_eq]
  simp only [tsCellAverage, card_carryInput, mul_one,
    tsCellCube_eq_scalarPhase selected hq c d hdc w w' hw hw' length D D' hD r r']

end LabelFamily

/-! ### From the scalar block gap to `ScalarTwoSlopesBound` -/

section Assembly

universe u v

variable {q J J' : ℕ} (selected : Fin J)

/-- Paper, proof of `b:two-slopes`, scalar case, "Iteration" and final estimate: the data of a
strict scalar block gap for the label profile with slopes `c, d` give the conclusion of the lemma
for these slopes and weights, with constants depending only on the gap data. -/
theorem scalarTwoSlopesBound_of_gapData (hq : 2 ≤ q) (n c d : ℕ) (hdc : d ≤ c)
    (w : Fin J → ℕ → ℝ) (w' : Fin J' → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (hw' : ∀ j, w' j 0 = 0)
    (data : TSScalarGapData selected (tsTwoProfile selected (Fin J') c d hdc) hq (w selected)
      (Sum.elim (fun j => w j.val) w') (n + 1)) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ScalarTwoSlopesBound.{u, v} q hq w w' selected n c d ζ K := by
  obtain ⟨g, hg, hsg, _hg1, hmom⟩ := data.exists_moment_bound
  refine ⟨halfWindowSaving q data.blockLength 1 g, Real.exp (3 * g / 8),
    halfWindowSaving_pos hq data.blockLength_pos one_pos hg, Real.exp_pos _, ?_⟩
  intro length Group _ _ _ _ measure _ _ embedding hmeasurable shift hshift Ω _ P _ E
    β β' hβ hβm C hC
  have hq0 : 0 < q := by omega
  have hQ : 0 < q ^ length := pow_pos hq0 length
  let Dw (ω : Ω) : Fin J → Fin (q ^ length) := windowOffsetResidues hQ (β ω)
  let Dc (ω : Ω) (j : Fin J) : Fin (q ^ (length / 2) * q ^ (length - length / 2)) :=
    Fin.cast (windowPowerSplit q length) (Dw ω j)
  let majorant (ω : Ω) : ℝ :=
    automataOffsetMomentMajorant (m := halfWindowBlockCount length data.blockLength)
      (pow_pos hq0 data.blockLength) selected data.bad
      (fun j => (finLowHighEquiv (q ^ (length / 2)) (q ^ (length - length / 2))
        (pow_pos hq0 (length / 2)) (Dc ω j)).2) g
  have hpoint (ω : Ω) : functionWindowCorrelation measure
      (twoSlopeProduct embedding (q ^ length) c d (fun j => digitCharacter q (w j))
        (fun j => digitCharacter q (w' j)) (β ω) (β' ω)) n ≤ majorant ω := by
    apply twoSlopeCorrelation_le_of_cellBound measure hQ embedding hmeasurable c d hdc _ _
      (fun j k => by simp [digitCharacter]) (fun j k => by simp [digitCharacter])
      (β ω) (β' ω) shift hshift _ (automataOffsetMomentMajorant_nonneg _ _ _ _ _)
    intro r r' hr hr'
    have hD : (Dw ω selected).val = 0 := by simp [Dw, windowOffsetResidues, windowReadout, hβ]
    have hcell := tsCellAverage_eq_scalarOperator selected hq c d hdc w w' hw hw' length
      (Dw ω) (windowOffsetResidues hQ (β' ω)) hD
      (fun j x => ⟨r j x, Nat.lt_succ_of_le (hr j x)⟩)
      (fun j x => ⟨r' j x, Nat.lt_succ_of_le (hr' j x)⟩)
    have hcast : tsOffsets selected (Dc ω)
        (fun o => Fin.cast (windowPowerSplit q length) (windowOffsetResidues hQ (β' ω) o)) =
        fun o => Fin.cast (windowPowerSplit q length)
          (tsOffsets selected (Dw ω) (windowOffsetResidues hQ (β' ω)) o) := by
      funext o
      rcases o with j | j <;> rfl
    have h := hmom length (Dc ω)
      (fun o => Fin.cast (windowPowerSplit q length) (windowOffsetResidues hQ (β' ω) o))
      (tsScalarIncoming selected c d hdc (fun j x => ⟨r j x, Nat.lt_succ_of_le (hr j x)⟩)
        (fun j x => ⟨r' j x, Nat.lt_succ_of_le (hr' j x)⟩))
    rw [hcast, tsScalarOperator_cast_modulus _ hq _ _ length (windowPowerSplit q length) hQ,
      ← hcell] at h
    exact h
  have hDm (j : Fin J) (hj : j ≠ selected) : Measurable (fun ω => Dc ω j) :=
    (measurable_of_finite (Fin.cast (windowPowerSplit q length))).comp
      (measurable_windowOffsetResidues_of hQ β j (hβm j))
  have hb (j : Fin J) (hj : j ≠ selected) :
      OriginalMarginalBound P E (fun ω => Dc ω j) (max 1 C) :=
    originalMarginalBound_finCast P E (windowPowerSplit q length) (fun ω => Dw ω j) _
      (originalMarginalBound_mono_constant P E (fun ω => Dw ω j) (le_max_right 1 C) (hC j hj))
  have hint := integral_halfWindow_original_majorant P E hq data.blockLength_pos length selected
    data.bad Dc hDm (max 1 C) (le_max_left 1 C) hb g hg.le hsg data.bad_fraction 1 0 le_rfl
  simp only [zero_mul, zero_add] at hint
  have hmajint : Integrable majorant (P.restrict E) := by
    apply integrable_automataOffsetMomentMajorant
    intro j hj
    exact (measurable_of_finite _).comp ((measurable_of_finite _).comp (hDm j hj))
  calc (∫ ω in E, functionWindowCorrelation measure _ n ∂P) ≤ ∫ ω in E, majorant ω ∂P :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => functionWindowCorrelation_nonneg _ _ _)
          hmajint (Filter.Eventually.of_forall hpoint)
    _ ≤ _ := hint

end Assembly

end GelfondSarnak.ArithmeticTools
