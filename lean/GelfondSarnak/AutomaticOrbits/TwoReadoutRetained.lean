import GelfondSarnak.AutomaticOrbits.TwoReadoutLower
import GelfondSarnak.Carry.Marginals
import GelfondSarnak.Carry.RandomOffsets

/-!
# From the retained Haar correlation to Lemma `b:two-slopes`

Paper, `integer-fixed.tex`: after the lower elimination the retained factor is the Haar
correlation of the two-slope product with offsets `β_j = cρ_j + σ`, `β'_j = dρ_j + σ'`. This file
brings it to the form of `ArithmeticTools.TwoSlopesTableBound`:

* `twoSlopeProduct_translate`, `functionWindowCorrelation_add_right`: a translation of the base
  point by `-σ/c` removes the constant from the `c`-offsets (the `d`-offsets, on which nothing is
  assumed, absorb it);
* `originalMarginalBound_mul`: the marginal of `⌊Q{cρ}⌋` is bounded by `c` times the marginal
  bound of `⌊Q{ρ}⌋` (the event `⌊Q{cρ}⌋ = v` is a union of `c` events `⌊Q{ρ}⌋ = u`);
* `setIntegral_le_of_twoSlopesTableBound`: the bound for a finite measure of total mass at most
  `M` (normalization to a probability measure).
-/

set_option autoImplicit false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Local

/-! ## Translation of the base point -/

/-- The Haar correlation on the circle is invariant under translation of the function. -/
theorem functionWindowCorrelation_add_right (f : UnitAddCircle → ℂ) (y : UnitAddCircle) (n : ℕ) :
    Automata.functionWindowCorrelation (volume : Measure UnitAddCircle) (fun x => f (x + y)) n =
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle) f n := by
  unfold Automata.functionWindowCorrelation
  congr 1
  funext z
  congr 1
  have h : (fun x => Automata.functionCube (fun x => f (x + y)) z x) =
      fun x => Automata.functionCube f z (x + y) := by
    funext x
    unfold Automata.functionCube
    apply Finset.prod_congr rfl
    intro ω _
    rw [add_right_comm]
  rw [h]
  exact integral_add_right_eq_self (fun x => Automata.functionCube f z x) y

/-- Translating the base point by `-s/c` moves the constant `s` from the `c`-offsets to the
`d`-offsets. -/
theorem twoSlopeProduct_translate {J J' : ℕ} (Q c d : ℕ) (hc : 0 < c)
    (T : Fin J → ℕ → ℂ) (T' : Fin J' → ℕ → ℂ) (β : Fin J → ℝ) (β' : Fin J' → ℝ) (s : ℝ)
    (x : UnitAddCircle) :
    ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d T T' (fun j => β j + s) β'
        (x + ((-s / c : ℝ) : UnitAddCircle)) =
      ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d T T' β
        (fun j => β' j + (d : ℝ) * Int.fract (-s / c)) x := by
  have hcr : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    rw [← AddCircle.coe_add]
    unfold ArithmeticTools.twoSlopeProduct
    simp only [AddMonoidHom.id_apply, circleRepresentative_coe]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro j _
      have heq : (c : ℝ) * Int.fract (a + -s / c) + (β j + s) =
          ((c : ℝ) * Int.fract a + β j) +
            (((c : ℤ) * (⌊a⌋ - ⌊a + -s / c⌋) : ℤ) : ℝ) := by
        simp only [Int.fract]
        push_cast
        field_simp
        ring
      rw [heq, windowReadout_add_int]
    · apply Finset.prod_congr rfl
      intro j _
      have heq : (d : ℝ) * Int.fract (a + -s / c) + β' j =
          ((d : ℝ) * Int.fract a + (β' j + (d : ℝ) * Int.fract (-s / c))) +
            (((d : ℤ) * (⌊a⌋ + ⌊-s / c⌋ - ⌊a + -s / c⌋) : ℤ) : ℝ) := by
        simp only [Int.fract]
        push_cast
        ring
      rw [heq, windowReadout_add_int]

/-- The correlation with a constant in the `c`-offsets equals the correlation without it. -/
theorem twoSlope_correlation_shift {J J' : ℕ} (Q c d : ℕ) (hc : 0 < c)
    (T : Fin J → ℕ → ℂ) (T' : Fin J' → ℕ → ℂ) (β : Fin J → ℝ) (β' : Fin J' → ℝ) (s : ℝ) (n : ℕ) :
    Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d T T'
          (fun j => β j + s) β') n =
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d T T' β
          (fun j => β' j + (d : ℝ) * Int.fract (-s / c))) n := by
  let y : UnitAddCircle := ((-s / c : ℝ) : UnitAddCircle)
  have hF : ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d T T'
      (fun j => β j + s) β' =
      fun x => ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d T T' β
        (fun j => β' j + (d : ℝ) * Int.fract (-s / c)) (x + -y) := by
    funext x
    rw [← twoSlopeProduct_translate Q c d hc T T' β β' s (x + -y)]
    congr 1
    simp only [y, neg_add_cancel_right]
  rw [hF, functionWindowCorrelation_add_right]

/-! ## Marginals of multiplied offsets -/

/-- Paper, `b:two-slopes` hypothesis `Pr(E, ⌊Q{β_j}⌋ = v) ≪ 1/Q` for `β_j = cρ_j`: it follows
from the original marginal bound for `ρ_j` with `c` times the constant. -/
theorem originalMarginalBound_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : Set Ω) {s Q : ℕ} (hQ : 0 < Q) (c : ℕ) (hc : 0 < c) (ρ : Ω → Fin s → ℝ) (j : Fin s)
    {C : ℝ}
    (hmarg : OriginalMarginalBound μ E (fun ω => windowResiduesModulo hQ Q (ρ ω) j) C) :
    OriginalMarginalBound μ E
      (fun ω => windowOffsetResidues hQ (fun k => (c : ℝ) * ρ ω k) j) ((c : ℝ) * C) := by
  intro v
  let u : Fin c → Fin Q := fun m => ⟨((v.val + Q * m.val) / c) % Q, Nat.mod_lt _ hQ⟩
  have hsub : E ∩ (fun ω => windowOffsetResidues hQ (fun k => (c : ℝ) * ρ ω k) j) ⁻¹' {v} ⊆
      ⋃ m : Fin c, E ∩ (fun ω => windowResiduesModulo hQ Q (ρ ω) j) ⁻¹' {u m} := by
    intro ω hω
    obtain ⟨hE, hv⟩ := hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hv
    have hval : windowReadout Q ((c : ℝ) * ρ ω j) = v.val := by
      have := congrArg Fin.val hv
      simpa only [windowOffsetResidues] using this
    let k := windowReadout (c * Q) (ρ ω j)
    have hk : k < c * Q := windowReadout_lt (Nat.mul_pos hc hQ) _
    have hmod : k % Q = v.val := by
      rw [← hval, windowReadout_mul_eq_mod hQ hc]
    have hdiv : k / Q < c := by
      rw [Nat.div_lt_iff_lt_mul hQ]
      exact hk
    have hk' : k = v.val + Q * (k / Q) := by
      have := Nat.mod_add_div k Q
      omega
    have hread : windowReadout Q (ρ ω j) = k / c := by
      rw [windowReadout_div_refine hQ hc, show Q * c = c * Q by ring]
    refine Set.mem_iUnion.2 ⟨⟨k / Q, hdiv⟩, hE, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, u]
    apply Fin.ext
    simp only [windowResiduesModulo]
    rw [hread]
    conv_lhs => rw [hk']
  calc μ.real (E ∩ (fun ω => windowOffsetResidues hQ (fun k => (c : ℝ) * ρ ω k) j) ⁻¹' {v})
      ≤ μ.real (⋃ m : Fin c, E ∩ (fun ω => windowResiduesModulo hQ Q (ρ ω) j) ⁻¹' {u m}) := by
        exact measureReal_mono hsub
    _ ≤ ∑ m : Fin c, μ.real (E ∩ (fun ω => windowResiduesModulo hQ Q (ρ ω) j) ⁻¹' {u m}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _m : Fin c, C / (Q : ℝ) := Finset.sum_le_sum (fun m _ => hmarg (u m))
    _ = (c : ℝ) * C / Q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ## Normalization -/

/-- `b:two-slopes` for a finite measure of total mass at most `M`: the bound is multiplied by the
mass, and the marginal constant is divided by it. -/
theorem setIntegral_le_of_twoSlopesTableBound {Ω : Type} [MeasurableSpace Ω]
    [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (n q ℓ c d : ℕ) (hq : 2 ≤ q) {J J' : ℕ} (selected : Fin J)
    (T : Fin J → ℕ → ℂ) (T' : Fin J' → ℕ → ℂ) {ζ K : ℝ} (hK : 0 ≤ K)
    (htest : ArithmeticTools.TwoSlopesTableBound.{0, 0} n q ℓ c d hq selected T T' ζ K)
    (β : Ω → Fin J → ℝ) (β' : Ω → Fin J' → ℝ) (hsel : ∀ ω, β ω selected = 0)
    {C M : ℝ}
    (hmarg : ∀ j, j ≠ selected → OriginalMarginalBound μ E
      (fun ω => windowOffsetResidues (pow_pos (by omega : 0 < q) ℓ) (β ω) j) C)
    (hmass : μ.real Set.univ ≤ M) :
    (∫ ω in E, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) (q ^ ℓ) c d T T'
          (β ω) (β' ω)) n ∂μ) ≤
      max M C * K * ((q : ℝ) ^ ℓ) ^ (-ζ) := by
  haveI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hq0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast (show 0 < q by omega)) ℓ
  have hrpow : 0 ≤ ((q : ℝ) ^ ℓ) ^ (-ζ) := Real.rpow_nonneg hq0.le _
  have hM : 0 ≤ M := measureReal_nonneg.trans hmass
  by_cases hzero : μ Set.univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.1 hzero
    subst hμ
    simp only [Measure.restrict_zero, integral_zero_measure]
    exact mul_nonneg (mul_nonneg (hM.trans (le_max_left _ _)) hK) hrpow
  · have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    let P : Measure Ω := (μ Set.univ)⁻¹ • μ
    have hP : IsProbabilityMeasure P := ⟨by
      simp only [P, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hzero hfin⟩
    let m : ℝ := μ.real Set.univ
    have hm : 0 < m := by
      simp only [m, Measure.real]
      exact ENNReal.toReal_pos hzero hfin
    have hreal (A : Set Ω) : P.real A = μ.real A / m := by
      simp only [P, m, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv]
      ring
    have hmargP : ∀ j, j ≠ selected → OriginalMarginalBound P E
        (fun ω => windowOffsetResidues (pow_pos (by omega : 0 < q) ℓ) (β ω) j) (C / m) := by
      intro j hj v
      rw [hreal]
      have h := hmarg j hj v
      rw [div_le_iff₀ hm]
      calc _ ≤ C / ((q ^ ℓ : ℕ) : ℝ) := h
        _ = C / m / ((q ^ ℓ : ℕ) : ℝ) * m := by field_simp
    have hmeas : ∀ j, Measurable (fun ω => β ω j) := fun j => measurable_of_countable _
    have h := htest UnitAddCircle volume (AddMonoidHom.id UnitAddCircle) measurable_id
      (fun k => (((k.val : ℝ) / (q ^ ℓ : ℕ) : ℝ) : UnitAddCircle)) (fun k => rfl)
      Ω P E β β' hsel hmeas (C / m) hmargP
    have hint : (∫ ω in E, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) (q ^ ℓ) c d T T'
          (β ω) (β' ω)) n ∂μ) =
        m * ∫ ω in E, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
          (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) (q ^ ℓ) c d T T'
            (β ω) (β' ω)) n ∂P := by
      simp only [P, Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
      simp only [m, Measure.real]
      field_simp [(ENNReal.toReal_pos hzero hfin).ne']
    rw [hint]
    have hstep := mul_le_mul_of_nonneg_left h hm.le
    refine hstep.trans ?_
    have hmax : m * max 1 (C / m) = max m C := by
      rw [mul_max_of_nonneg _ _ hm.le, mul_one, mul_div_cancel₀ _ hm.ne']
    calc m * (max 1 (C / m) * K * ((q : ℝ) ^ ℓ) ^ (-ζ))
        = max m C * K * ((q : ℝ) ^ ℓ) ^ (-ζ) := by rw [← hmax]; ring
      _ ≤ max M C * K * ((q : ℝ) ^ ℓ) ^ (-ζ) := by
        apply mul_le_mul_of_nonneg_right _ hrpow
        apply mul_le_mul_of_nonneg_right _ hK
        exact max_le_max hmass le_rfl

end GelfondSarnak.AutomaticOrbits
