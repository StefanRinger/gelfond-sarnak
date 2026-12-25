import GelfondSarnak.Automata.WindowContractionTheorem

/-!
# The same window bound on the original finite data measure

The window-transfer interface uses an original finite measure of bounded
mass. Its mass is never divided out. The distinguished zero offset costs
the original event mass, while every foreign offset keeps its original
event-intersected marginal. Their common budget is the maximum of the
original mass and marginal bounds.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators

/-- Paper: b:finite-window, b:thm-window-transfer. The exact original
offset moment bound holds on every finite data measure, without changing
its event, its positive masses, or any of its individual marginals. -/
theorem integral_automataOffsetMomentMajorant_le_finite {Ω : Type*} [MeasurableSpace Ω]
    {s R Q m : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hR : 0 < R) (hQ : 0 < Q) (hdiv : R ^ m ∣ Q)
    (j₀ : Fin s) (bad : Fin s → Finset (Fin R)) (D : Ω → Fin s → Fin Q)
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j))
    (C : ℝ) (hC : 0 ≤ C) (hmass : μ.real E ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E (fun x => D x j) C)
    (g : ℝ) (hg : 0 ≤ g) (hsg : (s : ℝ) * g ≤ 1)
    (hbad : ∀ j, j ≠ j₀ → ((bad j).card : ℝ) / (R : ℝ) ≤ 1 / (8 * (s : ℝ))) :
    (∫ x in E, automataOffsetMomentMajorant (m := m) hR j₀ bad (D x) g ∂μ) ≤
      C * Real.exp (-3 * g * (m : ℝ) / 8) := by
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let F (j : Fin s) (x : Ω) : ℝ := Real.exp ((s : ℝ) * g / 2 *
    automataForeignFailureCount j₀ bad (fun h j => radixPrefix hR m (D x j) h) j)
  have hFi (j : Fin s) : Integrable (F j) (μ.restrict E) := by
    by_cases hj : j = j₀
    · simp only [F, automataForeignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero,
        Real.exp_zero]
      exact integrable_const 1
    · simpa only [F, automataForeignFailureCount, hj, ite_false] using
        integrable_finite_marginal (μ.restrict E) (fun x => D x j) (hD j hj)
          (fun d => Real.exp ((s : ℝ) * g / 2 * blockFailureCount (bad j) (radixPrefix hR m d)))
  have hmoment (j : Fin s) : (∫ x in E, F j x ∂μ) ≤ C * Real.exp (g * (m : ℝ) / 8) := by
    by_cases hj : j = j₀
    · have hexp : 1 ≤ Real.exp (g * (m : ℝ) / 8) := Real.one_le_exp_iff.mpr (by positivity)
      have hb : μ.real E ≤ C * Real.exp (g * (m : ℝ) / 8) :=
        hmass.trans (by nlinarith)
      simpa only [F, automataForeignFailureCount, hj, ite_true, Nat.cast_zero, mul_zero,
        Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one] using hb
    · simpa only [F, automataForeignFailureCount, hj, ite_false] using
        original_marginal_blockFailure_moment_le μ E (fun x => D x j) (hD j hj)
          C hC (hbound j hj) hR hQ hdiv hs (bad j) g hg hsg (hbad j hj)
  calc
    _ = Real.exp (-g * (m : ℝ) / 2) *
        ((∑ j : Fin s, ∫ x in E, F j x ∂μ) / (s : ℝ)) := by
      simp only [automataOffsetMomentMajorant]
      rw [integral_const_mul, integral_div, integral_finsetSum _ (fun j _ => hFi j)]
    _ ≤ Real.exp (-g * (m : ℝ) / 2) *
        ((∑ _j : Fin s, C * Real.exp (g * (m : ℝ) / 8)) / (s : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hmoment j) hsR.le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hsR.ne', mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- Paper: b:finite-window. The two actual pointwise losses are
bounded by the same positive-power scale, with the literal one-block loss. -/
theorem halfWindow_majorant_power_le {q b : ℕ} (hq : 2 ≤ q) (hb : 0 < b)
    (length : ℕ) (g : ℝ) (hg : 0 ≤ g) (kappa K : ℝ) (hK : 0 ≤ K) :
    K * ((q : ℝ) ^ length) ^ (-kappa) +
      Real.exp (-3 * g * (halfWindowBlockCount length b : ℝ) / 8) ≤
      (K + Real.exp (3 * g / 8)) *
        ((q : ℝ) ^ length) ^ (-halfWindowSaving q b kappa g) := by
  have hbase : 1 ≤ (q : ℝ) ^ length :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hreset : ((q : ℝ) ^ length) ^ (-kappa) ≤
      ((q : ℝ) ^ length) ^ (-halfWindowSaving q b kappa g) :=
    Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_left _ _))
  have hblock : ((q : ℝ) ^ length) ^ (-3 * g / (16 * (b : ℝ) * Real.log q)) ≤
      ((q : ℝ) ^ length) ^ (-halfWindowSaving q b kappa g) := by
    simpa only [neg_div, neg_mul, halfWindowSaving] using
      Real.rpow_le_rpow_of_exponent_le hbase
        (neg_le_neg (min_le_right kappa (3 * g / (16 * (b : ℝ) * Real.log q))))
  have h := add_le_add (mul_le_mul_of_nonneg_left hreset hK)
    ((exp_halfWindowBlockCount_le_rpow hq hb length g hg).trans
      (mul_le_mul_of_nonneg_left hblock (Real.exp_pos _).le))
  simpa only [add_mul] using h

namespace WindowContractionData

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} {frames : ∀ j, ResetFrame (M j)}
  {hq : 2 ≤ q} {selected : Fin s} {n : ℕ}
  (data : WindowContractionData frames hq selected n)

/-- Paper: b:finite-window, b:thm-window-transfer. The actual finite
data mass and original offset marginal produce the same power saving.
No normalization of the data measure or event is performed. -/
theorem integral_majorant_finite_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (length : ℕ)
    (D : Ω → Fin s → Fin (q ^ length))
    (hD : ∀ j, j ≠ selected → Measurable (fun x => D x j))
    (B : ℝ) (hmass : μ.real Set.univ ≤ B) (C : ℝ)
    (hbound : ∀ j, j ≠ selected → OriginalMarginalBound μ E (fun x => D x j) C) :
    (∫ x in E, data.majorant length (D x) ∂μ) ≤
      max B C * data.constant * ((q : ℝ) ^ length) ^ (-data.saving) := by
  have hbudget : 0 ≤ max B C :=
    (measureReal_nonneg : 0 ≤ μ.real Set.univ).trans (hmass.trans (le_max_left B C))
  have hmassE : μ.real E ≤ max B C :=
    (measureReal_mono (Set.subset_univ E)).trans (hmass.trans (le_max_left B C))
  let D' (x : Ω) (j : Fin s) := Fin.cast (windowPowerSplit q length) (D x j)
  let upper (x : Ω) (j : Fin s) := upperOffset (hq := hq) length (D x j)
  have hD' (j : Fin s) (hj : j ≠ selected) : Measurable (fun x => D' x j) :=
    (measurable_of_finite (Fin.cast (windowPowerSplit q length))).comp (hD j hj)
  have hupper (j : Fin s) (hj : j ≠ selected) : Measurable (fun x => upper x j) :=
    (measurable_of_finite (upperOffset (hq := hq) length)).comp (hD j hj)
  have hb (j : Fin s) (hj : j ≠ selected) :
      OriginalMarginalBound μ E (fun x => D' x j) (max B C) :=
    originalMarginalBound_finCast μ E (windowPowerSplit q length) (fun x => D x j) _
      (originalMarginalBound_mono_constant μ E (fun x => D x j) (le_max_right B C) (hbound j hj))
  have hupperbound := originalMarginalBounds_finLowHigh_upper μ E
    (pow_pos (by omega : 0 < q) (length / 2))
    (pow_pos (by omega : 0 < q) (length - length / 2)) selected D' hD' (max B C) hb
  have hmoment := integral_automataOffsetMomentMajorant_le_finite
    (m := halfWindowBlockCount length data.scales.blockLength) μ E
    (pow_pos (by omega : 0 < q) data.scales.blockLength)
    (pow_pos (by omega : 0 < q) (length - length / 2))
    (halfWindowBlockCount_dvd q length data.scales.blockLength) selected data.scales.badSet
    upper hupper (max B C) hbudget hmassE hupperbound data.gap data.gap_pos.le
    data.gap_cap data.scales.badSet_fraction
  have hmomentInt := integrable_automataOffsetMomentMajorant
    (m := halfWindowBlockCount length data.scales.blockLength) (μ.restrict E)
    (pow_pos (by omega : 0 < q) data.scales.blockLength) selected data.scales.badSet
    upper hupper data.gap
  let entry := data.resetConstant * ((q : ℝ) ^ length) ^ (-data.resetSaving)
  have hentry : 0 ≤ entry := mul_nonneg data.resetConstant_pos.le (Real.rpow_nonneg (by positivity) _)
  calc
    _ = μ.real E * entry + ∫ x in E,
        automataOffsetMomentMajorant (m := halfWindowBlockCount length data.scales.blockLength)
          (pow_pos (by omega : 0 < q) data.scales.blockLength) selected data.scales.badSet
          (upper x) data.gap ∂μ := by
      rw [show (fun x => data.majorant length (D x)) =
        (fun x => entry + automataOffsetMomentMajorant
          (m := halfWindowBlockCount length data.scales.blockLength)
          (pow_pos (by omega : 0 < q) data.scales.blockLength) selected data.scales.badSet
          (upper x) data.gap) from rfl]
      rw [integral_add (integrable_const _) hmomentInt, setIntegral_const, smul_eq_mul]
    _ ≤ max B C * entry + max B C *
        Real.exp (-3 * data.gap * (halfWindowBlockCount length data.scales.blockLength : ℝ) / 8) :=
      add_le_add (mul_le_mul_of_nonneg_right hmassE hentry) hmoment
    _ = max B C * (entry +
        Real.exp (-3 * data.gap * (halfWindowBlockCount length data.scales.blockLength : ℝ) / 8)) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc, constant, saving] using mul_le_mul_of_nonneg_left
        (halfWindow_majorant_power_le hq data.scales.blockLength_pos length data.gap
          data.gap_pos.le data.resetSaving data.resetConstant data.resetConstant_pos.le) hbudget

/-- Paper: b:finite-window, b:thm-window-transfer. The complete
actual circle-window correlation has the power bound on the original
finite data measure required by the retained-window interface. -/
theorem integral_circle_finite_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (history : ∀ j, ∃ word, (M j).image Finset.univ word = (incoming j).val.1)
    (length : ℕ) (offset : Ω → Fin s → ℝ) (hoffset : ∀ x, offset x selected = 0)
    (hD : ∀ j, j ≠ selected → Measurable (fun x =>
      windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j))
    (B : ℝ) (hmass : μ.real Set.univ ≤ B) (C : ℝ)
    (hbound : ∀ j, j ≠ selected → OriginalMarginalBound μ E
      (fun x => windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x) j) C) :
    (∫ x in E, functionWindowCorrelation (volume : Measure UnitAddCircle)
      (haarCellProduct (AddMonoidHom.id UnitAddCircle) (q ^ length)
        (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
          (incoming j) (outgoing j) length) (offset x)) n ∂μ) ≤
      max B C * data.constant * ((q : ℝ) ^ length) ^ (-data.saving) := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let D (x : Ω) := windowOffsetResidues (pow_pos (by omega : 0 < q) length) (offset x)
  apply le_trans _ (data.integral_majorant_finite_bound μ E length D hD B hmass C hbound)
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => functionWindowCorrelation_nonneg _ _ _)
    (data.integrable_majorant (μ.restrict E) length D hD)
  exact Filter.Eventually.of_forall fun x => data.correlation_le_majorant volume
    centered hcentered parity incoming outgoing history length (AddMonoidHom.id UnitAddCircle)
    measurable_id (offset x) (hoffset x)
    (fun u => (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle)) (fun _ => rfl)

end WindowContractionData
end
end GelfondSarnak.Automata
