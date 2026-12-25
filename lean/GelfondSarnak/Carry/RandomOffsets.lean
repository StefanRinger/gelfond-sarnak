module

public import GelfondSarnak.Carry.Measurability
public import GelfondSarnak.Carry.FiniteBound

@[expose] public section

/-!
# The random-offset power saving

The hypotheses concern the original one-offset residue laws in
intersection with the event. The other digit weights and the joint
law are arbitrary. All finite carries and both Haar models have
already been linked to the same explicit pointwise majorant.
-/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators

/-- Paper: `b:lem-randomoffsets`, the original offset residue modulo `Q₀`. -/
def windowResiduesModulo {s Q₀ : ℕ} (hQ₀ : 0 < Q₀) (Q : ℕ)
    (c : Fin s → ℝ) : Fin s → Fin Q₀ :=
  fun j => ⟨windowReadout Q (c j) % Q₀, Nat.mod_lt _ hQ₀⟩

theorem measurable_windowResiduesModulo {Ω : Type*} [MeasurableSpace Ω]
    {s Q₀ : ℕ} (hQ₀ : 0 < Q₀) (Q : ℕ) (c : Ω → Fin s → ℝ)
    (hc : ∀ j, Measurable (fun x => c x j)) (j : Fin s) :
    Measurable (fun x => windowResiduesModulo hQ₀ Q (c x) j) := by
  exact (measurable_of_countable (fun n : ℕ => (⟨n % Q₀, Nat.mod_lt n hQ₀⟩ : Fin Q₀))).comp
    ((measurable_windowReadout Q).comp (hc j))

/-- Paper: `b:lem-randomoffsets`, the pointwise majorant with the prescribed least powers. -/
def paperOffsetMajorant {a s q Q m : ℕ} (hq : 2 ≤ q)
    (j₀ : Fin s) (w : ℕ → ℝ) (D : Fin s → Fin Q) : ℝ :=
  offsetMomentMajorant (a := a) (q := q) (m := m)
    (Nat.mul_pos (pow_pos (by omega : 0 < q) (carryLowerExponent a s q))
      (pow_pos (by omega : 0 < q) (carryUpperExponent s q)))
    j₀ D (carryRate a s q w)

/-- Paper: `b:lem-randomoffsets`, the actual Haar correlation satisfies the finite pointwise
majorant. -/
theorem haarWindowCorrelation_le_paper_majorant {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] {n s q Q m : ℕ}
    (ν : Measure G) [IsProbabilityMeasure ν] [IsAddLeftInvariant ν]
    (hq : 2 ≤ q) (hQ : 0 < Q) (hdiv : (carryRadix (n + 1) s q) ^ m ∣ Q)
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (c : Fin s → ℝ) (hc₀ : c j₀ = 0) :
    haarWindowCorrelation ν ι q Q w c n ≤
      paperOffsetMajorant (a := n + 1) (m := m) hq j₀ (w j₀) (windowOffsetResidues hQ c) := by
  apply haarWindowCorrelation_le_of_finiteCarryBound ν hQ ι hι q w c shift hshift
  · exact offsetMomentMajorant_nonneg _ _ _ _
  · intro r
    exact sqrt_finiteCarryCorrelation_le_paper_majorant (Nat.succ_pos n) hq hQ hdiv
      w hw j₀ (windowOffsetResidues hQ c)
      (by simp [windowOffsetResidues, hc₀, windowReadout]) r

/-- Paper: `randombound`, exponential decay in complete low blocks under the original marginals. -/
theorem integral_haarWindowCorrelation_le_exp {Ω G : Type*}
    [MeasurableSpace Ω] [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {n s q Q Q₀ m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (ν : Measure G) [IsProbabilityMeasure ν] [IsAddLeftInvariant ν]
    (hq : 2 ≤ q) (hQ : 0 < Q) (hQ₀ : 0 < Q₀) (hQ₀Q : Q₀ ∣ Q)
    (hdiv : (carryRadix (n + 1) s q) ^ m ∣ Q₀)
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (c : Ω → Fin s → ℝ) (hc : ∀ j, Measurable (fun x => c x j))
    (hc₀ : ∀ x, c x j₀ = 0) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ →
      OriginalMarginalBound μ E (fun x => windowResiduesModulo hQ₀ Q (c x) j) C) :
    (∫ x in E, haarWindowCorrelation ν ι q Q w (c x) n ∂μ) ≤
      C * Real.exp (-3 * carryRate (n + 1) s q (w j₀) * (m : ℝ) / 8) := by
  let Z := q ^ carryLowerExponent (n + 1) s q
  let H := q ^ carryUpperExponent s q
  have hR : 0 < Z * H := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hdiv' : (Z * H) ^ m ∣ Q₀ := by simpa only [carryRadix_eq_mul] using hdiv
  let D (x : Ω) : Fin s → Fin Q₀ := windowResiduesModulo hQ₀ Q (c x)
  have hD (j : Fin s) (_hj : j ≠ j₀) : Measurable (fun x => D x j) :=
    measurable_windowResiduesModulo hQ₀ Q c hc j
  have hpoint (x : Ω) : haarWindowCorrelation ν ι q Q w (c x) n ≤
      offsetMomentMajorant (a := n + 1) (q := q) (m := m) hR j₀ (D x)
        (carryRate (n + 1) s q (w j₀)) := by
    have hb := haarWindowCorrelation_le_paper_majorant ν hq hQ (hdiv.trans hQ₀Q)
      ι hι shift hshift w hw j₀ (c x) (hc₀ x)
    have heq := offsetMomentMajorant_residuePrefix (a := n + 1) (q := q)
      hR hQ₀ hdiv' j₀ (windowOffsetResidues hQ (c x)) (carryRate (n + 1) s q (w j₀))
    exact hb.trans_eq heq.symm
  have hInt := integrable_offsetMomentMajorant (a := n + 1) (q := q) (m := m)
    (μ.restrict E) hR j₀ D hD (carryRate (n + 1) s q (w j₀))
  calc
    (∫ x in E, haarWindowCorrelation ν ι q Q w (c x) n ∂μ) ≤
        ∫ x in E, offsetMomentMajorant (a := n + 1) (q := q) (m := m) hR j₀ (D x)
          (carryRate (n + 1) s q (w j₀)) ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => haarWindowCorrelation_nonneg ν ι q Q w (c x) n)
        hInt (Filter.Eventually.of_forall hpoint)
    _ ≤ _ := integral_offsetMomentMajorant_le μ E hR hQ₀ hdiv' j₀ D hD C hC hbound
      (carryRate (n + 1) s q (w j₀)) (carryRate_nonneg _ _ _ _)
      (count_mul_carryRate_le_one (n + 1) hs hq (w j₀))
      (badOffset_proportion_le hs (by omega) (carryLowerExponent_bound (n + 1) s hq)
        (carryUpperExponent_bound s hq))

/-- Paper: `b:lem-randomoffsets`, `randombound`. The full power saving, with its exact positive
exponent. -/
theorem randomOffsetPowerSaving {Ω G : Type*}
    [MeasurableSpace Ω] [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {n s q Q : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (ν : Measure G) [IsProbabilityMeasure ν] [IsAddLeftInvariant ν]
    (hq : 2 ≤ q) (hQ : 0 < Q) (k : ℕ) (hQ₀Q : q ^ k ∣ Q)
    (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (w : Fin s → ℕ → ℝ) (hw : ∀ j, w j 0 = 0) (j₀ : Fin s)
    (hactive : 0 < carryDefect q (w j₀))
    (c : Ω → Fin s → ℝ) (hc : ∀ j, Measurable (fun x => c x j))
    (hc₀ : ∀ x, c x j₀ = 0) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun x => windowResiduesModulo (pow_pos (by omega : 0 < q) k) Q (c x) j) C) :
    0 < carrySavingExponent (n + 1) s q (w j₀) ∧
      (∫ x in E, haarWindowCorrelation ν ι q Q w (c x) n ∂μ) ≤
        C * Real.exp (3 * carryRate (n + 1) s q (w j₀) / 8) *
          ((q : ℝ) ^ k) ^ (-carrySavingExponent (n + 1) s q (w j₀)) := by
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hB := carryRadixExponent_pos (n + 1) hs hq
  have hQ₀ : 0 < q ^ k := pow_pos (by omega) k
  have hdiv := power_radixBlockCount_dvd hq hB k
  have hexp := integral_haarWindowCorrelation_le_exp μ E ν hq hQ hQ₀ hQ₀Q hdiv
    ι hι shift hshift w hw j₀ c hc hc₀ C hC hbound
  refine ⟨carrySavingExponent_pos hs hq (w j₀) hactive, ?_⟩
  have hscale := exp_powerRadixBlockCount_le_rpow (q := q)
    (B := carryRadixExponent (n + 1) s q) (Q := (q : ℝ) ^ k)
    (by positivity) (carryRate_nonneg (n + 1) s q (w j₀))
  have hscale' := mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ C)
  exact hexp.trans (by simpa only [Real.rpow_eq_pow, carrySavingExponent, neg_mul, neg_div, mul_assoc] using hscale')

end GelfondSarnak
