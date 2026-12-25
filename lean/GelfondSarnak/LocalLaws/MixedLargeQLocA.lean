import GelfondSarnak.LocalLaws.MixedLargeInterfaces
import GelfondSarnak.Local.CompleteLowerConclusion

/-!
# Mixed character bounds, case Q: the integer-base lower selection

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, paragraph "Offsets and lower
averages", case Q: "use the integer-base lower selection proved with Lemma `b:sp-lowerdraw`. The
conditions for Lemma `b:sp-lowerdraw` hold with `A = 50`, length `Q^{100}` and
`T_*^{time} ≥ Q^{300}`. … Equation (`cllt:jointlow`) and Lemma `a:grid-stability`, with
`B = Q^{100}`, `L = T_*^{time}`, zero residual, allow their removal in `J` directions at cost
`O(σ')`. … Lemma `b:lem-randomoffsets` applies on the circle with `Q_0 = Q`, `a = J + 1`, `r'`
offsets including the reference, signed digit weights and the individual offset bounds already
proved."

The whole integer-base lower selection (Lemma `b:sp-lowerdraw`, Lemma `a:grid-stability`,
Lemma `b:lem-randomoffsets`, the Haar replacement of the base point and the final roots) is the
lower elimination of the local window theorem `b:local-window`, which is proved in
`GelfondSarnak.Local` (`Local.exists_uniform_complete_lower_contraction`, uniform over bounded
numbers of retained and discarded windows). This file restates it for a finite weighted family
of lower data indexed by arbitrary finite types, with zero residuals, all discarded windows in
base `q` with grid `Q`, and the measure given by finitely many nonnegative weights
(`mixedQ_lower_contraction`).

## Contents

* `MixedQLowDatum`: one lower datum (retained offsets, base point, retained slope, discarded
  offsets and slopes); `mixedQLowQuantity`: its absolute `t`-mean;
  `MixedQLowDatum.Tests`: the slope tests of `b:sp-lowerdraw` (`b:sp-marg`, `b:sp-mix`).
* `mixedQFinMeasure`: the finite measure `∑ m(ω) δ_ω`.
* `mixedQ_lower_contraction`: the lower contraction.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration MeasureTheory

/-! ## 1. The lower data -/

/-- One lower datum of case Q after the upper elimination: the retained offsets
`ξ(P_g(z_σ) − P_g(z_0))` at the retained height `h_*` (one per cube vertex), the base point and
the retained slope `v_0 = Ω_g(x)/T_*`, and for every discarded window its offset and its slope
`v_{i,h} = Ω_i(x)/Q^h`. The residuals of `b:sp-lowform` are zero (exact congruence
`cllt:jointlow`). -/
structure MixedQLowDatum (Ia Ir : Type) where
  retOff : Ir → ℝ
  origin : ℝ
  slope : ℝ
  discOff : Ia → ℝ
  discSlope : Ia → ℝ

/-- The absolute `t`-mean of the lower windows of one datum, `t ∈ [0, L)`: the retained windows
`F_{Q,w_j}(origin + v_0 t + c_j)` and the discarded windows `F_{Q,weight_j}(c'_j + v_j t)`, all
in base `q` with grid `Q`. -/
def mixedQLowQuantity {Ia Ir : Type} [Fintype Ia] [Fintype Ir] (q Q L : ℕ) (w : Ir → ℕ → ℝ)
    (weight : Ia → ℕ → ℝ) (D : MixedQLowDatum Ia Ir) : ℝ :=
  ‖intervalMean 0 L (fun t =>
    (∏ j, digitWindow q Q (w j) (D.origin + D.slope * (t : ℝ) + D.retOff j)) *
    ∏ j, digitWindow q Q (weight j) (D.discOff j + D.discSlope j * (t : ℝ)))‖

/-- Paper: Lemma `b:sp-lowerdraw` (tests `b:sp-marg`, `b:sp-mix` of `b:local-window`): the
retained slope satisfies `‖l v_0‖ ≥ Q^{-50}` for `1 ≤ |l| ≤ Q^{30}`, and every discarded slope
satisfies one of the two alternatives of the lemma. -/
def MixedQLowDatum.Tests {Ia Ir : Type} (Q : ℕ) (D : MixedQLowDatum Ia Ir) : Prop :=
  Drawing.SlopeNonresonance Q 50 D.slope 30 ∧
    ∀ j, Drawing.LowerSlopeAlternative Q 50 (D.discSlope j) D.slope

theorem mixedQLowQuantity_nonneg {Ia Ir : Type} [Fintype Ia] [Fintype Ir] (q Q L : ℕ)
    (w : Ir → ℕ → ℝ) (weight : Ia → ℕ → ℝ) (D : MixedQLowDatum Ia Ir) :
    0 ≤ mixedQLowQuantity q Q L w weight D := norm_nonneg _

/-! ## 2. Finite weighted measures -/

/-- The finite measure `∑_ω m(ω) δ_ω`. -/
def mixedQFinMeasure {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] (m : Ω → ℝ) : Measure Ω :=
  ∑ ω, (Real.toNNReal (m ω)) • Measure.dirac ω

theorem mixedQFinMeasure_apply {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {m : Ω → ℝ} (hm : ∀ ω, 0 ≤ m ω) (S : Set Ω)
    [DecidablePred (· ∈ S)] :
    (mixedQFinMeasure m).real S = ∑ ω, if ω ∈ S then m ω else 0 := by
  have hS : MeasurableSet S := S.toFinite.measurableSet
  unfold mixedQFinMeasure
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    by_cases h : ω ∈ S
    · simp [h, Real.toNNReal_of_nonneg (hm ω)]
    · simp [h]
  · intro ω _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    by_cases h : ω ∈ S <;> simp [h]

instance mixedQFinMeasure_finite {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] (m : Ω → ℝ) :
    IsFiniteMeasure (mixedQFinMeasure m) := by
  unfold mixedQFinMeasure
  infer_instance

theorem mixedQFinMeasure_integral {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {m : Ω → ℝ} (hm : ∀ ω, 0 ≤ m ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(mixedQFinMeasure m) = ∑ ω, m ω * f ω := by
  classical
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [mixedQFinMeasure_apply hm, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single ω]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ## 3. The lower contraction -/

/-- The datum of `Local.lowerAffineQuantity` (indices enumerated by `Fintype.equivFin`, zero
residuals). -/
def MixedQLowDatum.toLocal {Ia Ir : Type} [Fintype Ia] [Fintype Ir] (D : MixedQLowDatum Ia Ir) :
    Local.LowerAffineDatum (Fintype.card Ia) (Fintype.card Ir) where
  retainedOffsets := fun j => D.retOff ((Fintype.equivFin Ir).symm j)
  retainedOrigin := D.origin
  retainedSlope := D.slope
  retainedResidual := fun _ _ => 0
  discardedOffsets := fun j => D.discOff ((Fintype.equivFin Ia).symm j)
  discardedSlopes := fun j => D.discSlope ((Fintype.equivFin Ia).symm j)
  discardedResidual := fun _ => 0

theorem MixedQLowDatum.toLocal_quantity {Ia Ir : Type} [Fintype Ia] [Fintype Ir] (q Q L : ℕ)
    (w : Ir → ℕ → ℝ) (weight : Ia → ℕ → ℝ) (D : MixedQLowDatum Ia Ir) :
    Local.lowerAffineQuantity q Q L (fun j => w ((Fintype.equivFin Ir).symm j)) (fun _ => q)
        (fun _ => Q) (fun j => weight ((Fintype.equivFin Ia).symm j)) D.toLocal =
      mixedQLowQuantity q Q L w weight D := by
  unfold Local.lowerAffineQuantity mixedQLowQuantity
  congr 2
  funext t
  congr 1
  · exact Fintype.prod_equiv (Fintype.equivFin Ir).symm _ _ (fun j => by
      simp [MixedQLowDatum.toLocal])
  · exact Fintype.prod_equiv (Fintype.equivFin Ia).symm _ _ (fun j => by
      simp [MixedQLowDatum.toLocal, Stability.perturbedAffine])

theorem MixedQLowDatum.toLocal_valid {Ia Ir : Type} [Fintype Ia] [Fintype Ir] {Q : ℕ} (L : ℕ)
    (D : MixedQLowDatum Ia Ir) (h : D.Tests Q) : D.toLocal.Valid Q L 1 := by
  refine ⟨fun j y _ => by simp [MixedQLowDatum.toLocal], fun j => by
    simp [MixedQLowDatum.toLocal], fun j y _ => by simp [MixedQLowDatum.toLocal], h.1,
    fun j => h.2 _⟩

theorem mixedQ_windowReadout_lt {Q : ℕ} (hQ : 0 < Q) (x : ℝ) : windowReadout Q x < Q := by
  unfold windowReadout
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : (Q : ℝ) * Int.fract x < Q := by
    have := Int.fract_lt_one x
    nlinarith
  have h0 : 0 ≤ (Q : ℝ) * Int.fract x := mul_nonneg hQr.le (Int.fract_nonneg x)
  have hfl : ⌊(Q : ℝ) * Int.fract x⌋ < (Q : ℤ) := by
    rw [Int.floor_lt]; exact_mod_cast h1
  have hfl0 : 0 ≤ ⌊(Q : ℝ) * Int.fract x⌋ := Int.floor_nonneg.2 h0
  omega

/-- Paper: `cllt:jointtree`, "Offsets and lower averages", case Q: the integer-base lower
selection (Lemmas `b:sp-lowerdraw`, `a:grid-stability`, `b:lem-randomoffsets`, Haar replacement
and the final roots, proved as `Local.exists_uniform_complete_lower_contraction`). For bounds
`A` on the number of discarded windows and `R` on the number of retained windows, the data
mass bound `M`, the offset constant `C₀` and the bad-event constant `B` there are `c, K > 0`
such that for every finite weighted family of lower data satisfying the slope tests outside an
event of mass `≤ B/Q`, whose nonreference retained offsets have residue masses `≤ C₀/Q` on that
event, the integrated lower quantity is at most `K Q^{-c Γ(w_{j_0})}`. -/
theorem mixedQ_lower_contraction (A R q : ℕ) (hR : 0 < R) (hq : 2 ≤ q) (M C₀ B : ℝ)
    (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (Ia Ir : Type) [Fintype Ia] [Fintype Ir], Fintype.card Ia ≤ A →
      0 < Fintype.card Ir → Fintype.card Ir ≤ R →
    ∀ (Ω : Type) [Fintype Ω] (m : Ω → ℝ), (∀ ω, 0 ≤ m ω) → ∑ ω, m ω ≤ M →
    ∀ (E : Ω → Prop) [DecidablePred E],
    ∀ (Q W L k : ℕ), 4 ≤ Q → q ^ k = Q → (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ) → Q ^ 6 * W ≤ L →
      (A + 2) * W ≤ L →
    ∀ (w : Ir → ℕ → ℝ), (∀ j, w j 0 = 0) → ∀ (j₀ : Ir) (weight : Ia → ℕ → ℝ)
      (data : Ω → MixedQLowDatum Ia Ir),
      (∀ ω, E ω → (data ω).Tests Q) → (∀ ω, (data ω).retOff j₀ = 0) →
      ∑ ω, (if E ω then 0 else m ω) ≤ B / Q →
      (∀ j, j ≠ j₀ → ∀ d : ℕ,
        ∑ ω, (if E ω ∧ windowReadout Q ((data ω).retOff j) = d then m ω else 0) ≤ C₀ / Q) →
      ∑ ω, m ω * mixedQLowQuantity q Q L w weight (data ω) ≤
        K * (Q : ℝ) ^ (-c * carryDefect q (w j₀)) := by
  classical
  obtain ⟨c, K, hc, hK, hb⟩ := Local.exists_uniform_complete_lower_contraction A R 1 q hR le_rfl
    hq 1 M C₀ B le_rfl hM hC₀ hB
  refine ⟨c, K, hc, hK, ?_⟩
  intro Ia Ir _ _ hIa hIr0 hIrR Ω _ m hm hmM E _ Q W L k hQ hk hW hL hAW w hw j₀ weight data
    htests hzero hbad hmarg
  subst hk
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set er := Fintype.equivFin Ir with her
  set ea := Fintype.equivFin Ia with hea
  have hQ0 : 0 < q ^ k := by omega
  have hmass : (mixedQFinMeasure m).real Set.univ ≤ M := by
    rw [mixedQFinMeasure_apply hm]
    simpa using hmM
  have hsize : (Fintype.card Ia + 2) * W ≤ L :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hAW
  have hE : MeasurableSet {ω | E ω} := MeasurableSpace.measurableSet_top
  have hbad' : (mixedQFinMeasure m).real {ω | E ω}ᶜ ≤ B / ((q ^ k : ℕ) : ℝ) := by
    rw [mixedQFinMeasure_apply hm]
    refine le_trans (le_of_eq ?_) hbad
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω <;> simp [h]
  have hmarg' : ∀ j, j ≠ er j₀ → OriginalMarginalBound (mixedQFinMeasure m) {ω | E ω}
      (fun ω => windowResiduesModulo (pow_pos (by omega : 0 < q) k) (q ^ k)
        (data ω).toLocal.retainedOffsets j) C₀ := by
    intro j hj d
    have hj' : er.symm j ≠ j₀ := fun h => hj (by rw [← h]; simp)
    have := hmarg (er.symm j) hj' d.val
    rw [mixedQFinMeasure_apply hm]
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hlt := mixedQ_windowReadout_lt hQ0 ((data ω).retOff (er.symm j))
    have e1 : windowReadout (q ^ k) ((data ω).toLocal.retainedOffsets j) % (q ^ k) =
        windowReadout (q ^ k) ((data ω).retOff (er.symm j)) := by
      simp only [MixedQLowDatum.toLocal]
      rw [← her]
      exact Nat.mod_eq_of_lt hlt
    have hiff : ω ∈ {ω | E ω} ∩ (fun ω => windowResiduesModulo
        (pow_pos (by omega : 0 < q) k) (q ^ k) (data ω).toLocal.retainedOffsets j) ⁻¹' {d} ↔
        (E ω ∧ windowReadout (q ^ k) ((data ω).retOff (er.symm j)) = d.val) := by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        windowResiduesModulo, Fin.ext_iff]
      rw [e1]
    by_cases h : E ω ∧ windowReadout (q ^ k) ((data ω).retOff (er.symm j)) = d.val
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  have h := hb (Fintype.card Ia) (Fintype.card Ir) hIa hIr0 hIrR Ω (mixedQFinMeasure m) hmass
    {ω | E ω} hE (q ^ k) W L k hQ rfl hW hL hsize (fun j => w (er.symm j)) (fun j => hw _) (er j₀)
    (fun _ => q) (fun _ => q ^ k) (fun _ => ⟨hQ, le_rfl⟩) (fun _ => by simp) (fun j => weight (ea.symm j))
    (fun ω => (data ω).toLocal) (fun ω hω => (data ω).toLocal_valid L (htests ω hω))
    (fun ω => by simp [MixedQLowDatum.toLocal, ← her, hzero ω]) hbad' hmarg'
  rw [mixedQFinMeasure_integral hm, her, hea] at h
  simp only [MixedQLowDatum.toLocal_quantity, Equiv.symm_apply_apply] at h
  exact h

end GelfondSarnak.LocalLaws
