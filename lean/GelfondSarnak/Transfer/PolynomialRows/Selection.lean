module

public import GelfondSarnak.Transfer.PolynomialRows.IterationBounds

@[expose] public section

/-! Finite original-row elimination, using the proved inverse theorem at every actual removal. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Pure numerical hypotheses needed to apply the inverse theorem at each
of the finitely many possible removal scales. -/
structure InverseSchedule (degree stages : ℕ) (Y : ℝ)
    (density eta : ℕ → ℝ) (cutoff : ℕ → ℕ) (amplification noise : ℕ → ℝ) : Prop where
  density_pos : ∀ t ≤ stages, 0 < density t
  density_small : ∀ t ≤ stages, density t ≤ 1 / 8
  length_large : ∀ t ≤ stages, (density t ^ inverseExponent degree)⁻¹ ≤ Y
  eta_nonneg : ∀ t ≤ stages, 0 ≤ eta t
  eta_small : ∀ t ≤ stages, eta t ≤ density t ^ inverseExponent degree
  amplification_one : ∀ t ≤ stages, 1 ≤ amplification t
  noise_nonneg : ∀ t ≤ stages, 0 ≤ noise t
  height_budget : ∀ t ≤ stages,
    (density t ^ inverseExponent degree)⁻¹ * (cutoff t : ℝ) ≤ amplification t
  error_budget : ∀ t ≤ stages,
    eta t * (density t ^ inverseExponent degree)⁻¹ ≤ noise t

/-- Paper: b:sp-rows.
From any intermediate exact original-row representation, the actual inverse
theorem removes one least-order original row whenever a stopping test fails.
The process therefore reaches a stopping scale before exhausting its labels. -/
theorem select_original_rows_from {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (degree : ℕ)
    (hdegree : ∀ a, (rows a).natDegree ≤ degree)
    {Y : ℝ} (hY : 0 < Y) (sample : Finset ℤ)
    (hsample : ∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (density eta : ℕ → ℝ) (cutoff : ℕ → ℕ) (amplification noise : ℕ → ℝ)
    (schedule : InverseSchedule degree (Fintype.card κ) Y density eta cutoff amplification noise) :
    ∀ (active : Finset κ) (stage : ℕ), stage + active.card = Fintype.card κ →
      ∀ representation : RowRepresentation rows order active,
        RepresentationControl representation degree Y
          (eliminationHeight amplification stage) (eliminationError amplification noise stage) →
      ∃ (finalStage : ℕ) (survivors : Finset κ)
        (finalRepresentation : RowRepresentation rows order survivors),
        stage ≤ finalStage ∧ finalStage + survivors.card = Fintype.card κ ∧
        RepresentationControl finalRepresentation degree Y
          (eliminationHeight amplification finalStage) (eliminationError amplification noise finalStage) ∧
        StoppingScale rows survivors sample (cutoff finalStage) (eta finalStage)
          (density finalStage * Y) := by
  intro active
  induction active using Finset.strongInductionOn with
  | _ active ih =>
    intro stage hinvariant representation control
    have hstage : stage ≤ Fintype.card κ := by omega
    by_cases hstop : StoppingScale rows active sample (cutoff stage) (eta stage) (density stage * Y)
    · exact ⟨stage, active, representation, le_rfl, hinvariant, control, hstop⟩
    · simp only [StoppingScale, not_forall, not_lt] at hstop
      obtain ⟨frequency, hfrequency, hdense⟩ := hstop
      obtain ⟨hcutoff, hnonzero, hsupport⟩ :=
        (mem_activeFrequencies active (cutoff stage) frequency).mp hfrequency
      obtain ⟨removed, hremoved, relation, hdenom, hcoeff, hJ, hE, herror⟩ :=
        remove_resonant_row rows order active frequency hnonzero hsupport hdegree
          (density stage) Y (eta stage) (cutoff stage)
          (schedule.density_pos stage hstage) (schedule.density_small stage hstage)
          (schedule.length_large stage hstage) (schedule.eta_nonneg stage hstage)
          (schedule.eta_small stage hstage) (Nat.cast_nonneg _) (fun a => by exact_mod_cast hcutoff a)
          (nearIntegerSet rows frequency sample (eta stage)) hdense
          (fun n hn => hsample n (Finset.mem_filter.mp hn).1)
          (fun n hn => by simpa only [rowPolynomial_eval] using (Finset.mem_filter.mp hn).2)
      have hrelation : relation.HeightBound (amplification stage) :=
        ⟨hdenom.trans (schedule.height_budget stage hstage),
          fun a => (hcoeff a).trans (schedule.height_budget stage hstage)⟩
      have hcontrol := removal_control representation relation degree hY amplification noise stage
        (fun t ht => schedule.amplification_one t (ht.trans hstage))
        (fun t ht => schedule.noise_nonneg t (ht.trans hstage)) control hrelation hJ hE
        (fun i hi => (herror i hi).trans
          (div_le_div_of_nonneg_right (schedule.error_budget stage hstage) (by positivity)))
      have hnext : stage + 1 + (active.erase removed).card = Fintype.card κ := by
        rw [Finset.card_erase_of_mem hremoved]
        have hcard := Finset.card_pos.mpr ⟨removed, hremoved⟩
        omega
      obtain ⟨finalStage, survivors, finalRepresentation, hstageFinal, hfinal, hcontrolFinal, hstopFinal⟩ :=
        ih (active.erase removed) (Finset.erase_ssubset hremoved)
          (stage + 1) hnext (representation.remove relation) hcontrol
      exact ⟨finalStage, survivors, finalRepresentation, by omega, hfinal, hcontrolFinal, hstopFinal⟩

/-- Paper: b:sp-rows.
Starting from the identity representation gives a stopping scale after at
most the original number of row removals. All identities and errors still
refer to the original rows, and surviving rows retain their original order. -/
theorem select_original_rows {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (degree : ℕ)
    (hdegree : ∀ a, (rows a).natDegree ≤ degree)
    {Y : ℝ} (hY : 0 < Y) (sample : Finset ℤ)
    (hsample : ∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (density eta : ℕ → ℝ) (cutoff : ℕ → ℕ) (amplification noise : ℕ → ℝ)
    (schedule : InverseSchedule degree (Fintype.card κ) Y density eta cutoff amplification noise) :
    ∃ (stage : ℕ) (survivors : Finset κ)
      (representation : RowRepresentation rows order survivors),
      stage ≤ Fintype.card κ ∧ stage + survivors.card = Fintype.card κ ∧
      RepresentationControl representation degree Y
        (eliminationHeight amplification stage) (eliminationError amplification noise stage) ∧
      StoppingScale rows survivors sample (cutoff stage) (eta stage) (density stage * Y) := by
  obtain ⟨stage, survivors, representation, _, hcard, hcontrol, hstop⟩ :=
    select_original_rows_from rows order degree hdegree hY sample hsample
      density eta cutoff amplification noise schedule Finset.univ 0 (by simp)
        (RowRepresentation.initial rows order)
        (initial_control rows order degree Y amplification noise)
  exact ⟨stage, survivors, representation, by omega, hcard, hcontrol, hstop⟩

end
end GelfondSarnak.Transfer.PolynomialRows
