module

public import GelfondSarnak.Transfer.PolynomialRows.InverseScales

@[expose] public section

/-! Uniform inverse schedules for the finitely many original polynomial-row scales. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-rows.
All inverse side conditions hold simultaneously at the finitely many
possible scales. The threshold is chosen before the original rows, sample,
and stopping stage are supplied. -/
theorem eventually_inverse_schedule (degree stages : ℕ)
    (zeta tau : ℕ → ℝ) {K₁ F K : ℝ}
    (hzeta : ∀ t ≤ stages, 0 < zeta t)
    (htau : ∀ t ≤ stages, 0 < tau t)
    (htauSmall : ∀ t ≤ stages, tau t ≤ 1)
    (hK₁ : 0 < K₁) (hF : 0 ≤ F)
    (hK : K₁ * inverseExponent degree + F ≤ K)
    (hsmall : ∀ t ≤ stages, zeta t * K₁ * inverseExponent degree ≤ tau t / 100) :
    ∀ᶠ Y : ℝ in atTop,
      InverseSchedule degree stages Y (fun t => Y ^ (-zeta t * K₁))
        (fun t => Y ^ (-tau t)) (fun t => ⌊Y ^ (zeta t * F)⌋₊)
        (fun t => Y ^ (zeta t * K)) (fun t => Y ^ (-(99 / 100) * tau t)) := by
  have hall := (eventually_all_finset (Finset.range (stages + 1))).mpr
    (fun t ht => eventually_one_row_inverse_scale degree
      (hzeta t (by have := Finset.mem_range.mp ht; omega))
      (htau t (by have := Finset.mem_range.mp ht; omega))
      (htauSmall t (by have := Finset.mem_range.mp ht; omega)) hK₁ hF hK
      (hsmall t (by have := Finset.mem_range.mp ht; omega)))
  filter_upwards [hall] with Y hY
  have hh (t : ℕ) (ht : t ≤ stages) := hY t (Finset.mem_range.mpr (by omega))
  exact ⟨fun t ht => (hh t ht).1,
    fun t ht => (hh t ht).2.1,
    fun t ht => (hh t ht).2.2.1,
    fun t ht => (hh t ht).2.2.2.1,
    fun t ht => (hh t ht).2.2.2.2.1,
    fun t ht => (hh t ht).2.2.2.2.2.1,
    fun t ht => (hh t ht).2.2.2.2.2.2.1,
    fun t ht => (hh t ht).2.2.2.2.2.2.2.1,
    fun t ht => (hh t ht).2.2.2.2.2.2.2.2⟩

/-- Paper: b:sp-rows.
The actual finite removal construction works uniformly for every original
polynomial list and sample, with the displayed inverse powers at each stage. -/
theorem eventually_select_original_rows {κ : Type*} [Fintype κ]
    (degree : ℕ) (zeta tau : ℕ → ℝ) {K₁ F K : ℝ}
    (hzeta : ∀ t ≤ Fintype.card κ, 0 < zeta t)
    (htau : ∀ t ≤ Fintype.card κ, 0 < tau t)
    (htauSmall : ∀ t ≤ Fintype.card κ, tau t ≤ 1)
    (hK₁ : 0 < K₁) (hF : 0 ≤ F)
    (hK : K₁ * inverseExponent degree + F ≤ K)
    (hsmall : ∀ t ≤ Fintype.card κ, zeta t * K₁ * inverseExponent degree ≤ tau t / 100) :
    ∀ᶠ Y : ℝ in atTop, ∀ (rows : κ → ℝ[X]) (order : κ → ℕ),
      (∀ a, (rows a).natDegree ≤ degree) →
      ∀ sample : Finset ℤ, (∀ n ∈ sample, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      ∃ (stage : ℕ) (survivors : Finset κ)
        (representation : RowRepresentation rows order survivors),
        stage ≤ Fintype.card κ ∧ stage + survivors.card = Fintype.card κ ∧
        RepresentationControl representation degree Y
          (eliminationHeight (fun t => Y ^ (zeta t * K)) stage)
          (eliminationError (fun t => Y ^ (zeta t * K))
            (fun t => Y ^ (-(99 / 100) * tau t)) stage) ∧
        StoppingScale rows survivors sample ⌊Y ^ (zeta stage * F)⌋₊ (Y ^ (-tau stage))
          (Y ^ (-zeta stage * K₁) * Y) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_inverse_schedule degree (Fintype.card κ) zeta tau hzeta htau htauSmall hK₁ hF hK hsmall]
    with Y hY schedule
  intro rows order hdegree sample hsample
  exact select_original_rows rows order degree hdegree (zero_lt_one.trans_le hY) sample hsample
    _ _ _ _ _ schedule

end
end GelfondSarnak.Transfer.PolynomialRows
