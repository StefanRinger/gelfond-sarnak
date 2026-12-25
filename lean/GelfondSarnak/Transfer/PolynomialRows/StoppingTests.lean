module

public import GelfondSarnak.Transfer.PolynomialRows.RepresentationBounds

@[expose] public section

/-! The original exceptional set at a stopping scale is a finite union of original near-integer
tests. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Test vectors retain all original row labels, with zero coefficients outside the active set. -/
def activeFrequencies {κ : Type*} [Fintype κ] (active : Finset κ) (H : ℕ) : Finset (κ → ℤ) :=
  (frequencyBox κ H).filter (fun f => f ≠ 0 ∧ ∀ a, a ∉ active → f a = 0)

/-- Membership preserves the exact original finite cutoff and support. -/
theorem mem_activeFrequencies {κ : Type*} [Fintype κ] (active : Finset κ) (H : ℕ) (f : κ → ℤ) :
    f ∈ activeFrequencies active H ↔
      (∀ a, |f a| ≤ (H : ℤ)) ∧ f ≠ 0 ∧ (∀ a, a ∉ active → f a = 0) := by
  simp only [activeFrequencies, Finset.mem_filter, mem_frequencyBox]

/-- The complete original frequency box has its exact finite cardinality. -/
theorem frequencyBox_card (κ : Type*) [Fintype κ] (H : ℕ) :
    (frequencyBox κ H).card = (2 * H + 1) ^ Fintype.card κ := by
  unfold frequencyBox
  rw [Fintype.card_piFinset]
  have he : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [he, Finset.prod_const, Finset.card_univ]

/-- Filtering to genuine active nonzero tests can only reduce the original frequency count. -/
theorem activeFrequencies_card_le {κ : Type*} [Fintype κ] (active : Finset κ) (H : ℕ) :
    (activeFrequencies active H).card ≤ (2 * H + 1) ^ Fintype.card κ := by
  exact (Finset.card_filter_le _ _).trans_eq (frequencyBox_card κ H)

/-- The original integers at which one specific row test is nearly integral. -/
def nearIntegerSet {κ : Type*} [Fintype κ] (rows : κ → ℝ[X])
    (frequency : κ → ℤ) (sample : Finset ℤ) (eta : ℝ) : Finset ℤ :=
  sample.filter (fun n => circleNorm ((rowPolynomial rows frequency).eval (n : ℝ)) ≤ eta)

/-- A stopping scale means that no original active test is frequently nearly integral. -/
def StoppingScale {κ : Type*} [Fintype κ] (rows : κ → ℝ[X])
    (active : Finset κ) (sample : Finset ℤ) (H : ℕ) (eta threshold : ℝ) : Prop :=
  ∀ f ∈ activeFrequencies active H, ((nearIntegerSet rows f sample eta).card : ℝ) < threshold

/-- The full original exceptional set is formed before selecting any later local data. -/
def originalBadSet {κ : Type*} [Fintype κ] (rows : κ → ℝ[X])
    (active : Finset κ) (sample : Finset ℤ) (H : ℕ) (eta : ℝ) : Finset ℤ :=
  (activeFrequencies active H).biUnion (fun f => nearIntegerSet rows f sample eta)

/-- The exceptional set contains only original sampled integers. -/
theorem originalBadSet_subset {κ : Type*} [Fintype κ] (rows : κ → ℝ[X])
    (active : Finset κ) (sample : Finset ℤ) (H : ℕ) (eta : ℝ) :
    originalBadSet rows active sample H eta ⊆ sample := by
  intro n hn
  obtain ⟨f, _, hn⟩ := Finset.mem_biUnion.mp hn
  exact (Finset.mem_filter.mp hn).1

/-- Paper: b:sp-adm, b:sp-rows.
The original stopping-scale bad set has the union-bound cardinality, with
no subsequent conditioning or new marginal input. -/
theorem originalBadSet_card_le {κ : Type*} [Fintype κ] (rows : κ → ℝ[X])
    (active : Finset κ) (sample : Finset ℤ) (H : ℕ) (eta : ℝ) {threshold : ℝ}
    (hthreshold : 0 ≤ threshold) (hstop : StoppingScale rows active sample H eta threshold) :
    ((originalBadSet rows active sample H eta).card : ℝ) ≤
      ((2 * H + 1) ^ Fintype.card κ : ℕ) * threshold := by
  calc
    _ ≤ ∑ f ∈ activeFrequencies active H, ((nearIntegerSet rows f sample eta).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ activeFrequencies active H, threshold :=
      Finset.sum_le_sum (fun f hf => (hstop f hf).le)
    _ = ((activeFrequencies active H).card : ℝ) * threshold := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast activeFrequencies_card_le active H) hthreshold

/-- Paper: b:sp-adm.
Outside that original set every bounded active nonzero row combination
has its required separation from the integers. -/
theorem originalBadSet_nonresonance {κ : Type*} [Fintype κ] (rows : κ → ℝ[X])
    (active : Finset κ) (sample : Finset ℤ) (H : ℕ) (eta : ℝ) (n : ℤ)
    (hn : n ∈ sample) (hgood : n ∉ originalBadSet rows active sample H eta)
    (f : κ → ℤ) (hf : f ≠ 0) (hsupport : ∀ a, a ∉ active → f a = 0)
    (hfrequency : ∀ a, |f a| ≤ (H : ℤ)) :
    eta ≤ circleNorm (∑ a, (f a : ℝ) * (rows a).eval (n : ℝ)) := by
  by_contra h
  apply hgood
  apply Finset.mem_biUnion.mpr
  refine ⟨f, (mem_activeFrequencies active H f).mpr ⟨hfrequency, hf, hsupport⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨hn, by simpa only [rowPolynomial_eval] using (le_of_not_ge h)⟩

end
end GelfondSarnak.Transfer.PolynomialRows
