module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarNonzero
public import GelfondSarnak.Targets.Local

@[expose] public section

/-! Literal validity, original near/far alternatives and quantitative
frequency bounds for the concrete finite lower-test family. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Every actual finite lower test retains its original near/far branch,
including precisely the zero or nonzero target frequency in that branch. -/
theorem lowerTestFamily_original_cases {Label : Type*} [Fintype Label] {H Q : ℕ}
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (i : lowerTestFamily H Q lowerHeight near) :
    1 ≤ i.val.height ∧ i.val.height ≤ lowerHeight i.val.label ∧ i.val.frequency ≠ 0 ∧
      ((near i.val.label i.val.height ∧ i.val.targetFrequency = 0 ∧ |i.val.frequency| ≤ (Q ^ 30 : ℕ)) ∨
       (¬ near i.val.label i.val.height ∧ i.val.targetFrequency ≠ 0 ∧
         |i.val.frequency| ≤ (Q ^ 8 : ℕ) ∧ |i.val.targetFrequency| ≤ (Q ^ 8 : ℕ))) := by
  have hv := (Finset.mem_filter.mp i.property).2
  rcases i with ⟨i, hi⟩
  rcases i with j | j
  · change (LowerTestIndex.Valid lowerHeight near (.inl j)) at hv
    rcases hv with ⟨hh, hk, hn⟩
    have hbound := signedTestFrequency_bound j.2.2
    refine ⟨by change 1 ≤ j.2.1.val + 1; omega, hh, ?_, Or.inl ⟨hn, rfl, hbound⟩⟩
    intro hz
    rw [hz, abs_zero] at hk
    omega
  · change (LowerTestIndex.Valid lowerHeight near (.inr j)) at hv
    rcases hv with ⟨hh, hk, hn, hl⟩
    refine ⟨by change 1 ≤ j.2.1.val + 1; omega, hh, ?_, Or.inr ⟨hn, ?_,
      signedTestFrequency_bound j.2.2.1, signedTestFrequency_bound j.2.2.2⟩⟩
    · intro hz
      rw [hz, abs_zero] at hk
      omega
    · intro hz
      rw [hz, abs_zero] at hl
      omega

/-- Both signed test frequencies fit the same original thirtieth-power
box; the smaller mixed box and the zero marginal target are preserved. -/
theorem lowerTestFamily_frequency_bounds {Label : Type*} [Fintype Label] {H Q : ℕ}
    (hQ : 1 ≤ Q) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (i : lowerTestFamily H Q lowerHeight near) :
    |i.val.frequency| ≤ (Q ^ 30 : ℕ) ∧ |i.val.targetFrequency| ≤ (Q ^ 30 : ℕ) := by
  have h8 : ((Q ^ 8 : ℕ) : ℤ) ≤ (Q ^ 30 : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right hQ (by omega : 8 ≤ 30)
  rcases (lowerTestFamily_original_cases lowerHeight near i).2.2.2 with hm | hm
  · refine ⟨hm.2.2, ?_⟩
    rw [hm.2.1, abs_zero]
    positivity
  · exact ⟨hm.2.2.1.trans h8, hm.2.2.2.trans h8⟩

/-- Paper: b:sp-marg, b:sp-mix, b:sp-scalar. The original grid cap
supplies the exact real frequency budgets for every actual lower test. -/
theorem lowerTestFamily_real_frequency_budget {Label : Type*} [Fintype Label] {H Q : ℕ}
    {N omega : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hQheight : (Q : ℝ) ≤ N ^ (omega ^ 4))
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (i : lowerTestFamily H Q lowerHeight near) :
    |(i.val.frequency : ℝ)| ≤ N ^ (30 * omega ^ 4) ∧
      |(i.val.targetFrequency : ℝ)| ≤ N ^ (30 * omega ^ 4) := by
  have hf := lowerTestFamily_frequency_bounds hQ lowerHeight near i
  have hpower : (Q : ℝ) ^ 30 ≤ N ^ (30 * omega ^ 4) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQheight 30
    simpa only [rpow_nat_power (zero_le_one.trans hN), Nat.cast_ofNat, mul_comm (omega ^ 4)] using hp
  constructor
  · exact (by exact_mod_cast hf.1 : |(i.val.frequency : ℝ)| ≤ (Q : ℝ) ^ 30).trans hpower
  · exact (by exact_mod_cast hf.2 : |(i.val.targetFrequency : ℝ)| ≤ (Q : ℝ) ^ 30).trans hpower

/-- In the actual polynomial transfer the only marginal original label
is the retained reference; this is a consequence of the literal local
near definition and the singleton retained set. -/
theorem singleton_localNear_label {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference}) (label : LocalLabel shape) (height : ℕ)
    (hnear : LocalNear grid label height) : label = fixed.reference := by
  have hmem := hnear.1
  rw [hretained, Finset.mem_singleton] at hmem
  exact hmem

end
end GelfondSarnak.Transfer.PolynomialRows
