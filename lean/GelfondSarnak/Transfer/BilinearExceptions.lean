module

public import GelfondSarnak.Arithmetic.TransferInterface

@[expose] public section

/-! # The original pair exceptional set in the final bilinear reduction -/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
noncomputable section
open Classical Arithmetic

/-- The trivial correlation estimate uses the original common column cutoff. -/
theorem rowCorrelation_norm_le_card {α β : Type*} (columns : Finset β)
    (kernel : α → β → ℂ) (first second : α)
    (hfirst : ∀ n ∈ columns, ‖kernel first n‖ ≤ 1)
    (hsecond : ∀ n ∈ columns, ‖kernel second n‖ ≤ 1) :
    ‖rowCorrelation columns kernel first second‖ ≤ columns.card := by
  unfold rowCorrelation
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ columns, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_conj]
      simpa only [one_mul] using mul_le_mul (hfirst n hn) (hsecond n hn) (norm_nonneg _) zero_le_one
    _ = _ := by simp

/-- Paper: b:sp-bil, b:sp-II. Exceptional original pairs are summed at their original mass, before
taking the Cauchy--Schwarz root. -/
theorem correlation_budget_of_bad_pairs {α β : Type*} (rows : Finset α) (columns : Finset β)
    (kernel : α → β → ℂ) (bad : Finset (α × α)) {eta badDensity : ℝ}
    (heta : 0 ≤ eta) (hbadDensity : 0 ≤ badDensity)
    (hkernel : ∀ m ∈ rows, ∀ n ∈ columns, ‖kernel m n‖ ≤ 1)
    (hbad : (bad.card : ℝ) ≤ (rows.card : ℝ) ^ 2 * badDensity)
    (hgood : ∀ first ∈ rows, ∀ second ∈ rows, (first, second) ∉ bad →
      ‖rowCorrelation columns kernel first second‖ ≤ (columns.card : ℝ) * eta) :
    (∑ first ∈ rows, ∑ second ∈ rows, ‖rowCorrelation columns kernel first second‖) ≤
      (rows.card : ℝ) ^ 2 * columns.card * (eta + badDensity) := by
  let pairs := rows ×ˢ rows
  have hpoint (pair : α × α) (hp : pair ∈ pairs) :
      ‖rowCorrelation columns kernel pair.1 pair.2‖ ≤
        (columns.card : ℝ) * eta + if pair ∈ bad then (columns.card : ℝ) else 0 := by
    have hm := Finset.mem_product.mp hp
    by_cases hmem : pair ∈ bad
    · simp only [hmem, ite_true]
      have ht := rowCorrelation_norm_le_card columns kernel pair.1 pair.2
        (hkernel _ hm.1) (hkernel _ hm.2)
      nlinarith [mul_nonneg (Nat.cast_nonneg columns.card : (0 : ℝ) ≤ columns.card) heta]
    · simp only [hmem, ite_false, add_zero]
      exact hgood _ hm.1 _ hm.2 hmem
  have hcard : ((pairs.filter (fun pair => pair ∈ bad)).card : ℝ) ≤ bad.card := by
    exact_mod_cast Finset.card_le_card (show pairs.filter (fun pair => pair ∈ bad) ⊆ bad from
      fun pair hp => (Finset.mem_filter.mp hp).2)
  calc
    _ = ∑ pair ∈ pairs, ‖rowCorrelation columns kernel pair.1 pair.2‖ := by
      rw [Finset.sum_product]
    _ ≤ ∑ pair ∈ pairs, ((columns.card : ℝ) * eta + if pair ∈ bad then (columns.card : ℝ) else 0) :=
      Finset.sum_le_sum hpoint
    _ = (rows.card : ℝ) ^ 2 * ((columns.card : ℝ) * eta) +
        ((pairs.filter (fun pair => pair ∈ bad)).card : ℝ) * columns.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, pairs, Finset.card_product, Nat.cast_mul]
      ring
    _ ≤ (rows.card : ℝ) ^ 2 * ((columns.card : ℝ) * eta) +
        ((rows.card : ℝ) ^ 2 * badDensity) * columns.card :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcard.trans hbad) (Nat.cast_nonneg _))
    _ = _ := by ring

/-- Paper: b:sp-bil. The intersection of both original product restrictions is itself a legitimate
interval in the common inner range. -/
def pairCutoffInterval {X : ℝ} (interval : SummationInterval X)
    (Y first second : ℕ) : SummationInterval (Y : ℝ) where
  indices := (Finset.Ico Y (2 * Y)).filter
    (fun n => first * n ∈ interval.indices ∧ second * n ∈ interval.indices)
  orderConnected := by
    constructor
    intro a ha b hb c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb ⊢
    refine ⟨⟨ha.1.1.trans hc.1, hc.2.trans_lt hb.1.2⟩, ?_, ?_⟩
    · exact interval.orderConnected.out ha.2.1 hb.2.1
        ⟨Nat.mul_le_mul_left first hc.1, Nat.mul_le_mul_left first hc.2⟩
    · exact interval.orderConnected.out ha.2.2 hb.2.2
        ⟨Nat.mul_le_mul_left second hc.1, Nat.mul_le_mul_left second hc.2⟩
  lower := by
    intro n hn
    exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  upper := by
    intro n hn
    exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2

/-- Paper: b:sp-inner, b:sp-II. The actual row correlation is exactly the original two-multiplier
sum on its common product interval. -/
theorem productCutoff_correlation_interval {X : ℝ} (f : ℕ → ℂ)
    (interval : SummationInterval X) (Y first second : ℕ) :
    rowCorrelation (Finset.Ico Y (2 * Y)) (productCutoffKernel f (interval.indices : Set ℕ)) first second =
      ∑ n ∈ (pairCutoffInterval interval Y first second).indices,
        f (first * n) * conj (f (second * n)) := by
  simpa only [pairCutoffInterval, Finset.mem_coe] using
    productCutoff_correlation f (interval.indices : Set ℕ) (Finset.Ico Y (2 * Y)) first second

/-- Paper: b:sp-II, a:l2-bilinear. Good-pair inner bounds and the original exceptional-pair count
give precisely the complete Type-II interface, retaining arbitrary column coefficients through their
true squared norm. -/
theorem typeIIEstimate_of_original_pair_bounds {X U E Cgood Cbad : ℝ}
    (f : ℕ → ℂ) (hE : 0 ≤ E) (hCgood : 0 ≤ Cgood) (hCbad : 0 ≤ Cbad)
    (hf : ∀ n, ‖f n‖ ≤ 1)
    (hpairs : ∀ (interval : SummationInterval X) (M Y : ℕ),
      1 ≤ M → 1 ≤ Y → U / 2 < (M : ℝ) → U / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ (M : ℝ) ^ 2 * (Cbad * E ^ 2) ∧
        ∀ first ∈ Finset.Ico M (2 * M), ∀ second ∈ Finset.Ico M (2 * M),
          (first, second) ∉ bad → ∀ inner : SummationInterval (Y : ℝ),
          ‖∑ n ∈ inner.indices, f (first * n) * conj (f (second * n))‖ ≤ Cgood * Y * E ^ 2) :
    TypeIIEstimate X U E (Cgood + Cbad) f := by
  intro interval M Y hM hY hMU hYU hXY hYX a b ha
  obtain ⟨bad, hbad, hgood⟩ := hpairs interval M Y hM hY hMU hYU hXY hYX
  have hMcard : (Finset.Ico M (2 * M)).card = M := by simp; omega
  have hYcard : (Finset.Ico Y (2 * Y)).card = Y := by simp; omega
  have hkernel (m : ℕ) (hm : m ∈ Finset.Ico M (2 * M)) (n : ℕ)
      (hn : n ∈ Finset.Ico Y (2 * Y)) :
      ‖productCutoffKernel f (interval.indices : Set ℕ) m n‖ ≤ 1 := by
    unfold productCutoffKernel
    split_ifs
    · exact hf _
    · simp
  have hbudget := correlation_budget_of_bad_pairs (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
    (productCutoffKernel f (interval.indices : Set ℕ)) bad
    (show 0 ≤ Cgood * E ^ 2 by positivity) (show 0 ≤ Cbad * E ^ 2 by positivity)
    hkernel (by simpa only [hMcard] using hbad) ?_
  · have hbound := bilinear_l2_normalization (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y))
      (productCutoffKernel f (interval.indices : Set ℕ)) a b (Cgood + Cbad) M Y E
      (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE ha
      (by convert hbudget using 1 <;> simp only [hMcard, hYcard] <;> ring)
    simpa only [typeIISum, productCutoffKernel, Finset.mem_coe] using hbound
  · intro first hfirst second hsecond hnot
    rw [productCutoff_correlation_interval]
    rw [hYcard]
    convert hgood first hfirst second hsecond hnot (pairCutoffInterval interval Y first second) using 1 <;> ring

end
end GelfondSarnak.Transfer
