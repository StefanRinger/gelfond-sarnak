import GelfondSarnak.Transfer.BilinearExceptions
import GelfondSarnak.Transfer.PolynomialSignIntervals

/-! # Exact original arithmetic intervals for the digital transfer -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Transfer
open Arithmetic

/-- The literal original Type-I product restriction at its inner scale. -/
def typeIProductInterval {X : ℝ} (interval : SummationInterval X)
    (m : ℕ) (hm : 1 ≤ m) : SummationInterval (X / (m : ℝ)) where
  indices := (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => m * n ∈ interval.indices)
  orderConnected := by
    constructor
    intro a ha b hb c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb ⊢
    exact ⟨⟨ha.1.1.trans hc.1, hc.2.trans hb.1.2⟩,
      interval.orderConnected.out ha.2 hb.2
        ⟨Nat.mul_le_mul_left m hc.1, Nat.mul_le_mul_left m hc.2⟩⟩
  lower := by
    intro n hn
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply (div_le_iff₀ hmpos).mpr
    simpa only [Nat.cast_mul, mul_comm] using
      interval.lower (m * n) (Finset.mem_filter.mp hn).2
  upper := by
    intro n hn
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hmpos).mpr
    simpa only [Nat.cast_mul, mul_comm] using
      interval.upper (m * n) (Finset.mem_filter.mp hn).2

/-- Paper: b:sp-bil, b:sp-I. The finite positive factor box loses
no point of the original Type-I product restriction. -/
theorem mem_typeIProductInterval_iff {X : ℝ} (interval : SummationInterval X)
    (hX : 1 ≤ X) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    n ∈ (typeIProductInterval interval m hm).indices ↔ m * n ∈ interval.indices := by
  refine ⟨fun hn => (Finset.mem_filter.mp hn).2, fun hn => ?_⟩
  have hproduct := Finset.mem_Icc.mp (interval.mem_factor_range hX hn)
  have hnpositive : 1 ≤ n := by
    by_contra h
    have hnzero : n = 0 := by omega
    simp [hnzero] at hproduct
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnpositive,
    (Nat.le_mul_of_pos_left n (by omega)).trans hproduct.2⟩, hn⟩

/-- Paper: b:sp-I, b:sp-inner. The original conditional Type-I sum
is exactly the sum on its unchanged finite product interval. -/
theorem typeISum_eq_productInterval {X : ℝ} (f : ℕ → ℂ)
    (interval : SummationInterval X) (m : ℕ) (hm : 1 ≤ m) :
    typeISum f interval m =
      ∑ n ∈ (typeIProductInterval interval m hm).indices, f (m * n) := by
  simp only [typeISum, typeIProductInterval, Finset.sum_filter]

/-- Paper: b:sp-bil, b:sp-inner. Every original arithmetic interval
has the canonical natural Ico representation, retaining strict upper bounds. -/
theorem summationInterval_canonical_Ico {Y : ℝ} (interval : SummationInterval Y) :
    interval.indices = Finset.Ico (naturalIntervalStart interval.indices)
      (naturalIntervalStart interval.indices + interval.indices.card) ∧
    ∀ n ∈ Finset.Ico (naturalIntervalStart interval.indices)
      (naturalIntervalStart interval.indices + interval.indices.card),
      Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y := by
  have heq : interval.indices = Finset.Ico (naturalIntervalStart interval.indices)
      (naturalIntervalStart interval.indices + interval.indices.card) := by
    apply (ordConnected_finset_eq_shifted_range interval.indices interval.orderConnected).trans
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro hn
      exact ⟨n - naturalIntervalStart interval.indices, by omega, by omega⟩
  refine ⟨heq, fun n hn => ?_⟩
  rw [← heq] at hn
  exact ⟨interval.lower n hn, interval.upper n hn⟩

/-- Paper: b:sp-I, b:sp-inner. The actual Type-I sum is the literal
canonical Ico sum at Y equals X/m, including the empty interval. -/
theorem typeISum_eq_canonical_Ico {X : ℝ} (f : ℕ → ℂ)
    (interval : SummationInterval X) (m : ℕ) (hm : 1 ≤ m) :
    let inner := typeIProductInterval interval m hm
    let A := naturalIntervalStart inner.indices
    let L := inner.indices.card
    typeISum f interval m = (∑ n ∈ Finset.Ico A (A + L), f (m * n)) ∧
      ∀ n ∈ Finset.Ico A (A + L), X / (m : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) < 2 * (X / (m : ℝ)) := by
  have h := summationInterval_canonical_Ico (typeIProductInterval interval m hm)
  refine ⟨?_, h.2⟩
  exact (typeISum_eq_productInterval f interval m hm).trans
    (congrArg (fun points : Finset ℕ => ∑ n ∈ points, f (m * n)) h.1)

/-- Paper: b:sp-II, b:sp-inner. The original two-product cutoff
correlation uses the same canonical Ico and the original inner bounds. -/
theorem productCutoff_correlation_canonical_Ico {X : ℝ} (f : ℕ → ℂ)
    (interval : SummationInterval X) (Y first second : ℕ) :
    let inner := pairCutoffInterval interval Y first second
    let A := naturalIntervalStart inner.indices
    let L := inner.indices.card
    rowCorrelation (Finset.Ico Y (2 * Y))
      (productCutoffKernel f (interval.indices : Set ℕ)) first second =
      (∑ n ∈ Finset.Ico A (A + L), f (first * n) * conj (f (second * n))) ∧
      ∀ n ∈ Finset.Ico A (A + L), (Y : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) < 2 * (Y : ℝ) := by
  have h := summationInterval_canonical_Ico (pairCutoffInterval interval Y first second)
  refine ⟨?_, h.2⟩
  exact (productCutoff_correlation_interval f interval Y first second).trans
    (congrArg (fun points : Finset ℕ =>
      ∑ n ∈ points, f (first * n) * conj (f (second * n))) h.1)

end GelfondSarnak.Transfer
