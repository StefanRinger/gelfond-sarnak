module

public import GelfondSarnak.Arithmetic.Bilinear
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

/-! Exact Type-I and Type-II interfaces for the common arithmetic-weight transfer. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- The integers in an interval inside the original real dyadic range.
The order-connected finite representation covers every endpoint convention. -/
structure SummationInterval (X : ℝ) where
  indices : Finset ℕ
  orderConnected : Set.OrdConnected (indices : Set ℕ)
  lower : ∀ n ∈ indices, X ≤ (n : ℝ)
  upper : ∀ n ∈ indices, (n : ℝ) < 2 * X

/-- The empty interval is allowed. -/
def SummationInterval.empty (X : ℝ) : SummationInterval X where
  indices := ∅
  orderConnected := by simpa using (Set.ordConnected_empty : Set.OrdConnected (∅ : Set ℕ))
  lower := by simp
  upper := by simp

/-- Intersecting with an initial interval preserves the Type-I domain. -/
def SummationInterval.below {X : ℝ} (interval : SummationInterval X) (cutoff : ℕ) :
    SummationInterval X where
  indices := interval.indices.filter (fun n => n < cutoff)
  orderConnected := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb ⊢
    exact ⟨interval.orderConnected.out ha.1 hb.1 hc, lt_of_le_of_lt hc.2 hb.2⟩
  lower := fun n hn => interval.lower n (Finset.mem_filter.mp hn).1
  upper := fun n hn => interval.upper n (Finset.mem_filter.mp hn).1

/-- All indices lie in the same finite positive factor box. -/
theorem SummationInterval.mem_factor_range {X : ℝ} (interval : SummationInterval X)
    (hX : 1 ≤ X) {n : ℕ} (hn : n ∈ interval.indices) :
    n ∈ Finset.Icc 1 ⌊2 * X⌋₊ := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast hX.trans (interval.lower n hn)
  · exact Nat.le_floor (interval.upper n hn).le

/-- The product-restricted inner sum in the Type-I hypothesis. -/
def typeISum {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X) (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
    if m * n ∈ interval.indices then f (m * n) else 0

/-- Paper: a:weight-transfer.
The exact Type-I input: all subintervals and every multiplier up to `U²`. -/
def TypeIEstimate (X U E C : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ interval : SummationInterval X, ∀ m : ℕ,
    1 ≤ m → (m : ℝ) ≤ U ^ 2 →
      ‖typeISum f interval m‖ ≤ C * (X / (m : ℝ)) * E

/-- The Type-II sum on a complete dyadic factor rectangle. Zero coefficients
may impose any additional separate cutoffs on either variable. -/
def typeIISum {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X)
    (M Y : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ico M (2 * M), ∑ n ∈ Finset.Ico Y (2 * Y),
    a m * b n * (if m * n ∈ interval.indices then f (m * n) else 0)

/-- Paper: a:weight-transfer, a:l2-bilinear.
The genuine Type-II input, retaining the actual squared norm and the exact
box scale restrictions. It is not a weighted-sum conclusion in disguise. -/
def TypeIIEstimate (X U E C : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ interval : SummationInterval X, ∀ M Y : ℕ,
    1 ≤ M → 1 ≤ Y → U / 2 < (M : ℝ) → U / 2 < (Y : ℝ) →
    X / 4 < (M : ℝ) * (Y : ℝ) → (M : ℝ) * (Y : ℝ) < 2 * X →
    ∀ a b : ℕ → ℂ, (∀ m ∈ Finset.Ico M (2 * M), ‖a m‖ ≤ 1) →
      ‖typeIISum f interval M Y a b‖ ≤
        Real.sqrt C * (M : ℝ) * Real.sqrt (Y : ℝ) * E *
          Real.sqrt (∑ n ∈ Finset.Ico Y (2 * Y), ‖b n‖ ^ 2)

/-- The five arithmetic sums to which the common transfer applies. -/
def weightedIntervalSum {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X)
    (weight : Targets.ArithmeticWeight) : ℂ :=
  ∑ n ∈ interval.indices, (weight.value n : ℂ) * f n

end
end Arithmetic
end GelfondSarnak
