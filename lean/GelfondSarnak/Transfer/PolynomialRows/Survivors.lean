module

public import GelfondSarnak.Transfer.PolynomialRows.Selection

@[expose] public section

/-! Surviving original labels inherit the exact real-cutoff row tests outside one original bad set.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- A surviving-row frequency is extended by zero to the unchanged original list. -/
def extendFrequency {κ : Type*} (active : Finset κ) (f : active → ℤ) (a : κ) : ℤ :=
  if h : a ∈ active then f ⟨a, h⟩ else 0

/-- Extension agrees exactly with every surviving label. -/
theorem extendFrequency_apply {κ : Type*} (active : Finset κ) (f : active → ℤ) (a : active) :
    extendFrequency active f a = f a := by simp [extendFrequency]

/-- Extension has no coefficients on removed original rows. -/
theorem extendFrequency_support {κ : Type*} (active : Finset κ) (f : active → ℤ)
    (a : κ) (ha : a ∉ active) : extendFrequency active f a = 0 := by
  simp [extendFrequency, ha]

/-- A genuine surviving test remains nonzero on the original labels. -/
theorem extendFrequency_ne_zero {κ : Type*} (active : Finset κ)
    (f : active → ℤ) (hf : f ≠ 0) : extendFrequency active f ≠ 0 := by
  intro he
  apply hf
  funext a
  have hh := congrFun he a.val
  simpa only [extendFrequency_apply, Pi.zero_apply] using hh

/-- The extension preserves the exact original finite sum. -/
theorem extendFrequency_sum {κ : Type*} [Fintype κ] (active : Finset κ)
    (f : active → ℤ) (value : κ → ℝ) :
    (∑ a, (extendFrequency active f a : ℝ) * value a) =
      ∑ a : active, (f a : ℝ) * value a := by
  calc
    _ = ∑ a ∈ active, (extendFrequency active f a : ℝ) * value a :=
      (Finset.sum_subset active.subset_univ (fun a _ ha => by simp [extendFrequency, ha])).symm
    _ = ∑ a : active, (extendFrequency active f a : ℝ) * value a := (Finset.sum_coe_sort _ _).symm
    _ = _ := Finset.sum_congr rfl (fun a _ => by rw [extendFrequency_apply])

/-- A real coefficient cutoff on integers is exactly retained by its natural floor. -/
theorem integer_abs_le_floor {H : ℝ} (hH : 0 ≤ H) (f : ℤ) (hf : |(f : ℝ)| ≤ H) :
    |f| ≤ (⌊H⌋₊ : ℤ) := by
  have hnat : f.natAbs ≤ ⌊H⌋₊ := (Nat.le_floor_iff hH).mpr (by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs f)
    simp only [Int.cast_natCast, Int.cast_abs] at hh
    exact hh.trans_le hf)
  have hh : (f.natAbs : ℤ) ≤ (⌊H⌋₊ : ℤ) := by exact_mod_cast hnat
  simpa only [Int.natCast_natAbs] using hh

/-- Paper: b:sp-adm, b:sp-rows.
The actual surviving original rows satisfy the full row nonresonance test
with the unfloored real frequency bound. The exceptional set is still the
single finite union constructed on the original sample. -/
theorem survivor_nonresonance {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (active : Finset κ) (sample : Finset ℤ)
    {H : ℝ} (hH : 0 ≤ H) (eta : ℝ) (n : ℤ)
    (hn : n ∈ sample) (hgood : n ∉ originalBadSet rows active sample ⌊H⌋₊ eta) :
    RowNonresonance (fun a : active => (rows a).eval (n : ℝ)) H eta := by
  intro f hf hbound
  have hfrequency : ∀ a, |extendFrequency active f a| ≤ (⌊H⌋₊ : ℤ) := by
    intro a
    by_cases ha : a ∈ active
    · simpa only [extendFrequency, dif_pos ha] using integer_abs_le_floor hH (f ⟨a, ha⟩) (hbound ⟨a, ha⟩)
    · simp [extendFrequency, ha]
  have hh := originalBadSet_nonresonance rows active sample ⌊H⌋₊ eta n hn hgood
    (extendFrequency active f) (extendFrequency_ne_zero active f hf)
    (extendFrequency_support active f) hfrequency
  rwa [extendFrequency_sum] at hh

end
end GelfondSarnak.Transfer.PolynomialRows
