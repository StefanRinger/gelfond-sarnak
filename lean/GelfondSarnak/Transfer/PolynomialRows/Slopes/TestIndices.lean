module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.JointTests

@[expose] public section

/-! Concrete finite indexing of all lower marginal and mixed tests. The
cardinality bound retains zero-free validity while the ambient boxes
supply the exact signed frequency ranges. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The signed integer decoded from the complete interval `[-K,K]`. -/
def signedTestFrequency {K : ℕ} (i : Fin (2 * K + 1)) : ℤ := (i.val : ℤ) - K

/-- Every decoded signed frequency lies in its original closed interval. -/
theorem signedTestFrequency_bound {K : ℕ} (i : Fin (2 * K + 1)) :
    |signedTestFrequency i| ≤ (K : ℤ) := by
  unfold signedTestFrequency
  apply abs_le.mpr
  constructor <;> omega

/-- Every original signed frequency has a genuine finite index; no
frequency restriction is lost by the indexing convention. -/
theorem exists_signedTestFrequency {K : ℕ} {k : ℤ} (hk : |k| ≤ (K : ℤ)) :
    ∃ i : Fin (2 * K + 1), signedTestFrequency i = k := by
  have hkLow := (abs_le.mp hk).1
  have hkHigh := (abs_le.mp hk).2
  have hnonneg : 0 ≤ k + K := by omega
  refine ⟨⟨(k + K).toNat, ?_⟩, ?_⟩
  · have hcast := Int.toNat_of_nonneg hnonneg
    omega
  · unfold signedTestFrequency
    rw [Int.toNat_of_nonneg hnonneg]
    omega

/-- The actual two kinds of lower test have one or two independently
signed frequency coordinates, respectively. -/
abbrev LowerTestIndex (Label : Type*) (H Q : ℕ) :=
  (Label × Fin H × Fin (2 * Q ^ 30 + 1)) ⊕
    (Label × Fin H × Fin (2 * Q ^ 8 + 1) × Fin (2 * Q ^ 8 + 1))

/-- The original label being tested. -/
def LowerTestIndex.label {Label : Type*} {H Q : ℕ} : LowerTestIndex Label H Q → Label
  | .inl i => i.1
  | .inr i => i.1

/-- Heights are indexed by `1,…,H`, exactly as in the local tests. -/
def LowerTestIndex.height {Label : Type*} {H Q : ℕ} : LowerTestIndex Label H Q → ℕ
  | .inl i => i.2.1.val + 1
  | .inr i => i.2.1.val + 1

/-- The first signed frequency. -/
def LowerTestIndex.frequency {Label : Type*} {H Q : ℕ} : LowerTestIndex Label H Q → ℤ
  | .inl i => signedTestFrequency i.2.2
  | .inr i => signedTestFrequency i.2.2.1

/-- The target frequency is exactly zero in a marginal test. -/
def LowerTestIndex.targetFrequency {Label : Type*} {H Q : ℕ} : LowerTestIndex Label H Q → ℤ
  | .inl _ => 0
  | .inr i => signedTestFrequency i.2.2.2

/-- The validity filter includes the actual label height and near/far
classification, and removes exactly the prohibited zero frequencies. -/
def LowerTestIndex.Valid {Label : Type*} {H Q : ℕ}
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop) (i : LowerTestIndex Label H Q) : Prop :=
  i.height ≤ lowerHeight i.label ∧ 1 ≤ |i.frequency| ∧
    match i with
    | .inl _ => near i.label i.height
    | .inr _ => ¬ near i.label i.height ∧ 1 ≤ |i.targetFrequency|

/-- The original valid family is a finite subtype, so it remains one
family before any samples or their success events are restricted. -/
def lowerTestFamily {Label : Type*} [Fintype Label] (H Q : ℕ)
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop) : Finset (LowerTestIndex Label H Q) :=
  Finset.univ.filter (LowerTestIndex.Valid lowerHeight near)

/-- Every actual marginal test occurs in the valid finite family. -/
theorem lowerTestFamily_marginal {Label : Type*} [Fintype Label] {H Q : ℕ}
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (label : Label) {height : ℕ} (hheight : 1 ≤ height)
    (hlabelHeight : height ≤ lowerHeight label) (hmax : lowerHeight label ≤ H)
    (hnear : near label height) {k : ℤ} (hk : 1 ≤ |k|) (hkMax : |k| ≤ (Q ^ 30 : ℕ)) :
    ∃ i ∈ lowerTestFamily H Q lowerHeight near,
      i.label = label ∧ i.height = height ∧ i.frequency = k ∧ i.targetFrequency = 0 := by
  obtain ⟨ki, hki⟩ := exists_signedTestFrequency hkMax
  let i : LowerTestIndex Label H Q := .inl (label, ⟨height - 1, by omega⟩, ki)
  have heq : i.height = height := by change height - 1 + 1 = height; omega
  refine ⟨i, ?_, rfl, heq, hki, rfl⟩
  simp only [lowerTestFamily, Finset.mem_filter, Finset.mem_univ, true_and, LowerTestIndex.Valid]
  change i.height ≤ lowerHeight label ∧ 1 ≤ |signedTestFrequency ki| ∧ near label i.height
  simpa only [heq, hki] using And.intro hlabelHeight (And.intro hk hnear)

/-- Every actual mixed test occurs in the valid finite family, with both
signed nonzero frequencies retained independently. -/
theorem lowerTestFamily_mixed {Label : Type*} [Fintype Label] {H Q : ℕ}
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (label : Label) {height : ℕ} (hheight : 1 ≤ height)
    (hlabelHeight : height ≤ lowerHeight label) (hmax : lowerHeight label ≤ H)
    (hfar : ¬ near label height) {k l : ℤ}
    (hk : 1 ≤ |k|) (hkMax : |k| ≤ (Q ^ 8 : ℕ))
    (hl : 1 ≤ |l|) (hlMax : |l| ≤ (Q ^ 8 : ℕ)) :
    ∃ i ∈ lowerTestFamily H Q lowerHeight near,
      i.label = label ∧ i.height = height ∧ i.frequency = k ∧ i.targetFrequency = l := by
  obtain ⟨ki, hki⟩ := exists_signedTestFrequency hkMax
  obtain ⟨li, hli⟩ := exists_signedTestFrequency hlMax
  let i : LowerTestIndex Label H Q := .inr (label, ⟨height - 1, by omega⟩, ki, li)
  have heq : i.height = height := by change height - 1 + 1 = height; omega
  refine ⟨i, ?_, rfl, heq, hki, hli⟩
  simp only [lowerTestFamily, Finset.mem_filter, Finset.mem_univ, true_and, LowerTestIndex.Valid]
  change i.height ≤ lowerHeight label ∧ 1 ≤ |signedTestFrequency ki| ∧
    ¬ near label i.height ∧ 1 ≤ |signedTestFrequency li|
  simpa only [heq, hki, hli] using And.intro hlabelHeight (And.intro hk (And.intro hfar hl))

/-- Paper: b:sp-marg, b:sp-mix.
All original tests fit the concrete `12·labels·heights·Q^30` bound.
The validity filter can only decrease this original family. -/
theorem lowerTestFamily_card {Label : Type*} [Fintype Label] {H Q : ℕ} (hQ : 1 ≤ Q)
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop) :
    (lowerTestFamily H Q lowerHeight near).card ≤ 12 * Fintype.card Label * H * Q ^ 30 := by
  have h30 : 1 ≤ Q ^ 30 := one_le_pow₀ hQ
  have h8 : 1 ≤ Q ^ 8 := one_le_pow₀ hQ
  have hp : Q ^ 16 ≤ Q ^ 30 := Nat.pow_le_pow_right hQ (by omega)
  have hsquare : (2 * Q ^ 8 + 1) ^ 2 ≤ 9 * Q ^ 16 := by
    have hb : 2 * Q ^ 8 + 1 ≤ 3 * Q ^ 8 := by omega
    have hh := Nat.pow_le_pow_left hb 2
    convert hh using 1 <;> ring
  have hsum : (2 * Q ^ 30 + 1) + (2 * Q ^ 8 + 1) ^ 2 ≤ 12 * Q ^ 30 := by omega
  calc
    _ ≤ Fintype.card (LowerTestIndex Label H Q) := Finset.card_le_univ _
    _ = Fintype.card Label * H * ((2 * Q ^ 30 + 1) + (2 * Q ^ 8 + 1) ^ 2) := by
      simp only [LowerTestIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ Fintype.card Label * H * (12 * Q ^ 30) := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

end
end GelfondSarnak.Transfer.PolynomialRows
