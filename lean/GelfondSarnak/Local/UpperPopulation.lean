module

public import GelfondSarnak.Local.UpperCopies
public import GelfondSarnak.Local.UpperIteration

@[expose] public section

/-! # Exact window assignment and copy populations through all upper stages -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Windows assigned to the current stage. -/
def assignedUpperWindows {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ) : Finset κ :=
  windows.filter (fun j => owner j = stage)

/-- Windows not removed before the current stage. -/
def remainingUpperWindows {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ) : Finset κ :=
  windows.filter (fun j => stage ≤ owner j)

/-- Paper: `b:sp-iteration`, each original upper window enters exactly one stage partition. -/
theorem remainingUpperWindows_partition {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ) :
    remainingUpperWindows windows owner stage =
      remainingUpperWindows windows owner (stage + 1) ∪ assignedUpperWindows windows owner stage := by
  ext j
  simp only [remainingUpperWindows, assignedUpperWindows, Finset.mem_filter, Finset.mem_union]
  by_cases hj : j ∈ windows <;> simp_all <;> omega

/-- Paper: `b:sp-iteration`, a factor is removed only once. -/
theorem remainingUpperWindows_disjoint {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ) :
    Disjoint (remainingUpperWindows windows owner (stage + 1)) (assignedUpperWindows windows owner stage) := by
  apply Finset.disjoint_left.2
  intro j hj hk
  simp only [remainingUpperWindows, assignedUpperWindows, Finset.mem_filter] at hj hk
  omega

/-- Paper: `b:sp-iteration`.
Before taking any modulus, all current signed copies split exactly into the surviving window
population and the factors assigned to this stage. -/
theorem upper_population_factorization {ι κ : Type*} [Fintype ι]
    (copies : ι → UpperCopy) (windows : Finset κ) (owner : κ → ℕ) (stage : ℕ)
    (V : κ → ℤ → ℂ) (X : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner stage, V j z) X =
      upperCopyProduct copies (fun z => ∏ j ∈ remainingUpperWindows windows owner (stage + 1), V j z) X *
        ∏ pair ∈ (Finset.univ : Finset ι).product (assignedUpperWindows windows owner stage),
          conjugatePow (copies pair.1).parity (V pair.2 (X + (copies pair.1).offset)) := by
  rw [remainingUpperWindows_partition]
  simp only [Finset.prod_union (remainingUpperWindows_disjoint windows owner stage)]
  rw [upperCopyProduct_mul]
  congr 1
  simp only [upperCopyProduct, conjugatePow_prod]
  exact (Finset.prod_product (Finset.univ : Finset ι) (assignedUpperWindows windows owner stage)
    (fun pair : ι × κ => conjugatePow (copies pair.1).parity
      (V pair.2 (X + (copies pair.1).offset)))).symm

/-- Paper: `b:sp-iteration`, the initial population is the complete original upper-window set. -/
theorem remainingUpperWindows_zero {κ : Type*} (windows : Finset κ) (owner : κ → ℕ) :
    remainingUpperWindows windows owner 0 = windows := by
  simp [remainingUpperWindows]

/-- Paper: `b:sp-iteration`, after all assigned stages the upper population is empty. -/
theorem remainingUpperWindows_terminal {κ : Type*} (windows : Finset κ) (owner : κ → ℕ)
    (stages : ℕ) (howner : ∀ j ∈ windows, owner j < stages) :
    remainingUpperWindows windows owner stages = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro j hj
  have hh := Finset.mem_filter.1 hj
  have hb := howner j hh.1
  omega

/-- The actual cube index is a product of the original vertex sets in stage order. -/
def UpperCopyIndex (directions : ℕ → ℕ) : ℕ → Type
  | 0 => PUnit
  | stage + 1 => UpperCopyIndex directions stage × Finset (Fin (directions stage))

instance upperCopyIndexFintype (directions : ℕ → ℕ) : (stage : ℕ) → Fintype (UpperCopyIndex directions stage)
  | 0 => inferInstanceAs (Fintype PUnit)
  | stage + 1 => @instFintypeProd (UpperCopyIndex directions stage) (Finset (Fin (directions stage)))
      (upperCopyIndexFintype directions stage) inferInstance

/-- Original offsets and conjugations, accumulated without identifying distinct copies. -/
def upperCopyFamily (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (b : (stage : ℕ) → Fin (directions stage) → ℤ) :
    (stage : ℕ) → UpperCopyIndex directions stage → UpperCopy
  | 0, _ => ⟨0, 0⟩
  | stage + 1, pair => expandedUpperCopies (upperCopyFamily directions D b stage) (D stage) (b stage) pair

/-- Paper: `b:sp-iteration`, the exact number of copies is `2` to the accumulated number of original
directions. -/
theorem upperCopyIndex_card (directions : ℕ → ℕ) (stage : ℕ) :
    Fintype.card (UpperCopyIndex directions stage) = 2 ^ upperDirectionTotal directions stage := by
  induction stage with
  | zero =>
    change Fintype.card PUnit = _
    simp [upperDirectionTotal]
  | succ stage ih =>
    change Fintype.card (UpperCopyIndex directions stage × Finset (Fin (directions stage))) = _
    rw [expandedUpperCopies_card, ih]
    simp only [upperDirectionTotal, Finset.sum_range_succ, pow_add]

/-- Paper: `b:sp-iteration`, before the first stage there is exactly the original unsigned factor.
-/
theorem upperCopyFamily_initial (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (b : (stage : ℕ) → Fin (directions stage) → ℤ) (V : ℤ → ℂ) (X : ℤ) :
    upperCopyProduct (upperCopyFamily directions D b 0) V X = V X := by
  have hc : Fintype.card (UpperCopyIndex directions 0) = 1 := by
    simpa [upperDirectionTotal] using upperCopyIndex_card directions 0
  simp [upperCopyProduct, upperCopyFamily, conjugatePow, Finset.card_univ, hc]

/-- Paper: `b:sp-iteration`, the complete stage-to-stage copy update is the exact current cube. -/
theorem upperCopyFamily_next (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (b : (stage : ℕ) → Fin (directions stage) → ℤ) (stage : ℕ)
    (V : ℤ → ℂ) (X y : ℤ) :
    complexCube (fun z => upperCopyProduct (upperCopyFamily directions D b stage) V (X + D stage * z))
      (b stage) y = upperCopyProduct (upperCopyFamily directions D b (stage + 1)) V (X + D stage * y) :=
  complexCube_upperCopyProduct _ _ _ _ _ _

end GelfondSarnak.Local
