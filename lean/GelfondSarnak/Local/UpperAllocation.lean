module

public import GelfondSarnak.Local.SelectedUpperLaw

@[expose] public section

/-! # Independent direction laws for every actual assigned copy -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The selected original factor occupies its own direction in the fixed stage budget. -/
def allocatedUpperDirection {ι : Type*} (assigned : Finset ι) {a : ℕ}
    (ha : 0 < a) (hcard : assigned.card ≤ a) (i : ι) : Fin a :=
  if hi : i ∈ assigned then
    ⟨(assigned.equivFin ⟨i,hi⟩).val, lt_of_lt_of_le (assigned.equivFin ⟨i,hi⟩).isLt hcard⟩
  else ⟨0,ha⟩

/-- Fill unused directions by an actual original law, without deleting or conditioning any draw. -/
def allocatedUpperFamily {ι α : Type*} [Fintype α] (assigned : Finset ι) (a : ℕ)
    (law : (i : ι) → i ∈ assigned → FiniteLaw α) (fallback : FiniteLaw α) (j : Fin a) : FiniteLaw α :=
  if hj : j.val < assigned.card then
    law (assigned.equivFin.symm ⟨j.val,hj⟩).val (assigned.equivFin.symm ⟨j.val,hj⟩).property
  else fallback

/-- Paper: b:sp-iteration. Each ordinary direction uses exactly its selected original law. -/
theorem allocatedUpperFamily_assigned {ι α : Type*} [Fintype α] (assigned : Finset ι)
    {a : ℕ} (ha : 0 < a) (hcard : assigned.card ≤ a)
    (law : (i : ι) → i ∈ assigned → FiniteLaw α) (fallback : FiniteLaw α)
    (i : ι) (hi : i ∈ assigned) :
    allocatedUpperFamily assigned a law fallback (allocatedUpperDirection assigned ha hcard i) = law i hi := by
  simp only [allocatedUpperDirection, dif_pos hi, allocatedUpperFamily]
  rw [dif_pos (assigned.equivFin ⟨i,hi⟩).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- Paper: b:sp-iteration. Distinct actual assigned copies receive independent, distinct directions.
-/
theorem allocatedUpperDirection_injective {ι : Type*} (assigned : Finset ι)
    {a : ℕ} (ha : 0 < a) (hcard : assigned.card ≤ a) :
    Set.InjOn (allocatedUpperDirection assigned ha hcard) (↑assigned : Set ι) := by
  intro i hi j hj heq
  change i ∈ assigned at hi
  change j ∈ assigned at hj
  simp only [allocatedUpperDirection, dif_pos hi, dif_pos hj] at heq
  have hfin : assigned.equivFin ⟨i,hi⟩ = assigned.equivFin ⟨j,hj⟩ := Fin.ext (congrArg (fun v : Fin a => v.val) heq)
  exact congrArg Subtype.val (assigned.equivFin.injective hfin)

/-- The literal original list of independent laws, including every extra twist direction. -/
def allocatedUpperLaws {ι α : Type*} [Fintype α] (assigned : Finset ι) (a : ℕ)
    (law : (i : ι) → i ∈ assigned → FiniteLaw α) (fallback : FiniteLaw α) : List (FiniteLaw α) :=
  List.ofFn (allocatedUpperFamily assigned a law fallback)

/-- Paper: b:sp-iteration. The number of original stage laws is exactly the prescribed direction
budget. -/
theorem allocatedUpperLaws_length {ι α : Type*} [Fintype α] (assigned : Finset ι) (a : ℕ)
    (law : (i : ι) → i ∈ assigned → FiniteLaw α) (fallback : FiniteLaw α) :
    (allocatedUpperLaws assigned a law fallback).length = a := by simp [allocatedUpperLaws]

/-- Paper: b:sp-iteration. Enumerating the original laws does not change any one-direction marginal.
-/
theorem allocatedUpperLaws_get {ι α : Type*} [Fintype α] (assigned : Finset ι) (a : ℕ)
    (law : (i : ι) → i ∈ assigned → FiniteLaw α) (fallback : FiniteLaw α) (j : Fin a) :
    (allocatedUpperLaws assigned a law fallback).get
      (Fin.cast (allocatedUpperLaws_length assigned a law fallback).symm j) =
        allocatedUpperFamily assigned a law fallback j := by
  simp only [allocatedUpperLaws, List.get_ofFn]
  congr 1

/-- Paper: b:sp-upperdraw, b:sp-iteration. Every ordinary or padding draw remains one of the
selected original polynomial laws, so its original Fourier domination is available to the marginal
argument. -/
theorem allocatedUpperFamily_selected {ι : Type*} {vars degree B Q a : ℕ}
    (assigned : Finset ι) (hB : 0 < B) (hQ : 4 ≤ Q) (U : ℝ) (hU : 1 ≤ U)
    (slope : ι → MvPolynomial (Fin vars) ℝ)
    (hdegree : ∀ i ∈ assigned, (slope i).totalDegree ≤ degree - 1)
    (j : Fin a) :
    ∃ P : MvPolynomial (Fin vars) ℝ, ∃ hP : P.totalDegree ≤ degree - 1,
      allocatedUpperFamily assigned a (fun i hi => selectedUpperLaw hB hQ U hU (slope i) (hdegree i hi))
        (selectedUpperLaw (vars := vars) (s := degree) hB hQ U hU 0 (by simp)) j = selectedUpperLaw hB hQ U hU P hP ∧
      (P = 0 ∨ ∃ i ∈ assigned, P = slope i) := by
  unfold allocatedUpperFamily
  split_ifs with hj
  · let i := assigned.equivFin.symm ⟨j.val,hj⟩
    exact ⟨slope i.val, hdegree i.val i.property, rfl, Or.inr ⟨i.val,i.property,rfl⟩⟩
  · exact ⟨0, by simp, rfl, Or.inl rfl⟩

end GelfondSarnak.Local
