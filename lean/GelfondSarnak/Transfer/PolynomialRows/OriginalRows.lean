module

public import GelfondSarnak.Transfer.PolynomialRows.Theorem

@[expose] public section

/-! The actual divided-derivative original row list and its exact integer derivative closure. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-rows. Each original position supplies orders two
through the degree, and each group supplies one additional constant row. -/
abbrev OriginalLabel (Position Group : Type*) (degree : ℕ) :=
  (Position × Fin (degree - 1)) ⊕ Group

/-- The order belongs to the unchanged original label. -/
def originalOrder {Position Group : Type*} (degree : ℕ) : OriginalLabel Position Group degree → ℕ
  | Sum.inl a => a.2.val + 2
  | Sum.inr _ => degree

/-- The original rows are the actual divided derivatives and group constants. -/
def originalRows {Position Group : Type*} (degree : ℕ)
    (polynomial : Position → ℝ[X]) (constant : Group → ℝ) :
    OriginalLabel Position Group degree → ℝ[X]
  | Sum.inl a => hasseDeriv (a.2.val + 2) (polynomial a.1)
  | Sum.inr i => C (constant i)

/-- The original row labels have the exact finite cardinality. -/
theorem originalLabel_card (Position Group : Type*) [Fintype Position] [Fintype Group] (degree : ℕ) :
    Fintype.card (OriginalLabel Position Group degree) =
      Fintype.card Position * (degree - 1) + Fintype.card Group := by
  simp [OriginalLabel]

/-- Every original row has its stated positive order bounded by the degree. -/
theorem originalOrder_bounds {Position Group : Type*} {degree : ℕ} (hdegree : 2 ≤ degree)
    (a : OriginalLabel Position Group degree) : 1 ≤ originalOrder degree a ∧ originalOrder degree a ≤ degree := by
  rcases a with ⟨i, k⟩ | i
  · have hk := k.isLt
    simp only [originalOrder]
    omega
  · simp only [originalOrder]
    omega

/-- The chosen complexity bound can pay the sum of all original orders. -/
theorem originalOrder_sum_le {Position Group : Type*} [Fintype Position] [Fintype Group]
    {degree : ℕ} (hdegree : 2 ≤ degree) :
    ∑ a : OriginalLabel Position Group degree, originalOrder degree a ≤
      degree * (Fintype.card Position * (degree - 1) + Fintype.card Group) := by
  calc
    _ ≤ ∑ _a : OriginalLabel Position Group degree, degree :=
      Finset.sum_le_sum (fun a _ => (originalOrder_bounds hdegree a).2)
    _ = _ := by simp [originalLabel_card, Nat.mul_comm]

/-- Divided differentiation preserves the original common degree bound. -/
theorem originalRows_natDegree {Position Group : Type*} (degree : ℕ)
    (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    (hdegree : ∀ i, (polynomial i).natDegree ≤ degree)
    (a : OriginalLabel Position Group degree) : (originalRows degree polynomial constant a).natDegree ≤ degree := by
  rcases a with ⟨i, k⟩ | i
  · exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (hdegree i))
  · simp [originalRows]

/-- Successive divided derivatives differ from the higher original row
by exactly the integer binomial coefficient. -/
theorem hasseDeriv_iterate_eq_C (P : ℝ[X]) (k l : ℕ) :
    hasseDeriv l (hasseDeriv k P) = C (((k + l).choose l : ℕ) : ℝ) * hasseDeriv (k + l) P := by
  have hh := congrArg (fun f : ℝ[X] →ₗ[ℝ] ℝ[X] => f P) (hasseDeriv_comp (R := ℝ) l k)
  calc
    _ = (k + l).choose l • hasseDeriv (k + l) P := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Nat.add_comm] using hh
    _ = _ := by ext n; simp [coeff_smul, coeff_C_mul, nsmul_eq_mul]

/-- Paper: b:sp-rows.
Every positive divided derivative of an actual original row is zero or an
integer multiple of an unchanged original row of the increased order. -/
theorem originalRows_derivative_closure {Position Group : Type*} {degree : ℕ}
    (hdegree : 2 ≤ degree) (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    (hpolynomial : ∀ i, (polynomial i).natDegree ≤ degree)
    (a : OriginalLabel Position Group degree) (l : ℕ) (hl : 1 ≤ l) :
    hasseDeriv l (originalRows degree polynomial constant a) = 0 ∨
      ∃ (v : OriginalLabel Position Group degree) (c : ℕ),
        originalOrder degree v = originalOrder degree a + l ∧
        hasseDeriv l (originalRows degree polynomial constant a) =
          C (c : ℝ) * originalRows degree polynomial constant v := by
  rcases a with ⟨i, k⟩ | i
  · simp only [originalRows]
    rw [hasseDeriv_iterate_eq_C]
    by_cases hlarge : degree < k.val + 2 + l
    · left
      rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ ((hpolynomial i).trans_lt hlarge), mul_zero]
    · right
      let next : Fin (degree - 1) := ⟨k.val + l, by omega⟩
      refine ⟨Sum.inl (i, next), (k.val + 2 + l).choose l, ?_, ?_⟩
      · simp only [originalOrder, next]
        omega
      · simp only [originalRows, next, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · left
    exact hasseDeriv_C l _ (by omega)

end
end GelfondSarnak.Transfer.PolynomialRows
