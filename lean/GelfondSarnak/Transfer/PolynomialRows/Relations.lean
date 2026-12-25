module

public import GelfondSarnak.Transfer.PolynomialRows.IntegerApproximation

@[expose] public section

/-! Exact positive-denominator elimination of one original row, preserving order and support. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual integer combination of the listed original real polynomials. -/
def rowPolynomial {κ : Type*} [Fintype κ] (rows : κ → ℝ[X]) (frequency : κ → ℤ) : ℝ[X] :=
  ∑ a, C (frequency a : ℝ) * rows a

/-- A row combination keeps the common original upper degree bound. -/
theorem rowPolynomial_natDegree {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (frequency : κ → ℤ) {d : ℕ} (hdegree : ∀ a, (rows a).natDegree ≤ d) :
    (rowPolynomial rows frequency).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
  intro a _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hdegree a)

/-- The polynomial combination evaluates to the original real row test. -/
theorem rowPolynomial_eval {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (frequency : κ → ℤ) (x : ℝ) :
    (rowPolynomial rows frequency).eval x = ∑ a, (frequency a : ℝ) * (rows a).eval x := by
  simp [rowPolynomial, Polynomial.eval_finset_sum]

/-- A nonzero frequency has an original participating row of least assigned order. -/
theorem exists_least_order_row {κ : Type*} [Fintype κ] (order : κ → ℕ)
    (frequency : κ → ℤ) (hf : frequency ≠ 0) :
    ∃ v, frequency v ≠ 0 ∧ ∀ a, frequency a ≠ 0 → order v ≤ order a := by
  have hnonempty : ((Finset.univ : Finset κ).filter (fun a => frequency a ≠ 0)).Nonempty := by
    by_contra hn
    apply hf
    funext a
    by_contra ha
    exact hn ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ order hnonempty
  exact ⟨v, (Finset.mem_filter.mp hv).2,
    fun a ha => hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩

/-- The sign chosen to make the removed coefficient positive has absolute value one. -/
theorem sign_abs_one {f : ℤ} (hf : f ≠ 0) : |(f.sign : ℝ)| = 1 := by
  rcases Int.sign_trichotomy f with h | h | h
  · simp [h]
  · exact False.elim (hf (Int.sign_eq_zero_iff_zero.mp h))
  · simp [h]

/-- A single exact row substitution retains the untouched original rows. -/
structure RowSubstitution {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ) (removed : κ) where
  denominator : ℕ
  denominator_pos : 1 ≤ denominator
  coefficient : κ → ℤ
  coefficient_supported : ∀ a, a ∉ active.erase removed → coefficient a = 0
  coefficient_ordered : ∀ a, order a < order removed → coefficient a = 0
  integerPart : ℤ[X]
  error : ℝ[X]
  identity : C (denominator : ℝ) * rows removed =
    (∑ a, C (coefficient a : ℝ) * rows a) + integerPart.map (Int.castRingHom ℝ) + error

/-- The coefficient of the removed row is exactly zero after the substitution. -/
theorem RowSubstitution.coefficient_removed {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (relation : RowSubstitution rows order active removed) : relation.coefficient removed = 0 :=
  relation.coefficient_supported removed (by simp)

/-- Paper: b:sp-rows.
Solving a nontrivial integer relation at its least-order participating row
produces a positive denominator and no lower-order or removed coefficients.
The original surviving polynomials are left unchanged. -/
theorem solve_original_row {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
    (frequency : κ → ℤ) (hsupport : ∀ a, a ∉ active → frequency a = 0)
    (removed : κ) (hremoved : frequency removed ≠ 0)
    (hmin : ∀ a, frequency a ≠ 0 → order removed ≤ order a)
    (q : ℕ) (hq : 1 ≤ q) (J : ℤ[X]) (E : ℝ[X])
    (identity : C (q : ℝ) * rowPolynomial rows frequency = J.map (Int.castRingHom ℝ) + E) :
    ∃ relation : RowSubstitution rows order active removed,
      relation.denominator = q * (frequency removed).natAbs ∧
      (∀ a, relation.coefficient a = if a = removed then 0 else
        -(q : ℤ) * (frequency removed).sign * frequency a) ∧
      relation.integerPart = C (frequency removed).sign * J ∧
      relation.error = C ((frequency removed).sign : ℝ) * E := by
  let coefficient : κ → ℤ := fun a => if a = removed then 0 else
    -(q : ℤ) * (frequency removed).sign * frequency a
  have hsep : C ((q * (frequency removed).natAbs : ℕ) : ℝ) * rows removed =
      (∑ a, C (coefficient a : ℝ) * rows a) +
        (C (frequency removed).sign * J).map (Int.castRingHom ℝ) +
        C ((frequency removed).sign : ℝ) * E := by
    have horient := congrArg (fun P : ℝ[X] => C ((frequency removed).sign : ℝ) * P) identity
    have hsplit : rowPolynomial rows frequency =
        C (frequency removed : ℝ) * rows removed +
          ∑ a ∈ Finset.univ.erase removed, C (frequency a : ℝ) * rows a := by
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ removed)).symm
    have hcoeff : (∑ a, C (coefficient a : ℝ) * rows a) =
        -(C ((frequency removed).sign : ℝ) * C (q : ℝ)) *
          ∑ a ∈ Finset.univ.erase removed, C (frequency a : ℝ) * rows a := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ removed)]
      simp only [coefficient, ite_true, Int.cast_zero, C_0, zero_mul, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have har : a ≠ removed := (Finset.mem_erase.mp ha).1
      simp only [if_neg har, Int.cast_mul, Int.cast_neg, Int.cast_natCast, C_mul, C_neg]
      ring
    have hsign : C ((frequency removed).sign : ℝ) * C (frequency removed : ℝ) =
        C ((frequency removed).natAbs : ℝ) := by
      rw [← C_mul]
      congr 1
      have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self (frequency removed))
      simpa only [Int.cast_mul, Int.cast_natCast] using hh
    rw [hsplit] at horient
    rw [hcoeff, Polynomial.map_mul, Polynomial.map_C]
    simp only [Int.coe_castRingHom, Nat.cast_mul, C_mul]
    linear_combination horient - C (q : ℝ) * rows removed * hsign
  refine ⟨{
    denominator := q * (frequency removed).natAbs
    denominator_pos := by
      have hf : 0 < (frequency removed).natAbs := Int.natAbs_pos.mpr hremoved
      exact Nat.mul_pos (by omega) hf
    coefficient := coefficient
    coefficient_supported := ?_
    coefficient_ordered := ?_
    integerPart := C (frequency removed).sign * J
    error := C ((frequency removed).sign : ℝ) * E
    identity := hsep
  }, rfl, fun _ => rfl, rfl, rfl⟩
  · intro a ha
    by_cases har : a = removed
    · simp [coefficient, har]
    · have hnot : a ∉ active := by
        intro ha'
        exact ha (Finset.mem_erase.mpr ⟨har, ha'⟩)
      simp [coefficient, hsupport a hnot]
  · intro a ha
    have hzero : frequency a = 0 := by
      by_contra hn
      have := hmin a hn
      omega
    simp [coefficient, hzero]

end
end GelfondSarnak.Transfer.PolynomialRows
