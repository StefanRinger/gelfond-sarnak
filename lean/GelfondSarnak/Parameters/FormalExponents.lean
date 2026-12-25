module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import GelfondSarnak.Parameters.Exponents

@[expose] public section

/-! # Exact monomial indexing with one slack coordinate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical
open scoped BigOperators

/-- A degree-bounded exponent vector on the explicit formal indeterminates. -/
def BoundedExponent (vars degree : ℕ) :=
  {d : Fin vars → ℕ // ∑ i, d i ≤ degree}

/-- Add the unique slack coordinate, converting a degree bound into exact total degree. -/
def boundedExponentEquivExact (vars degree : ℕ) :
    BoundedExponent vars degree ≃ {d : Option (Fin vars) → ℕ // ∑ i, d i = degree} where
  toFun d := ⟨fun i => match i with
      | none => degree - ∑ j, d.val j
      | some j => d.val j, by
        rw [Fintype.sum_option]
        exact Nat.sub_add_cancel d.property⟩
  invFun d := ⟨fun i => d.val (some i), by
    have hh := d.property
    rw [Fintype.sum_option] at hh
    dsimp only
    omega⟩
  left_inv d := by
    apply Subtype.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have hh := d.property
      rw [Fintype.sum_option] at hh
      dsimp only
      omega
    | some j => rfl

/-- The monomial set is equivalent to a symmetric power after adjoining one slack letter. -/
def boundedExponentEquivSym (vars degree : ℕ) :
    BoundedExponent vars degree ≃ Sym (Option (Fin vars)) degree :=
  (boundedExponentEquivExact vars degree).trans
    (Sym.equivNatSumOfFintype (Option (Fin vars)) degree).symm

noncomputable instance boundedExponentFintype (vars degree : ℕ) :
    Fintype (BoundedExponent vars degree) :=
  Fintype.ofEquiv (Sym (Option (Fin vars)) degree) (boundedExponentEquivSym vars degree).symm

/-- Paper: `b:sp-formal`, the padded monomial set has exactly the required binomial cardinality. -/
theorem card_boundedExponent (vars degree : ℕ) :
    Fintype.card (BoundedExponent vars degree) = (vars + degree).choose degree := by
  rw [Fintype.card_congr (boundedExponentEquivSym vars degree), Sym.card_sym_eq_choose]
  simp only [Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

/-- The corresponding Mathlib exponent vector used by a multivariate polynomial. -/
def boundedExponentFinsupp {vars degree : ℕ} (d : BoundedExponent vars degree) :
    Fin vars →₀ ℕ := Finsupp.equivFunOnFinite.symm d.val

/-- Paper: `b:sp-formal`, every indexed exponent vector has the advertised degree bound. -/
theorem boundedExponentFinsupp_degree {vars degree : ℕ} (d : BoundedExponent vars degree) :
    (boundedExponentFinsupp d).sum (fun _ n => n) ≤ degree := by
  simpa only [boundedExponentFinsupp, Finsupp.equivFunOnFinite_symm_sum] using d.property

/-- Paper: `b:sp-formal`, distinct padded slots represent distinct monomials. -/
theorem boundedExponentFinsupp_injective {vars degree : ℕ} :
    Function.Injective (boundedExponentFinsupp : BoundedExponent vars degree → Fin vars →₀ ℕ) := by
  intro d d' h
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.symm.injective h

/-- Paper: `b:sp-formal`, every degree-bounded monomial occurs among the padded slots. -/
theorem exists_boundedExponent {vars degree : ℕ} (d : Fin vars →₀ ℕ)
    (hd : d.sum (fun _ n => n) ≤ degree) :
    ∃ e : BoundedExponent vars degree, boundedExponentFinsupp e = d := by
  have hsum : ∑ i, d i ≤ degree := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    exact hd
  refine ⟨⟨d, hsum⟩, ?_⟩
  exact Finsupp.equivFunOnFinite.symm_apply_apply d

/-- Paper: `b:sp-formal`, all actual nonzero polynomial coefficients occur in this exact fixed list.
-/
theorem support_has_boundedExponent {vars degree : ℕ}
    (P : MvPolynomial (Fin vars) ℝ) (hP : P.totalDegree ≤ degree)
    {d : Fin vars →₀ ℕ} (hd : d ∈ P.support) :
    ∃ e : BoundedExponent vars degree, boundedExponentFinsupp e = d :=
  exists_boundedExponent d ((MvPolynomial.le_totalDegree hd).trans hP)

/-- Paper: `b:sp-formal`, multiplying by the number of original labels gives exactly `b_u`. -/
theorem card_formalCoefficientSlots (positions pending s k : ℕ) (hk : k ≤ s) :
    Fintype.card (Fin positions × BoundedExponent (1 + pending) (s - k)) =
      coefficientCount positions pending s k := by
  simp only [Fintype.card_prod, Fintype.card_fin, card_boundedExponent, coefficientCount]
  congr 2
  omega

/-- Each original label has all coefficients, including zeros, in the same fixed monomial order. -/
def paddedFormalCoefficient {positions vars degree : ℕ}
    (P : Fin positions → MvPolynomial (Fin vars) ℝ)
    (i : Fin positions × BoundedExponent vars degree) : ℝ :=
  (P i.1).coeff (boundedExponentFinsupp i.2)

/-- Paper: `b:sp-formal`, zero polynomial coefficients are retained literally as zero entries. -/
theorem paddedFormalCoefficient_zero {positions vars degree : ℕ}
    (i : Fin positions × BoundedExponent vars degree) :
    paddedFormalCoefficient (fun _ => (0 : MvPolynomial (Fin vars) ℝ)) i = 0 := by
  simp [paddedFormalCoefficient]

end GelfondSarnak.Parameters
