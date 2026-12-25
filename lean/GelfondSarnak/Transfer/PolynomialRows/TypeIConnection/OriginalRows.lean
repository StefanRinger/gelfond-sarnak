module

public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.GridScalars
public import GelfondSarnak.Transfer.PolynomialAuxiliaryDegree

@[expose] public section

/-! # The unchanged original Type-I polynomial row family -/

section OriginalRows

/-! The original Type-I divided derivatives and group constant instantiate
the exception-free scalar conclusion on the same polynomial grid. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- The literal original labels of the single Type-I group. -/
abbrev TypeILabel (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) :=
  LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl))

/-- The original natural positions read as integers for the scalar identities. -/
def typeIPosition (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data) (label : TypeILabel data degree hdegree) : ℤ :=
  positions label.2.1 label.2.2

/-- The unchanged lower modulus for each original Type-I label. -/
def typeIModulus (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    {fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl))}
    {epsilon N : ℝ} (_grid : LocalGrid fixed epsilon N)
    (label : TypeILabel data degree hdegree) (h : ℕ) : ℝ :=
  (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ h

/-- The original Type-I row family has the actual divided derivatives and
the sole group constant, with the auxiliary cutoff kept separately. -/
def typeIRows (data : GlobalData) (degree cutoff : ℕ) (hdegree : 1 ≤ degree)
    (P : ℝ[X]) (positions : GlobalPosition data) (m : ℕ) :
    OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff → ℝ[X] :=
  originalRows cutoff
    (fun label => scaledInputPolynomial P (m : ℝ) (positions label.2.1 label.2.2 : ℝ))
    (fun _ : Fin 1 => P.coeff degree * (m : ℝ) ^ (degree - 1))

/-- Paper: b:mb-scalechecks. Differences of the original Type-I
nonnegative positions satisfy the same cap as those positions. -/
theorem typeIPosition_sub_bound (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data) {bound : ℝ}
    (hpositions : ∀ a j, (positions a j : ℝ) ≤ bound)
    (label reference : TypeILabel data degree hdegree) :
    |((typeIPosition data degree hdegree positions label -
      typeIPosition data degree hdegree positions reference : ℤ) : ℝ)| ≤ bound := by
  simp only [typeIPosition, Int.cast_sub, Int.cast_natCast]
  rw [abs_le]
  have hl := hpositions label.2.1 label.2.2
  have hr := hpositions reference.2.1 reference.2.2
  have hl0 : (0 : ℝ) ≤ positions label.2.1 label.2.2 := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ positions reference.2.1 reference.2.2 := Nat.cast_nonneg _
  constructor <;> linarith

/-- Paper: b:mb-slopeleading. The original top derivative is read
at the true input degree inside the independently enlarged row list. -/
theorem typeIRows_leading_eval (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (P : ℝ[X]) (hP : P.natDegree ≤ degree) (positions : GlobalPosition data)
    (m : ℕ) (label : TypeILabel data degree hdegree) (n : ℝ) :
    (typeIRows data degree cutoff hdegree P positions m
      (originalDerivativeLabel cutoff label degree hs hcutoff)).eval n =
        P.coeff degree * (m : ℝ) ^ degree := by
  exact actual_leading_row_at_auxiliary_cutoff P hs hcutoff hP
    (fun _ : TypeILabel data degree hdegree => (m : ℝ))
    (fun label : TypeILabel data degree hdegree => (positions label.2.1 label.2.2 : ℝ))
    (fun _ : Fin 1 => P.coeff degree * (m : ℝ) ^ (degree - 1)) label n

/-- Paper: b:mb-slopedifference. The additional Type-I group row
is literally the constant of degree one less, at every original center. -/
theorem typeIRows_difference_eval (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (P : ℝ[X]) (positions : GlobalPosition data)
    (m : ℕ) (group : Fin 1) (n : ℝ) :
    (typeIRows data degree cutoff hdegree P positions m (Sum.inr group)).eval n =
      P.coeff degree * (m : ℝ) ^ (degree - 1) := by
  simp only [typeIRows, originalRows, eval_C]

/-- Paper: b:glob-coefficient-uniformity, b:mb-scalechecks,
b:mb-slopeleading, b:mb-slopedifference. The original polynomial and all its
lower coefficients are chosen after the common scalar-test threshold. -/
theorem eventually_typeI_actual_scalar_good_uniform (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hepsomega : epsilon ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hheight : fixed.heightScale fixed.reference.2.1 = (1 / 10 : ℝ) +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) :
    let lambda := primeProportion (data.bases.base fixed.reference.2.1) p
    let separation := baseSeparation data.bases.base fixed.reference.2.1
    ∀ᶠ N : ℝ in atTop, ∀ P : ℝ[X], P.natDegree ≤ degree →
      leadingLower ≤ P.coeff degree →
      ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha degree lambda) (1 / 10 : ℝ) →
      ∀ (positions : GlobalPosition data), (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4)) →
      ∀ m : ℕ, 1 ≤ m →
      P.coeff degree * (m : ℝ) ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
      representation.HeightBound (N ^ (rowOmega cutoff ^ 4)) →
      ∀ (n : ℤ) (H : ℕ)
        (i : lowerTestFamily H (localRadix fixed epsilon N)
          (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid))
        (z : ℤ), z ≠ 0 → |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar cutoff
        (p ^ primeScaleHeight p N (testRho degree lambda))
        (selectedScalarCoefficients degree (fun _ : TypeILabel data degree hdegree => (m : ℝ))
          (typeIPosition data degree hdegree positions) (typeIModulus data degree hdegree grid)
          fixed.reference grid.targetModulus N (testRho degree lambda)
          (fun label => originalDerivativeLabel cutoff label degree hs hcutoff)
          (Sum.inr fixed.reference.1) (p ^ primeScaleHeight p N (testRho degree lambda))
          (gridScalarTargetResidue grid)
          (fun label : TypeILabel data degree hdegree => gridScalarResidue grid label.2.1) i.val z) n) := by
  intro lambda separation
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_global_typeI_selected_scalar_separation_uniform
      (κ := OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff)
      data degree hdegree hs fixed hretained
      hp hpdvd hindep hepsilon heps hepsomega hheight hleadingLower] with N hN hscalar
  intro P hP hleadingBound grid hlower htarget positions hinjective hposition m hm hmheight active representation
    hrepresentation n H i z hz hzheight
  have hr : 1 ≤ cutoff := hdegree.trans hcutoff
  have hclearing := auxiliary_constraintDenominator_bound hr hN homega hrepresentation.1
  exact hscalar (P.coeff degree) hleadingBound grid hlower htarget positions hinjective hposition
    (typeIRows data degree cutoff hdegree P positions m) (originalOrder cutoff) active representation
    cutoff hclearing (fun _ : TypeILabel data degree hdegree => (m : ℝ)) (m : ℝ)
    (by exact_mod_cast hm) hmheight (fun _ => rfl)
    (fun label => originalDerivativeLabel cutoff label degree hs hcutoff)
    (Sum.inr fixed.reference.1) n
    (fun label => typeIRows_leading_eval data degree cutoff hdegree hs hcutoff P hP positions m label (n : ℝ))
    (typeIRows_difference_eval data degree cutoff hdegree P positions m fixed.reference.1 (n : ℝ))
    H i z hz hzheight

/-- Paper: b:mb-scalechecks, b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar. The original Type-I polynomial rows satisfy every selected
scalar test on their actual grid, for every allowed original multiplier. -/
theorem eventually_typeI_actual_scalar_good (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (P : ℝ[X]) (hP : P.natDegree ≤ degree) (hleading : 0 < P.coeff degree)
    (fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl)))
    (hretained : fixed.retained = {fixed.reference})
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hepsomega : epsilon ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (homega : rowOmega cutoff ≤ testOmega degree
      (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (hheight : fixed.heightScale fixed.reference.2.1 = (1 / 10 : ℝ) +
      testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) :
    let lambda := primeProportion (data.bases.base fixed.reference.2.1) p
    let separation := baseSeparation data.bases.base fixed.reference.2.1
    ∀ᶠ N : ℝ in atTop,
      ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
        (testAlpha degree lambda) (1 / 10 : ℝ) →
      ∀ (positions : GlobalPosition data), (∀ a, Function.Injective (positions a)) →
      (∀ a j, (positions a j : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4)) →
      ∀ m : ℕ, 1 ≤ m →
      P.coeff degree * (m : ℝ) ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      ∀ (active : Finset (OriginalLabel (TypeILabel data degree hdegree) (Fin 1) cutoff))
        (representation : RowRepresentation (typeIRows data degree cutoff hdegree P positions m)
          (originalOrder cutoff) active),
      representation.HeightBound (N ^ (rowOmega cutoff ^ 4)) →
      ∀ (n : ℤ) (H : ℕ)
        (i : lowerTestFamily H (localRadix fixed epsilon N)
          (fun label : TypeILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid))
        (z : ℤ), z ≠ 0 → |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar cutoff
        (p ^ primeScaleHeight p N (testRho degree lambda))
        (selectedScalarCoefficients degree (fun _ : TypeILabel data degree hdegree => (m : ℝ))
          (typeIPosition data degree hdegree positions) (typeIModulus data degree hdegree grid)
          fixed.reference grid.targetModulus N (testRho degree lambda)
          (fun label => originalDerivativeLabel cutoff label degree hs hcutoff)
          (Sum.inr fixed.reference.1) (p ^ primeScaleHeight p N (testRho degree lambda))
          (gridScalarTargetResidue grid)
          (fun label : TypeILabel data degree hdegree => gridScalarResidue grid label.2.1) i.val z) n) := by
  dsimp only
  filter_upwards [eventually_typeI_actual_scalar_good_uniform data degree cutoff hdegree hs hcutoff
    hleading fixed hretained hp hpdvd hindep hepsilon heps hepsomega homega hheight]
    with N hscalar
  exact hscalar P hP le_rfl

end
end GelfondSarnak.Transfer.PolynomialRows

end OriginalRows
