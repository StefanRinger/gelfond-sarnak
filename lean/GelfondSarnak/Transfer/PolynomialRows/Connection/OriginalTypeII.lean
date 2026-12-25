module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.ActualGrid
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarGoodSet
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.GlobalScalarNonzero
public import GelfondSarnak.Transfer.PolynomialAuxiliaryDegree
public import GelfondSarnak.Transfer.TypeIIDiagonal

@[expose] public section

section OriginalTypeIIScope

/-! # The original Type-II readers and their single scalar event

The scalar event is fixed on the actual grid before any original row
representation is selected. Its law uses the unchanged dyadic multiplier
readers. The good-set statement retains the actual derivative row at the
input degree and the actual group constant at degree one less.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- The literal original labels of the two polynomial groups. -/
abbrev TypeIILabel (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree) :=
  LocalLabel (globalLocalShape data degree 2 hdegree (Or.inr rfl))

/-- The original natural positions, viewed as integers for the scalar identities. -/
def typeIIPosition (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data) (label : TypeIILabel data degree hdegree) : ℤ :=
  positions label.2.1 label.2.2

/-- The fixed last-group classification precedes all multiplier samples. -/
def typeIISameGroup (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (label : TypeIILabel data degree hdegree) : Bool := decide (label.1 = (1 : Fin 2))

/-- The modulus in each actual lower grid cell. -/
def typeIIModulus (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N : ℝ} (_grid : LocalGrid fixed epsilon N)
    (label : TypeIILabel data degree hdegree) (h : ℕ) : ℝ :=
  (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ h

/-- The actual original divided derivatives and group constants, with an
auxiliary row cutoff independent of the true input degree. -/
def typeIIRows (data : GlobalData) (degree cutoff : ℕ) (hdegree : 1 ≤ degree)
    (P : ℝ[X]) (positions : GlobalPosition data) (first second : ℕ) :
    OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff → ℝ[X] :=
  originalRows cutoff
    (fun label => scaledInputPolynomial P (twoGroupMultiplier first second label.1 : ℝ)
      (positions label.2.1 label.2.2 : ℝ))
    (fun group => P.coeff degree * (twoGroupMultiplier first second group : ℝ) ^ (degree - 1))

/-- Paper: b:sp-scalar. This is the single original scalar event
formed before the interval origin, the surviving rows and their clearing
factor are chosen. -/
def typeIIScalarBad (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data)
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (H R : ℕ)
    (omega rho leading first second : ℝ) : Prop :=
  staticScalarBad degree H (localRadix fixed epsilon N) N omega rho
    (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1)
    (LocalNear grid) (typeIISameGroup data degree hdegree)
    (typeIIPosition data degree hdegree positions) fixed.reference
    (typeIIModulus data degree hdegree grid) grid.targetModulus R
    (gridScalarTargetResidue grid)
    (fun label : TypeIILabel data degree hdegree => gridScalarResidue grid label.2.1)
    leading first second

/-- Paper: b:mb-scalechecks. Differences of the original nonnegative
positions obey the same cap as the positions themselves. -/
theorem typeIIPosition_sub_bound (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data) {bound : ℝ}
    (hpositions : ∀ a j, (positions a j : ℝ) ≤ bound)
    (label reference : TypeIILabel data degree hdegree) :
    |((typeIIPosition data degree hdegree positions label -
      typeIIPosition data degree hdegree positions reference : ℤ) : ℝ)| ≤ bound := by
  simp only [typeIIPosition, Int.cast_sub, Int.cast_natCast]
  rw [abs_le]
  have hl := hpositions label.2.1 label.2.2
  have hr := hpositions reference.2.1 reference.2.2
  have hl0 := Nat.cast_nonneg (α := ℝ) (positions label.2.1 label.2.2)
  have hr0 := Nat.cast_nonneg (α := ℝ) (positions reference.2.1 reference.2.2)
  constructor <;> linarith

/-- Paper: b:mb-slopeleading. The original top derivative row is
read at the true input degree, even under the larger auxiliary cutoff. -/
theorem typeIIRows_leading_eval (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (P : ℝ[X]) (hP : P.natDegree ≤ degree) (positions : GlobalPosition data)
    (first second : ℕ) (label : TypeIILabel data degree hdegree) (n : ℝ) :
    (typeIIRows data degree cutoff hdegree P positions first second
      (originalDerivativeLabel cutoff label degree hs hcutoff)).eval n =
        P.coeff degree * (twoGroupMultiplier first second label.1 : ℝ) ^ degree := by
  exact actual_leading_row_at_auxiliary_cutoff P hs hcutoff hP
    (fun a : TypeIILabel data degree hdegree => (twoGroupMultiplier first second a.1 : ℝ))
    (fun a : TypeIILabel data degree hdegree => (positions a.2.1 a.2.2 : ℝ))
    (fun group => P.coeff degree * (twoGroupMultiplier first second group : ℝ) ^ (degree - 1))
    label n

/-- Paper: b:mb-slopedifference. The additional original group row
is literally the constant of degree one less. -/
theorem typeIIRows_difference_eval (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (P : ℝ[X]) (positions : GlobalPosition data)
    (first second : ℕ) (group : Fin 2) (n : ℝ) :
    (typeIIRows data degree cutoff hdegree P positions first second (Sum.inr group)).eval n =
      P.coeff degree * (twoGroupMultiplier first second group : ℝ) ^ (degree - 1) := by
  simp only [typeIIRows, originalRows, eval_C]

/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
Outside the one original scalar event and the original diagonal, the
actual polynomial rows satisfy every selected rational-scalar test.
The original top-row identities, true clearing factor and nonzero
integer numerators are proved here for the same representation. -/
theorem typeII_actual_scalar_good (data : GlobalData) (degree cutoff : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    (P : ℝ[X]) (hP : P.natDegree ≤ degree)
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N nu omega rho : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference})
    (hQ : 2 ≤ localRadix fixed epsilon N) (R : ℕ) (hR : 1 ≤ R)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    (hN : 1 < N) (hnu : 0 ≤ nu)
    (hnuSmall : nu ≤ baseSeparation data.bases.base fixed.reference.2.1 / 1000)
    (hfrequency : (localRadix fixed epsilon N : ℝ) ^ 8 ≤ N ^ nu)
    (htarget : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (grid.targetModulus : ℝ))
    (hnearSmall : ∀ label h, h ≤ grid.lowerHeight label.2.1 → LocalNear grid label h →
      (gridScalarResidue grid label.2.1 h : ℝ) ≤ N ^ (rho / 2))
    (homega : rowOmega cutoff ≤ omega)
    (H first second : ℕ) (hdiag : first ≠ second)
    (hgood : ¬ typeIIScalarBad data degree hdegree positions grid H R omega rho
      (P.coeff degree) (first : ℝ) (second : ℝ))
    (active : Finset (OriginalLabel (TypeIILabel data degree hdegree) (Fin 2) cutoff))
    (representation : RowRepresentation (typeIIRows data degree cutoff hdegree P positions first second)
      (originalOrder cutoff) active)
    (hheight : representation.HeightBound (N ^ (rowOmega cutoff ^ 4))) (n : ℤ)
    (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid))
    (z : ℤ) (hz0 : z ≠ 0) (hz : |(z : ℝ)| ≤ N ^ (10 * omega)) :
    N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar cutoff R
      (selectedScalarCoefficients degree
        (fun label : TypeIILabel data degree hdegree => (twoGroupMultiplier first second label.1 : ℝ))
        (typeIIPosition data degree hdegree positions)
        (typeIIModulus data degree hdegree grid) fixed.reference grid.targetModulus N rho
        (fun label => originalDerivativeLabel cutoff label degree hs hcutoff)
        (Sum.inr fixed.reference.1) R (gridScalarTargetResidue grid)
        (fun label : TypeIILabel data degree hdegree => gridScalarResidue grid label.2.1) i.val z) n) := by
  have hr : 1 ≤ cutoff := hdegree.trans hcutoff
  have hreference : typeIISameGroup data degree hdegree fixed.reference = true := by
    have hlast := fixed.reference_last_group
    have href : fixed.reference.1 = (1 : Fin 2) := by
      apply Fin.ext
      change fixed.reference.1.val + 1 = 2 at hlast
      change fixed.reference.1.val = 1
      omega
    simp only [typeIISameGroup, href, decide_true]
  have hdiagReal : (first : ℝ) ≠ second := by exact_mod_cast hdiag
  have hclearing : 1 ≤ constraintDenominator cutoff representation.denominator := by
    unfold constraintDenominator
    exact Nat.one_le_pow _ _ representation.denominator_pos
  have hclearingSize := auxiliary_constraintDenominator_bound hr hN.le homega hheight.1
  have hnonzero := globalScalarNumerator_ne_zero data degree hdegree hs positions hinjective
    grid hretained hQ R hR rho hindep hN hnu hnuSmall hfrequency htarget hnearSmall H i z hz0
  apply representation.selectedScalar_good_of_staticGood N omega rho (zero_lt_one.trans hN).le
    (fun label : TypeIILabel data degree hdegree => grid.lowerHeight label.2.1) (LocalNear grid)
    (typeIISameGroup data degree hdegree)
    (fun label : TypeIILabel data degree hdegree => (twoGroupMultiplier first second label.1 : ℝ))
    (typeIIPosition data degree hdegree positions) fixed.reference
    (typeIIModulus data degree hdegree grid) grid.targetModulus (P.coeff degree)
    (first : ℝ) (second : ℝ)
    (fun label => originalDerivativeLabel cutoff label degree hs hcutoff)
    (Sum.inr fixed.reference.1) R (gridScalarTargetResidue grid)
    (fun label : TypeIILabel data degree hdegree => gridScalarResidue grid label.2.1) n
    hdiagReal hreference
    (fun label => twoGroupMultiplier_eq_sameGroup first second label.1)
    (fun label => typeIIRows_leading_eval data degree cutoff hdegree hs hcutoff
      P hP positions first second label (n : ℝ))
    (typeIIRows_difference_eval data degree cutoff hdegree P positions first second fixed.reference.1 (n : ℝ))
    hclearing hclearingSize hgood i z hz
  exact hnonzero

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end OriginalTypeIIScope
