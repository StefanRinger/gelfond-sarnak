module

public import GelfondSarnak.Transfer.PolynomialRows.TypeIConnection.ScalarCore
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.LocalGridScalarResidues
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticForeignCancellation
public import GelfondSarnak.Transfer.GlobalPositionCancellation

@[expose] public section

/-! # Nonvanishing of the original Type-I scalar numerators -/

section ArithmeticNonvanishing

/-! The one-group original grid has nonzero scalar numerators in every
lower test. Position injectivity resolves the same-base cancellation,
and the original prime separation resolves foreign-base cancellation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Paper: b:mb-nonzero, b:mb-slopeleading, b:mb-slopedifference.
Every actual Type-I lower test has a nonzero original integer numerator.
The single original group is retained; no additional multiplier and no
exceptional pair event enter this assertion. -/
theorem globalTypeIScalarNumerator_ne_zero (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (positions : GlobalPosition data) (hinjective : ∀ a, Function.Injective (positions a))
    {fixed : LocalFixed (globalLocalShape data degree 1 hdegree (Or.inl rfl))}
    {epsilon N nu : ℝ} (grid : LocalGrid fixed epsilon N)
    (hretained : fixed.retained = {fixed.reference})
    (hQ : 2 ≤ localRadix fixed epsilon N) (R : ℕ) (hR : 1 ≤ R) (rho : ℝ)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    (hN : 1 < N) (hnu : 0 ≤ nu)
    (hnuSmall : nu ≤ baseSeparation data.bases.base fixed.reference.2.1 / 1000)
    (hfrequency : (localRadix fixed epsilon N : ℝ) ^ 8 ≤ N ^ nu)
    (htarget : (99 / 1000 : ℝ) * Real.log N ≤ Real.log (grid.targetModulus : ℝ))
    (hnearSmall : ∀ label h, h ≤ grid.lowerHeight label.2.1 → LocalNear grid label h →
      (gridScalarResidue grid label.2.1 h : ℝ) ≤ N ^ (rho / 2))
    (H : ℕ)
    (i : lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) => grid.lowerHeight label.2.1)
      (LocalNear grid)) (z : ℤ) (hz : z ≠ 0) :
    let sameGroup := fun _ : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) => true
    let modulus := fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) =>
      fun h => (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ h
    let delta := fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) =>
      gridScalarResidue grid label.2.1
    let position := fun label : LocalLabel (globalLocalShape data degree 1 hdegree (Or.inl rfl)) =>
      (positions label.2.1 label.2.2 : ℤ)
    referenceScalarNumerator (staticScalarSameGroup sameGroup modulus grid.targetModulus N rho delta i.val)
      (staticScalarLeft degree sameGroup position fixed.reference modulus grid.targetModulus N rho R
        (gridScalarTargetResidue grid) delta i.val z)
      (staticScalarRight degree sameGroup modulus grid.targetModulus N rho
        (gridScalarTargetResidue grid) delta i.val z) ≠ 0 := by
  intro sameGroup modulus delta position
  have hradix : 0 < localBaseRadix fixed epsilon N i.val.label.2.1 := by
    unfold localBaseRadix
    apply pow_pos
    change 0 < data.bases.base i.val.label.2.1
    have := data.bases.base_ge_two i.val.label.2.1
    omega
  apply staticScalarNumerator_ne_zero hs hR (gridScalarTargetResidue_pos grid (by omega)) N rho
    (fun label => grid.lowerHeight label.2.1) (LocalNear grid) sameGroup
    (fun label => label.2.1 = fixed.reference.2.1) position fixed.reference modulus grid.targetModulus delta
    rfl rfl (fun a h hn => singleton_localNear_label grid hretained a h hn) hnearSmall
    (fun a h ha => by simp only [delta, gridScalarResidue, if_neg ha])
    (fun a h hh ha k l => gridScalarResidue_cancellation_iff grid (by omega) a.2.1 h hh ha k l)
    i (pow_ne_zero _ (by exact_mod_cast hradix.ne')) ?_ z hz
  intro hcancel
  have hbase := localGrid_staticCancellation_same_base grid hindep hN hnu hnuSmall hfrequency
    htarget H sameGroup i hcancel
  have hlabel := original_cancel_label_ne_reference grid hretained hQ H i hcancel.2
  have hgroup : i.val.label.1 = fixed.reference.1 := by
    apply Fin.ext
    have hleft : i.val.label.1.val < 1 := i.val.label.1.isLt
    have hright : fixed.reference.1.val < 1 := fixed.reference.1.isLt
    omega
  change (positions i.val.label.2.1 i.val.label.2.2 : ℤ) ≠
    (positions fixed.reference.2.1 fixed.reference.2.2 : ℤ)
  exact_mod_cast localLabel_position_ne_of_ne positions hinjective i.val.label fixed.reference
    hgroup hbase hlabel

end
end GelfondSarnak.Transfer.PolynomialRows

end ArithmeticNonvanishing
