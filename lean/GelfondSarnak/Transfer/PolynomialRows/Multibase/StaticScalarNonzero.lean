module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarBounds

@[expose] public section

/-! The actual three-branch integer numerator is nonzero once the literal
base residues and distinct-position alternative have been identified. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The three defined
scalar branches have genuinely nonzero integer numerators. The inputs are
elementary original-label and exact residue identities, plus the distinct
position alternative for an exactly cancelled leading slope. -/
theorem staticScalarNumerator_ne_zero {Label : Type*} [Fintype Label]
    {H Q degree R Deltastar : ℕ} (hdegree : 2 ≤ degree) (hR : 1 ≤ R)
    (hDeltastar : 1 ≤ Deltastar) (N rho : ℝ)
    (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (sameGroup : Label → Bool) (sameBase : Label → Prop)
    (position : Label → ℤ) (reference : Label) (modulus : Label → ℕ → ℝ)
    (target : ℝ) (Delta : Label → ℕ → ℕ)
    (hreference : sameGroup reference = true) (hbaseReference : sameBase reference)
    (hnearReference : ∀ a h, near a h → a = reference)
    (hnearSmall : ∀ a h, h ≤ lowerHeight a → near a h → (Delta a h : ℝ) ≤ N ^ (rho / 2))
    (hforeignResidue : ∀ a h, ¬ sameBase a → Delta a h = 0)
    (hsameResidue : ∀ a h, h ≤ lowerHeight a → sameBase a → ∀ k l : ℤ,
      k * Delta a h + l * Deltastar = 0 ↔ (k : ℝ) / modulus a h + (l : ℝ) / target = 0)
    (i : lowerTestFamily H Q lowerHeight near)
    (hmodulus : modulus i.val.label i.val.height ≠ 0)
    (hposition : staticSlopeCancellation sameGroup modulus target i.val →
      position i.val.label ≠ position reference)
    (z : ℤ) (hz : z ≠ 0) :
    referenceScalarNumerator (staticScalarSameGroup sameGroup modulus target N rho Delta i.val)
      (staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta i.val z)
      (staticScalarRight degree sameGroup modulus target N rho Deltastar Delta i.val z) ≠ 0 := by
  have hv := lowerTestFamily_original_cases lowerHeight near i
  have hk : i.val.frequency ≠ 0 := hv.2.2.1
  have htargetOfFar (hfar : ¬ near i.val.label i.val.height) : i.val.targetFrequency ≠ 0 := by
    rcases hv.2.2.2 with hm | hm
    · exact False.elim (hfar hm.1)
    · exact hm.2.1
  have hdegreeOne : 1 ≤ degree := by omega
  by_cases hc : staticSlopeCancellation sameGroup modulus target i.val
  · have hl : i.val.targetFrequency ≠ 0 := by
      intro hl
      have hrel := hc.2
      rw [hl, Int.cast_zero, zero_div, add_zero] at hrel
      have hkreal : (i.val.frequency : ℝ) = 0 := (div_eq_zero_iff.mp hrel).resolve_right hmodulus
      exact hk (by exact_mod_cast hkreal)
    simp only [staticScalarSameGroup, staticScalarLeft, staticScalarRight, if_pos hc,
      referenceScalarNumerator, if_true, add_zero]
    exact difference_scalar_numerator_ne_zero hdegree hDeltastar hz hl (hposition hc)
  · simp only [staticScalarSameGroup, staticScalarLeft, staticScalarRight, if_neg hc]
    by_cases hs : (Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2)
    · simp only [if_pos hs]
      by_cases hg : sameGroup i.val.label = true
      · rw [hg]
        apply small_same_group_numerator_ne_zero hdegreeOne _ _ hz
        intro hzero
        by_cases hbase : sameBase i.val.label
        · exact hc ⟨hg, (hsameResidue _ _ hv.2.1 hbase _ _).mp hzero⟩
        · have hl := htargetOfFar (by
            intro hn
            exact hbase (hnearReference _ _ hn ▸ hbaseReference))
          rw [hforeignResidue _ _ hbase, Nat.cast_zero, mul_zero, zero_add] at hzero
          have hD : (Deltastar : ℤ) ≠ 0 := by exact_mod_cast (show Deltastar ≠ 0 by omega)
          exact (mul_ne_zero hl hD) hzero
      · have hgFalse : sameGroup i.val.label = false := Bool.eq_false_iff.mpr hg
        rw [hgFalse]
        apply small_different_group_numerator_ne_zero hdegreeOne hDeltastar hz
        apply htargetOfFar
        intro hn
        apply hg
        rw [hnearReference _ _ hn]
        exact hreference
    · simp only [if_neg hs, referenceScalarNumerator, if_true, add_zero]
      apply large_scalar_numerator_ne_zero hdegreeOne hR hDeltastar _ hz
      apply htargetOfFar
      exact fun hn => hs (hnearSmall _ _ hv.2.1 hn)

end
end GelfondSarnak.Transfer.PolynomialRows
