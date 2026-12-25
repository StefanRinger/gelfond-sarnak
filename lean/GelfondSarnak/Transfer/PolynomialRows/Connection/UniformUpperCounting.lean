module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.UniformUpperCoefficients
public import GelfondSarnak.Transfer.PolynomialRows.Connection.ActualGrid
public import GelfondSarnak.Transfer.GlobalShape
public import GelfondSarnak.Geometry.UpperExceptional

@[expose] public section

section UniformUpperCountingScope

/-! # Original upper-root failures uniformly in the leading coefficient

The threshold precedes both the leading coefficient and the original
dyadic pair space. The mixed root tests and their original law are
unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Filter Parameters TestGeometry Targets

/-- Paper: b:glob-coefficient-uniformity, b:mb-upper. The original
upper-root exceptional density is uniform in every permitted leading
coefficient, the later multiplier length and its first law. -/
theorem eventually_uniform_typeII_original_upper_bad_bound (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon leadingLower : ℝ} (hepsilon : 0 < epsilon) (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
        (baseSeparation data.bases.base fixed.reference.2.1) ^ 4 / 100) →
      ∀ (M : ℕ) (hM : 0 < M),
      N ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ) →
      ∀ outer : FiniteLaw (Fin M),
        letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (outer.prod (FiniteLaw.uniform (Fin M))).real
          (fun pair => if upperFailure
            (paperUpperSystem data.bases.base
              (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon)
              fixed.reference.2.1 degree p N leading)
            (retainedHeightCap epsilon fixed.windowLength)
            (N ^ testNu degree (primeProportion (data.bases.base fixed.reference.2.1) p)
              (baseSeparation data.bases.base fixed.reference.2.1))
            (N ^ (-(1 / 2 : ℝ))) ((M + pair.1.val : ℕ) : ℝ)
            ((M + pair.2.val : ℕ) : ℝ) then 1 else 0) ≤
          126 * (data.bases.count : ℝ) * (retainedHeightCap epsilon fixed.windowLength + 1 : ℕ) *
            N ^ (-3 * testNu degree (primeProportion (data.bases.base fixed.reference.2.1) p)
              (baseSeparation data.bases.base fixed.reference.2.1)) := by
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_uniform_typeII_upper_coefficients data.bases.base data.bases.base_ge_two
      fixed.reference.2.1 hindep hs hp hpdvd hleadingLower,
    eventual_typeII_moderate_count data.bases.count hs hlambda hlambda1 hsep]
      with N hN hgrid hcoeff hcount
  intro leading hleadingLow hleadingHigh M hM hlength outer
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have result := upper_failure_mass_bound
    (paperUpperSystem data.bases.base
      (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon)
      fixed.reference.2.1 degree p N leading)
    outer (fun i : Fin M => ((M + i.val : ℕ) : ℝ))
    (retainedHeightCap epsilon fixed.windowLength) hN (testNu_bounds hs hlambda hsep).1.le
    (M : ℤ) hM
    (by
      intro referenceGroup a h k l first hheight hlower hl hkBound hlBound
      have heff := effectiveFrequency_bound referenceGroup
        (Real.rpow_nonneg (zero_le_one.trans hN) _) hkBound
      obtain ⟨hlo, hup⟩ := hcoeff leading hleadingLow hleadingHigh
        (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon) epsilon
        (fun a => (hgrid a).2.2.2) hepsSmall heps (fun a => (hgrid a).2.1)
        a h (effectiveFrequency referenceGroup k) l hlower hl heff hlBound
      have hh := hcount M (M : ℤ)
        (typeIILeading degree
          (p ^ primeScaleHeight p N (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)))
          ((data.bases.base a ^ actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon a) ^ h)
          (selectedTargetModulus (data.bases.base fixed.reference.2.1)
            (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon fixed.reference.2.1) N
            (testAlpha degree (primeProportion (data.bases.base fixed.reference.2.1) p)) (degreeConstant degree))
          leading referenceGroup k l)
        (typeIIConstant degree
          (p ^ primeScaleHeight p N (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)))
          ((data.bases.base a ^ actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon a) ^ h)
          leading referenceGroup k first) hlength hlo hup
      simpa only [typeIIRootPhase_decomposition, paperUpperSystem] using hh)
  simpa only [Fintype.card_fin, Int.cast_add, Int.cast_natCast, Nat.cast_add] using result

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end UniformUpperCountingScope
