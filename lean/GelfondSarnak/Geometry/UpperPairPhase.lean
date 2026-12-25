module

public import GelfondSarnak.Geometry.UpperTests
public import GelfondSarnak.Geometry.TestCounting

@[expose] public section

/-! # The two group types are genuine monomial tests in the second multiplier -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:sp-root, b:mb-upper. The actual root phase, with the tested group either fixed or equal
to the second multiplier. -/
def typeIIRootPhase (s R P T : ℕ) (A : ℝ) (referenceGroup : Bool)
    (u v : ℤ) (first second : ℝ) : ℝ :=
  (R : ℝ) ^ s * ((u : ℝ) * A * (if referenceGroup then second else first) ^ s / P +
    (v : ℝ) * A * second ^ s / T)

/-- Paper: b:mb-moderatecoefficient. The effective first frequency is zero outside the reference
group. -/
def effectiveFrequency (referenceGroup : Bool) (u : ℤ) : ℤ := if referenceGroup then u else 0

/-- Paper: b:mb-upper. The exact coefficient of the varying multiplier. -/
def typeIILeading (s R P T : ℕ) (A : ℝ) (referenceGroup : Bool) (u v : ℤ) : ℝ :=
  A * (R : ℝ) ^ s * ((effectiveFrequency referenceGroup u : ℝ) / P + (v : ℝ) / T)

/-- Paper: b:mb-upper. The remaining term is independent of the second multiplier and every local
interval origin. -/
def typeIIConstant (s R P : ℕ) (A : ℝ) (referenceGroup : Bool) (u : ℤ) (first : ℝ) : ℝ :=
  if referenceGroup then 0 else A * (R : ℝ) ^ s * (u : ℝ) * first ^ s / P

/-- Paper: b:mb-upper. Exact algebraic monomial decomposition of both group cases. -/
theorem typeIIRootPhase_decomposition (s R P T : ℕ) (A : ℝ) (referenceGroup : Bool)
    (u v : ℤ) (first second : ℝ) :
    typeIIRootPhase s R P T A referenceGroup u v first second =
      typeIILeading s R P T A referenceGroup u v * second ^ s +
        typeIIConstant s R P A referenceGroup u first := by
  cases referenceGroup <;> simp only [typeIIRootPhase, typeIILeading, typeIIConstant,
    effectiveFrequency, Bool.false_eq_true, ite_false, ite_true, Int.cast_zero] <;> ring

/-- Paper: b:mb-upper. The permitted zero first frequency covers the non-reference group without a
new Diophantine hypothesis. -/
theorem effectiveFrequency_bound (referenceGroup : Bool) {u : ℤ} {B : ℝ}
    (hB : 0 ≤ B) (hu : |(u : ℝ)| ≤ B) :
    |(effectiveFrequency referenceGroup u : ℝ)| ≤ B := by
  cases referenceGroup <;> simp [effectiveFrequency, hu, hB]

/-- Paper: b:mb-upper. Every actual Type-II upper root test has the stated original finite failure
count, uniformly in the first multiplier and interval origin. -/
theorem eventual_typeII_single_failure {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ (k : ι → ℕ) (epsilon : ℝ),
      (∀ i, 0 < k i) → epsilon ≤ 1 / 1000 →
      epsilon ≤ testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4 →
      (∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) →
      A ≤ N ^ (testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4) →
      ∀ (i : ι) (h : ℕ) (u v : ℤ) (referenceGroup : Bool) (first : ℝ) (origin : ℤ) (L : ℕ),
      ceilingHeight (q i ^ k i) N
        (bottomExponent star s (testRho s (primeProportion (q star) p))
          (testAlpha s (primeProportion (q star) p)) (degreeConstant s) i) ≤ h →
      v ≠ 0 → |(u : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      |(v : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      N ^ (5000 * modulusConstant (Fintype.card ι) s) ≤ L →
      ((Finset.univ.filter (fun n : Fin L => circleNorm
        (typeIIRootPhase s (p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)))
          ((q i ^ k i) ^ h)
          (selectedTargetModulus (q star) (k star) N (testAlpha s (primeProportion (q star) p)) (degreeConstant s))
          A referenceGroup u v first (((origin + (n.val : ℤ) : ℤ) : ℝ))) < N ^ (-(1 / 2 : ℝ)))).card : ℝ) / L ≤
            7 * N ^ (-5 * testNu s (primeProportion (q star) p) (baseSeparation q star)) := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hsep := baseSeparation_pos q hq star hindep
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_typeII_upper_coefficients q hq star hindep hs hp hpdvd hA,
    eventual_typeII_moderate_count (Fintype.card ι) hs hlambda hlambda1 hsep]
      with N hN hcoeff hcount
  intro k epsilon hk heps hepsomega hgrid hAscale i h u v referenceGroup first origin L hh hv hu hvbound hL
  have heff := effectiveFrequency_bound referenceGroup (Real.rpow_nonneg (by linarith : 0 ≤ N) _) hu
  obtain ⟨hlower, hupper⟩ := hcoeff k epsilon hk heps hepsomega hgrid hAscale
    i h (effectiveFrequency referenceGroup u) v hh hv heff hvbound
  have h := hcount L origin
    (typeIILeading s (p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)))
      ((q i ^ k i) ^ h)
      (selectedTargetModulus (q star) (k star) N (testAlpha s (primeProportion (q star) p)) (degreeConstant s))
      A referenceGroup u v)
    (typeIIConstant s (p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)))
      ((q i ^ k i) ^ h) A referenceGroup u first) hL hlower hupper
  simpa only [typeIIRootPhase_decomposition] using h

end GelfondSarnak.TestGeometry
