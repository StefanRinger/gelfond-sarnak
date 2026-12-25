module

public import GelfondSarnak.Geometry.UpperExceptional

@[expose] public section

/-! # Upper-test geometry at the actual repeated-floor radices -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter Classical

/-- Paper: b:local-window, b:mb-parameters. The exponent family uses the selected radix before
taking every foreign logarithmic floor. -/
def actualRadixExponents {ι : Type*} (q : ι → ℕ) (star : ι) (N epsilon : ℝ) : ι → ℕ :=
  fun i => radixExponent (q i) (selectedRadix (q star) N epsilon)

/-- Paper: b:mb-upper. A fixed cap contains every retained upper height at all sufficiently large
local scales. -/
def retainedHeightCap (epsilon length : ℝ) : ℕ := ⌈2 * length / epsilon⌉₊

/-- Paper: b:local-window, b:mb-upper. The concrete radices are admissible and all retained heights
lie below a scale-independent cap. -/
theorem eventual_actual_grid_geometry {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i) (star : ι) {epsilon length : ℝ}
    (hepsilon : 0 < epsilon) (hlength : 0 ≤ length) :
    ∀ᶠ N : ℝ in atTop, ∀ i,
      0 < actualRadixExponents q star N epsilon i ∧
      4 ≤ q i ^ actualRadixExponents q star N epsilon i ∧
      N ^ (epsilon / 2) ≤ ((q i ^ actualRadixExponents q star N epsilon i : ℕ) : ℝ) ∧
      ((q i ^ actualRadixExponents q star N epsilon i : ℕ) : ℝ) ≤ N ^ epsilon ∧
      ceilingHeight (q i ^ actualRadixExponents q star N epsilon i) N length ≤
        retainedHeightCap epsilon length := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventual_family_radix_bounds q hq star hepsilon]
    with N hN hgrid
  intro i
  refine ⟨(hgrid i).2.2.2, (hgrid i).2.2.1, (hgrid i).1, (hgrid i).2.1, ?_⟩
  have hfour : 4 ≤ q i ^ actualRadixExponents q star N epsilon i := (hgrid i).2.2.1
  exact ceilingHeight_uniform_bound (by omega)
    hN hepsilon hlength (hgrid i).1

/-- Paper: b:mb-upper. The Type-II exceptional proportion is a fixed constant times `N^(-3ν)` for
the paper's actual two floor choices, original multiplier law, and every sufficiently long
multiplier interval. -/
theorem eventual_typeII_grid_upper_failure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star) {A : ℝ} (hA : 0 < A)
    {epsilon length : ℝ} (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hepsomega : epsilon ≤ testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4)
    (hlength : 0 ≤ length) :
    ∀ᶠ N : ℝ in atTop,
      (∀ i, ceilingHeight (q i ^ actualRadixExponents q star N epsilon i) N length ≤
        retainedHeightCap epsilon length) ∧
      ∀ (outer : FiniteLaw κ) (first : κ → ℝ) (origin : ℤ) (L : ℕ) (hL : 0 < L),
      N ^ (5000 * modulusConstant (Fintype.card ι) s) ≤ L →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun z => if upperFailure
          (paperUpperSystem q (actualRadixExponents q star N epsilon) star s p N A)
          (retainedHeightCap epsilon length)
          (N ^ testNu s (primeProportion (q star) p) (baseSeparation q star))
          (N ^ (-(1 / 2 : ℝ))) (first z.1) (((origin + (z.2.val : ℤ) : ℤ) : ℝ)) then 1 else 0) ≤
            126 * (Fintype.card ι : ℝ) * (retainedHeightCap epsilon length + 1 : ℕ) *
              N ^ (-3 * testNu s (primeProportion (q star) p) (baseSeparation q star)) := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hsep := baseSeparation_pos q hq star hindep
  have homega := (testOmega_bounds hs hlambda hlambda1 hsep).1
  filter_upwards [eventual_actual_grid_geometry q hq star hepsilon hlength,
    Parameters.eventually_constant_le_rpow (pow_pos homega 4) A,
    eventual_typeII_upper_failure (κ := κ) q hq star hindep hs hp hpdvd hA]
      with N hgrid hAscale hfailure
  refine ⟨fun i => (hgrid i).2.2.2.2, ?_⟩
  intro outer first origin L hL hsize
  exact hfailure (actualRadixExponents q star N epsilon) epsilon
    (fun i => (hgrid i).1) heps hepsomega (fun i => (hgrid i).2.2.2.1)
    hAscale (retainedHeightCap epsilon length) outer first origin L hL hsize

/-- Paper: b:mb-upper. Outside the fixed exceptional set, every retained original test satisfies the
root lower bound. -/
theorem actual_upper_tests_of_not_failure {ι : Type*} [Fintype ι] (q : ι → ℕ) (star : ι)
    (s p : ℕ) (N A epsilon length : ℝ) (hN : 0 ≤ N)
    (hheights : ∀ i, ceilingHeight (q i ^ actualRadixExponents q star N epsilon i) N length ≤
      retainedHeightCap epsilon length) (first second : ℝ)
    (hgood : ¬ upperFailure
      (paperUpperSystem q (actualRadixExponents q star N epsilon) star s p N A)
      (retainedHeightCap epsilon length)
      (N ^ testNu s (primeProportion (q star) p) (baseSeparation q star))
      (N ^ (-(1 / 2 : ℝ))) first second)
    (referenceGroup : Bool) (i : ι) (h : ℕ)
    (hlower : (paperUpperSystem q (actualRadixExponents q star N epsilon) star s p N A).lowerHeight i ≤ h)
    (hupper : h ≤ ceilingHeight (q i ^ actualRadixExponents q star N epsilon i) N length)
    (u v : ℤ) (hv : v ≠ 0)
    (hu : |(u : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star))
    (hvbound : |(v : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star)) :
    N ^ (-(1 / 2 : ℝ)) ≤ circleNorm (typeIIRootPhase s
      (p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)))
      ((q i ^ actualRadixExponents q star N epsilon i) ^ h)
      (selectedTargetModulus (q star) (actualRadixExponents q star N epsilon star) N
        (testAlpha s (primeProportion (q star) p)) (degreeConstant s))
      A referenceGroup u v first second) := by
  exact upperFailure_complement _ (Real.rpow_nonneg hN _) hgood
    referenceGroup i h (hupper.trans (hheights i)) hlower u v hv hu hvbound

end GelfondSarnak.TestGeometry
