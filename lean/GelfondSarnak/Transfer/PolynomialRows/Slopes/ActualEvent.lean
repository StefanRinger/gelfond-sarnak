module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.ActualTests

@[expose] public section

/-! The original lower-test event is a concrete finite set on the actual outer sample space
and the complete local x interval. -/
set_option autoImplicit false
open scoped BigOperators
universe u v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- The actual simultaneous original lower-test failure set. It is defined
before restriction to successful samples and keeps the original product law. -/
def lowerSlopeBadSet {ι Label : Type*} [Fintype ι] [Fintype Label]
    (H Q Z : ℕ) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (slope : ι → Label → ℝ[X]) (modulus : Label → ℕ → ℝ)
    (reference : Label) (target : ℝ) (A : ℤ) : Finset (ι × Fin Z) :=
  Finset.univ.filter (fun p => ∃ a ∈ lowerTestFamily H Q lowerHeight near,
    circleNorm ((lowerTestPolynomial (slope p.1) modulus reference target a).eval
      (((A + p.2.val : ℤ) : ℝ))) < ((Q : ℝ) ^ 40)⁻¹)

/-- The complement of the concrete event gives every original test,
including the distinct marginal and mixed thresholds. -/
theorem lowerSlopeBadSet_complement {ι Label : Type*} [Fintype ι] [Fintype Label]
    {H Q Z : ℕ} (hQ : 1 ≤ Q) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (hheight : ∀ label, lowerHeight label ≤ H)
    (slope : ι → Label → ℝ[X]) (modulus : Label → ℕ → ℝ)
    (reference : Label) (target : ℝ) (A : ℤ) (p : ι × Fin Z)
    (hp : p ∉ lowerSlopeBadSet H Q Z lowerHeight near slope modulus reference target A) :
    OriginalLowerTests lowerHeight near Q
      (fun label => (slope p.1 label).eval (((A + p.2.val : ℤ) : ℝ))) modulus reference target := by
  apply originalLowerTests_of_finite_family hQ lowerHeight near hheight
  intro a ha
  by_contra hn
  apply hp
  simp only [lowerSlopeBadSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨a, ha, lt_of_not_ge hn⟩

/-- Paper: b:sp-marg, b:sp-mix, b:sp-pol, b:mb-slopeleading.
The true signed test family and its actual polynomials have one original
failure set of mass at most `144·labels·heights/Q`. The threshold precedes
the outer sample type and the test type, so both may grow with the scale.
Only the leading-coefficient distribution is used at this final step;
all lower polynomial coefficients and interval origins remain free. -/
theorem eventually_actual_lower_test_event {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (ι : Type u) [Fintype ι] (Label : Type v) [Fintype Label],
      ∀ (H Q : ℕ), 2 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop),
      (∀ label, lowerHeight label ≤ H) →
      ∀ (outer : FiniteLaw ι) (slope : ι → Label → ℝ[X])
        (modulus : Label → ℕ → ℝ) (reference : Label) (target : ℝ)
        (order : (lowerTestFamily H Q lowerHeight near) → ℕ),
      (∀ a, order a < degree) →
      (∀ (a : ↥(lowerTestFamily H Q lowerHeight near)) i, (lowerTestPolynomial (slope i) modulus reference target a.val).natDegree ≤ order a) →
      (∀ a : ↥(lowerTestFamily H Q lowerHeight near), ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree → ∀ I : ArcSet,
        |outer.real (fun i => if (((m : ℝ) *
          (lowerTestPolynomial (slope i) modulus reference target a.val).coeff (order a) : ℝ) : UnitAddCircle)
          ∈ I.carrier then 1 else 0) - I.length| ≤ 5 * N ^ (-(4 * rowOmega degree))) →
      ∀ (hZ : 0 < ⌊N ^ (2 : ℝ)⌋₊) (A : ℤ),
      letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊))).real
        (fun p => if p ∈ lowerSlopeBadSet H Q ⌊N ^ (2 : ℝ)⌋₊ lowerHeight near slope modulus reference target A
          then 1 else 0) ≤ 144 * (Fintype.card Label : ℝ) * H / Q ∧
      ∀ p : ι × Fin ⌊N ^ (2 : ℝ)⌋₊,
        p ∉ lowerSlopeBadSet H Q ⌊N ^ (2 : ℝ)⌋₊ lowerHeight near slope modulus reference target A →
        OriginalLowerTests lowerHeight near Q
          (fun label => (slope p.1 label).eval (((A + p.2.val : ℤ) : ℝ))) modulus reference target := by
  filter_upwards [eventually_uniform_joint_test_union (degree := degree) hdegree] with N hN
  intro ι inst Label instLabel H Q hQ hQheight lowerHeight near hheight outer slope modulus reference target order horder hphase hdistribution hZ A
  letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
  have hcard : (Fintype.card ↥(lowerTestFamily H Q lowerHeight near) : ℝ) ≤
      (12 * (Fintype.card Label : ℝ) * H) * (Q : ℝ) ^ 30 := by
    rw [Fintype.card_coe]
    exact_mod_cast lowerTestFamily_card (show 1 ≤ Q by omega) lowerHeight near
  have hbound := hN ι ↥(lowerTestFamily H Q lowerHeight near) Q hQ hQheight
    (12 * Fintype.card Label * H) (by positivity) hcard outer
    (fun a i => lowerTestPolynomial (slope i) modulus reference target a.val) order
    horder hphase hdistribution hZ A
  constructor
  · have hevent (p : ι × Fin ⌊N ^ (2 : ℝ)⌋₊) :
        p ∈ lowerSlopeBadSet H Q ⌊N ^ (2 : ℝ)⌋₊ lowerHeight near slope modulus reference target A ↔
        ∃ a : ↥(lowerTestFamily H Q lowerHeight near),
          circleNorm ((lowerTestPolynomial (slope p.1) modulus reference target a.val).eval
            (((A + p.2.val : ℤ) : ℝ))) < ((Q : ℝ) ^ 40)⁻¹ := by
      simp only [lowerSlopeBadSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_prop]
    simpa only [hevent, show (12 : ℝ) * (12 * Fintype.card Label * H) = 144 * Fintype.card Label * H by ring]
      using hbound
  · intro p hp
    exact lowerSlopeBadSet_complement (show 1 ≤ Q by omega) lowerHeight near hheight slope modulus reference target A p hp

end
end GelfondSarnak.Transfer.PolynomialRows
