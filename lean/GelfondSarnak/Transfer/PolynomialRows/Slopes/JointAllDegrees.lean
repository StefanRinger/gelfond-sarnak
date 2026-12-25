module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.JointDistribution

@[expose] public section

/-! The zero-degree cancellation case and every positive slope degree fit
one original-product-law estimate, without changing the sample measure. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- A constant polynomial slope retains exactly its original outer law
under the additional independent inner sampling. -/
theorem constant_polynomial_joint_event {ι κ : Type*} [Fintype ι] [Fintype κ]
    (outer : FiniteLaw ι) (inner : FiniteLaw κ) (phase : ι → ℝ[X]) (sample : κ → ℝ)
    (hphase : ∀ i, (phase i).natDegree ≤ 0) (I : ArcSet) :
    (outer.prod inner).real (fun p =>
      if ((((phase p.1).eval (sample p.2)) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) =
      outer.real (fun i => if (((phase i).coeff 0 : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) := by
  have heval (i : ι) (x : ℝ) : (phase i).eval x = (phase i).coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_le_zero (hphase i)]
    rw [eval_C]
  rw [FiniteLaw.prod_real]
  congr 1
  funext i
  simp only [heval, inner.real_const]

/-- Paper: b:sp-avoid, b:mb-slopeleading, b:mb-slopedifference. The exact
zero-degree case and all positive degrees below the original input degree have a
single bound in the original weighted product law. -/
theorem eventually_joint_all_slope_degrees {ι : Type*} [Fintype ι]
    {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (k : ℕ), k < degree →
      ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      ∀ (outer : FiniteLaw ι) (phase : ι → ℝ[X]),
      (∀ i, (phase i).natDegree ≤ k) →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree → ∀ I : ArcSet,
        |outer.real (fun i => if (((m : ℝ) * (phase i).coeff k : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0)
          - I.length| ≤ 5 * N ^ (-(4 * rowOmega degree))) →
      ∀ (hZ : 0 < ⌊N ^ (2 : ℝ)⌋₊) (A : ℤ) (I : ArcSet),
      letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
      |(outer.prod (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊))).real
        (fun p => if ((((phase p.1).eval (((A + p.2.val : ℤ) : ℝ))) : ℝ) : UnitAddCircle)
          ∈ I.carrier then 1 else 0) - I.length| ≤
            7 * N ^ (-(3 * rowOmega degree)) + 3 / (Q : ℝ) ^ 60 := by
  have hpositive : ∀ᶠ N : ℝ in atTop, ∀ k : Fin degree, 1 ≤ k.val →
      ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      ∀ (outer : FiniteLaw ι) (phase : ι → ℝ[X]),
      (∀ i, (phase i).natDegree ≤ k.val) →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree → ∀ I : ArcSet,
        |outer.real (fun i => if (((m : ℝ) * (phase i).coeff k.val : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0)
          - I.length| ≤ 5 * N ^ (-(4 * rowOmega degree))) →
      ∀ (hZ : 0 < ⌊N ^ (2 : ℝ)⌋₊) (A : ℤ) (I : ArcSet),
      letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
      |(outer.prod (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊))).real
        (fun p => if ((((phase p.1).eval (((A + p.2.val : ℤ) : ℝ))) : ℝ) : UnitAddCircle)
          ∈ I.carrier then 1 else 0) - I.length| ≤
            7 * N ^ (-(3 * rowOmega degree)) + 3 / (Q : ℝ) ^ 60 := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : 1 ≤ k.val
    · filter_upwards [eventually_joint_polynomial_slope_discrepancy (ι := ι) hdegree hk k.isLt]
        with N hN using fun _ => hN
    · exact Filter.Eventually.of_forall (fun _ hk' => False.elim (hk hk'))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpositive] with N hN hpos
  intro k hk Q hQ hQheight outer phase hphase hdistribution hZ A I
  letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
  by_cases hkzero : k = 0
  · subst k
    rw [constant_polynomial_joint_event outer (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊)) phase
      (fun j : Fin ⌊N ^ (2 : ℝ)⌋₊ => (((A + j.val : ℤ) : ℝ))) hphase I]
    have hunit := hdistribution 1 le_rfl (by simpa only [Nat.cast_one] using Real.one_le_rpow hN (rowOmega_bounds hdegree).1.le) I
    simp only [Nat.cast_one, one_mul] at hunit
    apply hunit.trans
    have hcompare := Real.rpow_le_rpow_of_exponent_le hN
      (show -(4 * rowOmega degree) ≤ -(3 * rowOmega degree) by linarith [(rowOmega_bounds hdegree).1])
    have hnonneg : 0 ≤ N ^ (-(3 * rowOmega degree)) := Real.rpow_nonneg (zero_le_one.trans hN) _
    have hlast : 0 ≤ 3 / (Q : ℝ) ^ 60 := by positivity
    nlinarith
  · exact hpos ⟨k, hk⟩ (Nat.one_le_iff_ne_zero.mpr hkzero) Q hQ hQheight outer phase hphase hdistribution hZ A I

end
end GelfondSarnak.Transfer.PolynomialRows
