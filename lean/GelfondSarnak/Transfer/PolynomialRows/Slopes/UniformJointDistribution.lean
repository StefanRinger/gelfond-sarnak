module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.JointAllDegrees

@[expose] public section

/-! Uniformity before the finite sample space is chosen is needed when
the actual weighted u interval grows with the local scale. -/
set_option autoImplicit false
open scoped BigOperators
universe u
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- Paper: b:sp-pol, distribution of slopes.
The threshold is chosen before the finite outer sample space, so its
cardinality may depend on the scale. The actual weighted outer law and
independent uniform local variable have
joint arc discrepancy `7 N^(-3ω) + 3/Q^60`. All excluded slope multiples
are counted in the original outer law; all lower coefficients are uniform. -/
theorem eventually_uniform_joint_polynomial_slopes {degree k : ℕ} (hdegree : 1 ≤ degree) (hk : 1 ≤ k) (hks : k < degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (ι : Type u) [Fintype ι], ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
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
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 2 (show -(1 / 2 : ℝ) < 0 by norm_num),
    eventually_polynomial_slope_discrepancy hdegree hk hks]
    with N hN hhalfRaw hlocal
  intro ι inst Q hQ hQheight outer phase hdegreePhase hdistribution hZ A I
  letI : NeZero ⌊N ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
  let bad : ι → Prop := fun i => ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ N ^ rowOmega degree ∧
    circleNorm ((m : ℝ) * (phase i).coeff k) < N ^ (-(1 / 2 : ℝ))
  have hhalf : N ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    simp only [Real.rpow_zero] at hhalfRaw
    linarith
  have hbad := slope_exception_mass hdegree hN hhalf outer (fun i => (phase i).coeff k) hdistribution
  have hgood (i : ι) (hi : ¬ bad i) :
      |(FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊)).real
        (fun j => if ((((phase i).eval (((A + j.val : ℤ) : ℝ))) : ℝ) : UnitAddCircle)
          ∈ I.carrier then 1 else 0) - I.length| ≤ 3 / (Q : ℝ) ^ 60 := by
    rw [uniform_event_card, Fintype.card_fin]
    apply hlocal Q hQ hQheight (phase i) (hdegreePhase i) ?_ A I
    intro m hm hmHeight
    by_contra hn
    exact hi ⟨m, hm, hmHeight, lt_of_not_ge hn⟩
  have hmain := joint_arc_discrepancy_with_exceptions outer (FiniteLaw.uniform (Fin ⌊N ^ (2 : ℝ)⌋₊))
    (fun i j => (phase i).eval (((A + j.val : ℤ) : ℝ))) bad I (by positivity) hgood
  exact hmain.trans (add_le_add hbad le_rfl)


/-- Paper: b:sp-avoid, b:mb-slopeleading, b:mb-slopedifference. The exact
zero-degree case and all positive degrees below the original input degree have a
single bound in the original weighted product law. -/
theorem eventually_uniform_joint_all_degrees {degree : ℕ} (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (ι : Type u) [Fintype ι], ∀ (k : ℕ), k < degree →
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
      ∀ (ι : Type u) [Fintype ι], ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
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
    · filter_upwards [eventually_uniform_joint_polynomial_slopes hdegree hk k.isLt]
        with N hN using fun _ => hN
    · exact Filter.Eventually.of_forall (fun _ hk' => False.elim (hk hk'))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpositive] with N hN hpos
  intro ι inst k hk Q hQ hQheight outer phase hphase hdistribution hZ A I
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
  · exact hpos ⟨k, hk⟩ (Nat.one_le_iff_ne_zero.mpr hkzero) ι Q hQ hQheight outer phase hphase hdistribution hZ A I

end
end GelfondSarnak.Transfer.PolynomialRows
