module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ScalarBudgets
public import GelfondSarnak.Geometry.TestCounting

@[expose] public section

/-! Weighted slope samples and the independent local variable retain their
original product law when the exceptional leading coefficients are paid. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- Averaging conditional arc estimates costs exactly the original mass of
the exceptional outer samples, with no restriction or renormalization. -/
theorem joint_arc_discrepancy_with_exceptions {ι κ : Type*} [Fintype ι] [Fintype κ]
    (outer : FiniteLaw ι) (inner : FiniteLaw κ) (phase : ι → κ → ℝ)
    (bad : ι → Prop) (I : ArcSet) {error : ℝ} (herror : 0 ≤ error)
    (hgood : ∀ i, ¬ bad i →
      |inner.real (fun j => if (phase i j : UnitAddCircle) ∈ I.carrier then 1 else 0) - I.length| ≤ error) :
    |(outer.prod inner).real (fun p => if (phase p.1 p.2 : UnitAddCircle) ∈ I.carrier then 1 else 0)
      - I.length| ≤ outer.real (fun i => if bad i then 1 else 0) + error := by
  let value : ι → ℝ := fun i => inner.real (fun j => if (phase i j : UnitAddCircle) ∈ I.carrier then 1 else 0)
  have hpoint (i : ι) : |value i - I.length| ≤ (if bad i then 1 else 0) + error := by
    by_cases hi : bad i
    · have hlow : 0 ≤ value i := inner.real_nonneg (fun _ => by split_ifs <;> norm_num)
      have hhigh : value i ≤ 1 := inner.real_le_const 1 (fun _ => by split_ifs <;> norm_num)
      have hh : |value i - I.length| ≤ 1 := abs_le.mpr ⟨by linarith [I.length_le_one], by linarith [I.length_nonneg]⟩
      simp only [if_pos hi]
      linarith
    · simpa only [if_neg hi, zero_add] using hgood i hi
  rw [FiniteLaw.prod_real]
  change |outer.real value - I.length| ≤ _
  rw [← outer.real_const I.length, ← outer.real_sub]
  calc
    _ ≤ outer.real (fun i => |value i - I.length|) := by
      unfold FiniteLaw.real
      calc
        _ ≤ ∑ i, |outer.weight i * (value i - I.length)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp only [abs_mul, abs_of_nonneg (outer.nonneg _)]
    _ ≤ outer.real (fun i => (if bad i then 1 else 0) + error) := outer.real_mono hpoint
    _ = _ := by rw [outer.real_add, outer.real_const]

/-- Paper: b:sp-pol, distribution of slopes.
The actual weighted outer law and independent uniform local variable have
joint arc discrepancy `7 N^(-3ω) + 3/Q^60`. All excluded slope multiples
are counted in the original outer law; all lower coefficients are uniform. -/
theorem eventually_joint_polynomial_slope_discrepancy {ι : Type*} [Fintype ι]
    {degree k : ℕ} (hdegree : 1 ≤ degree) (hk : 1 ≤ k) (hks : k < degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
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
  intro Q hQ hQheight outer phase hdegreePhase hdistribution hZ A I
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

end
end GelfondSarnak.Transfer.PolynomialRows
