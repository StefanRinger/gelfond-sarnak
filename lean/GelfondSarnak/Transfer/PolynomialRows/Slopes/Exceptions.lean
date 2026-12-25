module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Actual
public import GelfondSarnak.Drawing.ArcTranslation
public import GelfondSarnak.Selection.ClosedMultiplicationGeometry
public import GelfondSarnak.Geometry.UpperCounting

@[expose] public section

/-! The exceptional weighted slope mass is counted in the original normalized
law, before any restriction to successful samples. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters Drawing

/-- A discrepancy estimate controls a small-circle event using its closed
arc hull; strict failures and all endpoint atoms are preserved. -/
theorem small_circle_mass_of_discrepancy {ι : Type*} [Fintype ι]
    (law : FiniteLaw ι) (x : ι → ℝ) {radius error : ℝ}
    (hradius : 0 ≤ radius) (hhalf : radius ≤ 1 / 2)
    (hdisc : ∀ I : ArcSet,
      |law.real (fun i => if (x i : UnitAddCircle) ∈ I.carrier then 1 else 0) - I.length| ≤ error) :
    law.real (fun i => if circleNorm (x i) < radius then 1 else 0) ≤ 2 * radius + error := by
  let I : ArcSet := (CircleArc.mk (-radius) (2 * radius) (by positivity) (by linarith)).closedHull
  have h := (abs_le.mp (hdisc I)).2
  have hmono : law.real (fun i => if circleNorm (x i) < radius then 1 else 0) ≤
      law.real (fun i => if (x i : UnitAddCircle) ∈ I.carrier then 1 else 0) := by
    apply law.real_mono
    intro i
    by_cases hi : circleNorm (x i) < radius
    · have hmem : (x i : UnitAddCircle) ∈ I.carrier := by
        change (x i : UnitAddCircle) ∈ closedArcHull (-radius) (2 * radius)
        simpa only [sub_zero, zero_sub] using
          circleNorm_sub_mem_closedArcHull (x i) 0 radius (by simpa only [sub_zero] using hi.le)
      simp only [if_pos hi, if_pos hmem, le_refl]
    · simp only [if_neg hi]
      split_ifs <;> norm_num
  change _ - 2 * radius ≤ error at h
  linarith

/-- Paper: b:sp-pol, distribution of slopes.
Deleting every small positive multiple costs at most the exact finite union
bound in the original weighted law. No conditioning occurs in this count. -/
theorem small_slope_multiples_mass {ι : Type*} [Fintype ι]
    (law : FiniteLaw ι) (x : ι → ℝ) (K : ℕ) {radius error : ℝ}
    (hradius : 0 ≤ radius) (hhalf : radius ≤ 1 / 2)
    (hdisc : ∀ m : ℕ, 1 ≤ m → m ≤ K → ∀ I : ArcSet,
      |law.real (fun i => if (((m : ℝ) * x i : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0)
        - I.length| ≤ error) :
    law.real (fun i => if ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ∧
      circleNorm ((m : ℝ) * x i) < radius then 1 else 0) ≤ (K : ℝ) * (2 * radius + error) := by
  have hbound := TestGeometry.finite_event_union_bound law
    (fun m : Fin K => fun i => circleNorm (((m.val + 1 : ℕ) : ℝ) * x i) < radius)
    (fun _ => 2 * radius + error)
    (fun m => small_circle_mass_of_discrepancy law _ hradius hhalf
      (hdisc (m.val + 1) (by omega) (by omega)))
  have hevent (i : ι) : (∃ m : ℕ, 1 ≤ m ∧ m ≤ K ∧ circleNorm ((m : ℝ) * x i) < radius) ↔
      ∃ m : Fin K, circleNorm (((m.val + 1 : ℕ) : ℝ) * x i) < radius := by
    constructor
    · rintro ⟨m, hm, hmK, hsmall⟩
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      simpa only [show m - 1 + 1 = m by omega] using hsmall
    · rintro ⟨m, hm⟩
      exact ⟨m.val + 1, by omega, by omega, hm⟩
  simpa only [← hevent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hbound

/-- The small-multiple union retains the paper's `N^(-3ω)` saving. -/
theorem slope_exception_budget {degree : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) :
    (⌊N ^ rowOmega degree⌋₊ : ℝ) *
      (2 * N ^ (-(1 / 2 : ℝ)) + 5 * N ^ (-(4 * rowOmega degree))) ≤
        7 * N ^ (-(3 * rowOmega degree)) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have ho := rowOmega_le_small hdegree
  have hfirst : N ^ (rowOmega degree - 1 / 2) ≤ N ^ (-(3 * rowOmega degree)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hfloor := Nat.floor_le (Real.rpow_nonneg hNpos.le (rowOmega degree))
  calc
    _ ≤ N ^ rowOmega degree *
        (2 * N ^ (-(1 / 2 : ℝ)) + 5 * N ^ (-(4 * rowOmega degree))) :=
      mul_le_mul_of_nonneg_right hfloor (by positivity)
    _ = 2 * N ^ (rowOmega degree - 1 / 2) + 5 * N ^ (-(3 * rowOmega degree)) := by
      rw [mul_add]
      simp only [mul_left_comm (N ^ rowOmega degree)]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 2 <;> ring
    _ ≤ _ := by linarith

/-- Paper: b:sp-pol, distribution of slopes.
The original normalized law loses at most `7 N^(-3ω)` when all needed
positive multiples are separated by `N^(-1/2)`. -/
theorem slope_exception_mass {ι : Type*} [Fintype ι]
    {degree : ℕ} (hdegree : 1 ≤ degree) {N : ℝ} (hN : 1 ≤ N)
    (hhalf : N ^ (-(1 / 2 : ℝ)) ≤ 1 / 2)
    (law : FiniteLaw ι) (x : ι → ℝ)
    (hdisc : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ N ^ rowOmega degree → ∀ I : ArcSet,
      |law.real (fun i => if (((m : ℝ) * x i : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0)
        - I.length| ≤ 5 * N ^ (-(4 * rowOmega degree))) :
    law.real (fun i => if ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ N ^ rowOmega degree ∧
      circleNorm ((m : ℝ) * x i) < N ^ (-(1 / 2 : ℝ)) then 1 else 0) ≤
        7 * N ^ (-(3 * rowOmega degree)) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have h := small_slope_multiples_mass law x ⌊N ^ rowOmega degree⌋₊
    (Real.rpow_nonneg hNpos.le _) hhalf
    (fun m hm hmN => hdisc m hm ((by exact_mod_cast hmN : (m : ℝ) ≤ ⌊N ^ rowOmega degree⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hNpos.le _))))
  have heq (m : ℕ) : m ≤ ⌊N ^ rowOmega degree⌋₊ ↔ (m : ℝ) ≤ N ^ rowOmega degree :=
    Nat.le_floor_iff (Real.rpow_nonneg hNpos.le _)
  simpa only [heq] using h.trans (slope_exception_budget hdegree hN)

end
end GelfondSarnak.Transfer.PolynomialRows
