module

public import GelfondSarnak.Parameters.StepWeight
public import GelfondSarnak.Drawing.ArcTranslation
public import GelfondSarnak.Selection.ClosedMultiplicationGeometry

@[expose] public section

/-! # Selecting one positively weighted candidate outside every failed test -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Drawing
open scoped BigOperators

/-- Paper: `b:sp-inherit`, the failed circle-norm test is controlled by an actual closed arc,
including all atoms. -/
theorem finiteLaw_small_circle_bound {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)
    (x : Ω → ℝ) {cutoff : ℕ} (hcutoff : 0 < cutoff)
    {radius C : ℝ} (hradius : 0 ≤ radius) (hhalf : radius ≤ 1 / 2) (hC : 0 ≤ C)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (cutoff : ℤ) →
      ‖law.complex (fun p => e ((n : ℝ) * x p))‖ ≤ C) :
    law.real (fun p => if circleNorm (x p) < radius then 1 else 0) ≤
      2 * radius + 2 / Real.sqrt cutoff + (cutoff : ℝ) * C := by
  let I : ArcSet := (CircleArc.mk (-radius) (2 * radius) (by positivity) (by linarith)).closedHull
  have hdisc := finiteLaw_arc_discrepancy law (fun p => ((x p : ℝ) : UnitAddCircle)) hcutoff I hC
    (fun n hn hncut => by simpa only [fourier_real_argument] using hmode n hn hncut)
  have hmono : law.real (fun p => if circleNorm (x p) < radius then 1 else 0) ≤
      law.real (fun p => if ((x p : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) := by
    apply law.real_mono
    intro p
    by_cases hp : circleNorm (x p) < radius
    · have hmem : ((x p : ℝ) : UnitAddCircle) ∈ I.carrier := by
        change ((x p : ℝ) : UnitAddCircle) ∈
          Set.image (fun z : ℝ => (z : UnitAddCircle)) (Set.Icc (-radius) (-radius + 2 * radius))
        simpa only [closedArcHull, sub_zero, zero_sub] using
          circleNorm_sub_mem_closedArcHull (x p) 0 radius (by simpa only [sub_zero] using hp.le)
      simp only [if_pos hp, if_pos hmem, le_refl]
    · simp only [if_neg hp]
      split_ifs <;> norm_num
  have hb := (abs_le.1 hdisc).2
  change _ - 2 * radius ≤ _ at hb
  linarith

/-- Paper: `b:sp-step`, a finite union of failed tests of total probability below one leaves a
positive-weight candidate. -/
theorem exists_positive_avoiding {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (law : FiniteLaw Ω) (failed : ι → Ω → Prop) (bounds : ι → ℝ)
    (hbound : ∀ i, law.real (fun p => if failed i p then 1 else 0) ≤ bounds i)
    (htotal : (∑ i, bounds i) < 1) :
    ∃ p, 0 < law.weight p ∧ ∀ i, ¬ failed i p := by
  by_contra hn
  push_neg at hn
  have hcover (p : Ω) : law.weight p ≤ ∑ i, law.weight p * (if failed i p then (1 : ℝ) else 0) := by
    by_cases hp : law.weight p = 0
    · simp only [hp, zero_mul, Finset.sum_const_zero, le_refl]
    · have hpos : 0 < law.weight p := lt_of_le_of_ne (law.nonneg p) (Ne.symm hp)
      obtain ⟨i, hi⟩ := hn p hpos
      calc
        _ = law.weight p * (if failed i p then (1 : ℝ) else 0) := by simp only [if_pos hi, mul_one]
        _ ≤ ∑ j, law.weight p * (if failed j p then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j => law.weight p * (if failed j p then (1 : ℝ) else 0))
            (fun j _ => mul_nonneg (law.nonneg p) (by split_ifs <;> norm_num))
            (Finset.mem_univ i)
  have hmass : 1 ≤ ∑ i, law.real (fun p => if failed i p then 1 else 0) := by
    calc
      1 = ∑ p, law.weight p := law.total.symm
      _ ≤ ∑ p, ∑ i, law.weight p * (if failed i p then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun p _ => hcover p)
      _ = _ := by rw [Finset.sum_comm]; rfl
  have hsum : (∑ i, law.real (fun p => if failed i p then 1 else 0)) ≤ ∑ i, bounds i :=
    Finset.sum_le_sum (fun i _ => hbound i)
  linarith

/-- Paper: `b:sp-inherit`, a finite family of Fourier tests gives one common positively weighted
candidate with every required gap. -/
theorem exists_positive_circle_separated {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (law : FiniteLaw Ω) (x : ι → Ω → ℝ) {cutoff : ℕ} (hcutoff : 0 < cutoff)
    {radius C : ℝ} (hradius : 0 ≤ radius) (hhalf : radius ≤ 1 / 2) (hC : 0 ≤ C)
    (hmode : ∀ i, ∀ n : ℤ, n ≠ 0 → |n| < (cutoff : ℤ) →
      ‖law.complex (fun p => e ((n : ℝ) * x i p))‖ ≤ C)
    (hfailure : (Fintype.card ι : ℝ) * (2 * radius + 2 / Real.sqrt cutoff + (cutoff : ℝ) * C) < 1) :
    ∃ p, 0 < law.weight p ∧ ∀ i, radius ≤ circleNorm (x i p) := by
  obtain ⟨p, hp, hall⟩ := exists_positive_avoiding law
    (fun i p => circleNorm (x i p) < radius)
    (fun _ => 2 * radius + 2 / Real.sqrt cutoff + (cutoff : ℝ) * C)
    (fun i => finiteLaw_small_circle_bound law (x i) hcutoff hradius hhalf hC (hmode i))
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hfailure)
  exact ⟨p, hp, fun i => le_of_not_gt (hall i)⟩

/-- Paper: `b:sp-step`, a successful multiplier satisfies both the simultaneous tent returns and
every inherited nonresonance test. -/
theorem exists_step_from_weighted_fourier {ι : Type*} [Fintype ι] {m L cutoff degree : ℕ}
    (hL : 0 < L) (hcutoff : 0 < cutoff) {radius delta meanBound modeBound : ℝ}
    (hradius : 0 < radius) (hdelta : 0 ≤ delta) (hhalf : delta ≤ 1 / 2)
    (hmeanBound : 0 < meanBound) (hmodeBound : 0 ≤ modeBound)
    (coefficients : Fin m → ℝ) (targets : ι → Fin L → ℝ)
    (hmean : meanBound ≤ weightMean (B := L) (stepWeight radius degree coefficients))
    (hfourier : ∀ i, ∀ n : ℤ, n ≠ 0 → |n| < (cutoff : ℤ) →
      ‖sampleMean (fun p => (stepWeight radius degree coefficients p : ℂ) *
        e ((n : ℝ) * targets i p))‖ ≤ modeBound)
    (hfailure : (Fintype.card ι : ℝ) *
      (2 * delta + 2 / Real.sqrt cutoff + (cutoff : ℝ) * (meanBound⁻¹ * modeBound)) < 1) :
    ∃ p : Fin L, (∀ i, circleNorm (coefficients i * positiveSample p ^ degree) < radius) ∧
      ∀ i, delta ≤ circleNorm (targets i p) := by
  let w : Fin L → ℝ := stepWeight radius degree coefficients
  have hw := stepWeight_nonneg (L := L) radius degree coefficients
  have hpos : 0 < ∑ p, w p := (weightMean_pos_iff hL w).1 (hmeanBound.trans_le hmean)
  let law := normalizedLaw w hw hpos
  have hnorm (i : ι) (n : ℤ) (hn : n ≠ 0) (hncut : |n| < (cutoff : ℤ)) :
      ‖law.complex (fun p => e ((n : ℝ) * targets i p))‖ ≤ meanBound⁻¹ * modeBound :=
    norm_normalizedLaw_complex_le hL w hw hpos _ hmeanBound hmean (hfourier i n hn hncut)
  obtain ⟨p, hp, htests⟩ := exists_positive_circle_separated law targets hcutoff hdelta hhalf
    (by positivity) hnorm hfailure
  have hpw : stepWeight radius degree coefficients p ≠ 0 :=
    ((normalizedLaw_weight_pos_iff w hw hpos p).1 hp).ne'
  exact ⟨p, stepWeight_support hradius degree coefficients p hpw, htests⟩

end GelfondSarnak.Parameters
