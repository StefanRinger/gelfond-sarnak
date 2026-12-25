module

public import GelfondSarnak.Parameters.FiniteSelection
public import GelfondSarnak.Parameters.ReturnMass
public import GelfondSarnak.Parameters.PositiveFrequencies
public import GelfondSarnak.Parameters.SelectionBudgets
public import GelfondSarnak.Parameters.StepScales

@[expose] public section

/-! # The complete nonroot step choice from the inherited parent tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Filter Targets Drawing
open scoped BigOperators

/-- The already inherited nonzero-index tests on the common top coefficients. -/
def ParentNonresonance {groups : ℕ} (N nu : ℝ) (beta : Fin groups → ℝ) : Prop :=
  ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (nu / 10) →
    N ^ (-nu / 2) ≤ circleNorm ((h : ℝ) * beta g)

/-- Paper: `b:sp-step`, `b:sp-inherit`.
At every nonroot internal node the actual paper tests supply a positive
integer multiplier, uniformly in all lower coefficients. The gap `N^(-τ/4)`
is stronger than the required `N^(-τ/2)` and also covers the later rounded leaf scales. -/
theorem exists_nonroot_step {shape : LocalShape} (fixed : LocalFixed shape)
    {nu tau : ℝ} (hnu : 0 < nu) (htau : 0 < tau)
    (hsmall : tau ≤ fixed.kappa * nu / 1000000)
    (degree : ℕ) (hdegree : 2 ≤ degree) (hlower : degree < shape.degree) (m groups : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (coefficients : Fin m → ℝ) (beta : Fin groups → ℝ),
      ParentNonresonance N nu beta →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ^ nu ∧
          (∀ i, circleNorm (coefficients i * (l : ℝ) ^ degree) ≤
            N ^ (-nodeGamma fixed.kappa nu m degree)) ∧
          ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (tau / 10) →
            N ^ (-tau / 4) ≤ circleNorm ((h : ℝ) * beta g * (l : ℝ) ^ shape.degree) := by
  have hs : 2 ≤ shape.degree := by omega
  have hk := kappa_pos fixed
  have ha : 0 < fixed.kappa * nu := mul_pos hk hnu
  have hgamma := nodeGamma_pos hk hnu m degree
  have hcut : 0 < fixed.kappa * nu / 100 := by positivity
  have hdiff : 0 < nu * fixed.lambdaStar := mul_pos hnu (lambdaStar_pos fixed)
  have hsmall' : tau ≤ (fixed.kappa * nu / 100) / 10000 := by convert hsmall using 1 <;> ring
  have hfreq := eventually_differenceFrequency_bound shape.degree (nonroot_frequency_margin fixed hnu hsmall)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_floor_rpow_bounds hnu,
    eventually_floor_rpow_bounds hcut, eventually_floor_rpow_bounds hdiff,
    eventually_node_weylBudget fixed hnu,
    eventually_node_stepWeight_mass hk (kappa_le_one fixed) hnu degree hdegree m,
    eventually_rpow_neg_le hgamma (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_rpow_neg_le (show 0 < tau / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_selection_failure_budget hcut htau hsmall' groups, hfreq]
    with N hN hL hK hB hbudget hmass hradiusHalf hdeltaHalf hfailure hfreqN
  intro coefficients beta hparent
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let L : ℕ := ⌊N ^ nu⌋₊
  let H : ℕ := ⌊N ^ (tau / 10)⌋₊
  let K : ℕ := ⌊N ^ (fixed.kappa * nu / 100)⌋₊
  let targets (index : Fin groups × Fin H) (p : Fin L) : ℝ :=
    ((index.2.val + 1 : ℕ) : ℝ) * beta index.1 * positiveSample p ^ shape.degree
  let radius : ℝ := N ^ (-nodeGamma fixed.kappa nu m degree)
  let meanBound : ℝ := N ^ (-(fixed.kappa * nu / 400))
  let modeBound : ℝ := N ^ (-(fixed.kappa * nu))
  have hradius : 0 < radius := Real.rpow_pos_of_pos hNpos _
  have hmeanBound : 0 < meanBound := Real.rpow_pos_of_pos hNpos _
  have hmodeBound : 0 ≤ modeBound := Real.rpow_nonneg hNpos.le _
  have hfourier (index : Fin groups × Fin H) (n : ℤ) (hn : n ≠ 0) (hnK : |n| < (K : ℤ)) :
      ‖sampleMean (fun p : Fin L => (stepWeight radius degree coefficients p : ℂ) *
        e ((n : ℝ) * targets index p))‖ ≤ modeBound := by
    have hnreal : |(n : ℝ)| ≤ N ^ (fixed.kappa * nu / 100) := by
      have hh : |(n : ℝ)| < (K : ℝ) := by exact_mod_cast hnK
      exact hh.le.trans hK.2.2
    have ht : (((index.2.val + 1 : ℕ) : ℝ)) ≤ N ^ (tau / 10) := by
      exact (show ((index.2.val + 1 : ℕ) : ℝ) ≤ (H : ℝ) by exact_mod_cast (show index.2.val + 1 ≤ H by omega)).trans
        (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
    have htint : |(((index.2.val + 1 : ℕ) : ℤ) : ℝ)| ≤ N ^ (tau / 10) := by
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (index.2.val + 1) : (0 : ℝ) ≤ _)] using ht
    have hsep (h : Fin (shape.degree - 1) → ℕ)
        (hh : ∀ j, 1 ≤ h j ∧ h j ≤ ⌊N ^ (nu * fixed.lambdaStar)⌋₊) :
        N ^ (-nu / 2) ≤ circleNorm ((shape.degree.factorial : ℝ) *
          ((n : ℝ) * (((index.2.val + 1 : ℕ) : ℝ) * beta index.1)) * ∏ j, (h j : ℝ)) := by
      let t : ℤ := (index.2.val + 1 : ℕ)
      let q : ℤ := (differenceFactor shape.degree h : ℤ) * n * t
      have hq : q ≠ 0 := differenceFrequency_ne_zero shape.degree h (fun j => (hh j).1) hn (by dsimp [t]; omega)
      have hqone : 1 ≤ |(q : ℝ)| := by
        have hqInt : (1 : ℤ) ≤ |q| := by have := abs_pos.2 hq; omega
        exact_mod_cast hqInt
      have hqbound : |(q : ℝ)| ≤ N ^ (nu / 10) := hfreqN h (fun j => (hh j).2) n t hnreal htint
      have hhparent := hparent index.1 q hqone hqbound
      convert hhparent using 1
      congr 1
      simp only [q, t, differenceFactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_prod, Int.cast_prod]
      ring
    have hh := stepWeight_nonroot_fourier hs hlower hB.1 hL.1 hradius hradiusHalf coefficients
      ((n : ℝ) * (((index.2.val + 1 : ℕ) : ℝ) * beta index.1))
      (N ^ (-nu / 2)) modeBound (Real.rpow_pos_of_pos hNpos _) hmodeBound hbudget hsep
    simpa only [targets, mul_assoc] using hh
  have hnorm : meanBound⁻¹ * modeBound ≤ N ^ (-(fixed.kappa * nu) / 25) := by
    simpa only [meanBound, modeBound, neg_div] using normalized_nonroot_budget hN ha.le
  have hcount : (Fintype.card (Fin groups × Fin H) : ℝ) ≤ (groups : ℝ) * N ^ (tau / 10) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hNpos.le _)) (Nat.cast_nonneg _)
  have hfail : (Fintype.card (Fin groups × Fin H) : ℝ) *
      (2 * N ^ (-tau / 4) + 2 / Real.sqrt (K : ℝ) + (K : ℝ) * (meanBound⁻¹ * modeBound)) < 1 := by
    have hinner := add_le_add (le_refl (2 * N ^ (-tau / 4) + 2 / Real.sqrt (K : ℝ)))
      (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg K))
    have hm := mul_le_mul hcount hinner (by positivity)
      (show 0 ≤ (groups : ℝ) * N ^ (tau / 10) by positivity)
    apply hm.trans_lt
    convert hfailure using 1
    congr 3
    congr 1
    ring
  obtain ⟨p, hp, htests⟩ := exists_step_from_weighted_fourier hL.1 hK.1 hradius
    (Real.rpow_nonneg hNpos.le _) (by simpa only [neg_div] using hdeltaHalf)
    hmeanBound hmodeBound coefficients targets (hmass coefficients) hfourier hfail
  refine ⟨p.val + 1, (positiveSample_bounds p).1, ?_, ?_, ?_⟩
  · exact (show ((p.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) by exact_mod_cast (positiveSample_bounds p).2).trans hL.2.2
  · intro i
    simpa only [positiveSample_eq_natCast] using (hp i).le
  · intro g h hpos hbound
    obtain ⟨j, hj⟩ := exists_positive_frequency_index h hpos hbound
    have hh := htests (g, j)
    change N ^ (-tau / 4) ≤ circleNorm ((((j.val + 1 : ℕ) : ℝ) * beta g) * positiveSample p ^ shape.degree) at hh
    rw [hj, positiveSample_eq_natCast] at hh
    rw [mul_assoc, circleNorm_int_mul_natAbs, ← mul_assoc]
    exact hh

end GelfondSarnak.Parameters
