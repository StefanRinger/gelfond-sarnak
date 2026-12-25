module

public import GelfondSarnak.Parameters.NonrootStep

@[expose] public section

/-! # The complete root step choice from the original mixed root tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Filter Targets Drawing Fourier
open scoped BigOperators

/-- The original root condition allows a zero first index but requires a nonzero second index. -/
def MixedRootNonresonance {groups : ℕ} (N upsilon alpha : ℝ) (beta : Fin groups → ℝ) : Prop :=
  ∀ g, ∀ i h : ℤ, |(i : ℝ)| ≤ N ^ upsilon →
    1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ upsilon →
      N ^ (-(1 : ℝ) / 2) ≤ circleNorm ((i : ℝ) * alpha + (h : ℝ) * beta g)

/-- Paper: `b:sp-step`, `b:sp-root`, `b:sp-inherit`.
The original mixed root tests, with their unchanged nonzero second-index
condition, produce the root multiplier and all inherited child tests. -/
theorem exists_root_step {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {tau : ℝ} (htau : 0 < tau)
    (hsmall : tau ≤ fixed.kappa / 1000000) (groups : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (alpha : ℝ) (beta : Fin groups → ℝ),
      MixedRootNonresonance N fixed.testPower alpha beta →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ∧
          circleNorm (alpha * (l : ℝ) ^ shape.degree) ≤
            N ^ (-nodeGamma fixed.kappa 1 1 shape.degree) ∧
          ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (tau / 10) →
            N ^ (-tau / 4) ≤ circleNorm ((h : ℝ) * beta g * (l : ℝ) ^ shape.degree) := by
  have hk := kappa_pos fixed
  have hgamma := nodeGamma_pos hk (by norm_num : (0 : ℝ) < 1) 1 shape.degree
  have hcut : 0 < fixed.kappa / 100 := by positivity
  have htrunc : 0 < fixed.kappa / 20 := by positivity
  have hsmall' : tau ≤ (fixed.kappa / 100) / 10000 := by convert hsmall using 1 <;> ring
  have hfreq := eventually_differenceFrequency_bound shape.degree
    (show (1 : ℝ) * fixed.lambdaStar * (shape.degree - 1 : ℕ) + fixed.kappa / 20 + tau / 10 < fixed.testPower by
      simpa only [one_mul] using root_frequency_margin fixed hsmall)
  have hgammaSmall : nodeGamma fixed.kappa 1 1 shape.degree ≤ fixed.kappa / 1000 := by
    simpa only [mul_one] using nodeGamma_le_kappa_nu hk.le (by norm_num : (0 : ℝ) ≤ 1) 1 shape.degree
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_floor_rpow_bounds (by norm_num : (0 : ℝ) < 1),
    eventually_floor_rpow_bounds hcut, eventually_floor_rpow_bounds htrunc,
    eventually_floor_rpow_bounds (lambdaStar_pos fixed),
    eventually_node_weylBudget fixed (by norm_num : (0 : ℝ) < 1),
    eventually_node_stepWeight_mass hk (kappa_le_one fixed) (by norm_num : (0 : ℝ) < 1) shape.degree hs 1,
    eventually_rpow_neg_le hgamma (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_rpow_neg_le (show 0 < tau / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_selection_failure_budget hcut htau hsmall' groups,
    eventually_normalized_root_budget hk hgammaSmall, hfreq]
    with N hN hL hK hI hB hbudget hmass hradiusHalf hdeltaHalf hfailure hnormalized hfreqN
  simp only [Real.rpow_one, one_mul, mul_one] at hL hbudget hmass hfreqN
  intro alpha beta hroot
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let L : ℕ := ⌊N⌋₊
  let H : ℕ := ⌊N ^ (tau / 10)⌋₊
  let K : ℕ := ⌊N ^ (fixed.kappa / 100)⌋₊
  let I : ℕ := ⌊N ^ (fixed.kappa / 20)⌋₊
  let coefficients : Fin 1 → ℝ := fun _ => alpha
  let targets (index : Fin groups × Fin H) (p : Fin L) : ℝ :=
    ((index.2.val + 1 : ℕ) : ℝ) * beta index.1 * positiveSample p ^ shape.degree
  let radius : ℝ := N ^ (-nodeGamma fixed.kappa 1 1 shape.degree)
  let meanBound : ℝ := N ^ (-(fixed.kappa / 400))
  let modeBound : ℝ := N ^ (-fixed.kappa) + 2 / (radius * I)
  have hradius : 0 < radius := Real.rpow_pos_of_pos hNpos _
  have hmeanBound : 0 < meanBound := Real.rpow_pos_of_pos hNpos _
  have hmodeBound : 0 ≤ modeBound := by dsimp only [modeBound]; positivity
  have hfourier (index : Fin groups × Fin H) (n : ℤ) (hn : n ≠ 0) (hnK : |n| < (K : ℤ)) :
      ‖sampleMean (fun p : Fin L => (stepWeight radius shape.degree coefficients p : ℂ) *
        e ((n : ℝ) * targets index p))‖ ≤ modeBound := by
    have hnreal : |(n : ℝ)| ≤ N ^ (fixed.kappa / 20) := by
      have hh : |(n : ℝ)| < (K : ℝ) := by exact_mod_cast hnK
      exact (hh.le.trans hK.2.2).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
    have ht : (((index.2.val + 1 : ℕ) : ℝ)) ≤ N ^ (tau / 10) := by
      exact (show ((index.2.val + 1 : ℕ) : ℝ) ≤ (H : ℝ) by exact_mod_cast (show index.2.val + 1 ≤ H by omega)).trans
        (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
    have htint : |(((index.2.val + 1 : ℕ) : ℤ) : ℝ)| ≤ N ^ (tau / 10) := by
      simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (index.2.val + 1) : (0 : ℝ) ≤ _)] using ht
    have hsep (i : ℤ) (hi : |i| ≤ (I : ℤ)) (h : Fin (shape.degree - 1) → ℕ)
        (hh : ∀ j, 1 ≤ h j ∧ h j ≤ ⌊N ^ fixed.lambdaStar⌋₊) :
        N ^ (-(1 : ℝ) / 2) ≤ circleNorm ((shape.degree.factorial : ℝ) *
          ((n : ℝ) * (((index.2.val + 1 : ℕ) : ℝ) * beta index.1) + (i : ℝ) * alpha) * ∏ j, (h j : ℝ)) := by
      let t : ℤ := (index.2.val + 1 : ℕ)
      let a : ℤ := (differenceFactor shape.degree h : ℤ) * i
      let b : ℤ := (differenceFactor shape.degree h : ℤ) * n * t
      have hireal : |(i : ℝ)| ≤ N ^ (fixed.kappa / 20) := by
        have hh : |(i : ℝ)| ≤ (I : ℝ) := by exact_mod_cast hi
        exact hh.trans hI.2.2
      have hone : |((1 : ℤ) : ℝ)| ≤ N ^ (tau / 10) := by
        simpa only [Int.cast_one, abs_one] using Real.one_le_rpow hN (show 0 ≤ tau / 10 by positivity)
      have habound : |(a : ℝ)| ≤ N ^ fixed.testPower := by
        simpa only [mul_one, a] using hfreqN h (fun j => (hh j).2) i 1 hireal hone
      have hb : b ≠ 0 := differenceFrequency_ne_zero shape.degree h (fun j => (hh j).1) hn (by dsimp only [t]; omega)
      have hbone : 1 ≤ |(b : ℝ)| := by
        have hbInt : (1 : ℤ) ≤ |b| := by have := abs_pos.2 hb; omega
        exact_mod_cast hbInt
      have hbbound : |(b : ℝ)| ≤ N ^ fixed.testPower := hfreqN h (fun j => (hh j).2) n t hnreal htint
      have hhroot := hroot index.1 a b habound hbone hbbound
      convert hhroot using 1
      congr 1
      simp only [a, b, t, differenceFactor, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_prod, Int.cast_prod]
      ring
    have hh := root_tent_weighted_weyl hs hB.1 hL.1 hI.1 hradius hradiusHalf alpha
      ((n : ℝ) * (((index.2.val + 1 : ℕ) : ℝ) * beta index.1))
      (N ^ (-(1 : ℝ) / 2)) (N ^ (-fixed.kappa)) (Real.rpow_pos_of_pos hNpos _)
      (Real.rpow_nonneg hNpos.le _) hbudget hsep
    simpa only [stepWeight, Fin.prod_univ_one, coefficients, targets, mul_assoc] using hh
  have hnorm : meanBound⁻¹ * modeBound ≤ N ^ (-fixed.kappa / 25) := by
    simpa only [meanBound, modeBound, radius, I, neg_div] using hnormalized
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
  have hmassL : meanBound ≤ weightMean (B := L) (stepWeight radius shape.degree coefficients) := by
    calc
      _ ≤ weightMean (B := ⌊N ^ (1 : ℝ)⌋₊) (stepWeight radius shape.degree coefficients) := hmass coefficients
      _ = weightMean (B := L) (stepWeight radius shape.degree coefficients) := by
        exact congrArg (fun M : ℕ => weightMean (B := M) (stepWeight radius shape.degree coefficients))
          (show ⌊N ^ (1 : ℝ)⌋₊ = L by simp only [Real.rpow_one, L])
  obtain ⟨p, hp, htests⟩ := exists_step_from_weighted_fourier hL.1 hK.1 hradius
    (Real.rpow_nonneg hNpos.le _) (by simpa only [neg_div] using hdeltaHalf)
    hmeanBound hmodeBound coefficients targets hmassL hfourier hfail
  refine ⟨p.val + 1, (positiveSample_bounds p).1, ?_, ?_, ?_⟩
  · exact (show ((p.val + 1 : ℕ) : ℝ) ≤ (L : ℝ) by exact_mod_cast (positiveSample_bounds p).2).trans hL.2.2
  · simpa only [coefficients, positiveSample_eq_natCast] using (hp 0).le
  · intro g h hpos hbound
    obtain ⟨j, hj⟩ := exists_positive_frequency_index h hpos hbound
    have hh := htests (g, j)
    change N ^ (-tau / 4) ≤ circleNorm ((((j.val + 1 : ℕ) : ℝ) * beta g) * positiveSample p ^ shape.degree) at hh
    rw [hj, positiveSample_eq_natCast] at hh
    rw [mul_assoc, circleNorm_int_mul_natAbs, ← mul_assoc]
    exact hh

end GelfondSarnak.Parameters
