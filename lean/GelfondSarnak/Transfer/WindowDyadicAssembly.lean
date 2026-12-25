import GelfondSarnak.Transfer.WindowProgressionEstimates
import GelfondSarnak.Transfer.PolynomialDyadicSummation
import GelfondSarnak.Targets.PowerSaving

/-! # Exact global assembly of the dyadic window sequence

The sequence at a natural index is read at its actual original dyadic scale. Real interval endpoints
and the integer progression are preserved. Since the window gain is fixed and positive, the
elementary logarithm absorption finishes every weight with the prime denominator.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic Filter

/-- Paper: b:thm-window-transfer. A residue-masked weighted interval sum is exactly the
progression-filtered sum. -/
theorem windowWeightedInterval_eq_progression {X : ℝ} (sequence : ℝ → ℕ → ℂ)
    (twist : Polynomial ℝ) (interval : SummationInterval X) (weight : ArithmeticWeight)
    (d : ℕ) (a : ZMod d) :
    weightedIntervalSum (windowProgressionSequence X sequence twist d a) interval weight =
      progressionWeightedIntervalSum (windowTwistedSequence X sequence twist) interval weight d a := by
  simp only [weightedIntervalSum, progressionWeightedIntervalSum, windowProgressionSequence,
    Finset.sum_filter, mul_ite, mul_zero]

/-- Paper: b:thm-window-transfer. The global dyadic sequence is
assembled from exactly its original dyadic progression intervals, with
both real endpoints and the original integer residue unchanged. -/
theorem windowGlobalSum_eq_dyadic (sequence : ℝ → ℕ → ℂ) (twist : Polynomial ℝ)
    (cut : ProgressionCut) (weight : ArithmeticWeight) (N : ℕ) :
    windowGlobalSum sequence twist cut weight N =
      ∑ k ∈ dyadicLevels N,
        weightedIntervalSum
          (windowProgressionSequence ((2 : ℝ) ^ k) sequence twist cut.modulus
            (cut.residue : ZMod cut.modulus)) (originalDyadicCut cut N k) weight := by
  have hpartition : windowGlobalSum sequence twist cut weight N =
      ∑ k ∈ dyadicLevels N, ∑ n ∈ (cut.indices N).filter (fun n => Nat.log 2 n = k),
        (weight.value n : ℂ) * windowDyadicSequence sequence n * e (twist.eval (n : ℝ)) := by
    unfold windowGlobalSum
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
  rw [hpartition]
  apply Finset.sum_congr rfl
  intro k _
  rw [windowWeightedInterval_eq_progression, progressionWeightedIntervalSum,
    originalDyadicCut_residue_indices]
  apply Finset.sum_congr rfl
  intro n hn
  have hlog := (Finset.mem_filter.mp hn).2
  have hpositive : 0 < n := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    omega
  have hblock := (mem_dyadicBlock_iff n k hpositive).mpr hlog
  have hlow : (2 : ℝ) ^ k ≤ (n : ℝ) := by
    exact_mod_cast (Finset.mem_Ico.mp hblock).1
  have hupp : (n : ℝ) < 2 * (2 : ℝ) ^ k := by
    have h : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (Finset.mem_Ico.mp hblock).2
    simpa only [pow_succ, mul_comm] using h
  simp only [windowDyadicSequence, if_neg hpositive.ne', hlog, Nat.cast_pow,
    Nat.cast_ofNat, windowTwistedSequence, if_pos (And.intro hlow hupp), mul_assoc]

/-- Paper: b:thm-window-transfer. The full unchanged dyadic
target implies the full unchanged global target. All five weights use
the actual dyadic assembly, and prime starts retain their logarithmic
denominator after one fixed positive-gain absorption. -/
theorem windowGlobalConclusion_of_dyadic
    (parameters : WindowTransferParameters) (sequence : ℝ → ℕ → ℂ) (twistDegree : ℕ)
    (hbounded : ∀ (X : ℝ) (n : ℕ), X ≤ (n : ℝ) → (n : ℝ) < 2 * X →
      ‖sequence X n‖ ≤ 1)
    (hdyadic : WindowDyadicConclusion parameters sequence twistDegree) :
    WindowGlobalConclusion sequence twistDegree := by
  obtain ⟨dyadicGain, dyadicC, T, hdyadicGain, hdyadicC, hT, hdyadic⟩ := hdyadic
  let gain := min dyadicGain (1 / 4)
  have hgain : 0 < gain := lt_min hdyadicGain (by norm_num)
  let s := 1 - gain
  have hs : 3 / 4 ≤ s := by dsimp only [s, gain]; have := min_le_right dyadicGain (1 / 4 : ℝ); linarith
  have hsOne : s ≤ 1 := by dsimp only [s]; linarith
  let envelopeC := polynomialDyadicConstant * (dyadicC + 4)
  have henvelopeC : 0 < envelopeC := mul_pos polynomialDyadicConstant_pos (by linarith)
  obtain ⟨eta, C, heta, hC, henvelope⟩ :=
    eventually_envelope_power_saving envelopeC 1 gain 0 henvelopeC hgain le_rfl
  have hrootTends : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hrequirements : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ max T (Real.exp 1) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      (2 ≤ (N : ℝ) ∧ 1 ≤ Real.log (N : ℝ) ∧
        envelopeC * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (1 : ℝ) *
          Real.exp (-gain * Real.log (N : ℝ)) + 0 ≤ C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ)) :=
    (eventually_ge_atTop 2).and ((hrootTends.eventually (eventually_ge_atTop (max T (Real.exp 1)))).and
      (tendsto_natCast_atTop_atTop.eventually henvelope))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hrequirements
  refine ⟨eta, C, max 2 N0, heta, hC, le_max_left _ _, ?_⟩
  intro N hN twist htwist cut weight
  have hreq := hN0 N ((le_max_right _ _).trans hN)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNreal
  have hlogN : 1 ≤ Real.log (N : ℝ) := hreq.2.2.2.1
  have hlogTwo : 1 ≤ Real.log (2 * (N : ℝ)) :=
    hlogN.trans (Real.log_le_log hNpos (by linarith))
  let block (k : ℕ) := weightedIntervalSum
    (windowProgressionSequence ((2 : ℝ) ^ k) sequence twist cut.modulus
      (cut.residue : ZMod cut.modulus)) (originalDyadicCut cut N k) weight
  have hsmall (k : ℕ) (hk : k ∈ dyadicLevels N)
      (_ : (2 : ℝ) ^ k < (N : ℝ) ^ (1 / 2 : ℝ)) :
      ‖block k‖ ≤ 2 * (2 : ℝ) ^ k * (1 + Real.log (2 * (N : ℝ))) := by
    rw [show block k = progressionWeightedIntervalSum
      (windowTwistedSequence ((2 : ℝ) ^ k) sequence twist)
      (originalDyadicCut cut N k) weight cut.modulus (cut.residue : ZMod cut.modulus) from
        windowWeightedInterval_eq_progression sequence twist _ weight _ _]
    apply progression_interval_trivial_bound (dyadic_scale_bounds N (by omega) k hk).1
      (by linarith) _ _ weight
    intro n hn
    have hnN : n ≤ N := (Finset.mem_filter.mp hn).2.1
    have hnreal : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hnN
      linarith
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (norm_windowTwistedSequence_le_one _ sequence twist (hbounded _) n)).trans
        (norm_arithmeticWeight_le_log hNreal weight n hnreal)
  have hlarge (k : ℕ) (hk : k ∈ dyadicLevels N)
      (hlarge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k) :
      ‖block k‖ ≤ dyadicC * ((2 : ℝ) ^ k) ^ s := by
    let X := (2 : ℝ) ^ k
    have hXone := (dyadic_scale_bounds N (by omega) k hk).1
    have hXT : T ≤ X := (le_max_left _ _).trans (hreq.2.1.trans hlarge)
    have hXexp : Real.exp 1 ≤ X := (le_max_right _ _).trans (hreq.2.1.trans hlarge)
    have hlogX : 1 ≤ Real.log X := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hXexp
    have h := (hdyadic X hXT twist htwist cut.modulus cut.modulus_pos
      (cut.residue : ZMod cut.modulus)).2.2 (originalDyadicCut cut N k) weight
    have hplain : ‖block k‖ ≤ dyadicC * X ^ (1 - dyadicGain) := by
      change ‖block k‖ ≤
        dyadicC * X ^ (1 - dyadicGain) / (if weight = .prime then Real.log X else 1) at h
      split_ifs at h with hprime
      · apply h.trans
        apply (div_le_iff₀ (zero_lt_one.trans_le hlogX)).mpr
        exact le_mul_of_one_le_right
          (mul_nonneg hdyadicC.le (Real.rpow_nonneg (zero_le_one.trans hXone) _)) hlogX
      · rw [div_one] at h
        exact h
    apply hplain.trans
    apply mul_le_mul_of_nonneg_left _ hdyadicC.le
    exact Real.rpow_le_rpow_of_exponent_le hXone
      (sub_le_sub_left (min_le_left dyadicGain (1 / 4 : ℝ)) 1)
  have hsum := dyadic_sum_of_large_block_saving N (by omega) s dyadicC
    (1 + Real.log (2 * (N : ℝ))) hs hsOne hdyadicC.le (by linarith) block hsmall hlarge
  have henvelopeBound : ‖windowGlobalSum sequence twist cut weight N‖ ≤
      envelopeC * (N : ℝ) ^ s * Real.log (2 * (N : ℝ)) := by
    rw [windowGlobalSum_eq_dyadic]
    apply hsum.trans
    have hfactor : dyadicC + 2 * (1 + Real.log (2 * (N : ℝ))) ≤
        (dyadicC + 4) * Real.log (2 * (N : ℝ)) := by
      nlinarith [mul_nonneg hdyadicC.le (sub_nonneg.mpr hlogTwo)]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor polynomialDyadicConstant_pos.le)
      (Real.rpow_nonneg (Nat.cast_nonneg N) s)
    convert h using 1 <;> dsimp only [envelopeC] <;> ring
  have hfinal : ‖windowGlobalSum sequence twist cut weight N‖ ≤
      C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
    apply henvelopeBound.trans
    have hexp : Real.exp (-gain * Real.log (N : ℝ)) = (N : ℝ) ^ (-gain) := by
      rw [Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    have hpower : (N : ℝ) ^ s = (N : ℝ) * (N : ℝ) ^ (-gain) := by
      rw [show s = 1 + (-gain) by dsimp only [s]; ring,
        Real.rpow_add hNpos, Real.rpow_one]
    convert hreq.2.2.2.2 using 1 <;> simp only [Real.rpow_one, add_zero, hexp, hpower] <;> ring
  change ‖windowGlobalSum sequence twist cut weight N‖ ≤
    C * (N : ℝ) ^ (1 - eta) / (if weight = .prime then Real.log (N : ℝ) else 1)
  split_ifs
  · exact hfinal
  · rw [div_one]
    apply hfinal.trans
    apply (div_le_iff₀ (zero_lt_one.trans_le hlogN)).mpr
    exact le_mul_of_one_le_right
      (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hlogN

end GelfondSarnak.Transfer
