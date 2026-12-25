import GelfondSarnak.Automata.AutomaticWordCounts
import GelfondSarnak.Automata.ComparisonPrefixLimits
import GelfondSarnak.Automata.UniformWindowFamilies

/-!
# Positive word formulas from the actual comparison and uniform laws

The hypothesis on laws is finite-algebraic: the actual padded output laws are uniform. The
arithmetic hypothesis is the automatic comparison, proved in
`AutomataComparison/PowerComparison.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter Targets
open scoped BigOperators Topology

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [Nonempty A] {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:automatic-normality (positive, uniform-law case).
Uniform actual padded letter laws and the actual automatic comparison
give both original word-count power savings. The same positive constants
precede every prescribed word, the input scale and both kinds of starts.
 -/
theorem automaticWord_power_saving_of_uniform_laws
    (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    (huniform : ∀ (word : List (Fin q)) (letter : A),
      (F.paddedWordLaw hq ⟨0, by omega⟩ output word).mass letter = (Fintype.card A : ℝ)⁻¹)
    (length twistDegree : ℕ)
    (comparison : ∀ word : Fin length → A,
      AutomaticComparisonConclusion (automaticWordComparisonSequence F hq input output word) twistDegree) :
    ∃ eta C : ℝ, ∃ threshold : ℕ, 0 < eta ∧ 0 < C ∧ 2 ≤ threshold ∧
      ∀ N : ℕ, threshold ≤ N → ∀ word : Fin length → A,
        |(automaticWordCount (M := M) hq input output word N false : ℝ) -
          (N : ℝ) * uniformWordDensity A length| ≤ C * (N : ℝ) ^ (1 - eta) ∧
        |(automaticWordCount (M := M) hq input output word N true : ℝ) -
          (primeCount N : ℝ) * uniformWordDensity A length| ≤
            C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
  choose saving constant cutoff hsaving hconstant hcutoff hcomparison using comparison
  obtain ⟨commonSaving, commonConstant, hcommonSaving, hcommonConstant, hcommon⟩ :=
    exists_finite_positive_uniform_bounds saving constant hsaving hconstant
  obtain ⟨start, hstart⟩ := input.eventually_nonnegative
  obtain ⟨eta, C, heta, hC, henvelope⟩ := eventually_envelope_power_saving
    commonConstant 0 commonSaving start hcommonConstant hcommonSaving (Nat.cast_nonneg _)
  have henvelopeNat := (tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually henvelope
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp
    (henvelopeNat.and (eventually_ge_atTop ((Finset.univ : Finset (Fin length → A)).sup cutoff)))
  refine ⟨eta, C, max 2 threshold, heta, hC, le_max_left _ _, ?_⟩
  intro N hN word
  obtain ⟨⟨hNreal, hlog, henvelopeN⟩, hcutoffs⟩ := hthreshold N (by omega)
  have hNpositive : (0 : ℝ) < N := by linarith
  have hlogPositive : 0 < Real.log (N : ℝ) := by linarith
  have hwordCutoff : cutoff word ≤ N :=
    (Finset.le_sup (Finset.mem_univ word)).trans hcutoffs
  have hcomparisonBound (primeStarts : Bool) :
      ‖∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight primeStarts).value n : ℂ) *
        (2 * automaticWordComparisonSequence F hq input output word n)‖ ≤
        commonConstant * (N : ℝ) ^ (1 - commonSaving) := by
    have h := hcomparison word N hwordCutoff 0 (by simp) (positivePrefixCut N)
      (mainSamplingWeight primeStarts)
    rw [positivePrefixCut_indices] at h
    simp only [Polynomial.eval_zero, e_zero, mul_one, Real.rpow_eq_pow] at h
    have hden : 1 ≤ (if mainSamplingWeight primeStarts = ArithmeticWeight.prime then
        Real.log (N : ℝ) else 1) := by split_ifs <;> linarith
    have hdenPositive : 0 < (if mainSamplingWeight primeStarts = ArithmeticWeight.prime then
        Real.log (N : ℝ) else 1) := by linarith
    calc
      _ ≤ constant word * (N : ℝ) ^ (1 - saving word) /
          (if mainSamplingWeight primeStarts = ArithmeticWeight.prime then Real.log (N : ℝ) else 1) := h
      _ ≤ constant word * (N : ℝ) ^ (1 - saving word) := by
        apply (div_le_iff₀ hdenPositive).mpr
        exact le_mul_of_one_le_right
          (mul_nonneg (hconstant word).le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hden
      _ ≤ _ := mul_le_mul (hcommon word).2
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(hcommon word).1]))
        (by positivity) hcommonConstant.le
  have hfactor : commonConstant * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (0 : ℝ) *
      Real.exp (-commonSaving * Real.log (N : ℝ)) =
        commonConstant * (N : ℝ) ^ (1 - commonSaving) := by
    have hexp : Real.exp (-commonSaving * Real.log (N : ℝ)) = (N : ℝ) ^ (-commonSaving) := by
      rw [Real.rpow_def_of_pos hNpositive]
      congr 1
      ring
    rw [Real.rpow_zero, mul_one, hexp,
      show 1 - commonSaving = 1 + (-commonSaving) by ring,
      Real.rpow_add hNpositive, Real.rpow_one]
    ring
  rw [hfactor] at henvelopeN
  have hcount (primeStarts : Bool) :
      |(automaticWordCount (M := M) hq input output word N primeStarts : ℝ) -
        (mainBaseline N primeStarts : ℝ) * uniformWordDensity A length| ≤
        C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
    have hinitial := automaticWordWeight_sum_error input length start hstart N primeStarts
    have hdensity := uniformWordDensity_bounds A length
    have hnormDensity : ‖(uniformWordDensity A length : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdensity.1] using hdensity.2
    have hnorm :
        ‖(automaticWordCount (M := M) hq input output word N primeStarts : ℂ) -
          (mainBaseline N primeStarts : ℂ) * (uniformWordDensity A length : ℂ)‖ ≤
            commonConstant * (N : ℝ) ^ (1 - commonSaving) + start := by
      rw [automaticWordCount_discrepancy_eq F hq input output huniform word N primeStarts]
      refine (norm_add_le _ _).trans ?_
      apply add_le_add (hcomparisonBound primeStarts)
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul hinitial hnormDensity
        (norm_nonneg _) (Nat.cast_nonneg start)
    have hreal :
        ‖(automaticWordCount (M := M) hq input output word N primeStarts : ℂ) -
          (mainBaseline N primeStarts : ℂ) * (uniformWordDensity A length : ℂ)‖ =
        |(automaticWordCount (M := M) hq input output word N primeStarts : ℝ) -
          (mainBaseline N primeStarts : ℝ) * uniformWordDensity A length| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal] at hnorm
    exact hnorm.trans henvelopeN
  have hweak : C * (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) ≤ C * (N : ℝ) ^ (1 - eta) := by
    apply (div_le_iff₀ hlogPositive).mpr
    exact le_mul_of_one_le_right (by positivity) hlog
  constructor
  · simpa only [mainBaseline, Bool.false_eq_true, ite_false] using (hcount false).trans hweak
  · simpa only [mainBaseline, ite_true] using hcount true

end
end GelfondSarnak.Automata

