import GelfondSarnak.Automata.UniformAutomaticWords
import GelfondSarnak.Arithmetic.PrimeBounds

/-!
# Actual integer and prime-start frequencies from word power savings

The prime normalization uses the proved elementary Chebyshev lower
bound. Thus a power-saving formula with the true prime-count main term
gives the prime-start frequency without an additional prime number theorem or a
hidden normalization assumption.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter Targets
open scoped BigOperators Topology

/-- Paper: b:automatic-normality. An original integer word-count
power saving gives the actual normalized integer frequency. -/
theorem integer_frequency_tendsto_of_power_bound (count : ℕ → ℝ)
    (density saving constant : ℝ) (hsaving : 0 < saving)
    (hbound : ∀ᶠ N : ℕ in atTop,
      |count N - (N : ℝ) * density| ≤ constant * (N : ℝ) ^ (1 - saving)) :
    Tendsto (fun N : ℕ => count N / (N : ℝ)) atTop (nhds density) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hdecay : Tendsto (fun N : ℕ => constant * (N : ℝ) ^ (-saving))
      atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hsaving).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))
  refine squeeze_zero' (Filter.Eventually.of_forall (fun N => norm_nonneg _)) ?_ hdecay
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hN hpositive
  have hNR : (0 : ℝ) < N := by exact_mod_cast hpositive
  have heq : count N / (N : ℝ) - density =
      (count N - (N : ℝ) * density) / N := by field_simp <;> ring
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hNR]
  calc
    _ ≤ (constant * (N : ℝ) ^ (1 - saving)) / N :=
      div_le_div_of_nonneg_right hN hNR.le
    _ = constant * (N : ℝ) ^ (-saving) := by
      rw [show 1 - saving = 1 + (-saving) by ring,
        Real.rpow_add hNR, Real.rpow_one]
      field_simp <;> ring

/-- Paper: b:automatic-normality. The original prime word-count
power saving gives the actual frequency divided by the true prime count.
Only the proved Chebyshev lower bound is needed for this normalization. -/
theorem prime_frequency_tendsto_of_power_bound (count : ℕ → ℝ)
    (density saving constant : ℝ) (hsaving : 0 < saving) (hconstant : 0 < constant)
    (hbound : ∀ᶠ N : ℕ in atTop,
      |count N - (primeCount N : ℝ) * density| ≤
        constant * (N : ℝ) ^ (1 - saving) / Real.log (N : ℝ)) :
    Tendsto (fun N : ℕ => count N / (primeCount N : ℝ)) atTop (nhds density) := by
  let factor : ℝ := Real.log 2 / 3
  have hfactor : 0 < factor := by dsimp [factor]; positivity
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hdecay : Tendsto (fun N : ℕ => (constant / factor) * (N : ℝ) ^ (-saving))
      atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hsaving).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))
  refine squeeze_zero' (Filter.Eventually.of_forall (fun N => norm_nonneg _)) ?_ hdecay
  filter_upwards [hbound, eventually_ge_atTop (3 : ℕ)] with N hN hlarge
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlower : factor * (N : ℝ) / Real.log (N : ℝ) ≤ (primeCount N : ℝ) :=
    Arithmetic.primeCount_lower N hlarge
  have hlowerPositive : 0 < factor * (N : ℝ) / Real.log (N : ℝ) := by positivity
  have hprime : (0 : ℝ) < primeCount N := hlowerPositive.trans_le hlower
  have heq : count N / (primeCount N : ℝ) - density =
      (count N - (primeCount N : ℝ) * density) / (primeCount N : ℝ) := by field_simp <;> ring
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hprime]
  calc
    _ ≤ (constant * (N : ℝ) ^ (1 - saving) / Real.log (N : ℝ)) / (primeCount N : ℝ) :=
      div_le_div_of_nonneg_right hN hprime.le
    _ ≤ (constant * (N : ℝ) ^ (1 - saving) / Real.log (N : ℝ)) /
        (factor * (N : ℝ) / Real.log (N : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hlowerPositive hlower
    _ = (constant / factor) * (N : ℝ) ^ (-saving) := by
      rw [show 1 - saving = 1 + (-saving) by ring,
        Real.rpow_add hNR, Real.rpow_one]
      field_simp <;> ring

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [Nonempty A] {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:automatic-normality (positive, uniform-law case).
The actual comparison and uniform actual laws give uniform limiting
frequencies at ordinary and prime starts, for the original consecutive
positions and the original nonnegative-floor convention. -/
theorem automaticWord_frequencies_of_uniform_laws
    (hq : 2 ≤ q) (input : AdmissibleInput) (output : S → A)
    (huniform : ∀ (word : List (Fin q)) (letter : A),
      (F.paddedWordLaw hq ⟨0, by omega⟩ output word).mass letter = (Fintype.card A : ℝ)⁻¹)
    (length twistDegree : ℕ)
    (comparison : ∀ word : Fin length → A,
      AutomaticComparisonConclusion (automaticWordComparisonSequence F hq input output word) twistDegree) :
    ∀ word : Fin length → A,
      Tendsto (fun N : ℕ => (automaticWordCount (M := M) hq input output word N false : ℝ) / N)
        atTop (nhds (uniformWordDensity A length)) ∧
      Tendsto (fun N : ℕ => (automaticWordCount (M := M) hq input output word N true : ℝ) / primeCount N)
        atTop (nhds (uniformWordDensity A length)) := by
  obtain ⟨saving, constant, threshold, hsaving, hconstant, hthreshold, hbound⟩ :=
    automaticWord_power_saving_of_uniform_laws F hq input output huniform length twistDegree comparison
  intro word
  constructor
  · apply integer_frequency_tendsto_of_power_bound _ _ saving constant hsaving
    filter_upwards [eventually_ge_atTop threshold] with N hN
    exact (hbound N hN word).1
  · apply prime_frequency_tendsto_of_power_bound _ _ saving constant hsaving hconstant
    filter_upwards [eventually_ge_atTop threshold] with N hN
    exact (hbound N hN word).2

end
end GelfondSarnak.Automata

