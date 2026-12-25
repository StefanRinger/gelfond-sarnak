import GelfondSarnak.Arithmetic.WeightTransfer
import GelfondSarnak.Arithmetic.ProgressionTransfer
import GelfondSarnak.Arithmetic.FrequencyBookkeeping

/-! Progression-uniform and frequency-sensitive forms of the common weight transfer. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The arithmetic weight sum on the exact original interval and a residue class. -/
def progressionWeightedIntervalSum {X : ℝ} (f : ℕ → ℂ) (interval : SummationInterval X)
    (weight : Targets.ArithmeticWeight) (d : ℕ) (a : ZMod d) : ℂ := by
  classical
  exact ∑ n ∈ interval.indices.filter (fun n : ℕ => (n : ZMod d) = a),
    (weight.value n : ℂ) * f n

/-- Multiplication by a real linear phase does not change the unit bound. -/
theorem bounded_linear_phase {f : ℕ → ℂ} (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1) (θ : ℝ) :
    ∀ n : ℕ, ‖f n * e (θ * (n : ℝ))‖ ≤ 1 := by
  intro n
  rw [norm_mul, norm_e, mul_one]
  exact bounded n

/-- Paper: a:weight-transfer.
The sharp unit-weight estimate survives every arithmetic progression whenever
Type I is uniform in linear phases; the modulus costs no extra constant. -/
theorem unit_weight_transfer_progression {X U E C : ℝ} {f : ℕ → ℂ}
    (hX : 1 ≤ X) (hU : 1 ≤ U) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (typeI : ∀ θ : ℝ, TypeIEstimate X U E C (fun n => f n * e (θ * (n : ℝ))))
    (interval : SummationInterval X) (d : ℕ) [NeZero d] (a : ZMod d) :
    ‖progressionWeightedIntervalSum f interval .unit d a‖ ≤ C * X * E := by
  apply progression_sum_bound interval.indices
    (fun n => (Targets.ArithmeticWeight.value .unit n : ℂ) * f n)
    (C * X * E) (by positivity)
  intro θ
  have h := unit_weight_transfer hX hU (typeI θ) interval
  simpa only [weightedIntervalSum, mul_assoc] using h

/-- Paper: a:weight-transfer.
All five weights retain the same constants on every residue class under the
paper's linear-phase uniformity hypothesis. -/
theorem common_weight_transfer_progressions {X U E C : ℝ} {f : ℕ → ℂ}
    (hX : 3 ≤ X) (hU : 1 ≤ U) (hUX : U ≤ X ^ (1 / 4 : ℝ))
    (hE : X ^ (-1 / 4 : ℝ) ≤ E) (hEupper : E ≤ 1) (hC : 1 ≤ C)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (typeI : ∀ θ : ℝ, TypeIEstimate X U E C (fun n => f n * e (θ * (n : ℝ))))
    (typeII : ∀ θ : ℝ, TypeIIEstimate X U E C (fun n => f n * e (θ * (n : ℝ))))
    (interval : SummationInterval X) (d : ℕ) [NeZero d] (a : ZMod d) :
    (‖progressionWeightedIntervalSum f interval .unit d a‖ ≤ C * X * E) ∧
    (∀ weight : Targets.ArithmeticWeight, weight ≠ .unit →
      ‖progressionWeightedIntervalSum f interval weight d a‖ ≤
        204800 * C * X * E * Real.log (2 * X) ^ 6) := by
  have hXone : 1 ≤ X := by linarith
  have hEnonnegative : 0 ≤ E := (Real.rpow_nonneg (by linarith : 0 ≤ X) _).trans hE
  have hCnonnegative : 0 ≤ C := by linarith
  refine ⟨unit_weight_transfer_progression hXone hU hEnonnegative hCnonnegative typeI interval d a, ?_⟩
  intro weight hnotunit
  apply progression_sum_bound interval.indices (fun n => (weight.value n : ℂ) * f n)
    (204800 * C * X * E * Real.log (2 * X) ^ 6) (by positivity)
  intro θ
  have h := (common_weight_transfer hX hU hUX hE hEupper hC
    (bounded_linear_phase bounded θ) (typeI θ) (typeII θ)).2 weight hnotunit interval
  simpa only [weightedIntervalSum, mul_assoc] using h

/-- Paper: b:glob-frequency-bookkeeping.
The numerical frequency saving can enter the full five-weight transfer uniformly
for every defect, including the zero defect. -/
theorem common_weight_transfer_frequency {X U C c D : ℝ} {f : ℕ → ℂ}
    (hX : 3 ≤ X) (hU : 1 ≤ U) (hUX : U ≤ X ^ (1 / 4 : ℝ)) (hC : 1 ≤ C)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hD : 0 ≤ D) (hDhalf : D ≤ 1 / 2)
    (bounded : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (typeI : TypeIEstimate X U (frequencySaving X c D) C f)
    (typeII : TypeIIEstimate X U (frequencySaving X c D) C f) :
    WeightTransferConclusion X (frequencySaving X c D) C f := by
  have hE := frequencySaving_bounds (by linarith : 1 ≤ X) hc hc1 hD hDhalf
  exact common_weight_transfer hX hU hUX hE.1 hE.2 hC bounded typeI typeII

end
end Arithmetic
end GelfondSarnak
