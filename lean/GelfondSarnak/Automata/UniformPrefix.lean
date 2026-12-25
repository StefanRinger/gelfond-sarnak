import GelfondSarnak.Automata.MarkovConvergence

/-!
# Uniform endpoints in a finite family of cancellation estimates

A fixed-modulus cancellation input gives limits for fixed residue classes.
The finite family and the finitely many initial endpoints are treated
explicitly here. The resulting bound allows both interval endpoints to
vary with the ambient scale, as required in the automatic Möbius argument.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open Filter
open scoped BigOperators Topology

noncomputable section

/-- Paper: thm:automatic-orbit. A finite family of normalized prefix
limits is uniform over every endpoint below the ambient scale. -/
theorem finite_prefix_norm_decay_uniform {Index Space : Type*} [Fintype Index]
    [SeminormedAddCommGroup Space] (partialSum : Index → ℕ → Space)
    (decay : ∀ i, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖partialSum i n‖)
      atTop (nhds 0)) {error : ℝ} (herror : 0 < error) :
    ∃ threshold : ℕ, ∀ scale : ℕ, threshold ≤ scale →
      ∀ (i : Index) (endpoint : ℕ), endpoint ≤ scale →
        ‖partialSum i endpoint‖ ≤ error * (scale : ℝ) := by
  classical
  have hevent : ∀ᶠ n : ℕ in atTop,
      ∀ i, (n : ℝ)⁻¹ * ‖partialSum i n‖ < error :=
    Filter.eventually_all.mpr fun i => (tendsto_order.mp (decay i)).2 error herror
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp hevent
  let initial : ℝ := ∑ i, ∑ n ∈ Finset.range (cutoff + 1), ‖partialSum i n‖
  obtain ⟨threshold, hthreshold⟩ := exists_nat_ge (initial / error)
  refine ⟨threshold, ?_⟩
  intro scale hscale i endpoint hendpoint
  by_cases hlarge : cutoff ≤ endpoint ∧ 0 < endpoint
  · have hratio : ‖partialSum i endpoint‖ / (endpoint : ℝ) ≤ error := by
      simpa [div_eq_mul_inv, mul_comm] using (hcutoff endpoint hlarge.1 i).le
    have hvalue : ‖partialSum i endpoint‖ ≤ error * (endpoint : ℝ) :=
      (div_le_iff₀ (by exact_mod_cast hlarge.2)).mp hratio
    exact hvalue.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hendpoint) herror.le)
  · have hsmall : endpoint < cutoff + 1 := by omega
    have hinitial : ‖partialSum i endpoint‖ ≤ initial := by
      calc
        ‖partialSum i endpoint‖ ≤ ∑ n ∈ Finset.range (cutoff + 1), ‖partialSum i n‖ :=
          Finset.single_le_sum (fun n _ => norm_nonneg (partialSum i n))
            (Finset.mem_range.mpr hsmall)
        _ ≤ initial := Finset.single_le_sum
          (fun j _ => Finset.sum_nonneg fun n _ => norm_nonneg (partialSum j n))
          (Finset.mem_univ i)
    have hbound : initial / error ≤ (scale : ℝ) :=
      hthreshold.trans (by exact_mod_cast hscale)
    exact hinitial.trans (by simpa [mul_comm] using (div_le_iff₀ herror).mp hbound)

/-- Paper: thm:automatic-orbit. Cancellation for finitely many prefixes
controls arbitrary pairs of endpoints uniformly in the ambient scale. -/
theorem finite_interval_norm_decay_uniform {Index Space : Type*} [Fintype Index]
    [SeminormedAddCommGroup Space] (partialSum : Index → ℕ → Space)
    (decay : ∀ i, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖partialSum i n‖)
      atTop (nhds 0)) {error : ℝ} (herror : 0 < error) :
    ∃ threshold : ℕ, ∀ scale : ℕ, threshold ≤ scale →
      ∀ (i : Index) (lower upper : ℕ), lower ≤ scale → upper ≤ scale →
        ‖partialSum i upper - partialSum i lower‖ ≤ error * (scale : ℝ) := by
  obtain ⟨threshold, hthreshold⟩ :=
    finite_prefix_norm_decay_uniform partialSum decay (half_pos herror)
  refine ⟨threshold, ?_⟩
  intro scale hscale i lower upper hlower hupper
  calc
    ‖partialSum i upper - partialSum i lower‖ ≤ ‖partialSum i upper‖ + ‖partialSum i lower‖ :=
      norm_sub_le _ _
    _ ≤ (error / 2) * (scale : ℝ) + (error / 2) * (scale : ℝ) :=
      add_le_add (hthreshold scale hscale i upper hupper)
        (hthreshold scale hscale i lower hlower)
    _ = error * (scale : ℝ) := by ring

/-- Paper: thm:automatic-orbit. Signed real prefix cancellation has
the normalized norm limit needed for the uniform-endpoint argument. -/
theorem normalized_norm_tendsto_of_real {partialSum : ℕ → ℝ}
    (decay : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * partialSum n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖partialSum n‖) atTop (nhds 0) := by
  have h := decay.abs
  have hcast (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  simpa only [abs_mul, abs_inv, hcast, abs_zero,
    Real.norm_eq_abs] using h

/-- Paper: thm:automatic-orbit. Bounded complex coefficients may vary
with the scale and with every endpoint in a fixed finite family. -/
theorem finite_weighted_interval_decay_uniform {Index : Type*} [Fintype Index]
    (partialSum : Index → ℕ → ℂ)
    (decay : ∀ i, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖partialSum i n‖)
      atTop (nhds 0)) {error : ℝ} (herror : 0 < error) :
    ∃ threshold : ℕ, ∀ scale : ℕ, threshold ≤ scale →
      ∀ (coefficient : Index → ℂ) (lower upper : Index → ℕ),
        (∀ i, ‖coefficient i‖ ≤ 1) → (∀ i, lower i ≤ scale) →
        (∀ i, upper i ≤ scale) →
        ‖∑ i, coefficient i * (partialSum i (upper i) - partialSum i (lower i))‖ ≤
          error * (scale : ℝ) := by
  classical
  let count : ℝ := Fintype.card Index
  have hcount : 0 ≤ count := Nat.cast_nonneg _
  have hden : 0 < count + 1 := by positivity
  let tolerance : ℝ := error / (count + 1)
  have htolerance : 0 < tolerance := div_pos herror hden
  obtain ⟨threshold, hthreshold⟩ :=
    finite_interval_norm_decay_uniform partialSum decay htolerance
  refine ⟨threshold, ?_⟩
  intro scale hscale coefficient lower upper hcoefficient hlower hupper
  have hterm (i : Index) :
      ‖coefficient i * (partialSum i (upper i) - partialSum i (lower i))‖ ≤
        tolerance * (scale : ℝ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoefficient i)).trans
      (hthreshold scale hscale i (lower i) (upper i) (hlower i) (hupper i))
  have hsmall : count * tolerance ≤ error := by
    have hidentity : (count + 1) * tolerance = error := by
      dsimp [tolerance]
      field_simp
    nlinarith [htolerance.le]
  calc
    ‖∑ i, coefficient i * (partialSum i (upper i) - partialSum i (lower i))‖ ≤
        ∑ i, ‖coefficient i * (partialSum i (upper i) - partialSum i (lower i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Index, tolerance * (scale : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ = (count * tolerance) * (scale : ℝ) := by simp [count, mul_assoc]
    _ ≤ error * (scale : ℝ) := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)

end

end GelfondSarnak.Automata
