module

public import GelfondSarnak.Drawing.Lower.MixedFourier
public import GelfondSarnak.Drawing.Lower.MixedNumerics

@[expose] public section

/-! Completing the mixed-slope alternative with the original normalized tent law. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Drawing
noncomputable section
open Classical

/-- Paper: b:sp-lowerdraw.
The actual normalized tent law has retained-slope discrepancy at most `11 sigma/Q`
in the mixed alternative, with no discarded-only nonresonance hypothesis. -/
theorem lowerDraw_mixed_discrepancy {Q W : ℕ} [NeZero W]
    (hQ : 1 ≤ Q) {A v v₀ σ : ℝ}
    (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ))
    (u : UnitAddCircle)
    (retained : SlopeNonresonance Q A v₀ 30)
    (mixed : MixedSlopeNonresonance Q A v v₀)
    (hw : ∀ p : Fin W, 0 ≤ singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hpos : 0 < ∑ p : Fin W, singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hmean : lowerDrawRadius Q σ ≤
      weightMean (B := W) (singleTentWeight (lowerDrawRadius Q σ) v u)) (I : ArcSet) :
    |(normalizedLaw (singleTentWeight (lowerDrawRadius Q σ) v u) hw hpos).real
      (fun p => if slopeSample v₀ p ∈ I.carrier then 1 else 0) - I.length| ≤
        11 * (σ / (Q : ℝ)) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQone : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hσpos : 0 < σ := (Real.rpow_pos_of_pos hQpos _).trans_le hσ
  have hρ : 0 < lowerDrawRadius Q σ := div_pos hσpos (by positivity)
  have hρhalf : lowerDrawRadius Q σ ≤ 1 / 2 := by
    change σ / (2 * (Q : ℝ)) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mpr
    nlinarith
  have hL : 0 < Q ^ 4 := pow_pos (by omega) _
  have hB : 0 ≤ (lowerDrawRadius Q σ)⁻¹ *
      (1 / (2 * (W : ℝ) * (Q : ℝ) ^ (-A)) + 2 / (lowerDrawRadius Q σ * (Q : ℝ) ^ 8)) := by positivity
  have hdisc := finiteLaw_arc_discrepancy
    (normalizedLaw (singleTentWeight (lowerDrawRadius Q σ) v u) hw hpos)
    (slopeSample v₀) hL I hB
    (fun l hl hlQ => lowerDraw_mixed_fourier hQ hρ hρhalf u retained mixed hw hpos hmean l hl hlQ)
  apply hdisc.trans
  have hsqrt : Real.sqrt (((Q ^ 4 : ℕ) : ℝ)) = (Q : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (Q : ℝ) ^ 4 = ((Q : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt, Nat.cast_pow]
  have hnum := lowerDraw_mixed_error_from_budgets hQone hσpos hσone (by norm_num : (0 : ℝ) ≤ 2)
    (lowerDraw_length_gap hQ A hW) (lowerDraw_cubic_budget hQ hσ)
  norm_num only at hnum
  simpa only [lowerDrawRadius, mul_assoc, mul_comm, mul_left_comm] using hnum

/-- Paper: b:sp-lowerdraw.
Every retained arc of the required length has probability at most `12/Q`
in the mixed alternative. -/
theorem lowerDraw_mixed_arc_upper {Q W : ℕ} [NeZero W]
    (hQ : 1 ≤ Q) {A v v₀ σ : ℝ}
    (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ))
    (u : UnitAddCircle)
    (retained : SlopeNonresonance Q A v₀ 30)
    (mixed : MixedSlopeNonresonance Q A v v₀)
    (hw : ∀ p : Fin W, 0 ≤ singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hpos : 0 < ∑ p : Fin W, singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hmean : lowerDrawRadius Q σ ≤
      weightMean (B := W) (singleTentWeight (lowerDrawRadius Q σ) v u))
    (I : ArcSet) (hI : I.length = σ / (Q : ℝ)) :
    (normalizedLaw (singleTentWeight (lowerDrawRadius Q σ) v u) hw hpos).real
      (fun p => if slopeSample v₀ p ∈ I.carrier then 1 else 0) ≤ 12 / (Q : ℝ) := by
  have h := (abs_le.mp (lowerDraw_mixed_discrepancy hQ hσ hσone hW u retained mixed hw hpos hmean I)).2
  rw [hI] at h
  have hσQ : σ / (Q : ℝ) ≤ 1 / (Q : ℝ) :=
    div_le_div_of_nonneg_right hσone (Nat.cast_nonneg Q)
  calc
    _ ≤ 12 * (σ / (Q : ℝ)) := by linarith
    _ ≤ 12 * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_left hσQ (by norm_num)
    _ = _ := by ring

end
end GelfondSarnak.Drawing
