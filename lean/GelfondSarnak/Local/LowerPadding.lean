module

public import GelfondSarnak.Local.BoundedLowerConclusion

@[expose] public section

/-! # A neutral lower window handles zero discarded factors without a gap -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window. A zero-weight digit
window is identically one on every base and every real argument. -/
theorem digitWindow_zero_weight (q Q : ℕ) (x : ℝ) :
    digitWindow q Q (fun _ => 0) x = 1 := by
  simp [digitWindow, digitCharacter, weightedDigitSum]

/-- A neutral discarded coordinate leaves all retained data untouched. -/
def LowerAffineDatum.pad {a r : ℕ} (data : LowerAffineDatum a r) : LowerAffineDatum (a + 1) r where
  retainedOffsets := data.retainedOffsets
  retainedOrigin := data.retainedOrigin
  retainedSlope := data.retainedSlope
  retainedResidual := data.retainedResidual
  discardedOffsets := Fin.cons 0 data.discardedOffsets
  discardedSlopes := Fin.cons 0 data.discardedSlopes
  discardedResidual := Fin.cons 0 data.discardedResidual

/-- Paper: b:sp-lowerdraw. A neutral discarded slope satisfies
the mixed alternative using only the actual retained nonresonance test. -/
theorem zero_lower_slope_alternative {Q : ℕ} (hQ : 1 ≤ Q) {A v : ℝ}
    (hv : Drawing.SlopeNonresonance Q A v 30) : Drawing.LowerSlopeAlternative Q A 0 v := by
  right
  intro k l _ _ hl hlQ
  have hQz : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hh := hv l hl (hlQ.trans (pow_le_pow_right₀ hQz (by omega : 8 ≤ 30)))
  simpa only [mul_zero, zero_add] using hh

/-- Paper: lower elimination in b:local-window. Neutral padding
preserves every real residual and original slope condition. -/
theorem LowerAffineDatum.pad_valid {a r Q L d : ℕ} (data : LowerAffineDatum a r)
    (hQ : 1 ≤ Q) (hdata : data.Valid Q L d) : data.pad.Valid Q L d := by
  refine ⟨hdata.1, ?_, ?_, hdata.2.2.2.1, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [pad]
    · exact hdata.2.1 i
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · intro y _
      simp only [pad, Fin.cons_zero, Polynomial.eval_zero, abs_zero]
      positivity
    · exact hdata.2.2.1 i
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact zero_lower_slope_alternative hQ hdata.2.2.2.1
    · exact hdata.2.2.2.2 i

/-- Paper: lower elimination in b:local-window. Adding the neutral
coordinate does not alter the original interval average or its norm. -/
theorem lowerAffineQuantity_pad {a r : ℕ} (q Q L : ℕ) (w : Fin r → ℕ → ℝ)
    (base grid : Fin a → ℕ) (weight : Fin a → ℕ → ℝ) (data : LowerAffineDatum a r) :
    lowerAffineQuantity q Q L w (Fin.cons q base) (Fin.cons Q grid)
      (Fin.cons (fun _ => 0) weight) data.pad = lowerAffineQuantity q Q L w base grid weight data := by
  unfold lowerAffineQuantity
  congr 2
  funext t
  simp only [LowerAffineDatum.pad, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    digitWindow_zero_weight, one_mul]

end GelfondSarnak.Local
