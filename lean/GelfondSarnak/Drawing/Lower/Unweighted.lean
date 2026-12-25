module

public import GelfondSarnak.Drawing.GeometricSamples
public import GelfondSarnak.Drawing.Lower.Scales

@[expose] public section

/-! The exact nonresonance interfaces and unweighted lower-window discrepancy. -/
set_option autoImplicit false
namespace GelfondSarnak.Drawing
noncomputable section
open Classical

/-- The paper tests every nonzero integer frequency through the stated power. -/
def SlopeNonresonance (Q : ℕ) (A v : ℝ) (power : ℕ) : Prop :=
  ∀ k : ℤ, 1 ≤ |k| → |k| ≤ (Q : ℤ) ^ power →
    (Q : ℝ) ^ (-A) ≤ circleNorm ((k : ℝ) * v)

/-- The mixed alternative has no separate test on the discarded slope alone. -/
def MixedSlopeNonresonance (Q : ℕ) (A v v₀ : ℝ) : Prop :=
  ∀ k l : ℤ, 1 ≤ |k| → |k| ≤ (Q : ℤ) ^ 8 →
    1 ≤ |l| → |l| ≤ (Q : ℤ) ^ 8 →
      (Q : ℝ) ^ (-A) ≤ circleNorm ((k : ℝ) * v + (l : ℝ) * v₀)

/-- The paper's two possible slope alternatives, including both directions
of the integral-power relation and its additional discarded-slope test. -/
def LowerSlopeAlternative (Q : ℕ) (A v v₀ : ℝ) : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧
    (((v : UnitAddCircle) = (Q ^ d) • (v₀ : UnitAddCircle)) ∨
      ((v₀ : UnitAddCircle) = (Q ^ d) • (v : UnitAddCircle))) ∧
    SlopeNonresonance Q A v 30) ∨ MixedSlopeNonresonance Q A v v₀

/-- Paper: b:sp-lowerdraw.
The original, unweighted slope samples have discrepancy at most `3/Q^15`.
Every sample length above the prescribed lower bound is allowed. -/
theorem lowerDraw_unweighted_discrepancy {Q W : ℕ} [NeZero W]
    (hQ : 1 ≤ Q) {A v : ℝ} (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ))
    (tests : SlopeNonresonance Q A v 30) (I : ArcSet) :
    |(FiniteLaw.uniform (Fin W)).real (fun p => if slopeSample v p ∈ I.carrier then 1 else 0) - I.length| ≤
      3 / (Q : ℝ) ^ 15 := by
  have hQpositive : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQpow : 0 < Q ^ 30 := pow_pos (by omega : 0 < Q) 30
  apply (uniform_slope_discrepancy hQpow v
    (Real.rpow_pos_of_pos hQpositive (-A)) (fun k hk hkQ => ?_) I).trans
  · exact lowerDraw_unweighted_error hQ hW
  · apply tests k
    · have hpos := abs_pos.mpr hk
      omega
    · exact (by simpa only [Nat.cast_pow] using hkQ : |k| < (Q : ℤ) ^ 30).le

/-- The one-sided form used by the power-relation geometry retains the same original law. -/
theorem lowerDraw_unweighted_arc_upper {Q W : ℕ} [NeZero W]
    (hQ : 1 ≤ Q) {A v : ℝ} (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ))
    (tests : SlopeNonresonance Q A v 30) (I : ArcSet) :
    (FiniteLaw.uniform (Fin W)).real (fun p => if slopeSample v p ∈ I.carrier then 1 else 0) ≤
      I.length + 3 / (Q : ℝ) ^ 15 := by
  have h := (abs_le.mp (lowerDraw_unweighted_discrepancy hQ hW tests I)).2
  linarith

end
end GelfondSarnak.Drawing
