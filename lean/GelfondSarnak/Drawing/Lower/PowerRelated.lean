module

public import GelfondSarnak.Drawing.Lower.PowerIntersection
public import GelfondSarnak.Drawing.Lower.Normalization
public import GelfondSarnak.Drawing.Lower.Unweighted

@[expose] public section

/-! # The complete power-relation alternative of the lower drawing law -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical Fourier
open scoped BigOperators

/-- Paper: `b:sp-lowerdraw`, original-law intersection estimates survive
single-tent normalization with the explicit constant `24`. -/
theorem lowerDraw_power_arc_upper_of_discrepancy {Q W R : ℕ} [NeZero W]
    (hQ : 2 ≤ Q) (hRQ : Q ≤ R) (hR8 : R ≤ Q ^ 8) {σ : ℝ}
    (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1) (v v0 : ℝ) (u : UnitAddCircle)
    (hrel : circleNorm (v - (R : ℝ) * v0) = 0 ∨ circleNorm (v0 - (R : ℝ) * v) = 0)
    (hdisc : ∀ (slope : ℝ), slope = v ∨ slope = v0 → ∀ A : ArcSet,
      (FiniteLaw.uniform (Fin W)).real (fun p => if slopeSample slope p ∈ A.carrier then 1 else 0) ≤
        A.length + 3 / (Q : ℝ) ^ 15)
    (hw : ∀ p : Fin W, 0 ≤ singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hpos : 0 < ∑ p : Fin W, singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hmean : lowerDrawRadius Q σ ≤ weightMean (B := W) (singleTentWeight (lowerDrawRadius Q σ) v u))
    (I : ArcSet) (hI : I.length = σ / Q) :
    (normalizedLaw (singleTentWeight (lowerDrawRadius Q σ) v u) hw hpos).real
      (fun p => if slopeSample v0 p ∈ I.carrier then 1 else 0) ≤ 24 / (Q : ℝ) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hσpos : 0 < σ := (one_div_pos.2 hQR).trans_le hσ
  have hrho : 0 < lowerDrawRadius Q σ := by dsimp [lowerDrawRadius]; positivity
  let w : Fin W → ℝ := singleTentWeight (lowerDrawRadius Q σ) v u
  let support (p : Fin W) : Prop := w p ≠ 0
  let event (p : Fin W) : Prop := slopeSample v0 p ∈ I.carrier
  have hwone (p : Fin W) : w p ≤ 1 := circleTent_le_one hrho _
  have hnorm := normalizedLaw_supported_event_le w hw hpos hwone support event
    (fun p hp => hp) hrho hmean
  have hcard := power_related_support_intersection_le (NeZero.pos W) hQ hRQ hR8 hσ hσone
    v v0 u I hI hrel (fun slope hs A => by
      have hh := hdisc slope hs A
      simp only [FiniteLaw.uniform_real, Fintype.card_fin, slopeSample, one_div] at hh
      simp only [one_div]
      convert hh using 1
      congr 1)
  have hbound : (FiniteLaw.uniform (Fin W)).real
      (fun p => if support p ∧ event p then 1 else 0) ≤ 12 * σ / (Q : ℝ) ^ 2 := by
    simp only [FiniteLaw.uniform_real, Fintype.card_fin]
    rw [Finset.sum_boole]
    rw [mul_comm, ← div_eq_mul_inv]
    convert hcard using 1
    congr 2
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and,
      support, event, w, singleTentWeight, lowerDrawRadius, slopeSample]
  calc
    _ ≤ (FiniteLaw.uniform (Fin W)).real (fun p => if support p ∧ event p then 1 else 0) /
        lowerDrawRadius Q σ := by
      convert hnorm using 1
      congr 2
      funext p
      split_ifs <;> rfl
    _ ≤ (12 * σ / (Q : ℝ) ^ 2) / lowerDrawRadius Q σ :=
      div_le_div_of_nonneg_right hbound hrho.le
    _ = 24 / (Q : ℝ) := by
      dsimp [lowerDrawRadius]
      field_simp
      <;> ring

/-- Paper: `b:sp-lowerdraw`, the complete power-related alternative uses
the actual tests on both slopes and either direction of the circle relation. -/
theorem lowerDraw_power_arc_upper {Q W : ℕ} [NeZero W]
    (hQ : 2 ≤ Q) {σ A v v0 : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ)) (u : UnitAddCircle)
    (retained : SlopeNonresonance Q A v0 30)
    (alternative : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧
      (((v : UnitAddCircle) = (Q ^ d) • (v0 : UnitAddCircle)) ∨
        ((v0 : UnitAddCircle) = (Q ^ d) • (v : UnitAddCircle))) ∧
      SlopeNonresonance Q A v 30)
    (hw : ∀ p : Fin W, 0 ≤ singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hpos : 0 < ∑ p : Fin W, singleTentWeight (lowerDrawRadius Q σ) v u p)
    (hmean : lowerDrawRadius Q σ ≤ weightMean (B := W) (singleTentWeight (lowerDrawRadius Q σ) v u))
    (I : ArcSet) (hI : I.length = σ / Q) :
    (normalizedLaw (singleTentWeight (lowerDrawRadius Q σ) v u) hw hpos).real
      (fun p => if slopeSample v0 p ∈ I.carrier then 1 else 0) ≤ 24 / (Q : ℝ) := by
  obtain ⟨d, hd, hd8, hrel, discarded⟩ := alternative
  have hQone : 1 ≤ Q := by omega
  have hRQ : Q ≤ Q ^ d := le_self_pow hQone (by omega)
  have hR8 : Q ^ d ≤ Q ^ 8 := pow_le_pow_right' hQone hd8
  have hcircle : circleNorm (v - ((Q ^ d : ℕ) : ℝ) * v0) = 0 ∨
      circleNorm (v0 - ((Q ^ d : ℕ) : ℝ) * v) = 0 := by
    rcases hrel with hrel | hrel
    · left
      change ‖((v - ((Q ^ d : ℕ) : ℝ) * v0 : ℝ) : UnitAddCircle)‖ = 0
      rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hrel, sub_self, norm_zero]
    · right
      change ‖((v0 - ((Q ^ d : ℕ) : ℝ) * v : ℝ) : UnitAddCircle)‖ = 0
      rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hrel, sub_self, norm_zero]
  apply lowerDraw_power_arc_upper_of_discrepancy hQ hRQ hR8 hσ hσone v v0 u hcircle
    (fun slope hs J => ?_) hw hpos hmean I hI
  rcases hs with rfl | rfl
  · exact lowerDraw_unweighted_arc_upper hQone hW discarded J
  · exact lowerDraw_unweighted_arc_upper hQone hW retained J

end GelfondSarnak.Drawing
