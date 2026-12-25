module

public import GelfondSarnak.Drawing.Lower.Mixed
public import GelfondSarnak.Drawing.Lower.PowerRelated
public import GelfondSarnak.Drawing.ArcTranslation

@[expose] public section

/-! The complete lower-window drawing law, with explicit universal constants. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Drawing
noncomputable section
open Classical

/-- The uniform discrepancy conclusion does not need a nonempty-space instance
in its statement: the scale hypothesis proves every allowed sample length positive. -/
theorem lowerDraw_long_sample_discrepancy {Q W : ℕ} (hQ : 1 ≤ Q) {A v : ℝ}
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ))
    (retained : SlopeNonresonance Q A v 30) (T : ℕ) (hT : W ≤ T) (I : ArcSet) :
    |(T : ℝ)⁻¹ * ∑ t : Fin T, (if slopeSample v t ∈ I.carrier then 1 else 0) - I.length| ≤
      3 / (Q : ℝ) ^ 15 := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hWT : (Q : ℝ) ^ (A + 50) ≤ (T : ℝ) := hW.trans (by exact_mod_cast hT)
  have hTpos : 0 < T := by exact_mod_cast (Real.rpow_pos_of_pos hQpos _).trans_le hWT
  letI : NeZero T := ⟨hTpos.ne'⟩
  simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using
    lowerDraw_unweighted_discrepancy hQ hWT retained I

/-- Paper: b:sp-lowerdraw.
The normalized actual tent produces a law on the original integer sample space.
The support contracts the discarded slope; every retained arc of length
`sigma/Q` has probability at most `24/Q`, including independent differences.
Uniform samples of every length `T >= W` retain discrepancy at most `3/Q^15`.
The constants are independent of all slopes, centres, scales, and digit weights. -/
theorem lower_draw {Q W : ℕ} (hQ : 4 ≤ Q) {A v v₀ σ : ℝ}
    (_hA : 50 ≤ A)
    (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ))
    (retained : SlopeNonresonance Q A v₀ 30)
    (alternative : LowerSlopeAlternative Q A v v₀) :
    ∃ law : FiniteLaw (Fin W),
      (∀ p p' : Fin W, law.weight p ≠ 0 → law.weight p' ≠ 0 →
        circleNorm (((p.val : ℝ) - p'.val) * v) ≤ σ / (Q : ℝ)) ∧
      (∀ I : ArcSet, I.length = σ / (Q : ℝ) →
        law.real (fun p => if slopeSample v₀ p ∈ I.carrier then 1 else 0) ≤ 24 / (Q : ℝ)) ∧
      (∀ I : ArcSet, I.length = σ / (Q : ℝ) →
        (law.prod law).real (fun pp =>
          if ((((pp.1.val : ℝ) - pp.2.val) * v₀ : ℝ) : UnitAddCircle) ∈ I.carrier
          then 1 else 0) ≤ 24 / (Q : ℝ)) ∧
      (∀ T : ℕ, W ≤ T → ∀ I : ArcSet,
        |(T : ℝ)⁻¹ * ∑ t : Fin T, (if slopeSample v₀ t ∈ I.carrier then 1 else 0) - I.length| ≤
          3 / (Q : ℝ) ^ 15) := by
  have hQone : 1 ≤ Q := by omega
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQreal : 1 ≤ (Q : ℝ) := by exact_mod_cast hQone
  have hσpos : 0 < σ := (Real.rpow_pos_of_pos hQpos _).trans_le hσ
  have hWpos : 0 < W := by exact_mod_cast (Real.rpow_pos_of_pos hQpos _).trans_le hW
  letI : NeZero W := ⟨hWpos.ne'⟩
  let ρ := lowerDrawRadius Q σ
  have hρ : 0 < ρ := div_pos hσpos (by positivity)
  have hρhalf : ρ ≤ 1 / 2 := by
    change σ / (2 * (Q : ℝ)) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity : 0 < 2 * (Q : ℝ))).mpr
    nlinarith
  obtain ⟨u, hmean⟩ := exists_tentCentre hWpos hρ hρhalf v
  let w : Fin W → ℝ := singleTentWeight ρ v u
  have hw : ∀ p : Fin W, 0 ≤ w p := fun p => Fourier.circleTent_nonneg _ _
  have hpos : 0 < ∑ p : Fin W, w p :=
    (weightMean_pos_iff hWpos w).mp (hρ.trans_le hmean)
  let law := normalizedLaw w hw hpos
  have hσweak : 1 / (Q : ℝ) ≤ σ := by
    apply (div_le_iff₀ hQpos).mpr
    simpa only [mul_comm] using lowerDraw_linear_budget hQone hσ hσone
  have harcs (I : ArcSet) (hI : I.length = σ / (Q : ℝ)) :
      law.real (fun p => if slopeSample v₀ p ∈ I.carrier then 1 else 0) ≤ 24 / (Q : ℝ) := by
    rcases alternative with power | mixed
    · exact lowerDraw_power_arc_upper (by omega : 2 ≤ Q) hσweak hσone hW u retained power hw hpos hmean I hI
    · have h := lowerDraw_mixed_arc_upper hQone hσ hσone hW u retained mixed hw hpos hmean I hI
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg Q))
  refine ⟨law, ?_, harcs, ?_, ?_⟩
  · intro p p' hp hp'
    have hpw : w p ≠ 0 := by
      intro hzero
      apply hp
      simp only [law, normalizedLaw_weight, hzero, zero_div]
    have hpw' : w p' ≠ 0 := by
      intro hzero
      apply hp'
      simp only [law, normalizedLaw_weight, hzero, zero_div]
    have hs := singleTentWeight_support hρ v u p p' hpw hpw'
    have heq : 2 * ρ = σ / (Q : ℝ) := by dsimp [ρ, lowerDrawRadius]; ring
    exact hs.trans_eq heq
  · intro I hI
    have h := independent_difference_arc_bound law law
      (fun p : Fin W => (p.val : ℝ) * v₀) (fun p : Fin W => (p.val : ℝ) * v₀)
      (σ / (Q : ℝ)) (24 / (Q : ℝ)) harcs I hI
    simpa only [sub_mul] using h
  · intro T hT I
    exact lowerDraw_long_sample_discrepancy hQone hW retained T hT I

end
end GelfondSarnak.Drawing
