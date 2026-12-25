module

public import GelfondSarnak.Drawing.Lower.Theorem
public import GelfondSarnak.Local.CubePerturbation
public import GelfondSarnak.Probability.Support

@[expose] public section

/-! # The simultaneous original lower drawing family -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
Each discarded slope receives the actual normalized law of b:sp-lowerdraw.
The original laws are retained before any independent samples are made. -/
theorem exists_lower_drawing_family {a Q W : ℕ} (hQ : 4 ≤ Q) {v₀ σ : ℝ}
    (v : Fin a → ℝ) (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ))
    (retained : Drawing.SlopeNonresonance Q 50 v₀ 30)
    (alternative : ∀ j, Drawing.LowerSlopeAlternative Q 50 (v j) v₀) :
    ∃ p : Fin a → FiniteLaw (Fin W),
      (∀ j pp pp', (p j).weight pp ≠ 0 → (p j).weight pp' ≠ 0 →
        circleNorm (((pp.val : ℝ) - pp'.val) * v j) ≤ σ / (Q : ℝ)) ∧
      (∀ j I, I.length = σ / (Q : ℝ) →
        ((p j).prod (p j)).real (fun pp =>
          if ((((pp.1.val : ℝ) - pp.2.val) * v₀ : ℝ) : UnitAddCircle) ∈ (I : ArcSet).carrier
          then 1 else 0) ≤ 24 / (Q : ℝ)) := by
  have hex (j : Fin a) := Drawing.lower_draw (W := W) hQ (by norm_num : (50 : ℝ) ≤ 50)
    hσ hσone (by convert hW using 1 <;> norm_num) retained (alternative j)
  choose p hp hsingle hpair hlong using hex
  exact ⟨p, hp, hpair⟩

/-- The retained affine base point has its original discrepancy at every real translate. -/
theorem lower_base_point_discrepancy {Q W L : ℕ} (hQ : 1 ≤ Q) (hWL : W ≤ L)
    {v₀ : ℝ} (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ))
    (retained : Drawing.SlopeNonresonance Q 50 v₀ 30) (x : ℝ) :
    ∀ I : ArcSet, |(L : ℝ)⁻¹ * ∑ n : Fin L,
      (if ((x + v₀ * (n.val : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) - I.length| ≤
        3 / (Q : ℝ) ^ 15 := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hWpos : 0 < W := by exact_mod_cast (Real.rpow_pos_of_pos hQpos 100).trans_le hW
  have hL : 0 < L := hWpos.trans_le hWL
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hdisc : ∀ I : ArcSet,
      |(FiniteLaw.uniform (Fin L)).real (fun n => if Drawing.slopeSample v₀ n ∈ I.carrier then 1 else 0) - I.length| ≤
        3 / (Q : ℝ) ^ 15 := by
    intro I
    simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using
      Drawing.lowerDraw_long_sample_discrepancy hQ (by convert hW using 1 <;> norm_num) retained L hWL I
  have hshift := finite_discrepancy_translate (FiniteLaw.uniform (Fin L)) (Drawing.slopeSample v₀) x hdisc
  intro I
  simpa only [Drawing.slopeSample, ← AddCircle.coe_add, mul_comm, add_comm,
    FiniteLaw.uniform_real, Fintype.card_fin] using hshift I

/-- Paper: lower elimination in b:local-window.
Every sampled coordinate retains its original return bound, including
after all independent sibling draws have been fixed. -/
theorem lower_product_return {a Q W : ℕ} (p : Fin a → FiniteLaw (Fin W))
    (v : Fin a → ℝ) (σ : ℝ)
    (hsupport : ∀ j pp pp', (p j).weight pp ≠ 0 → (p j).weight pp' ≠ 0 →
      circleNorm (((pp.val : ℝ) - pp'.val) * v j) ≤ σ / (Q : ℝ))
    (t : Fin a → Fin W × Fin W)
    (ht : (FiniteLaw.independent (fun j => (p j).prod (p j))).weight t ≠ 0) (j : Fin a) :
    circleNorm ((drawDifference (t j) : ℝ) * v j) ≤ σ / (Q : ℝ) := by
  have h := FiniteLaw.independent_weight_ne_zero (fun j => (p j).prod (p j)) t ht j
  have hp : (p j).weight (t j).1 ≠ 0 ∧ (p j).weight (t j).2 ≠ 0 := mul_ne_zero_iff.mp h
  have heq : (drawDifference (t j) : ℝ) = ((t j).1.val : ℝ) - (t j).2.val := by
    simp only [drawDifference, drawStep, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  rw [heq]
  exact hsupport j _ _ hp.1 hp.2

end GelfondSarnak.Local
