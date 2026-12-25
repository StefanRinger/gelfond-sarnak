module

public import GelfondSarnak.Local.LowerDrawing
public import GelfondSarnak.Local.LowerPair
public import GelfondSarnak.Local.PiRemoval
public import GelfondSarnak.Local.RetainedResiduals
public import GelfondSarnak.Local.NoiseComparison

@[expose] public section

/-! # The complete lower elimination at fixed original offsets -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
All discarded affine windows, on all their original grids, are removed
using the actual lower drawing laws. Retained residuals are removed at
fixed offsets, followed by Haar replacement and the actual independent
arc noise. Every error is explicit and independent of the digit weights. -/
theorem lower_affine_elimination {a r Q W L d : ℕ} (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d)
    (q : ℕ) (w : Fin r → ℕ → ℝ) (c : Fin r → ℝ) (x v₀ : ℝ)
    (residual : Fin r → ℤ → ℝ)
    (hresidual : ∀ j (y : ℤ), |(y : ℝ)| ≤ 3 * L → |residual j y| ≤ 1 / (Q : ℝ) ^ 10)
    (base grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (weight : Fin a → ℕ → ℝ) (offset slope : Fin a → ℝ) (g : Fin a → Polynomial ℝ)
    (hgdeg : ∀ j, (g j).natDegree ≤ d)
    (hg : ∀ j (y : ℝ), |y| ≤ 3 * L → |(g j).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    {σ : ℝ} (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (retained : Drawing.SlopeNonresonance Q 50 v₀ 30)
    (alternative : ∀ j, Drawing.LowerSlopeAlternative Q 50 (slope j) v₀) :
    ‖intervalMean 0 L (fun t =>
      (∏ j, digitWindow q Q (w j) (x + v₀ * (t : ℝ) + c j + residual j t)) *
        ∏ j, digitWindow (base j) (grid j) (weight j)
          ((Stability.perturbedAffine (offset j) (slope j) (g j)).eval (t : ℝ)))‖ ^ (2 ^ a) ≤
      (24 / σ) ^ a * haarWindowCorrelation (volume : Measure UnitAddCircle)
        (AddMonoidHom.id UnitAddCircle) q Q w c a +
      4 * (r : ℝ) * 2 ^ a * a * σ +
      (2 + (r : ℝ) * 2 ^ a * Q) * (3 / (Q : ℝ) ^ 15) +
      (2 : ℝ) ^ a * r * (2 * Q * (2 * (1 / (Q : ℝ) ^ 10) + 3 / (Q : ℝ) ^ 15)) +
      (∑ j, (2 : ℝ) ^ (a - 1) * (160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) σ)) +
        vdError a W L := by
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQrOne : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hWpos : 0 < W := by exact_mod_cast (Real.rpow_pos_of_pos hQr 100).trans_le hW
  have hWL : W ≤ L := (Nat.le_mul_of_pos_left W (by omega : 0 < a + 1)).trans hsize
  have hLpos : 0 < L := hWpos.trans_le hWL
  have hσpos : 0 < σ := (Real.rpow_pos_of_pos hQr _).trans_le hσ
  obtain ⟨p, hp, harc⟩ := exists_lower_drawing_family hQ slope hσ hσone hW retained alternative
  let law := FiniteLaw.independent (fun j => (p j).prod (p j))
  let R (t : ℤ) := ∏ j, digitWindow q Q (w j) (x + v₀ * (t : ℝ) + c j + residual j t)
  let V (j : Fin a) (t : ℤ) := digitWindow (base j) (grid j) (weight j)
    ((Stability.perturbedAffine (offset j) (slope j) (g j)).eval (t : ℝ))
  have hR (t : ℤ) : ‖R t‖ = 1 := by simp [R, norm_prod, norm_digitWindow]
  have hV (j : Fin a) (t : ℤ) : ‖V j t‖ = 1 := norm_digitWindow ..
  have hb (t : Fin a → Fin W × Fin W) (j : Fin a) : |(drawDifference (t j) : ℝ)| ≤ W := by
    have h : ((drawDifference (t j)).natAbs : ℝ) ≤ W := by exact_mod_cast drawDifference_natAbs_le (t j)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hpair (t : Fin a → Fin W × Fin W) (ht : law.weight t ≠ 0)
      (j : Fin a) (ω : Finset (Fin a)) :
      (L : ℝ)⁻¹ * ∑ n : Fin L,
        ‖V j (0 + n.val + ∑ i ∈ ω, drawDifference (t i)) -
          V j (0 + n.val + ∑ i ∈ ω, drawDifference (t i) + drawDifference (t j))‖ ≤
            160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) σ := by
    have hscale : grid j ^ 6 * W ≤ L :=
      (Nat.mul_le_mul_right W (Nat.pow_le_pow_left (hgrid j).2 6)).trans hL
    simpa only [V, zero_add] using lower_affine_window_pair (hgrid j).1 (hgrid j).2
      hWpos hscale hsize hd (base j) (weight j) (offset j) (slope j) (g j) (hgdeg j)
      hσpos.le hσone (fun i => drawDifference (t i)) (hb t) j
      (lower_product_return p slope σ hp t ht j) (hg j) ω
  have hremove := independent_vanDerCorput_remove_factors ha hLpos p 0 Finset.univ R hR V
    (fun j _ => hV j) id (fun j => 160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) σ)
    (fun t ht j _ ω _ => hpair t ht j ω)
  have hdisc := lower_base_point_discrepancy (by omega : 1 ≤ Q) hWL hW retained x
  have hδhalf : 1 / (Q : ℝ) ^ 10 ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    exact (by exact_mod_cast (by omega : 2 ≤ Q) : (2 : ℝ) ≤ Q).trans
      (le_self_pow₀ hQrOne (by decide))
  have hhaar (t : Fin a → Fin W × Fin W) :
      ‖intervalMean 0 L (complexCube R (fun j => drawDifference (t j)))‖ ≤
        circleCubeNorm q Q w c (fun j => ((v₀ * (drawDifference (t j) : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + (r : ℝ) * 2 ^ a * Q) * (3 / (Q : ℝ) ^ 15) +
            (2 : ℝ) ^ a * r * (2 * Q * (2 * (1 / (Q : ℝ) ^ 10) + 3 / (Q : ℝ) ^ 15)) := by
    apply interval_retained_residual_le_haar hQpos hLpos q w c x v₀ 0 _ residual
      (by positivity) hδhalf (by positivity)
    · intro j n ω
      apply hresidual j
      have hsum : |((∑ i ∈ ω, drawDifference (t i) : ℤ) : ℝ)| ≤ (a : ℝ) * W := by
        rw [Int.cast_sum]
        exact cube_subset_shift_le (fun i => (drawDifference (t i) : ℝ)) (Nat.cast_nonneg W) (hb t) ω
      have hsize' : ((a : ℝ) + 1) * W ≤ L := by exact_mod_cast hsize
      have hn : (n.val : ℝ) ≤ L := by exact_mod_cast n.isLt.le
      have hsum' := abs_add_le (n.val : ℝ) ((∑ i ∈ ω, drawDifference (t i) : ℤ) : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg n.val : (0 : ℝ) ≤ n.val)] at hsum'
      simp only [zero_add, Int.cast_add, Int.cast_natCast]
      nlinarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W), (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    · simpa only [zero_add, Int.cast_natCast] using hdisc
  have hav := law.real_mono hhaar
  rw [FiniteLaw.real_add, FiniteLaw.real_add, FiniteLaw.real_const, FiniteLaw.real_const] at hav
  have hnoise := lower_draw_cube_haar_comparison hQpos q w c (fun j => (p j).prod (p j))
    (fun _ pp => v₀ * (drawDifference pp : ℝ)) hσpos hσone (by
      intro j I hI
      have h := harc j I hI
      have heq (pp : Fin W × Fin W) : v₀ * (drawDifference pp : ℝ) = ((pp.1.val : ℝ) - pp.2.val) * v₀ := by
        simp only [drawDifference, drawStep, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
        ring
      simpa only [heq] using h)
  dsimp only [law] at hav
  dsimp only [R, V] at hremove
  linarith

end GelfondSarnak.Local
