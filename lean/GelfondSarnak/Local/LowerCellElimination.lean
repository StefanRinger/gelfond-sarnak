import GelfondSarnak.Local.LowerDrawing
import GelfondSarnak.Local.LowerPair
import GelfondSarnak.Local.BoundedRetainedCancellation
import GelfondSarnak.Local.CellResiduals
import GelfondSarnak.Local.CellNoiseComparison

/-! # The actual lower elimination with bounded retained cell values

All geometric hypotheses, original draws, residuals and boundary terms
are unchanged. Retained tables may vanish; discarded tables in this
module are explicitly unit-valued on their actual readout range.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
Every actual bounded cell table inherits the original lower-grid pair
estimate, with the unchanged return scale and residual margin. -/
theorem lower_affine_cellValue_pair {a B L d Q R : ℕ} (hR : 4 ≤ R) (hRQ : R ≤ Q)
    (hB : 0 < B) (hL : R ^ 6 * B ≤ L) (hsize : (a + 1) * B ≤ L) (hd : 1 ≤ d)
    (table : ℕ → ℂ) (hbound : ∀ v, v < R → ‖table v‖ ≤ 1)
    (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ d)
    {sigma : ℝ} (hsigma : 0 ≤ sigma) (hsigmaone : sigma ≤ 1) (b : Fin a → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ B) (i : Fin a)
    (hreturn : circleNorm ((b i : ℝ) * v) ≤ sigma / Q)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (vertex : Finset (Fin a)) :
    (L : ℝ)⁻¹ * ∑ n : Fin L,
      ‖table (windowReadout R ((Stability.perturbedAffine c v g).eval
          (((n.val : ℤ) + ∑ j ∈ vertex, b j : ℤ) : ℝ))) -
        table (windowReadout R ((Stability.perturbedAffine c v g).eval
          (((n.val : ℤ) + ∑ j ∈ vertex, b j + b i : ℤ) : ℝ)))‖ ≤
            160 * ((d : ℝ) + 1) * lowerGridTolerance Q R sigma := by
  let r : ℝ := ((∑ j ∈ vertex, b j : ℤ) : ℝ)
  have hr : |r| ≤ (a : ℝ) * B := by
    dsimp only [r]
    rw [Int.cast_sum]
    exact cube_subset_shift_le (fun j => (b j : ℝ)) (Nat.cast_nonneg B) hb vertex
  have htol := lowerGridTolerance_bounds (by omega : 0 < R) hRQ hsigma hsigmaone
  have hsmall : ∀ y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r),
      |g.eval y| ≤ 1 / (R : ℝ) ^ 10 := by
    intro y hy
    exact (hg y (enlarged_stability_range hsize hr hy)).trans
      (inverse_tenth_power_mono (by omega : 0 < R) hRQ)
  have h := cellValue_stability_average hR hB hL hd table hbound c v r g hgdeg
    htol.1 htol.2.1 (b i) (hb i) (hreturn.trans htol.2.2) hsmall
  have harg (n : Fin L) : (((n.val : ℤ) + ∑ j ∈ vertex, b j : ℤ) : ℝ) =
      (n.val : ℝ) + r := by
    dsimp only [r]
    push_cast
    rfl
  have harg' (n : Fin L) : (((n.val : ℤ) + ∑ j ∈ vertex, b j + b i : ℤ) : ℝ) =
      (n.val : ℝ) + (b i : ℝ) + r := by
    dsimp only [r]
    push_cast
    ring
  simpa only [harg, harg'] using h

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. The actual lower drawing laws
remove unit discarded cell tables while retaining arbitrary bounded cell tables. Their residuals,
exact Haar cube, original arc noise, and every original error term remain explicit; this theorem
does not remove bounded nonunit discarded tables. -/
theorem lower_affine_cellValue_elimination {a r Q W L d : ℕ}
    (ha : 0 < a) (hQ : 4 ≤ Q)
    (hW : (Q : ℝ) ^ (100 : ℝ) ≤ (W : ℝ)) (hL : Q ^ 6 * W ≤ L)
    (hsize : (a + 1) * W ≤ L) (hd : 1 ≤ d)
    (table : Fin r → ℕ → ℂ) (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (c : Fin r → ℝ) (x v₀ : ℝ) (residual : Fin r → ℤ → ℝ)
    (hresidual : ∀ j (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      |residual j y| ≤ 1 / (Q : ℝ) ^ 10)
    (grid : Fin a → ℕ) (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    (discarded : Fin a → ℕ → ℂ)
    (hunit : ∀ j v, v < grid j → ‖discarded j v‖ = 1)
    (offset slope : Fin a → ℝ) (g : Fin a → Polynomial ℝ)
    (hgdeg : ∀ j, (g j).natDegree ≤ d)
    (hg : ∀ j (y : ℝ), |y| ≤ 3 * L → |(g j).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    {sigma : ℝ} (hsigma : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma)
    (hsigmaone : sigma ≤ 1)
    (retained : Drawing.SlopeNonresonance Q 50 v₀ 30)
    (alternative : ∀ j, Drawing.LowerSlopeAlternative Q 50 (slope j) v₀) :
    ‖intervalMean 0 L (fun t =>
      (∏ j, table j (windowReadout Q (x + v₀ * (t : ℝ) + c j + residual j t))) *
        ∏ j, discarded j (windowReadout (grid j)
          ((Stability.perturbedAffine (offset j) (slope j) (g j)).eval (t : ℝ))))‖ ^
        (2 ^ a) ≤
      (24 / sigma) ^ a * Automata.functionWindowCorrelation
        (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table c) a +
      4 * (r : ℝ) * 2 ^ a * a * sigma +
      (2 + (r : ℝ) * 2 ^ a * Q) * (3 / (Q : ℝ) ^ 15) +
      (2 : ℝ) ^ a * r * (2 * Q * (2 * (1 / (Q : ℝ) ^ 10) + 3 / (Q : ℝ) ^ 15)) +
      (∑ j, (2 : ℝ) ^ (a - 1) *
        (160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) sigma)) +
        vdError a W L := by
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQrOne : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hWpos : 0 < W := by
    exact_mod_cast (Real.rpow_pos_of_pos hQr 100).trans_le hW
  have hWL : W ≤ L := (Nat.le_mul_of_pos_left W (by omega : 0 < a + 1)).trans hsize
  have hLpos : 0 < L := hWpos.trans_le hWL
  have hsigmaPos : 0 < sigma := (Real.rpow_pos_of_pos hQr _).trans_le hsigma
  obtain ⟨p, hp, harc⟩ := exists_lower_drawing_family hQ slope hsigma hsigmaone
    hW retained alternative
  let law := FiniteLaw.independent (fun j => (p j).prod (p j))
  let R (t : ℤ) := ∏ j,
    table j (windowReadout Q (x + v₀ * (t : ℝ) + c j + residual j t))
  let V (j : Fin a) (t : ℤ) := discarded j (windowReadout (grid j)
    ((Stability.perturbedAffine (offset j) (slope j) (g j)).eval (t : ℝ)))
  have hR (t : ℤ) : ‖R t‖ ≤ 1 := by
    dsimp only [R]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => norm_cellValue_le_one hQpos (table j) (htable j) _)
  have hV (j : Fin a) (t : ℤ) : ‖V j t‖ = 1 :=
    hunit j _ (windowReadout_lt (by have h := (hgrid j).1; omega) _)
  have hb (t : Fin a → Fin W × Fin W) (j : Fin a) :
      |(drawDifference (t j) : ℝ)| ≤ W := by
    have h : ((drawDifference (t j)).natAbs : ℝ) ≤ W := by
      exact_mod_cast drawDifference_natAbs_le (t j)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hpair (t : Fin a → Fin W × Fin W) (ht : law.weight t ≠ 0)
      (j : Fin a) (vertex : Finset (Fin a)) :
      (L : ℝ)⁻¹ * ∑ n : Fin L,
        ‖V j (0 + n.val + ∑ i ∈ vertex, drawDifference (t i)) -
          V j (0 + n.val + ∑ i ∈ vertex, drawDifference (t i) + drawDifference (t j))‖ ≤
            160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) sigma := by
    have hscale : grid j ^ 6 * W ≤ L :=
      (Nat.mul_le_mul_right W (Nat.pow_le_pow_left (hgrid j).2 6)).trans hL
    simpa only [V, zero_add] using lower_affine_cellValue_pair (hgrid j).1 (hgrid j).2
      hWpos hscale hsize hd (discarded j) (fun v hv => (hunit j v hv).le)
      (offset j) (slope j) (g j) (hgdeg j) hsigmaPos.le hsigmaone
      (fun i => drawDifference (t i)) (hb t) j
      (lower_product_return p slope sigma hp t ht j) (hg j) vertex
  have hremove := independent_vanDerCorput_remove_factors_of_retained_bound
    ha hLpos p 0 Finset.univ R hR V (fun j _ => hV j) id
    (fun j => 160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) sigma)
    (fun t ht j _ vertex _ => hpair t ht j vertex)
  have hdisc := lower_base_point_discrepancy (by omega : 1 ≤ Q) hWL hW retained x
  have hdeltaHalf : 1 / (Q : ℝ) ^ 10 ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    exact (by exact_mod_cast (by omega : 2 ≤ Q) : (2 : ℝ) ≤ Q).trans
      (le_self_pow₀ hQrOne (by decide))
  have hhaar (t : Fin a → Fin W × Fin W) :
      ‖intervalMean 0 L (complexCube R (fun j => drawDifference (t j)))‖ ≤
        cellCubeNorm Q table c
          (fun j => ((v₀ * (drawDifference (t j) : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + (r : ℝ) * 2 ^ a * Q) * (3 / (Q : ℝ) ^ 15) +
            (2 : ℝ) ^ a * r *
              (2 * Q * (2 * (1 / (Q : ℝ) ^ 10) + 3 / (Q : ℝ) ^ 15)) := by
    apply interval_retained_cellValue_residual_le_haar hQpos hLpos table htable c
      x v₀ 0 _ residual (by positivity) hdeltaHalf (by positivity)
    · intro j n vertex
      apply hresidual j
      have hsum : |((∑ i ∈ vertex, drawDifference (t i) : ℤ) : ℝ)| ≤ (a : ℝ) * W := by
        rw [Int.cast_sum]
        exact cube_subset_shift_le (fun i => (drawDifference (t i) : ℝ))
          (Nat.cast_nonneg W) (hb t) vertex
      have hsize' : ((a : ℝ) + 1) * W ≤ L := by exact_mod_cast hsize
      have hn : (n.val : ℝ) ≤ L := by exact_mod_cast n.isLt.le
      have hsum' := abs_add_le (n.val : ℝ)
        ((∑ i ∈ vertex, drawDifference (t i) : ℤ) : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg n.val : (0 : ℝ) ≤ n.val)] at hsum'
      simp only [zero_add, Int.cast_add, Int.cast_natCast]
      nlinarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W), (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    · simpa only [zero_add, Int.cast_natCast] using hdisc
  have hav := law.real_mono hhaar
  rw [FiniteLaw.real_add, FiniteLaw.real_add, FiniteLaw.real_const, FiniteLaw.real_const] at hav
  have hnoise := lower_draw_cellCube_haar_comparison hQpos table htable c
    (fun j => (p j).prod (p j)) (fun _ pp => v₀ * (drawDifference pp : ℝ))
    hsigmaPos hsigmaone (by
      intro j I hI
      have h := harc j I hI
      have heq (pp : Fin W × Fin W) : v₀ * (drawDifference pp : ℝ) =
          ((pp.1.val : ℝ) - pp.2.val) * v₀ := by
        simp only [drawDifference, drawStep, Int.cast_sub, Int.cast_add, Int.cast_natCast,
          Int.cast_one]
        ring
      simpa only [heq] using h)
  dsimp only [law] at hav
  dsimp only [R, V] at hremove
  linarith

end GelfondSarnak.Local
