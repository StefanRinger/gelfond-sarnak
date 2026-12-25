import GelfondSarnak.Local.CellRetainedHaar
import GelfondSarnak.Local.CubePerturbation

/-! # Removing the original residuals from bounded retained cell tables

The same closed boundary sets, translated discrepancy, and original cube
vertices are used. No unit-norm condition is imposed on retained entries.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
Arbitrary point-dependent residuals of bounded actual cell entries have
the original linear boundary cost, including sampled boundary atoms. -/
theorem expected_norm_cellValue_residual_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (u : ι → UnitAddCircle) {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1)
    (residual : ι → ℝ) {delta epsilon : ℝ}
    (hdelta : 0 ≤ delta) (hhalf : delta ≤ 1 / 2)
    (hresidual : ∀ i, |residual i| ≤ delta)
    (hdisc : ∀ I : ArcSet,
      p.real (fun i => if u i ∈ I.carrier then 1 else 0) ≤ I.length + epsilon) :
    p.real (fun i => ‖circleCellValue Q table (u i) -
      circleCellValue Q table (u i + (residual i : UnitAddCircle))‖) ≤
        2 * (Q : ℝ) * (2 * delta + epsilon) := by
  calc
    _ ≤ p.real (fun i => 2 * (if u i ∈ windowBoundary Q delta then 1 else 0)) := by
      apply p.real_mono
      intro i
      have h := norm_circleCellValue_sub_translate_le hQ table hbound (residual i) (u i)
      apply h.trans
      by_cases hi : u i ∈ windowBoundary Q |residual i|
      · have hm := windowBoundary_mono Q (hresidual i) hi
        simp only [indicator_of_mem hi, ite_eq_left hm, mul_one, le_refl]
      · simp only [indicator_of_notMem hi]
        split_ifs <;> norm_num
    _ = 2 * p.real (fun i => if u i ∈ windowBoundary Q delta then 1 else 0) :=
      p.real_const_mul _ _
    _ ≤ 2 * ((Q : ℝ) * (2 * delta + epsilon)) :=
      mul_le_mul_of_nonneg_left
        (finite_windowBoundary_probability p u Q hdelta hhalf hdisc) (by norm_num)
    _ = _ := by ring

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
Removing all original residuals from a bounded retained cell cube costs
exactly the original sum over its factors and vertices. -/
theorem interval_retained_cellValue_residual_error {a s Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (x v : ℝ) (A : ℤ)
    (b : Fin a → ℤ) (residual : Fin s → ℤ → ℝ) {delta epsilon : ℝ}
    (hdelta : 0 ≤ delta) (hhalf : delta ≤ 1 / 2)
    (hresidual : ∀ j n (vertex : Finset (Fin a)),
      |residual j (A + (n : Fin L).val + ∑ i ∈ vertex, b i)| ≤ delta)
    (hdisc : ∀ I : ArcSet,
      |(L : ℝ)⁻¹ * ∑ n : Fin L,
        (if ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) -
          I.length| ≤ epsilon) :
    ‖intervalMean A L (complexCube
        (fun t => ∏ j, table j (windowReadout Q
          (x + v * (t : ℝ) + offset j + residual j t))) b) -
      intervalMean A L (complexCube
        (fun t => ∏ j, table j (windowReadout Q (x + v * (t : ℝ) + offset j))) b)‖ ≤
          (2 : ℝ) ^ a * s * (2 * Q * (2 * delta + epsilon)) := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let p := FiniteLaw.uniform (Fin L)
  let u (n : Fin L) : UnitAddCircle :=
    ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)
  have hdu : ∀ I : ArcSet,
      |p.real (fun n => if u n ∈ I.carrier then 1 else 0) - I.length| ≤ epsilon := by
    intro I
    simpa only [p, u, FiniteLaw.uniform_real, Fintype.card_fin] using hdisc I
  have herror (vertex : Finset (Fin a)) (j : Fin s) :
      p.real (fun n =>
        ‖table j (windowReadout Q
            (x + v * ((A + n.val + ∑ i ∈ vertex, b i : ℤ) : ℝ) + offset j +
              residual j (A + n.val + ∑ i ∈ vertex, b i))) -
          table j (windowReadout Q
            (x + v * ((A + n.val + ∑ i ∈ vertex, b i : ℤ) : ℝ) + offset j))‖) ≤
        2 * Q * (2 * delta + epsilon) := by
    let shift := v * ((∑ i ∈ vertex, b i : ℤ) : ℝ) + offset j
    have hshift := finite_discrepancy_translate p u shift hdu
    have h := expected_norm_cellValue_residual_le p
      (fun n => u n + (shift : UnitAddCircle)) hQ (table j) (hbound j)
      (fun n => residual j (A + n.val + ∑ i ∈ vertex, b i)) hdelta hhalf
      (fun n => hresidual j n vertex) (fun I => by
        have hi := (abs_le.mp (hshift I)).2
        linarith)
    have heq (n : Fin L) : u n + (shift : UnitAddCircle) =
        ((x + v * ((A + n.val + ∑ i ∈ vertex, b i : ℤ) : ℝ) + offset j : ℝ) :
          UnitAddCircle) := by
      dsimp [u, shift]
      rw [← AddCircle.coe_add]
      apply congrArg (fun z : ℝ => (z : UnitAddCircle))
      push_cast
      ring
    simpa only [heq, ← AddCircle.coe_add, circleCellValue_coe, norm_sub_rev] using h
  have hcube := expected_product_cube_sub_le p (Finset.univ : Finset (Fin s))
    (fun j _ t => table j (windowReadout Q (x + v * (t : ℝ) + offset j + residual j t)))
    (fun j _ t => table j (windowReadout Q (x + v * (t : ℝ) + offset j)))
    (fun j _ _ _ => norm_cellValue_le_one hQ (table j) (hbound j) _)
    (fun j _ _ _ => norm_cellValue_le_one hQ (table j) (hbound j) _)
    (fun _ => b) (fun n => A + n.val) (fun _ => 2 * Q * (2 * delta + epsilon))
    (fun vertex j _ => herror vertex j)
  have hmean := norm_intervalMean_sub_le hL A
    (complexCube (fun t => ∏ j, table j (windowReadout Q
      (x + v * (t : ℝ) + offset j + residual j t))) b)
    (complexCube (fun t => ∏ j, table j (windowReadout Q
      (x + v * (t : ℝ) + offset j))) b)
  apply hmean.trans
  simpa only [p, FiniteLaw.uniform_real, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_assoc] using hcube

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. The actual retained product
with all its small residuals is bounded by its exact Haar cube, without a scalar-phase
representation or a unit-norm assumption on its entries. -/
theorem interval_retained_cellValue_residual_le_haar {a s Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (table : Fin s → ℕ → ℂ)
    (hbound : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (x v : ℝ) (A : ℤ)
    (b : Fin a → ℤ) (residual : Fin s → ℤ → ℝ) {delta epsilon : ℝ}
    (hdelta : 0 ≤ delta) (hhalf : delta ≤ 1 / 2) (hepsilon : 0 ≤ epsilon)
    (hresidual : ∀ j n (vertex : Finset (Fin a)),
      |residual j (A + (n : Fin L).val + ∑ i ∈ vertex, b i)| ≤ delta)
    (hdisc : ∀ I : ArcSet,
      |(L : ℝ)⁻¹ * ∑ n : Fin L,
        (if ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) -
          I.length| ≤ epsilon) :
    ‖intervalMean A L (complexCube
      (fun t => ∏ j, table j (windowReadout Q
        (x + v * (t : ℝ) + offset j + residual j t))) b)‖ ≤
        cellCubeNorm Q table offset (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + (s : ℝ) * 2 ^ a * Q) * epsilon +
            (2 : ℝ) ^ a * s * (2 * Q * (2 * delta + epsilon)) := by
  have herr := interval_retained_cellValue_residual_error hQ hL table hbound offset
    x v A b residual hdelta hhalf hresidual hdisc
  have hhaar := interval_retained_cellCube_le_haar hQ hL table hbound offset x v A b
    hepsilon hdisc
  change ‖intervalMean A L (complexCube (fun t => ∏ j,
    table j (windowReadout Q (x + v * (t : ℝ) + offset j))) b)‖ ≤ _ at hhaar
  have hn := norm_le_norm_add_norm_sub
    (intervalMean A L (complexCube (fun t => ∏ j,
      table j (windowReadout Q (x + v * (t : ℝ) + offset j))) b))
    (intervalMean A L (complexCube (fun t => ∏ j,
      table j (windowReadout Q (x + v * (t : ℝ) + offset j + residual j t))) b))
  rw [norm_sub_rev] at hn
  linarith

end GelfondSarnak.Local
