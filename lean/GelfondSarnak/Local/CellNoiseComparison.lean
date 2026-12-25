import GelfondSarnak.Local.CellCubeNorm

/-! # Independent original draws versus the actual bounded Haar cell cube

The original arc-noise law and its density factor are retained. Actual cell
entries are only required to have norm at most one on their readout range.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
Adding the original uniform arc noise costs the same linear boundary
budget for bounded cell tables, including zero entries. -/
theorem cellCubeNorm_le_noised_average {a s Q : ℕ} (hQ : 0 < Q)
    (table : Fin s → ℕ → ℂ) (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1)
    (offset : Fin s → ℝ) (z : Fin a → ℝ)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaone : delta ≤ 1) :
    cellCubeNorm Q table offset (fun i => (z i : UnitAddCircle)) ≤
      (∫ y : Fin a → UnitAddCircle,
        Probability.jointNoiseKernel (fun _ => initialNoiseArc delta hdelta.le hdeltaone) y *
          cellCubeNorm Q table offset (fun i => y i + (z i : UnitAddCircle))) +
            4 * (Q : ℝ) * s * 2 ^ a * a * delta := by
  let I : Fin a → CircleArc := fun _ => initialNoiseArc delta hdelta.le hdeltaone
  let K := Probability.jointNoiseKernel I
  let f := cellCubeNorm (a := a) Q table offset
  let b : Fin a → UnitAddCircle := fun i => (z i : UnitAddCircle)
  let E : ℝ := 4 * (Q : ℝ) * s * 2 ^ a * a * delta
  have hK := Probability.integrable_jointNoiseKernel I
  have hmean : (∫ y, K y) = 1 := Probability.integral_jointNoiseKernel I (fun _ => hdelta)
  have hF : Integrable (fun y => K y * f (y + b)) :=
    Probability.integrable_density_mul_test K _ hK (Probability.jointNoiseKernel_nonneg I)
      ((measurable_cellCubeNorm Q table offset).comp (measurable_id.add_const b))
      (fun y => cellCubeNorm_nonneg Q table offset (y + b))
      (fun y => cellCubeNorm_le_one hQ table htable offset (y + b))
  have hpoint (y : Fin a → UnitAddCircle) : K y * f b ≤ K y * f (y + b) + K y * E := by
    by_cases hy : K y = 0
    · simp only [hy, zero_mul, add_zero, le_refl]
    · have hsmall := joint_initial_noise_support hdelta.le hdeltaone y hy
      have h := cellCubeNorm_add_noise_le hQ table htable offset z y hdelta.le hsmall
      have hh := mul_le_mul_of_nonneg_left h (Probability.jointNoiseKernel_nonneg I y)
      change Probability.jointNoiseKernel I y *
          cellCubeNorm Q table offset (fun i => (z i : UnitAddCircle)) ≤
        Probability.jointNoiseKernel I y *
          cellCubeNorm Q table offset (fun i => y i + (z i : UnitAddCircle)) +
        Probability.jointNoiseKernel I y * (4 * (Q : ℝ) * s * 2 ^ a * a * delta)
      simpa only [mul_add] using hh
  calc
    f b = ∫ y, K y * f b := by rw [integral_mul_const, hmean, one_mul]
    _ ≤ ∫ y, (K y * f (y + b) + K y * E) :=
      integral_mono (hK.mul_const _) (hF.add (hK.mul_const E)) hpoint
    _ = _ := by
      rw [integral_add hF (hK.mul_const E), integral_mul_const, hmean, one_mul]
      rfl

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer.
The original independent draw laws are dominated by the actual Haar cell
correlation, with one unchanged density factor for each direction. -/
theorem independent_cellCubeNorm_le_haar {ι : Type*} [Fintype ι] {a s Q : ℕ}
    (hQ : 0 < Q) (table : Fin s → ℕ → ℂ)
    (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1) (offset : Fin s → ℝ)
    (p : Fin a → FiniteLaw ι) (u : Fin a → ι → ℝ)
    {delta B : ℝ} (hdelta : 0 < delta) (hdeltaone : delta ≤ 1)
    (hbound : ∀ j, ∀ I : ArcSet, I.length = delta →
      (p j).real (fun i => if (u j i : UnitAddCircle) ∈ I.carrier then 1 else 0) ≤ B) :
    (FiniteLaw.independent p).real (fun v => cellCubeNorm Q table offset
      (fun j => (u j (v j) : UnitAddCircle))) ≤
        (B / delta) ^ a * Automata.functionWindowCorrelation
          (volume : Measure UnitAddCircle)
          (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset) a +
            4 * (Q : ℝ) * s * 2 ^ a * a * delta := by
  let I : Fin a → CircleArc := fun _ => initialNoiseArc delta hdelta.le hdeltaone
  let E : ℝ := 4 * (Q : ℝ) * s * 2 ^ a * a * delta
  have hpoint (v : Fin a → ι) := cellCubeNorm_le_noised_average hQ table htable offset
    (fun j => u j (v j)) hdelta hdeltaone
  have hav := (FiniteLaw.independent p).real_mono hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  have hhaar := Probability.joint_noised_average_le_haar p u I (fun _ => B)
    (fun j J hJ => hbound j J hJ) (cellCubeNorm (a := a) Q table offset)
    (measurable_cellCubeNorm Q table offset) (cellCubeNorm_nonneg Q table offset)
    (cellCubeNorm_le_one hQ table htable offset)
  have heq : (∏ j : Fin a, B / (I j).length) = (B / delta) ^ a := by
    simp only [I, initialNoiseArc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heq, integral_cellCubeNorm] at hhaar
  apply hav.trans
  dsimp only [I] at hhaar
  linarith

/-- Paper: lower elimination in b:local-window, b:thm-window-transfer. At the original noise scale
sigma/Q and original arc bound 24/Q, the exact factor is (24/sigma)^a and the boundary term is
unchanged for every actual bounded retained cell table. -/
theorem lower_draw_cellCube_haar_comparison {ι : Type*} [Fintype ι] {a s Q : ℕ}
    (hQ : 0 < Q) (table : Fin s → ℕ → ℂ)
    (htable : ∀ j v, v < Q → ‖table j v‖ ≤ 1) (offset : Fin s → ℝ)
    (p : Fin a → FiniteLaw ι) (u : Fin a → ι → ℝ)
    {sigma : ℝ} (hsigma : 0 < sigma) (hsigmaone : sigma ≤ 1)
    (hbound : ∀ j, ∀ I : ArcSet, I.length = sigma / (Q : ℝ) →
      (p j).real (fun i => if (u j i : UnitAddCircle) ∈ I.carrier then 1 else 0) ≤ 24 / (Q : ℝ)) :
    (FiniteLaw.independent p).real (fun v => cellCubeNorm Q table offset
      (fun j => (u j (v j) : UnitAddCircle))) ≤
        (24 / sigma) ^ a * Automata.functionWindowCorrelation
          (volume : Measure UnitAddCircle)
          (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle) Q table offset) a +
            4 * s * 2 ^ a * a * sigma := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hdeltaone : sigma / (Q : ℝ) ≤ 1 := (div_le_iff₀ hQr).mpr (by nlinarith)
  have h := independent_cellCubeNorm_le_haar hQ table htable offset p u
    (div_pos hsigma hQr) hdeltaone hbound
  have hquot : ((24 : ℝ) / Q) / (sigma / Q) = 24 / sigma := by field_simp
  rw [hquot] at h
  convert h using 1 <;> field_simp <;> ring

end GelfondSarnak.Local
