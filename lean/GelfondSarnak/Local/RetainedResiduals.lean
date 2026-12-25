module

public import GelfondSarnak.Local.CubePerturbation
public import GelfondSarnak.Local.RetainedHaar

@[expose] public section

/-! # The retained residual polynomials are removed before Haar replacement -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
Point-dependent residuals at every retained vertex cost the original
linear boundary error, uniformly in all retained offsets and weights. -/
theorem interval_retained_residual_error {a s Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (x v : ℝ) (A : ℤ)
    (b : Fin a → ℤ) (residual : Fin s → ℤ → ℝ) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (hresidual : ∀ j n (ω : Finset (Fin a)),
      |residual j (A + (n : Fin L).val + ∑ i ∈ ω, b i)| ≤ δ)
    (hdisc : ∀ I : ArcSet,
      |(L : ℝ)⁻¹ * ∑ n : Fin L,
        (if ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) - I.length| ≤ ε) :
    ‖intervalMean A L (complexCube
        (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j + residual j t)) b) -
      intervalMean A L (complexCube
        (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j)) b)‖ ≤
          (2 : ℝ) ^ a * s * (2 * Q * (2 * δ + ε)) := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let p := FiniteLaw.uniform (Fin L)
  let u (n : Fin L) : UnitAddCircle := ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)
  have hdu : ∀ I : ArcSet, |p.real (fun n => if u n ∈ I.carrier then 1 else 0) - I.length| ≤ ε := by
    intro I
    simpa only [p, u, FiniteLaw.uniform_real, Fintype.card_fin] using hdisc I
  have herror (ω : Finset (Fin a)) (j : Fin s) :
      p.real (fun n =>
        ‖digitWindow q Q (w j) (x + v * ((A + n.val + ∑ i ∈ ω, b i : ℤ) : ℝ) + c j +
            residual j (A + n.val + ∑ i ∈ ω, b i)) -
          digitWindow q Q (w j) (x + v * ((A + n.val + ∑ i ∈ ω, b i : ℤ) : ℝ) + c j)‖) ≤
        2 * Q * (2 * δ + ε) := by
    let offset := v * ((∑ i ∈ ω, b i : ℤ) : ℝ) + c j
    have hshift := finite_discrepancy_translate p u offset hdu
    have h := expected_norm_window_residual_le p (fun n => u n + (offset : UnitAddCircle))
      hQ q (w j) (fun n => residual j (A + n.val + ∑ i ∈ ω, b i)) hδ hhalf
      (fun n => hresidual j n ω) (fun I => by
        have hi := (abs_le.mp (hshift I)).2
        linarith)
    have heq (n : Fin L) : u n + (offset : UnitAddCircle) =
        ((x + v * ((A + n.val + ∑ i ∈ ω, b i : ℤ) : ℝ) + c j : ℝ) : UnitAddCircle) := by
      dsimp [u, offset]
      rw [← AddCircle.coe_add]
      apply congrArg (fun z : ℝ => (z : UnitAddCircle))
      push_cast
      ring
    simpa only [heq, ← AddCircle.coe_add, circleWindow_coe, norm_sub_rev] using h
  have hcube := expected_product_cube_sub_le p (Finset.univ : Finset (Fin s))
    (fun j _ t => digitWindow q Q (w j) (x + v * (t : ℝ) + c j + residual j t))
    (fun j _ t => digitWindow q Q (w j) (x + v * (t : ℝ) + c j))
    (fun _ _ _ _ => (norm_digitWindow ..).le) (fun _ _ _ _ => (norm_digitWindow ..).le)
    (fun _ => b) (fun n => A + n.val) (fun _ => 2 * Q * (2 * δ + ε))
    (fun ω j _ => herror ω j)
  have hmean := norm_intervalMean_sub_le hL A
    (complexCube (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j + residual j t)) b)
    (complexCube (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j)) b)
  apply hmean.trans
  simpa only [p, FiniteLaw.uniform_real, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_assoc] using hcube

/-- Paper: lower elimination in b:local-window.
The original retained product, including all small residuals, is bounded
by the exact Haar cube at fixed offsets and fixed draws. -/
theorem interval_retained_residual_le_haar {a s Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (x v : ℝ) (A : ℤ)
    (b : Fin a → ℤ) (residual : Fin s → ℤ → ℝ) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hε : 0 ≤ ε)
    (hresidual : ∀ j n (ω : Finset (Fin a)),
      |residual j (A + (n : Fin L).val + ∑ i ∈ ω, b i)| ≤ δ)
    (hdisc : ∀ I : ArcSet,
      |(L : ℝ)⁻¹ * ∑ n : Fin L,
        (if ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) - I.length| ≤ ε) :
    ‖intervalMean A L (complexCube
      (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j + residual j t)) b)‖ ≤
        circleCubeNorm q Q w c (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + (s : ℝ) * 2 ^ a * Q) * ε +
            (2 : ℝ) ^ a * s * (2 * Q * (2 * δ + ε)) := by
  have herr := interval_retained_residual_error hQ hL q w c x v A b residual hδ hhalf hresidual hdisc
  have hhaar := interval_retained_cube_le_haar hQ hL q w c x v A b hε hdisc
  have hn := norm_le_norm_add_norm_sub
    (intervalMean A L (complexCube (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j)) b))
    (intervalMean A L (complexCube (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j + residual j t)) b))
  rw [norm_sub_rev] at hn
  linarith

end GelfondSarnak.Local
