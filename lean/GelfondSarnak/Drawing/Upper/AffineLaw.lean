module

public import GelfondSarnak.Drawing.Upper.AffineBudgets

@[expose] public section

/-! # One affine upper law simultaneously gives cancellation support and target equidistribution -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical
open scoped BigOperators

/-- Paper: b:sp-upperdraw. The genuine one-tent law has the same exact linear Fourier domination as
the tensor construction. -/
theorem normalized_singleTent_fourier_bound {B : ℕ} (hB : 0 < B) {rho : ℝ}
    (hrho : 0 < rho) (hrhoHalf : rho ≤ 1 / 2) (v : ℝ) (u : UnitAddCircle)
    (hw : ∀ p : Fin B, 0 ≤ singleTentWeight rho v u p)
    (hmean : rho ≤ weightMean (B := B) (singleTentWeight rho v u))
    (hpos : 0 < ∑ p : Fin B, singleTentWeight rho v u p) (f : Fin B → ℂ) :
    ‖(normalizedLaw (singleTentWeight rho v u) hw hpos).complex f‖ ≤ rho⁻¹ * linearPeak f := by
  have hwgt : tentWeight rho (fun _ : Fin 1 => v) (fun _ => u) = (singleTentWeight rho v u : Fin B → ℝ) := by
    funext p
    simp [tentWeight, singleTentWeight]
  have hmean' : rho ^ 1 ≤ weightMean (B := B) (tentWeight rho (fun _ : Fin 1 => v) (fun _ => u)) := by
    simpa only [hwgt, pow_one] using hmean
  have hpos' : 0 < ∑ p : Fin B, tentWeight rho (fun _ : Fin 1 => v) (fun _ => u) p := by
    simpa only [hwgt] using hpos
  have hh := normalized_tentWeight_fourier_bound hB hrho hrhoHalf (fun _ : Fin 1 => v)
    (fun _ => u) hmean' hpos' f
  simpa only [hwgt, pow_one] using hh

/-- Paper: b:sp-inherit. The original affine root tests select one actual upper law before every
target constant term and every arc, with its support, Fourier domination and fourth-power image
discrepancy all valid together. -/
theorem affine_upper_draw {Q B : ℕ} (hQ : 4 ≤ Q)
    (hB : (Q : ℝ) ^ 200 ≤ (B : ℝ)) (v v₀ : ℝ) (tests : AffineUpperTests Q v v₀) :
    ∃ law : FiniteLaw (Fin B),
      (∀ p p' : Fin B, 0 < law.weight p → 0 < law.weight p' →
        circleNorm (((p.val : ℝ) - p'.val) * v) ≤ 2 / (Q : ℝ) ^ 2) ∧
      (∀ f, ‖law.complex f‖ ≤ (Q : ℝ) ^ 2 * linearPeak f) ∧
      (∀ constant : ℝ, ∀ arc : ArcSet,
        |law.real (fun p => if ((((p.val : ℝ) * v₀ + constant : ℝ) : UnitAddCircle)) ∈ arc.carrier then 1 else 0) - arc.length| ≤
          5 * (Q : ℝ) ^ (-(4 : ℝ))) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hBpos : 0 < B := by exact_mod_cast (pow_pos hQpos 200).trans_le hB
  letI : NeZero B := ⟨hBpos.ne'⟩
  let rho : ℝ := ((Q : ℝ) ^ 2)⁻¹
  have hrho : 0 < rho := by dsimp only [rho]; positivity
  have hrhoHalf : rho ≤ 1 / 2 := by
    simpa only [upperRadius, pow_zero, inv_one, mul_one] using
      upperRadius_le_half (show 2 ≤ Q by omega) (U := (1 : ℝ)) le_rfl 0
  obtain ⟨u, hmean⟩ := exists_tentCentre hBpos hrho hrhoHalf v
  have hw : ∀ p : Fin B, 0 ≤ singleTentWeight rho v u p := fun p => Fourier.circleTent_nonneg _ _
  have hpos : 0 < ∑ p : Fin B, singleTentWeight rho v u p :=
    (weightMean_pos_iff hBpos _).mp (hrho.trans_le hmean)
  let law := normalizedLaw (singleTentWeight rho v u) hw hpos
  refine ⟨law, ?_, ?_, ?_⟩
  · intro p p' hp hp'
    have hpw := ((normalizedLaw_weight_pos_iff _ _ _ p).mp hp).ne'
    have hpw' := ((normalizedLaw_weight_pos_iff _ _ _ p').mp hp').ne'
    simpa only [rho, div_eq_mul_inv] using singleTentWeight_support hrho v u p p' hpw hpw'
  · intro f
    simpa only [rho, inv_inv] using normalized_singleTent_fourier_bound hBpos hrho hrhoHalf v u hw hmean hpos f
  · intro constant arc
    apply (finiteLaw_arc_discrepancy law
      (fun p => ((((p.val : ℝ) * v₀ + constant : ℝ) : UnitAddCircle)))
      (show 0 < Q ^ 8 by positivity) arc (show 0 ≤ 3 / (Q : ℝ) ^ 26 by positivity) ?_).trans
      (affine_upper_arc_budget (by omega))
    intro l hl hlQ
    rw [norm_affine_fourier_shift]
    exact (upper_affine_tent_fourier (by omega) hrho hrhoHalf u tests hw hpos hmean l hl hlQ).trans
      (affine_upper_fourier_budget (by omega) hB)

end GelfondSarnak.Drawing
