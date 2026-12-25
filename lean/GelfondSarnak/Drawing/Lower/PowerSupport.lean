module

public import GelfondSarnak.Selection.MultiplicationBounds
public import GelfondSarnak.Drawing.Upper.Support

@[expose] public section

/-! # The actual support arc of the single-tent lower draw -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical Fourier
open scoped BigOperators

/-- The canonical real lift of the chosen tent centre. -/
def lowerCentreLift (u : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u).val

/-- Paper: `b:sp-lowerdraw`, the chosen centre lift represents the actual circle centre. -/
theorem lowerCentreLift_coe (u : UnitAddCircle) : ((lowerCentreLift u : ℝ) : UnitAddCircle) = u :=
  AddCircle.coe_equivIco

/-- The closed arc that contains the complete single-tent support. -/
def lowerSupportArc (rho : ℝ) (hrho : 0 ≤ rho) (hhalf : rho ≤ 1 / 2)
    (u : UnitAddCircle) : ArcSet :=
  (CircleArc.mk (lowerCentreLift u - rho) (2 * rho) (by positivity) (by linarith)).closedHull

/-- Paper: `b:sp-lowerdraw`, the support arc has exactly the required length `2rho`. -/
theorem lowerSupportArc_length (rho : ℝ) (hrho : 0 ≤ rho) (hhalf : rho ≤ 1 / 2)
    (u : UnitAddCircle) : (lowerSupportArc rho hrho hhalf u).length = 2 * rho := rfl

/-- Paper: `b:sp-lowerdraw`, every nonzero single-tent value lies in the actual closed support arc.
-/
theorem mem_lowerSupportArc_of_tent_ne_zero {rho : ℝ} (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2)
    (u x : UnitAddCircle) (hx : circleTent rho (x - u) ≠ 0) :
    x ∈ (lowerSupportArc rho hrho.le hhalf u).carrier := by
  obtain ⟨xr, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hnorm := norm_lt_of_circleTent_ne_zero hrho _ hx
  have hreal : |xr - lowerCentreLift u - (round (xr - lowerCentreLift u) : ℝ)| < rho := by
    rw [← circleNorm_eq_abs_sub_round]
    simpa only [circleNorm, AddCircle.coe_sub, lowerCentreLift_coe] using hnorm
  let z : ℤ := round (xr - lowerCentreLift u)
  have hz : ((z : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
    exact ⟨z, by simp⟩
  refine ⟨xr - z, ?_, ?_⟩
  · change xr - z ∈ Set.Icc (lowerCentreLift u - rho) (lowerCentreLift u - rho + 2 * rho)
    have hb := abs_lt.1 hreal
    change -(rho) < xr - lowerCentreLift u - z ∧ xr - lowerCentreLift u - z < rho at hb
    constructor <;> linarith
  · simp only [AddCircle.coe_sub, hz, sub_zero]

/-- Paper: `b:sp-lowerdraw`, the normalized single-tent support is contained in the same fixed arc.
-/
theorem singleTentWeight_support_arc {W : ℕ} {rho : ℝ}
    (hrho : 0 < rho) (hhalf : rho ≤ 1 / 2) (v : ℝ) (u : UnitAddCircle) (p : Fin W)
    (hp : singleTentWeight rho v u p ≠ 0) :
    (((p.val : ℝ) * v : ℝ) : UnitAddCircle) ∈ (lowerSupportArc rho hrho.le hhalf u).carrier :=
  mem_lowerSupportArc_of_tent_ne_zero hrho hhalf u _ hp

/-- Paper: `b:sp-lowerdraw`, a power relation modulo one passes to every integer sample. -/
theorem sample_power_relation {R : ℕ} {v v0 : ℝ}
    (hrel : circleNorm (v - (R : ℝ) * v0) = 0) (p : ℕ) :
    (((p : ℝ) * v : ℝ) : UnitAddCircle) = R • (((p : ℝ) * v0 : ℝ) : UnitAddCircle) := by
  have hco : (v : UnitAddCircle) = R • (v0 : UnitAddCircle) := by
    have hh := (norm_eq_zero).1 hrel
    change ((v - (R : ℝ) * v0 : ℝ) : UnitAddCircle) = 0 at hh
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul] at hh
    exact sub_eq_zero.1 hh
  simp only [← nsmul_eq_mul, AddCircle.coe_nsmul, hco]
  simp only [smul_smul, Nat.mul_comm]

end GelfondSarnak.Drawing
