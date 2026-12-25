module

public import GelfondSarnak.Local.CubeAverages
public import GelfondSarnak.Probability.PiDifferencing

@[expose] public section

/-! # Factor removal in the original coordinate-product drawing law -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: upper and lower elimination in b:local-window.
The original interval pair estimates remove all assigned factors at fixed draws. -/
theorem interval_cube_removal_error {a L : ℕ} (hL : 0 < L) (A : ℤ)
    {ι : Type*} (s : Finset ι) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ = 1)
    (V : ι → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1)
    (b : Fin a → ℤ) (direction : ι → Fin a) (ε : ι → ℝ)
    (hpair : ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
      (L : ℝ)⁻¹ * ∑ n : Fin L,
        ‖V i (A + n.val + ∑ j ∈ ω, b j) -
          V i (A + n.val + ∑ j ∈ ω, b j + b (direction i))‖ ≤ ε i) :
    ‖intervalMean A L (complexCube (fun x => R x * ∏ i ∈ s, V i x) b) -
      intervalMean A L (complexCube R b)‖ ≤
        ∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hcancel := expected_cube_factor_cancellation (FiniteLaw.uniform (Fin L)) s
    (fun _ => R) (fun _ => hR) (fun i _ => V i) (fun i hi _ => hV i hi)
    (fun _ => b) (fun n => A + n.val) direction ε
    (by intro i hi ω hω; simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hpair i hi ω hω)
  exact (norm_intervalMean_sub_le hL A _ _).trans (by
    simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hcancel)

/-- Paper: lower elimination in b:local-window.
The complete original independent family gives the factor-removal bound,
retaining both interval endpoint errors and zero-weight samples correctly. -/
theorem independent_vanDerCorput_remove_factors {a B L : ℕ} (ha : 0 < a) (hL : 0 < L)
    (p : Fin a → FiniteLaw (Fin B)) (A : ℤ)
    {ι : Type*} (s : Finset ι) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ = 1)
    (V : ι → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1)
    (direction : ι → Fin a) (ε : ι → ℝ)
    (hpair : ∀ v : Fin a → Fin B × Fin B,
      (FiniteLaw.independent (fun j => (p j).prod (p j))).weight v ≠ 0 →
      ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
        (L : ℝ)⁻¹ * ∑ n : Fin L,
          ‖V i (A + n.val + ∑ j ∈ ω, drawDifference (v j)) -
            V i (A + n.val + ∑ j ∈ ω, drawDifference (v j) + drawDifference (v (direction i)))‖ ≤ ε i) :
    ‖intervalMean A L (fun x => R x * ∏ i ∈ s, V i x)‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => ‖intervalMean A L (complexCube R (fun j => drawDifference (v j)))‖) +
          (∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i) + vdError a B L := by
  let F (x : ℤ) := R x * ∏ i ∈ s, V i x
  let C := ∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i
  have hF (y : ℤ) : ‖F y‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, hR y, one_mul, norm_prod]
    exact (Finset.prod_eq_one (fun i hi => hV i hi y)).le
  have hstep := interval_vanDerCorput_independent ha hL p A F hF
  have hpoint (v : Fin a → Fin B × Fin B)
      (hv : (FiniteLaw.independent (fun j => (p j).prod (p j))).weight v ≠ 0) :
      ‖intervalMean A L (complexCube F (fun j => drawDifference (v j)))‖ ≤
        ‖intervalMean A L (complexCube R (fun j => drawDifference (v j)))‖ + C := by
    have herr := interval_cube_removal_error hL A s R hR V hV _ direction ε (hpair v hv)
    have hn := norm_le_norm_add_norm_sub
      (intervalMean A L (complexCube R (fun j => drawDifference (v j))))
      (intervalMean A L (complexCube F (fun j => drawDifference (v j))))
    rw [norm_sub_rev] at hn
    dsimp only [F, C] at *
    linarith
  have hav := (FiniteLaw.independent (fun j => (p j).prod (p j))).real_mono_on_support hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  dsimp only [C] at hav
  linarith

end GelfondSarnak.Local
