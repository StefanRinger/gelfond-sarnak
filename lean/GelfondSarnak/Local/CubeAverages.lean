module

public import GelfondSarnak.Local.CubeCancellation
public import GelfondSarnak.Probability.Support

@[expose] public section

/-! # Removing digit factors inside the original interval and drawing laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

theorem finiteLaw_real_finset_sum {ι κ : Type*} [Fintype ι]
    (p : FiniteLaw ι) (s : Finset κ) (f : κ → ι → ℝ) :
    p.real (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, p.real (f j) := by
  unfold FiniteLaw.real
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Paper: upper and lower elimination in b:local-window.
The pairwise stability bounds average under any original law. -/
theorem expected_cube_factor_cancellation {Ω ι : Type*} [Fintype Ω] {a : ℕ}
    (p : FiniteLaw Ω) (s : Finset ι) (R : Ω → ℤ → ℂ)
    (hR : ∀ x y, ‖R x y‖ = 1) (V : ι → Ω → ℤ → ℂ)
    (hV : ∀ i ∈ s, ∀ x y, ‖V i x y‖ = 1)
    (b : Ω → Fin a → ℤ) (y : Ω → ℤ) (direction : ι → Fin a)
    (ε : ι → ℝ)
    (hpair : ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
      p.real (fun x => ‖V i x (y x + ∑ j ∈ ω, b x j) -
        V i x (y x + ∑ j ∈ ω, b x j + b x (direction i))‖) ≤ ε i) :
    p.real (fun x => ‖complexCube (fun z => R x z * ∏ i ∈ s, V i x z) (b x) (y x) -
      complexCube (R x) (b x) (y x)‖) ≤
        ∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i := by
  apply (p.real_mono (fun x => cube_factor_cancellation s (R x) (hR x)
    (fun i => V i x) (fun i hi => hV i hi x) (b x) (y x) direction)).trans
  rw [finiteLaw_real_finset_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [finiteLaw_real_finset_sum]
  calc
    _ ≤ ∑ _ω ∈ cubeFace (direction i), ε i := Finset.sum_le_sum (fun ω hω => hpair i hi ω hω)
    _ = _ := by simp [cubeFace_card]

theorem norm_intervalMean_sub_le {L : ℕ} (hL : 0 < L) (A : ℤ) (f g : ℤ → ℂ) :
    ‖intervalMean A L f - intervalMean A L g‖ ≤
      (L : ℝ)⁻¹ * ∑ n : Fin L, ‖f (A + n.val) - g (A + n.val)‖ := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  rw [intervalMean_eq_uniform A hL, intervalMean_eq_uniform A hL,
    ← FiniteLaw.complex_sub]
  simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using
    (FiniteLaw.uniform (Fin L)).norm_complex_le (fun n => f (A + n.val) - g (A + n.val))

/-- Paper: b:sp-iteration and lower elimination in b:local-window.
One complete differencing step removes the assigned factors using only
their concrete original-interval pair errors. Zero-weight samples impose
no hypotheses. -/
theorem interval_vanDerCorput_remove_factors {B L : ℕ} (hL : 0 < L)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B))) (A : ℤ)
    {ι : Type*} (s : Finset ι) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ = 1)
    (V : ι → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1)
    (direction : ι → Fin (p :: ps).length) (ε : ι → ℝ)
    (hpair : ∀ t : DrawSamples B (p :: ps).length, (drawProductLaw (p :: ps)).weight t ≠ 0 →
      ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
        (L : ℝ)⁻¹ * ∑ n : Fin L,
          ‖V i (A + n.val + ∑ j ∈ ω, drawVector t j) -
            V i (A + n.val + ∑ j ∈ ω, drawVector t j + drawVector t (direction i))‖ ≤ ε i) :
    ‖intervalMean A L (fun x => R x * ∏ i ∈ s, V i x)‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => ‖intervalMean A L (complexCube R (drawVector t))‖) +
        (∑ i ∈ s, (2 : ℝ) ^ ((p :: ps).length - 1) * ε i) + vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let F (x : ℤ) := R x * ∏ i ∈ s, V i x
  let C := ∑ i ∈ s, (2 : ℝ) ^ ((p :: ps).length - 1) * ε i
  have hF (y : ℤ) : ‖F y‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, hR y, one_mul, norm_prod]
    exact (Finset.prod_eq_one (fun i hi => hV i hi y)).le
  have hstep := interval_vanDerCorput p ps A hL F hF
  have hpoint (t : DrawSamples B (p :: ps).length)
      (ht : (drawProductLaw (p :: ps)).weight t ≠ 0) :
      (intervalMean A L (drawCube t F)).re ≤
        ‖intervalMean A L (complexCube R (drawVector t))‖ + C := by
    have hcancel := expected_cube_factor_cancellation (FiniteLaw.uniform (Fin L)) s
      (fun _ => R) (fun _ => hR) (fun i _ => V i) (fun i hi _ => hV i hi)
      (fun _ => drawVector t) (fun n => A + n.val) direction ε
      (by intro i hi ω hω; simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hpair t ht i hi ω hω)
    have herr := (norm_intervalMean_sub_le hL A (complexCube F (drawVector t))
      (complexCube R (drawVector t))).trans (by
        simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hcancel)
    have hnorm := norm_le_norm_add_norm_sub
      (intervalMean A L (complexCube R (drawVector t)))
      (intervalMean A L (complexCube F (drawVector t)))
    rw [norm_sub_rev] at hnorm
    have heq : drawCube t F = complexCube F (drawVector t) := funext (drawCube_eq_complexCube t F)
    rw [heq]
    have hre := Complex.re_le_norm (intervalMean A L (complexCube F (drawVector t)))
    dsimp only [C]
    linarith
  have hav := (drawProductLaw (p :: ps)).real_mono_on_support hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  unfold drawnCubeMean at hstep
  rw [FiniteLaw.complex_re] at hstep
  dsimp only [C] at hav
  linarith

end GelfondSarnak.Local
