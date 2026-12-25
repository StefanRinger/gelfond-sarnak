module

public import GelfondSarnak.Local.LowerScales
public import GelfondSarnak.Local.CubeWindows

@[expose] public section

/-! # The prescribed lower-window return cancels an actual affine factor -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: lower elimination in b:local-window.
The original short-return condition, the exact max-grid tolerance, and
the original real residual bound give every required cube-pair estimate. -/
theorem lower_affine_window_pair {a B L d Q R : ℕ} (hR : 4 ≤ R) (hRQ : R ≤ Q)
    (hB : 0 < B) (hL : R ^ 6 * B ≤ L) (hsize : (a + 1) * B ≤ L) (hd : 1 ≤ d)
    (q : ℕ) (w : ℕ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ d)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσone : σ ≤ 1) (b : Fin a → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ B) (i : Fin a)
    (hreturn : circleNorm ((b i : ℝ) * v) ≤ σ / Q)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (ω : Finset (Fin a)) :
    (L : ℝ)⁻¹ * ∑ n : Fin L,
      ‖digitWindow q R w ((Stability.perturbedAffine c v g).eval
          (((n.val : ℤ) + ∑ j ∈ ω, b j : ℤ) : ℝ)) -
        digitWindow q R w ((Stability.perturbedAffine c v g).eval
          (((n.val : ℤ) + ∑ j ∈ ω, b j + b i : ℤ) : ℝ))‖ ≤
            160 * ((d : ℝ) + 1) * lowerGridTolerance Q R σ := by
  let r : ℝ := ((∑ j ∈ ω, b j : ℤ) : ℝ)
  have hr : |r| ≤ (a : ℝ) * B := by
    dsimp only [r]
    rw [Int.cast_sum]
    exact cube_subset_shift_le (fun j => (b j : ℝ)) (Nat.cast_nonneg B) hb ω
  have htol := lowerGridTolerance_bounds (by omega : 0 < R) hRQ hσ hσone
  have hsmall : ∀ y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r),
      |g.eval y| ≤ 1 / (R : ℝ) ^ 10 := by
    intro y hy
    exact (hg y (enlarged_stability_range hsize hr hy)).trans
      (inverse_tenth_power_mono (by omega : 0 < R) hRQ)
  have h := window_stability_average hR hB hL hd w c v r g hgdeg htol.1 htol.2.1
    (b i) (hb i) (hreturn.trans htol.2.2) hsmall (q := q)
  have harg (n : Fin L) : (((n.val : ℤ) + ∑ j ∈ ω, b j : ℤ) : ℝ) = (n.val : ℝ) + r := by
    dsimp only [r]
    push_cast
    rfl
  have harg' (n : Fin L) : (((n.val : ℤ) + ∑ j ∈ ω, b j + b i : ℤ) : ℝ) =
      (n.val : ℝ) + (b i : ℝ) + r := by
    dsimp only [r]
    push_cast
    ring
  simpa only [harg, harg'] using h

end GelfondSarnak.Local
