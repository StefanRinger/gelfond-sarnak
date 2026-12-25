module

public import GelfondSarnak.Local.StabilityAverage
public import GelfondSarnak.Local.CubeCancellation

@[expose] public section

/-! # Stability of the actual integer-affine upper windows -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: `b:sp-aff`, integer polynomial terms disappear from the actual digit window. -/
theorem digitWindow_integer_affine {q Q : ℕ} (w : ℕ → ℝ)
    (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (y : ℤ)
    (hform : ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n) :
    digitWindow q Q w (phase y) =
      digitWindow q Q w ((Stability.perturbedAffine c v g).eval (y : ℝ)) := by
  obtain ⟨n, hn⟩ := hform
  rw [hn, digitWindow_add_int, Stability.eval_perturbedAffine]

/-- Paper: `a:grid-stability`, `b:sp-iteration`.
The original integer phase inherits the real affine-window estimate on every translated interval
used by a cube face. -/
theorem upper_window_stability_average {q Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (w : ℕ → ℝ) (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖digitWindow q Q w (phase ((t.val : ℤ) + r)) -
        digitWindow q Q w (phase ((t.val : ℤ) + b + r))‖ ≤
          160 * ((s : ℝ) + 1) * σ := by
  have hgr : ∀ y ∈ Set.Icc (-(B : ℝ) + (r : ℝ)) ((L : ℝ) + B + r),
      |g.eval y| ≤ 1 / (Q : ℝ) ^ 10 := by
    intro y hy
    obtain ⟨hylo, hyhi⟩ := hy
    apply hg
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le (r : ℝ), le_abs_self (r : ℝ), show (0 : ℝ) ≤ L by positivity]
  have hpoint (t : Fin L) (d : ℤ) (hd : |(d : ℝ)| ≤ B) :
      |(((t.val : ℤ) + d + r : ℤ) : ℝ)| ≤ 3 * L := by
    have ht : (t.val : ℝ) ≤ L := by exact_mod_cast t.isLt.le
    simp only [Int.cast_add, Int.cast_natCast]
    calc
      |(t.val : ℝ) + d + r| ≤ |(t.val : ℝ) + d| + |(r : ℝ)| := abs_add_le _ _
      _ ≤ ((t.val : ℝ) + |(d : ℝ)|) + |(r : ℝ)| :=
        add_le_add (by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ t.val by positivity)] using abs_add_le (t.val : ℝ) (d : ℝ)) (le_refl _)
      _ ≤ 3 * L := by nlinarith [show (0 : ℝ) ≤ L by positivity]
  have ht := window_stability_average (q := q) hQ hB hL hs w c v (r : ℝ) g hgdeg hσ hσone b hb hreturn hgr
  convert ht using 1
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have hzero := hpoint t 0 (by simpa using show (0 : ℝ) ≤ B by positivity)
  simp only [add_zero] at hzero
  rw [digitWindow_integer_affine w phase c v g _ (hform _ hzero),
    digitWindow_integer_affine w phase c v g _ (hform _ (hpoint t b hb))]
  simp only [Int.cast_add, Int.cast_natCast]

/-- Paper: `b:sp-iteration`, conjugating an upper factor does not change its pair error. -/
theorem upper_window_stability_conjugate {q Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (w : ℕ → ℝ) (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q) (parity : ℕ) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖conjugatePow parity (digitWindow q Q w (phase ((t.val : ℤ) + r))) -
        conjugatePow parity (digitWindow q Q w (phase ((t.val : ℤ) + b + r)))‖ ≤
          160 * ((s : ℝ) + 1) * σ := by
  simp only [norm_conjugatePow_sub]
  exact upper_window_stability_average hQ hB hL hs w phase c v g hgdeg hform hg r b hmargin hb hσ hσone hreturn

end GelfondSarnak.Local
