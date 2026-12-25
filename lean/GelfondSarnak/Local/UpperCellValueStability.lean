module

public import GelfondSarnak.Local.CellValueBounds
public import GelfondSarnak.Local.CubeCancellation

@[expose] public section

/-! # Upper stability for bounded values on the original finite cells

The original integer-affine form, remainder bounds, translated intervals,
and boundary margin are unchanged. Only the actual cell entries are bounded.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:sp-aff and b:thm-window-transfer. Integer terms disappear from the actual
readout of any cell table, without a digit-weight representation. -/
theorem cellValue_integer_affine {Q : ℕ} (table : ℕ → ℂ)
    (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (y : ℤ)
    (hform : ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n) :
    table (windowReadout Q (phase y)) =
      table (windowReadout Q ((Stability.perturbedAffine c v g).eval (y : ℝ))) := by
  obtain ⟨n, hn⟩ := hform
  rw [hn, windowReadout_add_int, Stability.eval_perturbedAffine]

/-- Paper: a:grid-stability, b:sp-iteration and b:thm-window-transfer. The original integer phase
inherits the bounded-cell stability estimate on every original translated interval, with the
unchanged error constant and the unchanged boundary margin. -/
theorem upper_cellValue_stability_average {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1)
    (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖table (windowReadout Q (phase ((t.val : ℤ) + r))) -
        table (windowReadout Q (phase ((t.val : ℤ) + b + r)))‖ ≤
          160 * ((s : ℝ) + 1) * σ := by
  have hgr : ∀ y ∈ Set.Icc (-(B : ℝ) + (r : ℝ)) ((L : ℝ) + B + r),
      |g.eval y| ≤ 1 / (Q : ℝ) ^ 10 := by
    intro y hy
    obtain ⟨hylo, hyhi⟩ := hy
    apply hg
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le (r : ℝ), le_abs_self (r : ℝ),
      show (0 : ℝ) ≤ L by positivity]
  have hpoint (t : Fin L) (d : ℤ) (hd : |(d : ℝ)| ≤ B) :
      |(((t.val : ℤ) + d + r : ℤ) : ℝ)| ≤ 3 * L := by
    have ht : (t.val : ℝ) ≤ L := by exact_mod_cast t.isLt.le
    simp only [Int.cast_add, Int.cast_natCast]
    calc
      |(t.val : ℝ) + d + r| ≤ |(t.val : ℝ) + d| + |(r : ℝ)| := abs_add_le _ _
      _ ≤ ((t.val : ℝ) + |(d : ℝ)|) + |(r : ℝ)| :=
        add_le_add (by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ t.val by positivity)]
          using abs_add_le (t.val : ℝ) (d : ℝ)) (le_refl _)
      _ ≤ 3 * L := by nlinarith [show (0 : ℝ) ≤ L by positivity]
  have ht := cellValue_stability_average hQ hB hL hs table hbound c v (r : ℝ)
    g hgdeg hσ hσone b hb hreturn hgr
  convert ht using 1
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have hzero := hpoint t 0 (by simpa using show (0 : ℝ) ≤ B by positivity)
  simp only [add_zero] at hzero
  rw [cellValue_integer_affine table phase c v g _ (hform _ hzero),
    cellValue_integer_affine table phase c v g _ (hform _ (hpoint t b hb))]
  simp only [Int.cast_add, Int.cast_natCast]

/-- Paper: b:sp-iteration and b:thm-window-transfer. Every conjugated upper cell factor has
the same original pair error, with no modulus-one assumption on its table. -/
theorem upper_cellValue_stability_conjugate {Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Q → ‖table v‖ ≤ 1)
    (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q) (parity : ℕ) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖conjugatePow parity (table (windowReadout Q (phase ((t.val : ℤ) + r)))) -
        conjugatePow parity (table (windowReadout Q (phase ((t.val : ℤ) + b + r))))‖ ≤
          160 * ((s : ℝ) + 1) * σ := by
  simp only [norm_conjugatePow_sub]
  exact upper_cellValue_stability_average hQ hB hL hs table hbound phase c v g
    hgdeg hform hg r b hmargin hb hσ hσone hreturn

end GelfondSarnak.Local
