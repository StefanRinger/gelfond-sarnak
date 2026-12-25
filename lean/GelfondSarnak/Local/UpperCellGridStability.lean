module

public import GelfondSarnak.Local.UpperGridStability
public import GelfondSarnak.Local.UpperCellValueStability

@[expose] public section

/-! # Common upper drawing returns for the original finite cell tables

The numerical comparison between the common grid and each actual cell grid
is unchanged. Only entries of the cell table that can be read are bounded.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:sp-iteration and b:thm-window-transfer. The original common drawing return controls
an arbitrary bounded table on each actual grid, with the original pair error. -/
theorem upper_grid_cellValue_stability {Q Qa L B s m base : ℕ}
    (hQa : 4 ≤ Qa) (hsmall : Qa ≤ Q) (hlarge : Q ≤ base * Qa)
    (hsize : 2 * m + base ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (table : ℕ → ℂ) (hbound : ∀ v, v < Qa → ‖table v‖ ≤ 1)
    (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ 2 * m / (Q : ℝ) ^ 2) (parity : ℕ) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖conjugatePow parity (table (windowReadout Qa (phase ((t.val : ℤ) + r)))) -
        conjugatePow parity (table (windowReadout Qa (phase ((t.val : ℤ) + b + r))))‖ ≤
          160 * ((s : ℝ) + 1) * (2 * m + base) / Q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQapos : (0 : ℝ) < Qa := by exact_mod_cast (show 0 < Qa by omega)
  have hscales := upperStabilityScale_bounds (m := (m : ℝ)) (base := (base : ℝ))
    (by positivity) hQpos hQapos (by exact_mod_cast hsmall)
    (by exact_mod_cast hlarge) (by exact_mod_cast hsize)
  have hgridL : Qa ^ 6 * B ≤ L :=
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_left hsmall 6)).trans hL
  have hggrid (y : ℝ) (hy : |y| ≤ 3 * L) : |g.eval y| ≤ 1 / (Qa : ℝ) ^ 10 := by
    apply (hg y hy).trans
    exact one_div_le_one_div_of_le (pow_pos hQapos _)
      (pow_le_pow_left₀ hQapos.le (by exact_mod_cast hsmall) _)
  have hh := upper_cellValue_stability_conjugate hQa hB hgridL hs table hbound
    phase c v g hgdeg hform hggrid r b hmargin hb hscales.1 hscales.2.2.2
    (hreturn.trans hscales.2.1) parity
  exact hh.trans (by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hscales.2.2.1
      (show 0 ≤ 160 * ((s : ℝ) + 1) by positivity))

end GelfondSarnak.Local
