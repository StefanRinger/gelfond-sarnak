module

public import GelfondSarnak.Local.UpperWindowStability

@[expose] public section

/-! # The common upper drawing return controls every retained base grid -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The stability scale for one actual base grid under the common drawing test. -/
def upperStabilityScale (m Q Qa : ℝ) : ℝ := max (2 * m * Qa / Q ^ 2) (1 / Qa)

/-- Paper: `b:sp-iteration`, a common drawing return gives a valid stability scale on every
comparable base grid. -/
theorem upperStabilityScale_bounds {m Q Qa base : ℝ} (hm : 0 ≤ m) (hQ : 0 < Q)
    (hQa : 0 < Qa) (hsmall : Qa ≤ Q) (hlarge : Q ≤ base * Qa) (hsize : 2 * m + base ≤ Q) :
    1 / Qa ≤ upperStabilityScale m Q Qa ∧
      2 * m / Q ^ 2 ≤ upperStabilityScale m Q Qa / Qa ∧
      upperStabilityScale m Q Qa ≤ (2 * m + base) / Q ∧
      upperStabilityScale m Q Qa ≤ 1 := by
  have hbase : 0 ≤ base := by nlinarith
  have hfirst : 2 * m * Qa / Q ^ 2 ≤ 2 * m / Q := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hQ) hQ).2
    nlinarith [mul_nonneg hm (sub_nonneg.2 hsmall)]
  have hsecond : 1 / Qa ≤ base / Q := (div_le_div_iff₀ hQa hQ).2 (by simpa using hlarge)
  have hbound : upperStabilityScale m Q Qa ≤ (2 * m + base) / Q := by
    apply max_le
    · exact hfirst.trans (div_le_div_of_nonneg_right (by linarith) hQ.le)
    · exact hsecond.trans (div_le_div_of_nonneg_right (by linarith) hQ.le)
  refine ⟨le_max_right _ _, ?_, hbound, hbound.trans ?_⟩
  · apply (le_div_iff₀ hQa).2
    simpa only [upperStabilityScale, div_mul_eq_mul_div] using le_max_left (2 * m * Qa / Q ^ 2) (1 / Qa)
  · exact (div_le_one hQ).2 hsize

/-- Paper: `b:sp-iteration`.
The literal affine upper windows on all base grids obey one frequency-independent `1/Q` pair bound
under the original common drawing support. -/
theorem upper_grid_window_stability {q Q Qa L B s m base : ℕ}
    (hQa : 4 ≤ Qa) (hsmall : Qa ≤ Q) (hlarge : Q ≤ base * Qa)
    (hsize : 2 * m + base ≤ Q) (hB : 0 < B) (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (w : ℕ → ℝ) (phase : ℤ → ℝ) (c v : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase y = c + v * (y : ℝ) + g.eval (y : ℝ) + n)
    (hg : ∀ y : ℝ, |y| ≤ 3 * L → |g.eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ 2 * m / (Q : ℝ) ^ 2) (parity : ℕ) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖conjugatePow parity (digitWindow q Qa w (phase ((t.val : ℤ) + r))) -
        conjugatePow parity (digitWindow q Qa w (phase ((t.val : ℤ) + b + r)))‖ ≤
          160 * ((s : ℝ) + 1) * (2 * m + base) / Q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQapos : (0 : ℝ) < Qa := by exact_mod_cast (show 0 < Qa by omega)
  have hscales := upperStabilityScale_bounds (m := (m : ℝ)) (base := (base : ℝ)) (by positivity) hQpos hQapos
    (by exact_mod_cast hsmall) (by exact_mod_cast hlarge) (by exact_mod_cast hsize)
  have hgridL : Qa ^ 6 * B ≤ L := (Nat.mul_le_mul_right B (Nat.pow_le_pow_left hsmall 6)).trans hL
  have hggrid (y : ℝ) (hy : |y| ≤ 3 * L) : |g.eval y| ≤ 1 / (Qa : ℝ) ^ 10 := by
    apply (hg y hy).trans
    exact one_div_le_one_div_of_le (pow_pos hQapos _) (pow_le_pow_left₀ hQapos.le (by exact_mod_cast hsmall) _)
  have hh := upper_window_stability_conjugate (q := q) hQa hB hgridL hs w phase c v g hgdeg hform hggrid
    r b hmargin hb hscales.1 hscales.2.2.2 (hreturn.trans hscales.2.1) parity
  exact hh.trans (by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hscales.2.2.1
      (show 0 ≤ 160 * ((s : ℝ) + 1) by positivity))

end GelfondSarnak.Local
