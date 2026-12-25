import GelfondSarnak.Automata.FunctionCubes

/-!
# Unit-modulus expansion of ordinary cell tables

This is the first algebraic step in the window substitution rule. The
two coefficients are constant, positive, and have total mass one.
Retained centered factors need not undergo this expansion.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

/-- Paper: b:thm-window-transfer. Every bounded complex cell value
is the arithmetic mean of two unit-modulus values, including zero. -/
theorem exists_unitModulus_pair (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ z = (u + v) / 2 := by
  by_cases hzero : z = 0
  · subst z
    exact ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  let r : ℝ := ‖z‖
  let t : ℝ := Real.sqrt (1 - r ^ 2)
  let w : ℂ := z / (r : ℂ)
  have hr : 0 < r := norm_pos_iff.mpr hzero
  have hr1 : r ≤ 1 := hz
  have ht : t ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : ‖w‖ = 1 := by
    dsimp [w, r]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hzero)]
  have hplus : ‖(r : ℂ) + (t : ℂ) * Complex.I‖ = 1 := by
    have hs := Complex.sq_norm ((r : ℂ) + (t : ℂ) * Complex.I)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add] at hs
    nlinarith [norm_nonneg ((r : ℂ) + (t : ℂ) * Complex.I)]
  have hminus : ‖(r : ℂ) - (t : ℂ) * Complex.I‖ = 1 := by
    have hs := Complex.sq_norm ((r : ℂ) - (t : ℂ) * Complex.I)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      Complex.sub_im, Complex.mul_im, mul_one, zero_sub] at hs
    nlinarith [norm_nonneg ((r : ℂ) - (t : ℂ) * Complex.I)]
  refine ⟨w * ((r : ℂ) + (t : ℂ) * Complex.I),
    w * ((r : ℂ) - (t : ℂ) * Complex.I), ?_, ?_, ?_⟩
  · rw [norm_mul, hw, hplus, one_mul]
  · rw [norm_mul, hw, hminus, one_mul]
  · calc
      z = w * (r : ℂ) := (div_mul_cancel₀ z hrc).symm
      _ = _ := by ring

/-- Paper: b:thm-window-transfer. A whole cell table admits the
same two constant coefficients simultaneously at every cell. The new
tables depend only on the original cell index. -/
theorem exists_unitModulus_tables {ι : Type*} (table : ι → ℂ)
    (hbound : ∀ i, ‖table i‖ ≤ 1) :
    ∃ first second : ι → ℂ,
      (∀ i, ‖first i‖ = 1) ∧ (∀ i, ‖second i‖ = 1) ∧
        ∀ i, table i = (first i + second i) / 2 := by
  choose first second hfirst hsecond hmean using
    (fun i => exists_unitModulus_pair (table i) (hbound i))
  exact ⟨first, second, hfirst, hsecond, hmean⟩

/-- Paper: b:thm-window-transfer. Expanding ordinary factors
introduces only a finite external choice and one constant coefficient.
No additional factor or label is introduced. -/
theorem prod_unitModulus_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (first second : ι → ℂ) :
    (∏ i, (first i + second i) / 2) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ choice : ι → Bool, ∏ i, if choice i then first i else second i := by
  have hsum : (∏ i, (first i + second i)) =
      ∑ choice : ι → Bool, ∏ i, if choice i then first i else second i := by
    simpa [Fintype.sum_bool] using
      (Fintype.prod_sum (fun i (b : Bool) => if b then first i else second i))
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- Paper: b:thm-window-transfer. The constant coefficients in
the finite ordinary-factor expansion have total absolute mass one. -/
theorem unitModulus_expansion_mass {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ _choice : ι → Bool, ‖((2 : ℂ) ^ Fintype.card ι)⁻¹‖) = 1 := by
  simp [nsmul_eq_mul, norm_inv, norm_pow]

end
end GelfondSarnak.Automata
