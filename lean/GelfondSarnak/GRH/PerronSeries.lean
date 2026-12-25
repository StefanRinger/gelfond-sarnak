import GelfondSarnak.GRH.PerronInversion
import Mathlib.NumberTheory.LSeries.Basic

/-!
# Triangular Perron calculus

Adapted from the public `LambertDigits` project, Apache-2.0; see `THIRD_PARTY.md`.
Every theorem is generic in the Dirichlet series or in the positive scale.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

open Complex MeasureTheory
open scoped BigOperators

/-- Paper: a:grh-progression. A generic triangular Perron identity. -/
lemma perron_term_kernel (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * perronKernel x s =
      a n * perronKernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold perronKernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring

/-- Paper: a:grh-progression. A generic triangular Perron identity. -/
lemma perron_term_integrable (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      perronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [perron_term_kernel a hn hx]
    exact (perronKernel_integrable (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)

/-- Paper: a:grh-progression. A generic triangular Perron identity. -/
lemma perron_term_norm (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      perronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖perronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  congr 1
  simp [LSeries.norm_term_eq]

/-- Paper: a:grh-progression. A generic triangular Perron identity. -/
theorem perron_series_interchange (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    normalizedVerticalIntegral (fun s => LSeries a s * perronKernel x s) σ =
      ∑' n : ℕ, normalizedVerticalIntegral
        (fun s => LSeries.term a s n * perronKernel x s) σ := by
  have hi := perronKernel_integrable hx hσ
  have hterms := fun n => perron_term_integrable a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        perronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [perron_term_norm, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [normalizedVerticalIntegral, verticalIntegral, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm

/-- Paper: a:grh-progression. A generic triangular Perron identity. -/
lemma perron_term_value (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (hxn : x ≠ (n : ℝ)) :
    normalizedVerticalIntegral (fun s => LSeries.term a s n * perronKernel x s) σ =
      if (n : ℝ) < x then a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) else 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * perronKernel x s) =
      fun s => a n * perronKernel (x / (n : ℝ)) s := by
    funext s
    exact perron_term_kernel a hn hx s
  rw [hk]
  have hconst : normalizedVerticalIntegral (fun s => a n * perronKernel (x / (n : ℝ)) s) σ =
      a n * normalizedVerticalIntegral (perronKernel (x / (n : ℝ))) σ := by
    simp only [normalizedVerticalIntegral, verticalIntegral, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst]
  by_cases hnlt : (n : ℝ) < x
  · rw [ite_eq_left hnlt]
    have hp := perron_gt_one ((one_lt_div hn').mpr hnlt) hσ
    change normalizedVerticalIntegral (perronKernel (x / (n : ℝ))) σ = _ at hp
    rw [hp]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hnlt]
    have hlt : x < (n : ℝ) := lt_of_le_of_ne (le_of_not_gt hnlt) hxn
    have hp := perron_lt_one (div_pos hx hn') ((div_lt_one hn').mpr hlt) hσ
    change normalizedVerticalIntegral (perronKernel (x / (n : ℝ))) σ = 0 at hp
    rw [hp, mul_zero]

end GelfondSarnak.GRH
