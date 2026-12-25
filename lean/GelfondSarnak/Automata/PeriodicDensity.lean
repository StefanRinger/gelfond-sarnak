import GelfondSarnak.Automata.BlockMeans
import GelfondSarnak.Automata.LowResetWords
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! # The ordinary natural density of the actual periodic exception set -/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Filter
open scoped Classical BigOperators Topology

/-- The actual fraction of natural inputs below the cutoff satisfying a predicate. -/
def predicateDensity (p : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Finset.range N).filter p).card : ℝ) / N

/-- Paper: thm:automatic-prime. A periodic predicate has its ordinary
natural density, equal to the exact fraction in one complete period. -/
theorem periodic_predicate_density_tendsto (p : ℕ → Prop) (Q : ℕ) (hQ : 0 < Q)
    (hp : Function.Periodic p Q) :
    Tendsto (predicateDensity p) atTop (𝓝 (predicateDensity p Q)) := by
  let f : ℕ → ℂ := fun n => if p n then 1 else 0
  let c : ℂ := ((predicateDensity p Q : ℝ) : ℂ)
  have he (N : ℕ) : prefixMean f N = ((predicateDensity p N : ℝ) : ℂ) := by
    simp only [prefixMean, f, predicateDensity, Finset.sum_boole,
      Complex.ofReal_div, Complex.ofReal_natCast]
  have hblock (m : ℕ) : (∑ d ∈ Finset.range Q, f (Q * m + d)) =
      (((Finset.range Q).filter p).card : ℂ) := by
    calc
      _ = ∑ d ∈ Finset.range Q, f d := by
        apply Finset.sum_congr rfl
        intro d _
        have hperiod : p (Q * m + d) = p d := by
          simpa only [Nat.add_comm, Nat.mul_comm, Nat.cast_id] using hp.nat_mul m d
        simp only [f, hperiod]
      _ = _ := by simp only [f, Finset.sum_boole]
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hmean : Tendsto (prefixMean f) atTop (𝓝 c) := by
    refine tendsto_prefixMean_of_uniform_blocks f 1 (by norm_num) ?_ c ?_
    · intro n
      dsimp only [f]
      split_ifs <;> norm_num
    · intro ε hε
      refine ⟨Q, hQ, ?_⟩
      intro m
      rw [Finset.sum_sub_distrib, hblock]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, c,
        predicateDensity, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [mul_div_cancel₀ _ hQC, sub_self, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hε.le
  have hre := (Complex.continuous_re.tendsto c).comp hmean
  change Tendsto (fun N => (prefixMean f N).re) atTop (𝓝 c.re) at hre
  simpa only [he, c, Complex.ofReal_re] using hre

/-- Paper: thm:automatic-prime. Finite-period counting agrees with the
ordinary natural density for the polynomial exception predicate. -/
theorem polynomial_low_reset_natural_density {q r : ℕ} (hq : 0 < q)
    (P : Polynomial ℤ) (z : DigitBlock q r) (L : ℕ) :
    Tendsto (predicateDensity (fun n : ℕ => polynomialLowResetException hq P z L n))
      atTop (𝓝 (polynomialLowResetDensity hq P z L)) := by
  let p : ℕ → Prop := fun n => polynomialLowResetException hq P z L n
  have hp : Function.Periodic p (q ^ L) := by
    intro n
    simpa only [p, Nat.cast_add] using polynomialLowResetException_periodic hq P z L n
  have hc : Fintype.card {n : Fin (q ^ L) // p n.val} =
      ((Finset.range (q ^ L)).filter p).card := by
    let e : {n : Fin (q ^ L) // p n.val} ≃
        {n : ℕ // n ∈ (Finset.range (q ^ L)).filter p} :=
      { toFun := fun n => ⟨n.val.val, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr n.val.isLt, n.property⟩⟩
        invFun := fun n => ⟨⟨n.val, Finset.mem_range.mp (Finset.mem_filter.mp n.property).1⟩,
          (Finset.mem_filter.mp n.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hd : predicateDensity p (q ^ L) = polynomialLowResetDensity hq P z L := by
    unfold predicateDensity polynomialLowResetDensity
    rw [← hc]
    simp only [p, polynomialLowResetException, Int.cast_natCast, Nat.cast_pow]
  exact hd ▸ periodic_predicate_density_tendsto p (q ^ L) (pow_pos hq _) hp

end
end GelfondSarnak.Automata
