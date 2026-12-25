import GelfondSarnak.Automata.EntryLowReset

/-!
# Averaging the actual low-entry exception

The exceptional base sets are averaged over every increment vector.
The offset law is not conditioned or altered by the reset event.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- A complete finite mean loses at most its exceptional fraction and
the uniform bound valid at every nonexceptional point. -/
theorem norm_finiteMean_le_exception {J : Type*} [Fintype J] [Nonempty J]
    (f : J → ℂ) (bad : Finset J) {B : ℝ} (hB : 0 ≤ B)
    (hall : ∀ j, ‖f j‖ ≤ 1) (hgood : ∀ j, j ∉ bad → ‖f j‖ ≤ B) :
    ‖(Fintype.card J : ℂ)⁻¹ * ∑ j, f j‖ ≤
      (bad.card : ℝ) / (Fintype.card J : ℝ) + B := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hpoint (j : J) : ‖f j‖ ≤ (if j ∈ bad then (1 : ℝ) else 0) + B := by
    by_cases hj : j ∈ bad
    · simpa only [hj, ↓reduceIte] using (hall j).trans (by linarith)
    · simpa only [hj, ↓reduceIte, zero_add] using hgood j hj
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card J : ℝ)⁻¹ * ∑ j, ‖f j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (Fintype.card J : ℝ)⁻¹ *
        ∑ j, ((if j ∈ bad then (1 : ℝ) else 0) + B) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpoint j)
        (inv_nonneg.mpr hc.le)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Finset.univ_inter]
      field_simp

/-- The complete product-input exception has the same uniform base
fraction as every fixed increment vector. -/
theorem product_exception_fraction_le {B I : Type*} [Fintype B] [Nonempty B]
    [Fintype I] [Nonempty I] (bad : I → Finset B) {epsilon : ℝ}
    (hbad : ∀ i, ((bad i).card : ℝ) / (Fintype.card B : ℝ) ≤ epsilon) :
    (((Finset.univ.filter fun x : B × I => x.1 ∈ bad x.2).card : ℝ) /
      (Fintype.card (B × I) : ℝ)) ≤ epsilon := by
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hcard : ((Finset.univ.filter fun x : B × I => x.1 ∈ bad x.2).card : ℝ) =
      ∑ i : I, ((bad i).card : ℝ) := by
    calc
      _ = ∑ x : B × I, if x.1 ∈ bad x.2 then (1 : ℝ) else 0 := by simp
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp
  rw [hcard, Fintype.card_prod, Nat.cast_mul]
  apply (div_le_iff₀ (mul_pos hB hI)).mpr
  calc
    _ ≤ ∑ _i : I, epsilon * (Fintype.card B : ℝ) :=
      Finset.sum_le_sum fun i _ => (div_le_iff₀ hB).mp (hbad i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end GelfondSarnak.Automata
