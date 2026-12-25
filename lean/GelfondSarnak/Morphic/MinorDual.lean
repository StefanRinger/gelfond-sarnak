import GelfondSarnak.Morphic.MinorAnalysis

/-!
# Dualizing the absolute short averages

Paper, proof of Lemma d:short-projected, display (d:minor-short): "Dualize the absolute values.
Up to `O(H/Y)` the expression is `Y⁻¹∑_{n≤Y} f(n)e(αn)θ(n)` with `|θ| ≤ 1` and
`|θ(n+1) − θ(n)| ≤ 2/H`."

* `exists_dual_weight`: for every one-bounded `a`,
  `∑_{x=1}^{Y} |H⁻¹∑_{h=1}^{H} a(x+h)| ≤ |∑_{n=1}^{Y} a(n)θ(n)| + H` for a weight `θ` with
  `|θ| ≤ 1` and variation at most `2/H`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open scoped ComplexConjugate

/-- The unimodular rotation of a complex number to its absolute value. -/
def rotUnit (z : ℂ) : ℂ := if z = 0 then 0 else conj z / (‖z‖ : ℂ)

theorem rotUnit_mul (z : ℂ) : rotUnit z * z = (‖z‖ : ℂ) := by
  unfold rotUnit
  split_ifs with h
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one]

theorem norm_rotUnit_le (z : ℂ) : ‖rotUnit z‖ ≤ 1 := by
  unfold rotUnit
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr h)]

/-- Paper: d:short-projected (d:minor-short). Dualization of the absolute values. -/
theorem exists_dual_weight (H Y : ℕ) (hH : 1 ≤ H) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∃ θ : ℕ → ℂ, (∀ n, ‖θ n‖ ≤ 1) ∧ (∀ n, ‖θ (n + 1) - θ n‖ ≤ 2 / H) ∧
      ∑ x ∈ Finset.Icc 1 Y, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a (x + h)‖ ≤
        ‖∑ n ∈ Finset.Icc 1 Y, a n * θ n‖ + H := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  set S : ℕ → ℂ := fun x => (H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a (x + h) with hS
  set u : ℕ → ℂ := fun x => rotUnit (S x) with hu
  set θ : ℕ → ℂ := fun n => (H : ℂ)⁻¹ *
    ∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0 with hθ
  refine ⟨θ, ?_, ?_, ?_⟩
  · -- `|θ| ≤ 1`
    intro n
    have hcount : ((Finset.Icc 1 Y).filter (fun x => x < n ∧ n ≤ x + H)).card ≤ H := by
      calc ((Finset.Icc 1 Y).filter (fun x => x < n ∧ n ≤ x + H)).card
          ≤ (Finset.Ico (n - H) n).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter] at hx
            simp only [Finset.mem_Ico]
            omega
        _ ≤ H := by rw [Nat.card_Ico]; omega
    have hsum : ‖∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0‖ ≤ H := by
      calc ‖∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0‖
          ≤ ∑ x ∈ Finset.Icc 1 Y, ‖if x < n ∧ n ≤ x + H then u x else 0‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            split_ifs
            · exact norm_rotUnit_le _
            · simp
        _ = ((Finset.Icc 1 Y).filter (fun x => x < n ∧ n ≤ x + H)).card := by
            rw [Finset.sum_boole]
        _ ≤ H := by exact_mod_cast hcount
    simp only [hθ, norm_mul, norm_inv, Complex.norm_natCast]
    calc (H : ℝ)⁻¹ * ‖∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0‖
        ≤ (H : ℝ)⁻¹ * H := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH0.le)
      _ = 1 := inv_mul_cancel₀ hH0.ne'
  · -- variation
    intro n
    have hdiff : ∀ x, ‖(if x < n + 1 ∧ n + 1 ≤ x + H then u x else 0) -
        (if x < n ∧ n ≤ x + H then u x else 0)‖ ≤
        (if x = n then (1 : ℝ) else 0) + (if x + H = n then (1 : ℝ) else 0) := by
      intro x
      by_cases h1 : x < n + 1 ∧ n + 1 ≤ x + H <;> by_cases h2 : x < n ∧ n ≤ x + H
      · simp only [h1, h2, and_self, if_true, sub_self, norm_zero]
        positivity
      · have hx : x = n := by omega
        rw [if_pos h1, if_neg h2, sub_zero, if_pos hx]
        have := norm_rotUnit_le (S x)
        have h0 : (0 : ℝ) ≤ if x + H = n then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · have hx : x + H = n := by omega
        rw [if_neg h1, if_pos h2, zero_sub, norm_neg, if_pos hx]
        have := norm_rotUnit_le (S x)
        have h0 : (0 : ℝ) ≤ if x = n then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · simp only [h1, h2, if_false, sub_self, norm_zero]
        positivity
    have hone : ∑ x ∈ Finset.Icc 1 Y, (if x = n then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    have htwo : ∑ x ∈ Finset.Icc 1 Y, (if x + H = n then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have : ((Finset.Icc 1 Y).filter (fun x => x + H = n)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        simp only [Finset.mem_filter] at hx hy
        omega
      exact_mod_cast this
    have hsub : θ (n + 1) - θ n = (H : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y,
        ((if x < n + 1 ∧ n + 1 ≤ x + H then u x else 0) -
          (if x < n ∧ n ≤ x + H then u x else 0)) := by
      simp only [hθ]
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    calc (H : ℝ)⁻¹ * ‖∑ x ∈ Finset.Icc 1 Y,
          ((if x < n + 1 ∧ n + 1 ≤ x + H then u x else 0) -
            (if x < n ∧ n ≤ x + H then u x else 0))‖
        ≤ (H : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y,
            ((if x = n then (1 : ℝ) else 0) + (if x + H = n then (1 : ℝ) else 0)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hH0.le)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => hdiff x))
      _ ≤ (H : ℝ)⁻¹ * 2 := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hH0.le)
          rw [Finset.sum_add_distrib]
          linarith
      _ = 2 / H := by ring
  · -- the dual identity
    have hrow : ∀ x ∈ Finset.Icc 1 Y,
        ∑ n ∈ Finset.Icc 1 (Y + H), (if x < n ∧ n ≤ x + H then u x * a n else 0) =
          ∑ h ∈ Finset.Icc 1 H, u x * a (x + h) := by
      intro x hx
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 (Y + H)).filter (fun n => x < n ∧ n ≤ x + H) =
          (Finset.Icc 1 H).image (fun h => x + h) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hx ⊢
        constructor
        · intro hn
          exact ⟨n - x, by omega, by omega⟩
        · rintro ⟨h, hh, rfl⟩
          omega
      rw [hset, Finset.sum_image (fun h₁ _ h₂ _ e => by simpa using e)]
    have hid : ∑ x ∈ Finset.Icc 1 Y, u x * S x =
        ∑ n ∈ Finset.Icc 1 (Y + H), a n * θ n := by
      simp only [hθ, hS]
      calc ∑ x ∈ Finset.Icc 1 Y, u x * ((H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a (x + h))
          = (H : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y, ∑ h ∈ Finset.Icc 1 H, u x * a (x + h) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun h _ => ?_)
            ring
        _ = (H : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y, ∑ n ∈ Finset.Icc 1 (Y + H),
              (if x < n ∧ n ≤ x + H then u x * a n else 0) := by
            congr 1
            exact Finset.sum_congr rfl (fun x hx => (hrow x hx).symm)
        _ = ∑ n ∈ Finset.Icc 1 (Y + H), a n * ((H : ℂ)⁻¹ *
              ∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            split_ifs <;> ring
    have hlhs : ∑ x ∈ Finset.Icc 1 Y, ‖S x‖ = ‖∑ x ∈ Finset.Icc 1 Y, u x * S x‖ := by
      simp only [hu, rotUnit_mul]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun x _ => norm_nonneg _))]
    have hsplit : ∑ n ∈ Finset.Icc 1 (Y + H), a n * θ n =
        ∑ n ∈ Finset.Icc 1 Y, a n * θ n + ∑ n ∈ Finset.Ioc Y (Y + H), a n * θ n := by
      have e1 : Finset.Icc 1 (Y + H) = Finset.Ioc 0 (Y + H) := by ext n; simp; omega
      have e2 : Finset.Icc 1 Y = Finset.Ioc 0 Y := by ext n; simp; omega
      rw [e1, e2, Finset.sum_Ioc_consecutive _ (Nat.zero_le Y) (Nat.le_add_right Y H)]
    have htail : ‖∑ n ∈ Finset.Ioc Y (Y + H), a n * θ n‖ ≤ H := by
      have hθ1 : ∀ n, ‖θ n‖ ≤ 1 := by
        intro n
        have hcount : ((Finset.Icc 1 Y).filter (fun x => x < n ∧ n ≤ x + H)).card ≤ H := by
          calc ((Finset.Icc 1 Y).filter (fun x => x < n ∧ n ≤ x + H)).card
              ≤ (Finset.Ico (n - H) n).card := by
                apply Finset.card_le_card
                intro x hx
                simp only [Finset.mem_filter] at hx
                simp only [Finset.mem_Ico]
                omega
            _ ≤ H := by rw [Nat.card_Ico]; omega
        have hsum : ‖∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0‖ ≤ H := by
          calc ‖∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0‖
              ≤ ∑ x ∈ Finset.Icc 1 Y, ‖if x < n ∧ n ≤ x + H then u x else 0‖ := norm_sum_le _ _
            _ ≤ ∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum (fun x _ => ?_)
                split_ifs
                · exact norm_rotUnit_le _
                · simp
            _ = ((Finset.Icc 1 Y).filter (fun x => x < n ∧ n ≤ x + H)).card := by
                rw [Finset.sum_boole]
            _ ≤ H := by exact_mod_cast hcount
        simp only [hθ, norm_mul, norm_inv, Complex.norm_natCast]
        calc (H : ℝ)⁻¹ * ‖∑ x ∈ Finset.Icc 1 Y, if x < n ∧ n ≤ x + H then u x else 0‖
            ≤ (H : ℝ)⁻¹ * H := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH0.le)
          _ = 1 := inv_mul_cancel₀ hH0.ne'
      calc ‖∑ n ∈ Finset.Ioc Y (Y + H), a n * θ n‖
          ≤ ∑ n ∈ Finset.Ioc Y (Y + H), ‖a n * θ n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc Y (Y + H), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            rw [norm_mul]
            nlinarith [ha n, hθ1 n, norm_nonneg (a n), norm_nonneg (θ n)]
        _ = H := by simp
    calc ∑ x ∈ Finset.Icc 1 Y, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, a (x + h)‖
        = ‖∑ x ∈ Finset.Icc 1 Y, u x * S x‖ := hlhs
      _ = ‖∑ n ∈ Finset.Icc 1 Y, a n * θ n + ∑ n ∈ Finset.Ioc Y (Y + H), a n * θ n‖ := by
          rw [hid, hsplit]
      _ ≤ ‖∑ n ∈ Finset.Icc 1 Y, a n * θ n‖ + ‖∑ n ∈ Finset.Ioc Y (Y + H), a n * θ n‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ n ∈ Finset.Icc 1 Y, a n * θ n‖ + H := by linarith

end

end GelfondSarnak.Morphic
