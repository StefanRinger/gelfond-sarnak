import GelfondSarnak.PisotNumeration.CSmp2AffCore

/-!
# The affine test, the size of the error

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests":
"on the full rectangle `|z| ≤ 2N²`, `|t| ≤ 3T`, each error is at most
`O(N^{10A_1+1+4(l−r)−A_2(l−r)}) ≤ N^{−6}`."

Abstract form: if every non-reserved bracket of order `o = e + k + 1 − ρ` (with nonzero
coefficient) is within `M_f N^{−A o}` of an integer, `|z| ≤ 2N²`, `|t| ≤ 3T`, `T ≤ N`,
`B_p E ≤ N²`, `|j| ≤ J`, `|a_l| ≤ C_a` and the row sums of `W` are at most `W_b`, then the
reduction `csmp2_affine_core` is at most `(s+1)^4 C_a 48^s J^s W_b M_f N^{1−A}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- A nonzero coefficient forces the index constraints `k + 1 ≤ l`, `e ≤ l − k − 1`, `ρ ≤ e`. -/
theorem csmp2_coef_ne_zero {a : ℕ → ℤ} {Bp E : ℕ} {j z t : ℤ} {l k e ρ : ℕ}
    (h : csmp2Coef a Bp E j z t l k e ρ ≠ 0) : k + 1 ≤ l ∧ e ≤ l - (k + 1) ∧ ρ ≤ e := by
  unfold csmp2Coef at h
  have h1 : (l.choose (k + 1) * (l - (k + 1)).choose e * e.choose ρ : ℕ) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  simp only [ne_eq, mul_eq_zero, not_or] at h1
  obtain ⟨⟨h1, h2⟩, h3⟩ := h1
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc; exact h1 (Nat.choose_eq_zero_of_lt (by omega))
  · by_contra hc; exact h2 (Nat.choose_eq_zero_of_lt (by omega))
  · by_contra hc; exact h3 (Nat.choose_eq_zero_of_lt (by omega))

theorem csmp2_choose_le_two_pow (n k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ n := by
  have := Nat.choose_le_two_pow n k
  exact_mod_cast this

/-- The size of one coefficient. -/
theorem csmp2_coef_abs_le {s : ℕ} {a : ℕ → ℤ} {Bp E : ℕ} {j z t : ℤ} {l k e ρ : ℕ}
    (hl : l ≤ s) (hc : k + 1 ≤ l ∧ e ≤ l - (k + 1) ∧ ρ ≤ e) {N T J Ca : ℝ} (hN : 1 ≤ N)
    (hz : |(z : ℝ)| ≤ 2 * N ^ 2) (ht : |(t : ℝ)| ≤ 3 * T) (hT : T ≤ N)
    (hD : ((Bp * E : ℕ) : ℝ) ≤ N ^ 2) (hJ : 1 ≤ J) (hj : |(j : ℝ)| ≤ J)
    (ha : |(a l : ℝ)| ≤ Ca) :
    |(csmp2Coef a Bp E j z t l k e ρ : ℝ)| ≤
      Ca * 48 ^ s * J ^ s * N ^ (3 * (e + k + 1 - ρ) - 2) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hN0 : 0 < N := by linarith
  have hCa : 0 ≤ Ca := le_trans (abs_nonneg _) ha
  have hval : (csmp2Coef a Bp E j z t l k e ρ : ℝ) = (a l : ℝ) *
      ((l.choose (k + 1) * (l - (k + 1)).choose e * e.choose ρ : ℕ) : ℝ) *
      (j : ℝ) ^ (l - (k + 1) - e) * ((Bp : ℝ) ^ k * (E : ℝ) ^ k) * (z : ℝ) ^ (e - ρ) *
      (t : ℝ) ^ (k + 1) := by
    unfold csmp2Coef; push_cast; ring
  rw [hval]
  simp only [abs_mul, abs_pow]
  have c1 : |((l.choose (k + 1) * (l - (k + 1)).choose e * e.choose ρ : ℕ) : ℝ)| ≤ 8 ^ s := by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    calc (l.choose (k + 1) : ℝ) * ((l - (k + 1)).choose e : ℝ) * (e.choose ρ : ℝ)
        ≤ 2 ^ s * 2 ^ s * 2 ^ s := by
          gcongr
          · exact (csmp2_choose_le_two_pow _ _).trans (pow_le_pow_right₀ (by norm_num) hl)
          · exact (csmp2_choose_le_two_pow _ _).trans (pow_le_pow_right₀ (by norm_num)
              (by omega))
          · exact (csmp2_choose_le_two_pow _ _).trans (pow_le_pow_right₀ (by norm_num)
              (by omega))
      _ = 8 ^ s := by rw [← mul_pow, ← mul_pow]; norm_num
  have c2 : |(j : ℝ)| ^ (l - (k + 1) - e) ≤ J ^ s :=
    (pow_le_pow_left₀ (abs_nonneg _) hj _).trans (pow_le_pow_right₀ hJ (by omega))
  have c3 : |(Bp : ℝ)| ^ k * |(E : ℝ)| ^ k ≤ N ^ (2 * k) := by
    rw [← mul_pow, pow_mul, ← abs_mul]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hD
  have c4 : |(z : ℝ)| ^ (e - ρ) ≤ 2 ^ s * N ^ (2 * (e - ρ)) := by
    calc |(z : ℝ)| ^ (e - ρ) ≤ (2 * N ^ 2) ^ (e - ρ) := pow_le_pow_left₀ (abs_nonneg _) hz _
      _ = 2 ^ (e - ρ) * N ^ (2 * (e - ρ)) := by rw [mul_pow, pow_mul]
      _ ≤ 2 ^ s * N ^ (2 * (e - ρ)) := by
          gcongr
          · norm_num
          · omega
  have c5 : |(t : ℝ)| ^ (k + 1) ≤ 3 ^ s * N ^ (k + 1) := by
    calc |(t : ℝ)| ^ (k + 1) ≤ (3 * N) ^ (k + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith)) _
      _ = 3 ^ (k + 1) * N ^ (k + 1) := by rw [mul_pow]
      _ ≤ 3 ^ s * N ^ (k + 1) := by
          gcongr
          · norm_num
          · omega
  have hexp : 2 * k + 2 * (e - ρ) + (k + 1) ≤ 3 * (e + k + 1 - ρ) - 2 := by omega
  calc |(a l : ℝ)| * |((l.choose (k + 1) * (l - (k + 1)).choose e * e.choose ρ : ℕ) : ℝ)| *
        |(j : ℝ)| ^ (l - (k + 1) - e) * (|(Bp : ℝ)| ^ k * |(E : ℝ)| ^ k) *
        |(z : ℝ)| ^ (e - ρ) * |(t : ℝ)| ^ (k + 1)
      ≤ Ca * 8 ^ s * J ^ s * N ^ (2 * k) * (2 ^ s * N ^ (2 * (e - ρ))) *
          (3 ^ s * N ^ (k + 1)) := by
        gcongr
    _ = Ca * 48 ^ s * J ^ s * N ^ (2 * k + 2 * (e - ρ) + (k + 1)) := by
        rw [pow_add, pow_add, show (48 : ℝ) = 8 * 2 * 3 by norm_num, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- Paper: c:arithmetic-sampling (the affine test, the error bound). -/
theorem csmp2_affine_bound {d r : ℕ} (s : ℕ) (a : ℕ → ℤ) (Bp E : ℕ) (α : Fin r → ℝ)
    (W : Fin d → Fin r → ℤ) (m j y z u t : ℤ) (i : Fin d) {N T J Ca Wb Mf : ℝ} {A : ℕ}
    (hA : 3 ≤ A) (hN : 1 ≤ N)
    (hz : |(z : ℝ)| ≤ 2 * N ^ 2) (ht : |(t : ℝ)| ≤ 3 * T) (hT : T ≤ N)
    (hD : ((Bp * E : ℕ) : ℝ) ≤ N ^ 2) (hJ : 1 ≤ J) (hj : |(j : ℝ)| ≤ J)
    (ha : ∀ l ≤ s, |(a l : ℝ)| ≤ Ca) (hW : ∑ c, |(W i c : ℝ)| ≤ Wb) (hMf : 0 ≤ Mf)
    (hnear : ∀ p ∈ (csmp2Ix s).erase (csmp2I0 s), p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br α m y u p c) ≤
          Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ)))) :
    ∑ p ∈ (csmp2Ix s).erase (csmp2I0 s),
        |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) ≤
      (s + 1 : ℝ) ^ 4 * (Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ))) := by
  have hN0 : 0 < N := by linarith
  have hCa : 0 ≤ Ca := le_trans (abs_nonneg _) (ha 0 (Nat.zero_le _))
  have hWb : 0 ≤ Wb := le_trans (Finset.sum_nonneg fun c _ => abs_nonneg _) hW
  have hterm : ∀ p ∈ (csmp2Ix s).erase (csmp2I0 s),
      |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) ≤
        Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ)) := by
    intro p hp
    by_cases h0 : csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 = 0
    · rw [h0, Int.cast_zero, abs_zero, zero_mul]; positivity
    obtain ⟨h1, h2, h3⟩ := csmp2_coef_ne_zero h0
    have hpl : p.1 ≤ s := by
      have := (Finset.mem_erase.mp hp).2
      simp only [csmp2Ix, mem_product, mem_range] at this; omega
    set o : ℕ := p.2.2.1 + p.2.1 + 1 - p.2.2.2 with ho
    have ho1 : 1 ≤ o := by omega
    have hc := csmp2_coef_abs_le (s := s) hpl ⟨h1, h2, h3⟩ hN hz ht hT hD hJ hj (ha _ hpl)
    have hsum : ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) ≤
        Wb * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) := by
      calc ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c)
          ≤ ∑ c, |(W i c : ℝ)| * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
              (hnear p hp h1 h2 h3 c) (abs_nonneg _)
        _ = (∑ c, |(W i c : ℝ)|) * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) := by
            rw [Finset.sum_mul]
        _ ≤ Wb * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) := by gcongr
    have hpow : N ^ (3 * o - 2) * N ^ (-((A : ℝ) * (o : ℝ))) ≤ N ^ (1 - (A : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
      refine Real.rpow_le_rpow_of_exponent_le hN ?_
      have hA' : (3 : ℝ) ≤ A := by exact_mod_cast hA
      have ho' : (1 : ℝ) ≤ o := by exact_mod_cast ho1
      have hc3 : ((3 * o - 2 : ℕ) : ℝ) = 3 * (o : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc3]
      nlinarith
    calc |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c)
        ≤ (Ca * 48 ^ s * J ^ s * N ^ (3 * o - 2)) *
            (Wb * (Mf * N ^ (-((A : ℝ) * (o : ℝ))))) :=
          mul_le_mul hc hsum (Finset.sum_nonneg fun c _ =>
            mul_nonneg (abs_nonneg _) (circleNorm_nonneg _)) (by positivity)
      _ = Ca * 48 ^ s * J ^ s * Wb * Mf * (N ^ (3 * o - 2) * N ^ (-((A : ℝ) * (o : ℝ)))) := by
          ring
      _ ≤ Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ)) := by gcongr
  have hcard : (((csmp2Ix s).erase (csmp2I0 s)).card : ℝ) ≤ (s + 1 : ℝ) ^ 4 := by
    have h1 : ((csmp2Ix s).erase (csmp2I0 s)).card ≤ (csmp2Ix s).card := Finset.card_erase_le
    have h2 : (csmp2Ix s).card ≤ (s + 1) ^ 4 := by
      simp only [csmp2Ix, card_product, card_range]
      have : s ≤ s + 1 := by omega
      calc (s + 1) * (s * ((s + 1) * (s + 1))) ≤ (s + 1) * ((s + 1) * ((s + 1) * (s + 1))) := by
            gcongr
        _ = (s + 1) ^ 4 := by ring
    exact_mod_cast h1.trans h2
  calc _ ≤ ∑ _p ∈ (csmp2Ix s).erase (csmp2I0 s),
        Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ)) := Finset.sum_le_sum hterm
    _ = (((csmp2Ix s).erase (csmp2I0 s)).card : ℝ) *
        (Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

end GelfondSarnak.PisotNumeration
