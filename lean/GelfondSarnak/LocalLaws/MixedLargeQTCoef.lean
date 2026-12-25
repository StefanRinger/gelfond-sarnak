import GelfondSarnak.LocalLaws.MixedLargeQTCong
import GelfondSarnak.LocalLaws.MixedLargeQTFejer

/-!
# Mixed character bounds, case Q: the polynomial phases and their denominators

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q":

"The multiplied phase is `uβ` with `y' = y + x` and
`β = a B₀ (k (D₀/T') m_i P'(m_i y') + (l/R) m_g P'(m_g y'))`. The denominator divides `R_1` and
hence `M_b`. … For `i ≠ g` the coefficient of `m_g^s (y')^{s−1}` is `a s B₀ A l / R`, nonzero and
of modulus `≤ N^{-1/20}`. … For `i = g` the corresponding coefficient is
`a s B₀ A c_m (k D₀/T' + l/R)` … If `T'/D₀ ≥ N^{1/10}` it is again nonzero and of modulus
`≤ N^{-1/20}`. In the second test `|h − h_*| ≥ 9` prevents `k T_*/T' = −l` at the stated
frequencies. If `T'/D₀ < N^{1/10}`, then `l ≠ 0`, because in the first test `T'/D₀ ≥ R/Q^8`.
Multiply the polynomial by `max(1, T'/D₀)`, an integer killing the `k` contribution modulo one
in this coefficient. The remaining contribution is nonzero of absolute value `≤ N^{-1/20}`. The
multiplied coefficient has denominator `≥ N^{1/20}`, and so does the original."

* `qtE P B₀ m`: the polynomial `E_m(z) = B₀ m P'(m z)` in `z`; it has degree `≤ s − 1`,
  coefficient `s B₀ A m^s` at `z^{s−1}` (`qtE_coeff`) and integral values at integers
  (`qtE_int`); the slope is `Ω = u D₀ E_m(y + x)` (`qt_omega_eq`);
* `qt_den_gt_of_abs_lt`: a nonzero rational `w` with `|w| Θ < 1` has denominator `> Θ`;
* `qt_coef_den`: the denominator lower bound for the coefficient
  `a s L₀ c_m (k D₀/Q^h + l/R)` (`L₀ = B₀ A`), in the three cases of the paper, with the threshold
  `τ` (`τ = N^{1/8}` in the application, `τ² ≤ R`) instead of `N^{1/10}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Polynomial

/-! ## 1. The polynomial `E_m(z) = B₀ m P'(m z)` -/

/-- Paper: `cllt:mixed-tests`, case Q: `E_m(z) = B₀ m P'(m z)`, so that
`Ω_i(x) = d P_{i0}'(x) = u D₀ E_{m_i}(y + x)` for `d = B₀ D₀ u`. -/
def qtE (P : Polynomial ℚ) (B₀ : ℕ) (m : ℤ) : Polynomial ℚ :=
  C ((B₀ : ℚ) * m) * P.derivative.comp (C (m : ℚ) * X)

theorem qtE_eval (P : Polynomial ℚ) (B₀ : ℕ) (m : ℤ) (z : ℚ) :
    (qtE P B₀ m).eval z = (B₀ : ℚ) * m * P.derivative.eval ((m : ℚ) * z) := by
  simp [qtE, eval_comp]

theorem qtE_natDegree_le (P : Polynomial ℚ) (B₀ : ℕ) (m : ℤ) :
    (qtE P B₀ m).natDegree ≤ P.natDegree - 1 := by
  unfold qtE
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  have h1 : (C (m : ℚ) * X).natDegree ≤ 1 := by
    by_cases hm : (m : ℚ) = 0
    · rw [hm]; simp
    · rw [natDegree_C_mul_X _ hm]
  calc P.derivative.natDegree * (C (m : ℚ) * X).natDegree ≤ (P.natDegree - 1) * 1 :=
        Nat.mul_le_mul (natDegree_derivative_le P) h1
    _ = _ := mul_one _

/-- The coefficient of `z^{s−1}` in `E_m(z) = B₀ m P'(m z)` is `s B₀ A m^s`. -/
theorem qtE_coeff (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ : ℕ) {m : ℤ} (hm : m ≠ 0) :
    (qtE P B₀ m).coeff (P.natDegree - 1) =
      (P.natDegree : ℚ) * ((B₀ : ℚ) * P.leadingCoeff) * (m : ℚ) ^ P.natDegree := by
  set s := P.natDegree with hs
  have hP0 : P ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hs; omega
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hco : P.derivative.coeff (s - 1) = P.leadingCoeff * s := by
    rw [coeff_derivative, Nat.sub_add_cancel hP1, leadingCoeff, ← hs]
    congr 1
    rw [Nat.cast_sub hP1]; push_cast; ring
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hnd : P.derivative.natDegree = s - 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derivative_le P)
      (by rw [hco]; exact mul_ne_zero hlc hs0)
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : (C (m : ℚ) * X).natDegree = 1 := natDegree_C_mul_X _ hmq
  have hcomp := coeff_comp_degree_mul_degree (p := P.derivative) (q := C (m : ℚ) * X)
    (by rw [hq]; norm_num)
  rw [hnd, hq, mul_one, leadingCoeff_C_mul_X] at hcomp
  rw [qtE, coeff_C_mul, hcomp, leadingCoeff, hnd, hco]
  have hpow : (m : ℚ) ^ s = m * m ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hP1]
  rw [hpow]; ring

/-- `E_m(z) = B₀ m P'(m z)` is integral at integers when `B₀ P ∈ ℤ[X]`. -/
theorem qtE_int (P : Polynomial ℚ) (B₀ : ℕ) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    (m z : ℤ) : ((qtE P B₀ m).eval (z : ℚ)).den = 1 := by
  have key : (B₀ : ℚ) * m * P.derivative.eval ((m : ℚ) * z) =
      ((m * ∑ i ∈ Finset.range (P.derivative.natDegree + 1),
        ((B₀ : ℚ) * P.coeff (i + 1)).num * (i + 1) * (m * z) ^ i : ℤ) : ℚ) := by
    rw [eval_eq_sum_range]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_derivative, Rat.coe_int_num_of_den_eq_one (hB _)]
    ring
  rw [qtE_eval, key]
  exact Rat.den_intCast _

/-- The integer value `E_m(z)`. -/
def qtEInt (P : Polynomial ℚ) (B₀ : ℕ) (m z : ℤ) : ℤ := ((qtE P B₀ m).eval (z : ℚ)).num

theorem qtEInt_cast (P : Polynomial ℚ) (B₀ : ℕ) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    (m z : ℤ) : ((qtEInt P B₀ m z : ℤ) : ℚ) = (qtE P B₀ m).eval (z : ℚ) :=
  Rat.coe_int_num_of_den_eq_one (qtE_int P B₀ hB m z)

/-- Paper: `cllt:jointlow`: the slope `Ω(x) = B₀ D₀ u m P'(m(y + x)) = u D₀ E_m(y + x)`. -/
theorem qt_omega_eq (P : Polynomial ℚ) (B₀ D₀ : ℕ) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    (u m y x : ℤ) :
    mixedQOmega P B₀ D₀ u m y x = u * D₀ * qtEInt P B₀ m (y + x) := by
  unfold mixedQOmega
  have h := qtEInt_cast P B₀ hB m (y + x)
  rw [qtE_eval] at h
  have e1 : (B₀ : ℚ) * D₀ * u * m * P.derivative.eval ((m : ℚ) * ((y : ℚ) + x)) =
      ((u * D₀ * qtEInt P B₀ m (y + x) : ℤ) : ℚ) := by
    push_cast
    rw [h]; push_cast; ring
  rw [e1, Int.floor_intCast]

/-! ## 2. Denominators -/

/-- A nonzero rational `w` with `|w| Θ < 1` has denominator `> Θ`. -/
theorem qt_den_gt_of_abs_lt {w : ℚ} (hw : w ≠ 0) {Θ : ℕ} (h : |(w : ℝ)| * Θ < 1) :
    Θ < w.den := by
  by_contra hle
  push Not at hle
  have hden : (0 : ℝ) < w.den := by exact_mod_cast w.den_pos
  have hnum : (1 : ℝ) ≤ |(w.num : ℝ)| := by
    have : w.num ≠ 0 := Rat.num_ne_zero.2 hw
    have : (1 : ℤ) ≤ |w.num| := Int.one_le_abs this
    exact_mod_cast this
  have he : |(w : ℝ)| * w.den = |(w.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, div_mul_cancel₀ _ hden.ne']
  have : |(w : ℝ)| * w.den ≤ |(w : ℝ)| * Θ :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (abs_nonneg _)
  linarith

/-- `den (μ c) ≤ den c` for an integer `μ`. -/
theorem qt_den_mul_int_le (c : ℚ) (μ : ℤ) : ((μ : ℚ) * c).den ≤ c.den := by
  have h : ((((c.den : ℤ) : ℚ)) * ((μ : ℚ) * c)).den = 1 := by
    have : (((c.den : ℤ) : ℚ)) * ((μ : ℚ) * c) = ((μ * c.num : ℤ) : ℚ) := by
      push_cast; rw [← Rat.den_mul_eq_num]; ring
    rw [this]; exact Rat.den_intCast _
  have := qt_den_le_of_mul_int (by exact_mod_cast c.den_pos.ne' : (c.den : ℤ) ≠ 0) h
  simpa using this

/-- `den (n + w) = den w`-type bound: `den w ≤ den (n + w)` for an integer `n`. -/
theorem qt_den_le_den_int_add (n : ℤ) (w : ℚ) : w.den ≤ ((n : ℚ) + w).den := by
  set v : ℚ := (n : ℚ) + w with hv
  have h : ((((v.den : ℤ) : ℚ)) * w).den = 1 := by
    have : (((v.den : ℤ) : ℚ)) * w = ((v.num - v.den * n : ℤ) : ℚ) := by
      push_cast; rw [← Rat.den_mul_eq_num, hv]; ring
    rw [this]; exact Rat.den_intCast _
  have := qt_den_le_of_mul_int (by exact_mod_cast v.den_pos.ne' : (v.den : ℤ) ≠ 0) h
  simpa using this

/-- Paper: `cllt:mixed-tests`, case Q, the position of the denominators: the coefficient
`a s L₀ c_m (k D₀/Q^h + l/R)` (`L₀ = B₀ A`, `D₀ = Q^{h_* − e}`, `R = Q^e`, `T' = Q^h`) has
denominator `> Θ` in each test:

* first test (`l = 0`, `k ≠ 0`, `|k| ≤ Q^{30}`, `h_* ≤ h + 8`): nonzero, small;
* second test (`l ≠ 0`, `|k|, |l| ≤ Q^8`, and `k = 0` or `|h − h_*| ≥ 9`): if `Q^h ≥ D₀ τ` the
  coefficient is nonzero and small; otherwise multiply by `μ = max(1, Q^h/D₀) ≤ τ`, which kills
  the `k` contribution modulo one.

The multiplier satisfies `1 ≤ |a| ≤ Q^{40}`, the scale `1 ≤ τ`, `τ² ≤ R` and
`2 Q^{78} s |L₀| c_m Θ < τ` (in the application `τ = N^{1/8}`). -/
theorem qt_coef_den {Q e hs h : ℕ} (hQ : 2 ≤ Q) (he : e ≤ hs) {L₀ : ℤ} (hL₀ : L₀ ≠ 0)
    {s cm : ℕ} (hs1 : 1 ≤ s) (hcm : 1 ≤ cm) {a k l : ℤ} (ha : a ≠ 0)
    (haQ : |a| ≤ (Q : ℤ) ^ 40) {Θ : ℕ} {τ : ℝ} (hτ1 : 1 ≤ τ) (hτR : τ ^ 2 ≤ (Q : ℝ) ^ e)
    (hkey : 2 * (Q : ℝ) ^ 78 * s * |(L₀ : ℝ)| * cm * Θ < τ)
    (htest : (l = 0 ∧ k ≠ 0 ∧ |k| ≤ (Q : ℤ) ^ 30 ∧ hs ≤ h + 8) ∨
      (l ≠ 0 ∧ |k| ≤ (Q : ℤ) ^ 8 ∧ |l| ≤ (Q : ℤ) ^ 8 ∧ (k = 0 ∨ h + 9 ≤ hs ∨ hs + 9 ≤ h))) :
    Θ < ((a : ℚ) * s * L₀ * cm *
      (k * ((Q ^ (hs - e) : ℕ) : ℚ) / ((Q ^ h : ℕ) : ℚ) + l / ((Q ^ e : ℕ) : ℚ))).den := by
  -- notation
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (by omega : 1 < Q)
  have hQ0 : (0 : ℝ) < Q := by linarith
  set Qr : ℝ := (Q : ℝ) with hQr
  set X : ℚ := (a : ℚ) * s * L₀ * cm with hX
  have hX0 : X ≠ 0 := by
    rw [hX]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast ha) ?_)
      (by exact_mod_cast hL₀)) (by exact_mod_cast (show cm ≠ 0 by omega))
    exact_mod_cast (show s ≠ 0 by omega)
  set K0 : ℝ := Qr ^ 40 * s * |(L₀ : ℝ)| * cm with hK0
  have hXabs : |(X : ℝ)| ≤ K0 := by
    rw [hX, hK0]
    push_cast
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have : |(a : ℝ)| ≤ Qr ^ 40 := by
      have h1 : ((|a| : ℤ) : ℝ) ≤ (((Q : ℤ) ^ 40 : ℤ) : ℝ) := by exact_mod_cast haQ
      push_cast at h1; exact h1
    have hL : 0 ≤ |(L₀ : ℝ)| := abs_nonneg _
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ cm := Nat.cast_nonneg _
    gcongr
  have hK0pos : 0 < K0 := by
    rw [hK0]
    have : (0 : ℝ) < |(L₀ : ℝ)| := abs_pos.2 (by exact_mod_cast hL₀)
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hc0 : (0 : ℝ) < cm := by exact_mod_cast hcm
    positivity
  have hQ8 : (1 : ℝ) ≤ Qr ^ 8 := one_le_pow₀ hQ1.le
  have hkey' : 2 * (Qr ^ 38 * K0) * Θ < τ := by
    rw [hK0]
    have e1 : 2 * (Qr ^ 38 * (Qr ^ 40 * s * |(L₀ : ℝ)| * cm)) * Θ =
        2 * Qr ^ 78 * s * |(L₀ : ℝ)| * cm * Θ := by ring
    rw [e1]; exact hkey
  have hτ0 : 0 < τ := by linarith
  have hR : (0 : ℝ) < Qr ^ e := pow_pos hQ0 e
  have hRτ : τ ≤ Qr ^ e := by nlinarith
  have hΘ0 : (0 : ℝ) ≤ Θ := Nat.cast_nonneg _
  have hQ38 : Qr ^ 8 ≤ Qr ^ 38 := pow_le_pow_right₀ hQ1.le (by norm_num)
  have hD : ((Q ^ (hs - e) : ℕ) : ℝ) * Qr ^ e = Qr ^ hs := by
    push_cast; rw [← pow_add, Nat.sub_add_cancel he]
  -- the common rational
  set Y : ℚ := k * ((Q ^ (hs - e) : ℕ) : ℚ) / ((Q ^ h : ℕ) : ℚ) + l / ((Q ^ e : ℕ) : ℚ) with hY
  show Θ < (X * Y).den
  have hYr : ((Y : ℚ) : ℝ) = (k : ℝ) * ((Q ^ (hs - e) : ℕ) : ℝ) / Qr ^ h + (l : ℝ) / Qr ^ e := by
    rw [hY]; push_cast; rfl
  have hQh : (0 : ℝ) < Qr ^ h := pow_pos hQ0 h
  rcases htest with ⟨hl0, hk0, hk30, hh8⟩ | ⟨hl0, hk8, hl8, hkh⟩
  · -- first test
    refine qt_den_gt_of_abs_lt ?_ ?_
    · rw [hY, hl0]
      simp only [Int.cast_zero, zero_div, add_zero]
      refine mul_ne_zero hX0 (div_ne_zero (mul_ne_zero (by exact_mod_cast hk0) ?_) ?_)
      · exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
      · exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
    · have hYabs : |(Y : ℝ)| ≤ Qr ^ 38 / Qr ^ e := by
        rw [hYr, hl0]
        simp only [Int.cast_zero, zero_div, add_zero]
        rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hQh]
        have hk : |(k : ℝ)| ≤ Qr ^ 30 := by
          have h1 : ((|k| : ℤ) : ℝ) ≤ (((Q : ℤ) ^ 30 : ℤ) : ℝ) := by exact_mod_cast hk30
          push_cast at h1; exact h1
        rw [div_le_div_iff₀ hQh hR]
        have hD' : ((Q ^ (hs - e) : ℕ) : ℝ) * Qr ^ e ≤ Qr ^ 8 * Qr ^ h := by
          rw [hD, ← pow_add]; exact pow_le_pow_right₀ hQ1.le (by omega)
        calc |(k : ℝ)| * ((Q ^ (hs - e) : ℕ) : ℝ) * Qr ^ e
            ≤ Qr ^ 30 * (((Q ^ (hs - e) : ℕ) : ℝ) * Qr ^ e) := by
              rw [mul_assoc]; gcongr
          _ ≤ Qr ^ 30 * (Qr ^ 8 * Qr ^ h) := by gcongr
          _ = Qr ^ 38 * Qr ^ h := by ring
      rw [Rat.cast_mul, abs_mul]
      calc |(X : ℝ)| * |(Y : ℝ)| * Θ ≤ K0 * (Qr ^ 38 / Qr ^ e) * Θ := by gcongr
        _ = (Qr ^ 38 * K0) * Θ / Qr ^ e := by ring
        _ < 1 := by
          rw [div_lt_one hR]
          have : 0 ≤ (Qr ^ 38 * K0) * Θ := by positivity
          linarith
  · -- second test
    have hk : |(k : ℝ)| ≤ Qr ^ 8 := by
      have h1 : ((|k| : ℤ) : ℝ) ≤ (((Q : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hk8
      push_cast at h1; exact h1
    have hl : |(l : ℝ)| ≤ Qr ^ 8 := by
      have h1 : ((|l| : ℤ) : ℝ) ≤ (((Q : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hl8
      push_cast at h1; exact h1
    by_cases hbig : ((Q ^ (hs - e) : ℕ) : ℝ) * τ ≤ Qr ^ h
    · -- `T'/D₀ ≥ τ`: nonzero and small
      refine qt_den_gt_of_abs_lt (mul_ne_zero hX0 ?_) ?_
      · -- nonvanishing: `k Q^{h_*} ≠ −l Q^h`
        intro hY0
        have hYr0 : ((Y : ℚ) : ℝ) = 0 := by rw [hY0]; simp
        rw [hYr, div_add_div _ _ hQh.ne' hR.ne', div_eq_zero_iff] at hYr0
        rcases hYr0 with h0 | h0
        · have h1 : (k : ℝ) * (((Q ^ (hs - e) : ℕ) : ℝ) * Qr ^ e) + Qr ^ h * l = 0 := by
            linarith [h0]
          rw [hD] at h1
          have h2 : (k * (Q : ℤ) ^ hs + (Q : ℤ) ^ h * l : ℤ) = 0 := by
            have : ((k * (Q : ℤ) ^ hs + (Q : ℤ) ^ h * l : ℤ) : ℝ) = 0 := by
              push_cast; linarith [h1]
            exact_mod_cast this
          rcases hkh with hk0 | hh | hh
          · rw [hk0, zero_mul, zero_add] at h2
            rcases mul_eq_zero.1 h2 with h3 | h3
            · exact (pow_ne_zero _ (by exact_mod_cast (show Q ≠ 0 by omega))) h3
            · exact hl0 h3
          · -- `h + 9 ≤ h_*`: `l = −k Q^{h_* − h}`
            have e1 : (Q : ℤ) ^ hs = (Q : ℤ) ^ h * (Q : ℤ) ^ (hs - h) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [e1] at h2
            have h3 : (Q : ℤ) ^ h * (k * (Q : ℤ) ^ (hs - h) + l) = 0 := by linarith [h2]
            rcases mul_eq_zero.1 h3 with h4 | h4
            · exact (pow_ne_zero _ (by exact_mod_cast (show Q ≠ 0 by omega))) h4
            · have hl' : l = -(k * (Q : ℤ) ^ (hs - h)) := by linarith
              by_cases hk0 : k = 0
              · rw [hk0] at hl'; simp at hl'; exact hl0 hl'
              · have h5 : (Q : ℤ) ^ 9 ≤ |l| := by
                  rw [hl', abs_neg, abs_mul, abs_pow, Nat.abs_cast]
                  have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
                  have h6 : (Q : ℤ) ^ 9 ≤ (Q : ℤ) ^ (hs - h) :=
                    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Q by omega)) (by omega)
                  nlinarith [pow_pos (show (0 : ℤ) < Q by exact_mod_cast (show 0 < Q by omega)) 9]
                have h6 : (Q : ℤ) ^ 8 < (Q : ℤ) ^ 9 :=
                  pow_lt_pow_right₀ (by exact_mod_cast (show 1 < Q by omega)) (by norm_num)
                linarith
          · -- `h_* + 9 ≤ h`: `k = −l Q^{h − h_*}`
            have e1 : (Q : ℤ) ^ h = (Q : ℤ) ^ hs * (Q : ℤ) ^ (h - hs) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [e1] at h2
            have h3 : (Q : ℤ) ^ hs * (k + (Q : ℤ) ^ (h - hs) * l) = 0 := by linarith [h2]
            rcases mul_eq_zero.1 h3 with h4 | h4
            · exact (pow_ne_zero _ (by exact_mod_cast (show Q ≠ 0 by omega))) h4
            · have hk' : k = -((Q : ℤ) ^ (h - hs) * l) := by linarith
              have h5 : (Q : ℤ) ^ 9 ≤ |k| := by
                rw [hk', abs_neg, abs_mul, abs_pow, Nat.abs_cast]
                have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl0
                have h6 : (Q : ℤ) ^ 9 ≤ (Q : ℤ) ^ (h - hs) :=
                  pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Q by omega)) (by omega)
                nlinarith [pow_pos (show (0 : ℤ) < Q by exact_mod_cast (show 0 < Q by omega)) 9]
              have h6 : (Q : ℤ) ^ 8 < (Q : ℤ) ^ 9 :=
                pow_lt_pow_right₀ (by exact_mod_cast (show 1 < Q by omega)) (by norm_num)
              linarith
        · exact hQh.ne' (by linarith [mul_pos hQh hR, h0, mul_comm (Qr ^ h) (Qr ^ e)])
      · have hYabs : |(Y : ℝ)| ≤ 2 * Qr ^ 8 / τ := by
          rw [hYr]
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hQh, abs_of_pos hR]
          have h1 : |(k : ℝ)| * ((Q ^ (hs - e) : ℕ) : ℝ) / Qr ^ h ≤ Qr ^ 8 / τ := by
            rw [div_le_div_iff₀ hQh hτ0]
            calc |(k : ℝ)| * ((Q ^ (hs - e) : ℕ) : ℝ) * τ
                ≤ Qr ^ 8 * (((Q ^ (hs - e) : ℕ) : ℝ) * τ) := by rw [mul_assoc]; gcongr
              _ ≤ Qr ^ 8 * Qr ^ h := by gcongr
          have h2 : |(l : ℝ)| / Qr ^ e ≤ Qr ^ 8 / τ := by
            rw [div_le_div_iff₀ hR hτ0]
            calc |(l : ℝ)| * τ ≤ Qr ^ 8 * Qr ^ e := by gcongr
              _ = _ := rfl
          calc _ ≤ Qr ^ 8 / τ + Qr ^ 8 / τ := add_le_add h1 h2
            _ = 2 * Qr ^ 8 / τ := by ring
        rw [Rat.cast_mul, abs_mul]
        calc |(X : ℝ)| * |(Y : ℝ)| * Θ ≤ K0 * (2 * Qr ^ 8 / τ) * Θ := by gcongr
          _ = 2 * (Qr ^ 8 * K0) * Θ / τ := by ring
          _ < 1 := by
            rw [div_lt_one hτ0]
            have : 2 * (Qr ^ 8 * K0) * Θ ≤ 2 * (Qr ^ 38 * K0) * Θ := by gcongr
            linarith
    · -- `T'/D₀ < τ`: multiply by `μ = max(1, Q^h/D₀)`
      push Not at hbig
      obtain ⟨μ, hμ1, hμτ, n, hn⟩ : ∃ μ : ℕ, 1 ≤ μ ∧ (μ : ℝ) ≤ τ ∧ ∃ n : ℤ,
          (μ : ℚ) * (X * Y) = n + X * l * μ / ((Q ^ e : ℕ) : ℚ) := by
        by_cases hhe : hs - e ≤ h
        · refine ⟨Q ^ (h - (hs - e)), Nat.one_le_pow _ _ (by omega), ?_, ?_⟩
          · have e1 : ((Q ^ (h - (hs - e)) : ℕ) : ℝ) * ((Q ^ (hs - e) : ℕ) : ℝ) = Qr ^ h := by
              push_cast; rw [← pow_add, Nat.sub_add_cancel hhe]
            have hD0 : (0 : ℝ) < ((Q ^ (hs - e) : ℕ) : ℝ) := by positivity
            nlinarith
          · refine ⟨((a * s * L₀ * cm * k : ℤ)), ?_⟩
            rw [hY, hX]
            have e1 : ((Q ^ (h - (hs - e)) : ℕ) : ℚ) * ((Q ^ (hs - e) : ℕ) : ℚ) =
                ((Q ^ h : ℕ) : ℚ) := by
              push_cast; rw [← pow_add, Nat.sub_add_cancel hhe]
            have hQh' : ((Q ^ h : ℕ) : ℚ) ≠ 0 := by
              exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
            have hQe' : ((Q ^ e : ℕ) : ℚ) ≠ 0 := by
              exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
            field_simp
            rw [← e1]; push_cast; ring
        · refine ⟨1, le_refl _, by simpa using hτ1, ((a * s * L₀ * cm * k * Q ^ (hs - e - h) : ℤ)), ?_⟩
          rw [hY, hX]
          have e1 : ((Q ^ (hs - e) : ℕ) : ℚ) = ((Q ^ h : ℕ) : ℚ) * ((Q ^ (hs - e - h) : ℕ) : ℚ) := by
            push_cast; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hQh' : ((Q ^ h : ℕ) : ℚ) ≠ 0 := by
            exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
          have hQe' : ((Q ^ e : ℕ) : ℚ) ≠ 0 := by
            exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
          rw [e1]
          field_simp
          push_cast; ring
      set w : ℚ := X * l * μ / ((Q ^ e : ℕ) : ℚ) with hw
      have hw0 : w ≠ 0 := by
        rw [hw]
        refine div_ne_zero (mul_ne_zero (mul_ne_zero hX0 (by exact_mod_cast hl0))
          (by exact_mod_cast (show μ ≠ 0 by omega))) ?_
        exact_mod_cast (pow_pos (by omega : 0 < Q) _).ne'
      have hwbig : Θ < w.den := by
        refine qt_den_gt_of_abs_lt hw0 ?_
        have hwr : (w : ℝ) = (X : ℝ) * l * μ / Qr ^ e := by rw [hw]; push_cast; rfl
        rw [hwr, abs_div, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hR]
        have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
        calc |(X : ℝ)| * |(l : ℝ)| * μ / Qr ^ e * Θ ≤ K0 * Qr ^ 8 * τ / Qr ^ e * Θ := by
              gcongr
          _ = (Qr ^ 8 * K0) * Θ * τ / Qr ^ e := by ring
          _ < 1 := by
            rw [div_lt_one hR]
            have h1 : (Qr ^ 8 * K0) * Θ ≤ (Qr ^ 38 * K0) * Θ := by gcongr
            have h2 : (Qr ^ 8 * K0) * Θ < τ := by
              have : 0 ≤ (Qr ^ 38 * K0) * Θ := by positivity
              linarith
            calc (Qr ^ 8 * K0) * Θ * τ < τ * τ := mul_lt_mul_of_pos_right h2 hτ0
              _ = τ ^ 2 := by ring
              _ ≤ Qr ^ e := hτR
      have h1 := qt_den_le_den_int_add n w
      rw [← hn] at h1
      have h2 := qt_den_mul_int_le (X * Y) (μ : ℤ)
      push_cast at h2
      omega

end GelfondSarnak.LocalLaws
