import GelfondSarnak.AutomaticOrbits.DilationPureNumeric

/-!
# The valuation key of test (iii) for `F1`

Paper, `appendices/integer-fixed.tex` ("Two or more positive-degree terms"):

"For (iii) put `Δ_* = M_*/T_*` and `Δ_{a,h} = 1_{a=*} M_*/Q^h`. Up to the unit `M_0/M_*` modulo
`R_0`, the numerator of every tested phase is `u_0` times the integer polynomial
`G(x) = kΔ_{a,h}F_i'(x) + lΔ_*F_2'(x)`. […] The polynomial has at least one nonzero coefficient
since the distinct positive-degree terms of `P` make the two dilated derivatives linearly
independent […] At a positive degree `j` of `P` the corresponding coefficient is
`j B [x^j]P (kΔ_{a,h}m_i^j + lΔ_*p^j)`. […] For `a = *` and `h < h_*` in a mixed test, factor
`Δ_*` and consider `kQ^{h_*-h}m_i^j + l p^j`. Take `p,p'` greater than all prime factors of the
bases. If the `ℓ_0`-part of this power of `Q` exceeds `Q^8`, only the valuation of `l` remains.
Otherwise the power is `≤ Q^{8/λ}`."

With the common modulus `M = M_0`, `U = Q_a^h` and `T = T_*`, the multiplier of the degree-`j`
coefficient is `μ_j = k (M/U) m_g^j + l (M/T) p^j` (`dilF1Mu`), where `m_g` is the multiplier of
the tested group and `p` the multiplier of the reference group.

* `dilF1_key_side`, `dilF1_key_star`: the `ℓ`-part of `k Q^m α + l Q^c β` with units `α`, `β`
  prime to `ℓ` (here `Q^{8/λ}` is replaced by `Q^{8q_*}`, as in `dil_key_star`).
* `dilF1_two_exponents`: `A a^{j₁} + B b^{j₁}` and `A a^{j₂} + B b^{j₂}` do not both vanish for
  `a ≠ b`, `B ≠ 0`, `j₁ < j₂` ("the two dilated derivatives [are] linearly independent").
* `dilF1_key`: for every lower test, every nonzero `μ_j` (`j ≤ s`) has `ℓ`-part at most
  `2 p^s Q^{40+8q_*} Q^c`, and of any two exponents `j₁ < j₂` one gives `μ_j ≠ 0`.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets Transfer

/-- Paper: the multiplier `k Δ_{a,h} m_g^j + l Δ_* p^j` of the degree-`j` coefficient of the
tested polynomial, before factoring the unit `M_0/M_*`: `k (M/U) a^j + l (M/T) b^j`. -/
def dilF1Mu (M U T a b : ℕ) (k l : ℤ) (j : ℕ) : ℤ :=
  k * ((M / U : ℕ) : ℤ) * (a : ℤ) ^ j + l * ((M / T : ℕ) : ℤ) * (b : ℤ) ^ j

/-- Multiplying by a unit prime to `ℓ` does not change the `ℓ`-adic valuation. -/
theorem dilF1_padicValInt_mul_unit {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {x α : ℤ} (hx : x ≠ 0)
    (hα : ¬ (ℓ : ℤ) ∣ α) : padicValInt ℓ (x * α) = padicValInt ℓ x := by
  have hα0 : α ≠ 0 := by rintro rfl; exact hα (dvd_zero _)
  rw [padicValInt.mul hx hα0, padicValInt.eq_zero_of_not_dvd hα, add_zero]

/-- An integer prime to `ℓ` is nonzero, so its absolute value is at least one. -/
theorem dilF1_one_le_abs_of_not_dvd {ℓ : ℕ} {α : ℤ} (hα : ¬ (ℓ : ℤ) ∣ α) : 1 ≤ |(α : ℝ)| := by
  have hα0 : α ≠ 0 := by rintro rfl; exact hα (dvd_zero _)
  have : (1 : ℤ) ≤ |α| := Int.one_le_abs hα0
  rw [← Int.cast_abs]
  exact_mod_cast this

/-- `ℓ^{e j} ≤ Q^8` forces `Q^j ≤ Q^{8q}` for `Q = q^e` (`q < ℓ^q`). (The argument of
`dil_key_star`.) -/
theorem dilF1_pow_le_of_part {ℓ q e : ℕ} (hℓ : 1 < ℓ) (j : ℕ)
    (h : (ℓ : ℝ) ^ (e * j) ≤ ((q ^ e : ℕ) : ℝ) ^ 8) :
    ((q ^ e : ℕ) : ℝ) ^ j ≤ ((q ^ e : ℕ) : ℝ) ^ (8 * q) := by
  have hqℓ : (q : ℝ) ≤ (ℓ : ℝ) ^ q := by exact_mod_cast (Nat.lt_pow_self hℓ).le
  calc ((q ^ e : ℕ) : ℝ) ^ j = (q : ℝ) ^ (e * j) := by push_cast; rw [← pow_mul]
    _ ≤ ((ℓ : ℝ) ^ q) ^ (e * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) hqℓ _
    _ = ((ℓ : ℝ) ^ (e * j)) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (((q ^ e : ℕ) : ℝ) ^ 8) ^ q := pow_le_pow_left₀ (by positivity) h _
    _ = ((q ^ e : ℕ) : ℝ) ^ (8 * q) := by rw [← pow_mul]

/-- `ℓ^{e j}` divides `(q^e)^j` for `ℓ ∣ q`, so `e j ≤ v_ℓ((q^e)^j)`. -/
theorem dilF1_valuation_pow_ge {ℓ q e : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ q) (hQ : 2 ≤ q ^ e)
    (j : ℕ) : e * j ≤ padicValInt ℓ (((q ^ e : ℕ) : ℤ) ^ j) := by
  have hQj : (((q ^ e : ℕ) : ℤ) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : q ^ e ≠ 0))
  have hej : (ℓ : ℤ) ^ (e * j) ∣ ((q ^ e : ℕ) : ℤ) ^ j := by
    push_cast
    rw [← pow_mul, mul_comm e j, pow_mul, pow_mul]
    exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hℓq) _) _
  rcases (padicValInt_dvd_iff (p := ℓ) _ _).mp hej with h | h
  · exact absurd h hQj
  · exact h

/-- Paper: "If the `ℓ_0`-part of this power of `Q` exceeds `Q^8`, only the valuation of `l`
remains. Otherwise the power is `≤ Q^{8/λ}`" (here `Q^{8q}`): for `l ≠ 0`, `|k|, |l| ≤ Q^8` and
`α`, `β` bounded by `C` with `β` prime to `ℓ`, a nonzero `k Q^j α + l β` has `ℓ`-part at most
`2 C Q^{8+8q}`. -/
theorem dilF1_key_side {ℓ q e : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ q) (hQ : 2 ≤ q ^ e)
    (k l α β : ℤ) (C : ℝ) (hβ : ¬ (ℓ : ℤ) ∣ β) (hαC : |(α : ℝ)| ≤ C) (hβC : |(β : ℝ)| ≤ C)
    (hl : l ≠ 0) (hk8 : |(k : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 8)
    (hl8 : |(l : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 8) (j : ℕ)
    (hne : k * ((q ^ e : ℕ) : ℤ) ^ j * α + l * β ≠ 0) :
    (ℓ : ℝ) ^ padicValInt ℓ (k * ((q ^ e : ℕ) : ℤ) ^ j * α + l * β) ≤
      2 * C * ((q ^ e : ℕ) : ℝ) ^ (8 + 8 * q) := by
  set Q : ℕ := q ^ e with hQdef
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hC1 : 1 ≤ C := (dilF1_one_le_abs_of_not_dvd hβ).trans hβC
  have hlβ : l * β ≠ 0 := mul_ne_zero hl (by rintro rfl; exact hβ (dvd_zero _))
  have hvlβ : padicValInt ℓ (l * β) = padicValInt ℓ l := dilF1_padicValInt_mul_unit hl hβ
  have hQ8 : (Q : ℝ) ^ 8 ≤ (Q : ℝ) ^ (8 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
  by_cases hv : padicValInt ℓ l < padicValInt ℓ ((Q : ℤ) ^ j)
  · -- only the valuation of `l` remains
    have hdvd : (ℓ : ℤ) ^ (padicValInt ℓ (l * β) + 1) ∣ k * (Q : ℤ) ^ j * α := by
      rw [hvlβ]
      have h1 : (ℓ : ℤ) ^ (padicValInt ℓ l + 1) ∣ (Q : ℤ) ^ j :=
        (pow_dvd_pow _ (by omega)).trans (padicValInt_dvd _)
      exact (h1.mul_left k).mul_right α
    obtain ⟨_, hle⟩ := dil_padic_add_le hlβ hdvd
    calc (ℓ : ℝ) ^ padicValInt ℓ (k * (Q : ℤ) ^ j * α + l * β)
        ≤ (ℓ : ℝ) ^ padicValInt ℓ l := by
          rw [← hvlβ]; exact pow_le_pow_right₀ hℓ1.le hle
      _ ≤ |(l : ℝ)| := dil_pow_padicValInt_le hl
      _ ≤ (Q : ℝ) ^ 8 := hl8
      _ ≤ (Q : ℝ) ^ (8 + 8 * q) := hQ8
      _ ≤ 2 * C * (Q : ℝ) ^ (8 + 8 * q) := by
          have : (0 : ℝ) ≤ (Q : ℝ) ^ (8 + 8 * q) := by positivity
          nlinarith
  · -- the power of `Q` is at most `Q^{8q}`
    push Not at hv
    have hvej := dilF1_valuation_pow_ge hℓq hQ j
    have hℓej : (ℓ : ℝ) ^ (e * j) ≤ (Q : ℝ) ^ 8 :=
      calc (ℓ : ℝ) ^ (e * j) ≤ (ℓ : ℝ) ^ padicValInt ℓ l :=
            pow_le_pow_right₀ hℓ1.le (hvej.trans hv)
        _ ≤ |(l : ℝ)| := dil_pow_padicValInt_le hl
        _ ≤ (Q : ℝ) ^ 8 := hl8
    have hQj := dilF1_pow_le_of_part hℓ.out.one_lt j hℓej
    refine (dil_pow_padicValInt_le hne).trans ?_
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hQ0]
    have h1 : |(k : ℝ)| * (Q : ℝ) ^ j * |(α : ℝ)| ≤ (Q : ℝ) ^ 8 * (Q : ℝ) ^ (8 * q) * C :=
      mul_le_mul (mul_le_mul hk8 hQj (by positivity) (by positivity)) hαC (abs_nonneg _)
        (by positivity)
    have h2 : |(l : ℝ)| * |(β : ℝ)| ≤ (Q : ℝ) ^ 8 * C :=
      mul_le_mul hl8 hβC (abs_nonneg _) (by positivity)
    have h3 : (Q : ℝ) ^ 8 * (Q : ℝ) ^ (8 * q) = (Q : ℝ) ^ (8 + 8 * q) := by rw [← pow_add]
    have h4 : (Q : ℝ) ^ 8 * C ≤ (Q : ℝ) ^ (8 + 8 * q) * C :=
      mul_le_mul_of_nonneg_right hQ8 (by linarith)
    nlinarith

/-- Paper: `integer-fixed.tex` for two multipliers, selected base. With `Q = q^e`,
`ℓ ∣ q` and units `α`, `β` prime to `ℓ` bounded by `C`, a nonzero numerator `k Q^m α + l Q^c β`
of a near test (`l = 0`, `|k| ≤ Q^30`, `m ≤ c + 8`) or of a mixed test (`k, l ≠ 0`,
`|k|, |l| ≤ Q^8`) has `ℓ`-part at most `2 C Q^{40+8q} Q^c`. -/
theorem dilF1_key_star {ℓ q e : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ q) (hQ : 2 ≤ q ^ e)
    (k l α β : ℤ) (C : ℝ) (hα : ¬ (ℓ : ℤ) ∣ α) (hβ : ¬ (ℓ : ℤ) ∣ β)
    (hαC : |(α : ℝ)| ≤ C) (hβC : |(β : ℝ)| ≤ C) (m c : ℕ)
    (hcase : (l = 0 ∧ |(k : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 30 ∧ m ≤ c + 8) ∨
      (k ≠ 0 ∧ l ≠ 0 ∧ |(k : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 8 ∧ |(l : ℝ)| ≤ ((q ^ e : ℕ) : ℝ) ^ 8))
    (hne : k * ((q ^ e : ℕ) : ℤ) ^ m * α + l * ((q ^ e : ℕ) : ℤ) ^ c * β ≠ 0) :
    (ℓ : ℝ) ^ padicValInt ℓ (k * ((q ^ e : ℕ) : ℤ) ^ m * α + l * ((q ^ e : ℕ) : ℤ) ^ c * β) ≤
      2 * C * ((q ^ e : ℕ) : ℝ) ^ (40 + 8 * q) * ((q ^ e : ℕ) : ℝ) ^ c := by
  set Q : ℕ := q ^ e with hQdef
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hC1 : 1 ≤ C := (dilF1_one_le_abs_of_not_dvd hβ).trans hβC
  have hQZ : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hQpowle : ∀ j : ℕ, (ℓ : ℝ) ^ padicValInt ℓ ((Q : ℤ) ^ j) ≤ (Q : ℝ) ^ j := by
    intro j
    refine (dil_pow_padicValInt_le (pow_ne_zero _ hQZ)).trans ?_
    push_cast; rw [abs_pow, abs_of_pos hQ0]
  have hbig : (Q : ℝ) ^ (8 + 8 * q) ≤ (Q : ℝ) ^ (40 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
  rcases hcase with ⟨hl0, hk30, hm⟩ | ⟨hk0, hl0, hk8, hl8⟩
  · -- near test
    subst hl0
    have hsum : k * (Q : ℤ) ^ m * α + 0 * (Q : ℤ) ^ c * β = (k * (Q : ℤ) ^ m) * α := by ring
    rw [hsum] at hne ⊢
    have hkQ : k * (Q : ℤ) ^ m ≠ 0 := by
      intro h; apply hne; rw [h, zero_mul]
    rw [dilF1_padicValInt_mul_unit hkQ hα]
    refine (dil_pow_padicValInt_le hkQ).trans ?_
    push_cast
    rw [abs_mul, abs_pow, abs_of_pos hQ0]
    calc |(k : ℝ)| * (Q : ℝ) ^ m ≤ (Q : ℝ) ^ 30 * (Q : ℝ) ^ (c + 8) :=
          mul_le_mul hk30 (pow_le_pow_right₀ hQ1 hm) (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 38 * (Q : ℝ) ^ c := by ring
      _ ≤ 2 * C * (Q : ℝ) ^ (40 + 8 * q) * (Q : ℝ) ^ c := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Q : ℝ) ^ 38 ≤ (Q : ℝ) ^ (40 + 8 * q) := pow_le_pow_right₀ hQ1 (by omega)
          have : (0 : ℝ) ≤ (Q : ℝ) ^ (40 + 8 * q) := by positivity
          nlinarith
  · rcases le_or_gt c m with hcm | hmc
    · -- `m = c + j`: factor `Q^c`
      obtain ⟨j, rfl⟩ : ∃ j, m = c + j := ⟨m - c, by omega⟩
      have hsplit : k * (Q : ℤ) ^ (c + j) * α + l * (Q : ℤ) ^ c * β =
          (Q : ℤ) ^ c * (k * (Q : ℤ) ^ j * α + l * β) := by ring
      rw [hsplit] at hne ⊢
      have hy : k * (Q : ℤ) ^ j * α + l * β ≠ 0 := right_ne_zero_of_mul hne
      rw [dil_pow_padicValInt_mul (pow_ne_zero _ hQZ) hy]
      have hside := dilF1_key_side hℓq hQ k l α β C hβ hαC hβC hl0 hk8 hl8 j hy
      calc (ℓ : ℝ) ^ padicValInt ℓ ((Q : ℤ) ^ c) *
            (ℓ : ℝ) ^ padicValInt ℓ (k * (Q : ℤ) ^ j * α + l * β)
          ≤ (Q : ℝ) ^ c * (2 * C * (Q : ℝ) ^ (8 + 8 * q)) :=
            mul_le_mul (hQpowle c) hside (by positivity) (by positivity)
        _ ≤ (Q : ℝ) ^ c * (2 * C * (Q : ℝ) ^ (40 + 8 * q)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hbig (by linarith)
        _ = 2 * C * (Q : ℝ) ^ (40 + 8 * q) * (Q : ℝ) ^ c := by ring
    · -- `c = m + j`: factor `Q^m`
      obtain ⟨j, rfl⟩ : ∃ j, c = m + j := ⟨c - m, by omega⟩
      have hsplit : k * (Q : ℤ) ^ m * α + l * (Q : ℤ) ^ (m + j) * β =
          (Q : ℤ) ^ m * (l * (Q : ℤ) ^ j * β + k * α) := by ring
      rw [hsplit] at hne ⊢
      have hy : l * (Q : ℤ) ^ j * β + k * α ≠ 0 := right_ne_zero_of_mul hne
      rw [dil_pow_padicValInt_mul (pow_ne_zero _ hQZ) hy]
      have hside := dilF1_key_side hℓq hQ l k β α C hα hβC hαC hk0 hl8 hk8 j hy
      have hQm : (Q : ℝ) ^ m ≤ (Q : ℝ) ^ (m + j) := pow_le_pow_right₀ hQ1 (by omega)
      calc (ℓ : ℝ) ^ padicValInt ℓ ((Q : ℤ) ^ m) *
            (ℓ : ℝ) ^ padicValInt ℓ (l * (Q : ℤ) ^ j * β + k * α)
          ≤ (Q : ℝ) ^ (m + j) * (2 * C * (Q : ℝ) ^ (8 + 8 * q)) :=
            mul_le_mul ((hQpowle m).trans hQm) hside (by positivity) (by positivity)
        _ ≤ (Q : ℝ) ^ (m + j) * (2 * C * (Q : ℝ) ^ (40 + 8 * q)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hbig (by linarith)
        _ = 2 * C * (Q : ℝ) ^ (40 + 8 * q) * (Q : ℝ) ^ (m + j) := by ring

/-- Paper: "the distinct positive-degree terms of `P` make the two dilated derivatives linearly
independent": for `a ≠ b` positive and `B ≠ 0`, the numbers `A a^{j} + B b^{j}` do not vanish
at two different exponents. -/
theorem dilF1_two_exponents {A B : ℤ} {a b : ℕ} (hB : B ≠ 0) (hb : 0 < b) (hab : a ≠ b)
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (h1 : A * (a : ℤ) ^ j₁ + B * (b : ℤ) ^ j₁ = 0)
    (h2 : A * (a : ℤ) ^ j₂ + B * (b : ℤ) ^ j₂ = 0) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, j₂ = j₁ + (d + 1) := ⟨j₂ - j₁ - 1, by omega⟩
  have hkey : (B * (b : ℤ) ^ j₁) * ((b : ℤ) ^ (d + 1) - (a : ℤ) ^ (d + 1)) = 0 := by
    have e2 : A * (a : ℤ) ^ (j₁ + (d + 1)) + B * (b : ℤ) ^ (j₁ + (d + 1)) =
        (A * (a : ℤ) ^ j₁) * (a : ℤ) ^ (d + 1) + (B * (b : ℤ) ^ j₁) * (b : ℤ) ^ (d + 1) := by
      rw [pow_add, pow_add]; ring
    have hA : A * (a : ℤ) ^ j₁ = -(B * (b : ℤ) ^ j₁) := by linarith
    rw [e2, hA] at h2
    linear_combination h2
  have hBb : B * (b : ℤ) ^ j₁ ≠ 0 := mul_ne_zero hB (pow_ne_zero _ (by exact_mod_cast hb.ne'))
  have hpow : (b : ℤ) ^ (d + 1) = (a : ℤ) ^ (d + 1) := by
    have := (mul_eq_zero.mp hkey).resolve_left hBb
    linarith
  have hpowN : b ^ (d + 1) = a ^ (d + 1) := by exact_mod_cast hpow
  exact hab (Nat.pow_left_injective (by omega : d + 1 ≠ 0) hpowN).symm

/-- `ℓ ∤ w m^j` for `ℓ ∤ w`, `ℓ ∤ m`. -/
theorem dilF1_not_dvd_mul_pow {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {w m : ℕ} (hw : ¬ ℓ ∣ w)
    (hm : ¬ ℓ ∣ m) (j : ℕ) : ¬ (ℓ : ℤ) ∣ ((w : ℤ) * (m : ℤ) ^ j) := by
  intro h
  have h' : ℓ ∣ w * m ^ j := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul hℓ.out).mp h' with h1 | h1
  · exact hw h1
  · exact hm (hℓ.out.dvd_of_dvd_pow h1)

/-- `ℓ ∤ m^j` for `ℓ ∤ m`. -/
theorem dilF1_not_dvd_pow {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m : ℕ} (hm : ¬ ℓ ∣ m) (j : ℕ) :
    ¬ (ℓ : ℤ) ∣ ((m : ℤ) ^ j) := by
  intro h
  have h' : ℓ ∣ m ^ j := by exact_mod_cast h
  exact hm (hℓ.out.dvd_of_dvd_pow h')

/-- Paper: `integer-fixed.tex`, the key of test (iii) for two multipliers. For every
lower test of `F1` (near: the reference label within eight heights of `h_*`, `l = 0`,
`1 ≤ |k| ≤ Q^30`; mixed: `1 ≤ |k|, |l| ≤ Q^8`), with the multiplier `mult g` of each group (prime
to `ℓ`, at most the reference multiplier `p`, different from it outside the reference group):
every nonzero `μ_j` with `j ≤ s` has `ℓ`-part at most `2 p^s Q^{40+8q_*} Q^c`, and of two
exponents `j₁ < j₂` one has `μ_j ≠ 0`. -/
theorem dilF1_key {shape : LocalShape} (fixed : LocalFixed shape) {ε N : ℝ}
    (grid : LocalGrid fixed ε N) (hretained : fixed.retained = {fixed.reference})
    (hlabel : ∀ label : LocalLabel shape, label.2.1 = fixed.reference.2.1 →
      label.2 = fixed.reference.2)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓq : ℓ ∣ shape.base fixed.reference.2.1)
    (r w c : ℕ) (hw : ¬ ℓ ∣ w) (hQ2 : 2 ≤ localRadix fixed ε N)
    (hQsel : localBaseRadix fixed ε N fixed.reference.2.1 = localRadix fixed ε N)
    (hM : grid.commonModulus =
      w * localRadix fixed ε N ^ grid.lowerHeight fixed.reference.2.1)
    (hc : grid.retainedHeight + c = grid.lowerHeight fixed.reference.2.1)
    (hforeign : ∀ a, a ≠ fixed.reference.2.1 →
      ℓ ^ r * localBaseRadix fixed ε N a ^ grid.lowerHeight a ∣ grid.commonModulus)
    (hsize : (localRadix fixed ε N : ℝ) ^ 8 * (localRadix fixed ε N : ℝ) ^ c <
      ((ℓ ^ r : ℕ) : ℝ))
    (mult : Fin shape.groups → ℕ) (hmultℓ : ∀ g, ¬ ℓ ∣ mult g)
    (hmultle : ∀ g, mult g ≤ mult fixed.reference.1)
    (hmultne : ∀ g, g ≠ fixed.reference.1 → mult g ≠ mult fixed.reference.1)
    (s : ℕ) (label : LocalLabel shape) (h : ℕ) (k l : ℤ)
    (hh2 : h ≤ grid.lowerHeight label.2.1)
    (hcase : (LocalNear grid label h ∧ l = 0 ∧ 1 ≤ |(k : ℝ)| ∧
        |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 30) ∨
      (¬ LocalNear grid label h ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8 ∧
        1 ≤ |(l : ℝ)| ∧ |(l : ℝ)| ≤ (localRadix fixed ε N : ℝ) ^ 8)) :
    (∀ j, j ≤ s →
      dilF1Mu grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
        (mult label.1) (mult fixed.reference.1) k l j ≠ 0 →
      (ℓ : ℝ) ^ padicValInt ℓ (dilF1Mu grid.commonModulus
          (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
          (mult label.1) (mult fixed.reference.1) k l j) ≤
        2 * (mult fixed.reference.1 : ℝ) ^ s *
          (localRadix fixed ε N : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
          (localRadix fixed ε N : ℝ) ^ c) ∧
    (∀ j₁ j₂, j₁ < j₂ →
      dilF1Mu grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
        (mult label.1) (mult fixed.reference.1) k l j₁ ≠ 0 ∨
      dilF1Mu grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus
        (mult label.1) (mult fixed.reference.1) k l j₂ ≠ 0) := by
  set Q : ℕ := localRadix fixed ε N with hQdef
  set p : ℕ := mult fixed.reference.1 with hpdef
  have hQpos : 0 < Q := by omega
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hQZ : (Q : ℤ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have hmult0 : ∀ g, 0 < mult g := by
    intro g
    rcases Nat.eq_zero_or_pos (mult g) with h0 | h0
    · exact absurd (h0 ▸ dvd_zero ℓ) (hmultℓ g)
    · exact h0
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmult0 fixed.reference.1
  have hk0 : ∀ {k : ℤ}, 1 ≤ |(k : ℝ)| → k ≠ 0 := by
    intro k hk hk0; rw [hk0] at hk; simp at hk; linarith
  -- the target quotient `M/T_* = w Q^c`
  have hT : grid.commonModulus / grid.targetModulus = w * Q ^ c := by
    unfold LocalGrid.targetModulus
    rw [hM, ← hc, pow_add, mul_comm (Q ^ grid.retainedHeight) (Q ^ c), ← mul_assoc]
    exact Nat.mul_div_cancel _ (pow_pos hQpos _)
  have hwZ : ¬ (ℓ : ℤ) ∣ (w : ℤ) := by
    intro hdiv; exact hw (Int.natCast_dvd_natCast.mp hdiv)
  have hw0 : (w : ℤ) ≠ 0 := by
    intro h0; apply hwZ; rw [h0]; exact dvd_zero _
  -- the bound of the units `mult^j ≤ p^s`
  have hunit : ∀ g j, j ≤ s → |((((mult g : ℕ) : ℤ) ^ j : ℤ) : ℝ)| ≤ (p : ℝ) ^ s := by
    intro g j hj
    push_cast
    rw [abs_pow, Nat.abs_cast]
    calc (mult g : ℝ) ^ j ≤ (p : ℝ) ^ j :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmultle g) _
      _ ≤ (p : ℝ) ^ s := pow_le_pow_right₀ hp1 hj
  have hbound0 : (0 : ℝ) ≤ 2 * (p : ℝ) ^ s * (Q : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) *
      (Q : ℝ) ^ c := by positivity
  by_cases ha : label.2.1 = fixed.reference.2.1
  · -- the selected base: factor the unit `w`
    have hlab2 : label.2 = fixed.reference.2 := hlabel label ha
    have hhH : h ≤ grid.lowerHeight fixed.reference.2.1 := by rw [← ha]; exact hh2
    set m := grid.lowerHeight fixed.reference.2.1 - h with hmdef
    have hU : grid.commonModulus / localBaseRadix fixed ε N label.2.1 ^ h = w * Q ^ m := by
      rw [ha, hQsel, hM]
      have : Q ^ grid.lowerHeight fixed.reference.2.1 = Q ^ m * Q ^ h := by
        rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc]
      exact Nat.mul_div_cancel _ (pow_pos hQpos _)
    have hmu : ∀ j, dilF1Mu grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h)
        grid.targetModulus (mult label.1) p k l j =
        (k * (Q : ℤ) ^ m * ((mult label.1 : ℤ) ^ j) + l * (Q : ℤ) ^ c * ((p : ℤ) ^ j)) *
          (w : ℤ) := by
      intro j
      unfold dilF1Mu
      rw [hU, hT]
      push_cast
      ring
    -- the cases in the form of `dilF1_key_star`
    have hcase' : (l = 0 ∧ |(k : ℝ)| ≤ ((Q : ℕ) : ℝ) ^ 30 ∧ m ≤ c + 8) ∨
        (k ≠ 0 ∧ l ≠ 0 ∧ |(k : ℝ)| ≤ ((Q : ℕ) : ℝ) ^ 8 ∧ |(l : ℝ)| ≤ ((Q : ℕ) : ℝ) ^ 8) := by
      rcases hcase with ⟨hnear, hl, _, hk2⟩ | ⟨_, hk1, hk2, hl1, hl2⟩
      · left
        refine ⟨hl, hk2, ?_⟩
        have := hnear.2
        rw [abs_le] at this
        omega
      · exact Or.inr ⟨hk0 hk1, hk0 hl1, hk2, hl2⟩
    have hQform : Q = shape.base fixed.reference.2.1 ^
        (Int.floor (ε * (Real.log N / Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat :=
      rfl
    refine ⟨?_, ?_⟩
    · intro j hj hne
      rw [hmu j] at hne ⊢
      have hinner := left_ne_zero_of_mul hne
      rw [dilF1_padicValInt_mul_unit hinner hwZ]
      have key := dilF1_key_star (ℓ := ℓ) (q := shape.base fixed.reference.2.1)
        (e := (Int.floor (ε * (Real.log N /
          Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat) hℓq
        (by rw [← hQform]; exact hQ2) k l ((mult label.1 : ℤ) ^ j) ((p : ℤ) ^ j) ((p : ℝ) ^ s)
        (dilF1_not_dvd_pow (hmultℓ _) j) (dilF1_not_dvd_pow (hmultℓ _) j)
        (hunit label.1 j hj) (hunit fixed.reference.1 j hj) m c
        (by rw [← hQform]; exact hcase') (by rw [← hQform]; exact hinner)
      rw [← hQform] at key
      exact key
    · intro j₁ j₂ hj
      rcases hcase with ⟨hnear, hl, hk1, _⟩ | ⟨hnot, hk1, hk2, hl1, hl2⟩
      · -- near: `μ_j = w k Q^m m^j ≠ 0`
        left
        rw [hmu j₁, hl]
        refine mul_ne_zero ?_ hw0
        rw [zero_mul, zero_mul, add_zero]
        exact mul_ne_zero (mul_ne_zero (hk0 hk1) (pow_ne_zero _ hQZ))
          (pow_ne_zero _ (by exact_mod_cast (hmult0 _).ne'))
      · by_cases hg : label.1 = fixed.reference.1
        · -- the reference label: `k Q^m + l Q^c ≠ 0` by `dil_key_star`
          left
          have hlab : label = fixed.reference := Prod.ext hg hlab2
          have hfar : ¬ |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8 := by
            intro hd
            apply hnot
            refine ⟨?_, hd⟩
            rw [hlab, hretained]
            exact Finset.mem_singleton_self _
          rw [abs_le] at hfar
          have hcase'' : (l = 0 ∧ 1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ((Q : ℕ) : ℝ) ^ 30 ∧ m ≤ c + 8) ∨
              (1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ((Q : ℕ) : ℝ) ^ 8 ∧ 1 ≤ |(l : ℝ)| ∧
                |(l : ℝ)| ≤ ((Q : ℕ) : ℝ) ^ 8 ∧ (m + 9 ≤ c ∨ c + 9 ≤ m)) :=
            Or.inr ⟨hk1, hk2, hl1, hl2, by omega⟩
          have key := dil_key_star (ℓ := ℓ) (q := shape.base fixed.reference.2.1)
            (e := (Int.floor (ε * (Real.log N /
              Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat) hℓq
            (by rw [← hQform]; exact hQ2) k l m c (by rw [← hQform]; exact hcase'')
          rw [← hQform] at key
          rw [hmu j₁, hg]
          have hsplit : (k * (Q : ℤ) ^ m * ((p : ℤ) ^ j₁) + l * (Q : ℤ) ^ c * ((p : ℤ) ^ j₁)) *
              (w : ℤ) = (k * (Q : ℤ) ^ m + l * (Q : ℤ) ^ c) * ((p : ℤ) ^ j₁ * (w : ℤ)) := by
            ring
          rw [hsplit]
          exact mul_ne_zero key.1 (mul_ne_zero
            (pow_ne_zero _ (by exact_mod_cast (hmult0 _).ne')) hw0)
        · -- another group: the two exponents
          by_contra hboth
          push Not at hboth
          obtain ⟨h1, h2⟩ := hboth
          rw [hmu j₁] at h1
          rw [hmu j₂] at h2
          have h1' := (mul_eq_zero.mp h1).resolve_right hw0
          have h2' := (mul_eq_zero.mp h2).resolve_right hw0
          refine dilF1_two_exponents (A := k * (Q : ℤ) ^ m) (B := l * (Q : ℤ) ^ c)
            (mul_ne_zero (hk0 hl1) (pow_ne_zero _ hQZ)) (hmult0 _) (hmultne _ hg) hj ?_ ?_
          · linear_combination h1'
          · linear_combination h2'
  · -- a foreign base: only mixed tests, and `R ∣ M/U'`
    have hnot : ¬ LocalNear grid label h := by
      intro hnear
      apply ha
      have := hnear.1
      rw [hretained, Finset.mem_singleton] at this
      rw [this]
    rcases hcase with ⟨hnear, _⟩ | ⟨_, hk1, hk2, hl1, hl2⟩
    · exact absurd hnear hnot
    obtain ⟨f, hf⟩ := hforeign label.2.1 ha
    have hQa : 0 < localBaseRadix fixed ε N label.2.1 := by
      unfold localBaseRadix
      exact pow_pos (by have := shape.base_ge_two label.2.1; omega) _
    have hU : grid.commonModulus / localBaseRadix fixed ε N label.2.1 ^ h =
        ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) * f) := by
      rw [hf]
      have : localBaseRadix fixed ε N label.2.1 ^ grid.lowerHeight label.2.1 =
          localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) *
            localBaseRadix fixed ε N label.2.1 ^ h := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have : ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) *
            localBaseRadix fixed ε N label.2.1 ^ h) * f =
          ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^ (grid.lowerHeight label.2.1 - h) * f) *
            localBaseRadix fixed ε N label.2.1 ^ h := by ring
      rw [this]
      exact Nat.mul_div_cancel _ (pow_pos hQa _)
    have hl0 : l ≠ 0 := hk0 hl1
    have hY : ((Q : ℕ) : ℤ) ^ c ≠ 0 := pow_ne_zero _ hQZ
    have hlY : |((l * ((Q : ℕ) : ℤ) ^ c : ℤ) : ℝ)| ≤ (Q : ℝ) ^ 8 * (Q : ℝ) ^ c := by
      push_cast
      rw [abs_mul, abs_pow, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right hl2 (by positivity)
    have hsize' : |((l * ((Q : ℕ) : ℤ) ^ c : ℤ) : ℝ)| < (ℓ : ℝ) ^ r := by
      have h2 := hsize
      push_cast at h2
      linarith
    have hforeign_j : ∀ j, dilF1Mu grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h)
        grid.targetModulus (mult label.1) p k l j ≠ 0 ∧
        (ℓ : ℝ) ^ padicValInt ℓ (dilF1Mu grid.commonModulus
          (localBaseRadix fixed ε N label.2.1 ^ h) grid.targetModulus (mult label.1) p k l j) ≤
          |((l * ((Q : ℕ) : ℤ) ^ c : ℤ) : ℝ)| := by
      intro j
      have hxdvd : (ℓ : ℤ) ^ r ∣ k * ((ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^
          (grid.lowerHeight label.2.1 - h) * f) : ℕ) : ℤ) * (mult label.1 : ℤ) ^ j := by
        apply Dvd.dvd.mul_right
        apply Dvd.dvd.mul_left
        push_cast
        exact Dvd.intro _ rfl
      have key := dil_key_foreign r _ l ((w : ℤ) * (p : ℤ) ^ j) (((Q : ℕ) : ℤ) ^ c) hxdvd
        (dilF1_not_dvd_mul_pow hw (hmultℓ _) j) hl0 hY hsize'
      have hform : dilF1Mu grid.commonModulus (localBaseRadix fixed ε N label.2.1 ^ h)
          grid.targetModulus (mult label.1) p k l j =
          k * ((ℓ ^ r * (localBaseRadix fixed ε N label.2.1 ^
            (grid.lowerHeight label.2.1 - h) * f) : ℕ) : ℤ) * (mult label.1 : ℤ) ^ j +
            l * ((w : ℤ) * (p : ℤ) ^ j) * ((Q : ℕ) : ℤ) ^ c := by
        unfold dilF1Mu
        rw [hU, hT]
        push_cast
        ring
      rw [hform]
      exact key
    refine ⟨fun j _ _ => (hforeign_j j).2.trans (hlY.trans ?_), fun j₁ _ _ =>
      Or.inl (hforeign_j j₁).1⟩
    have h2 : (Q : ℝ) ^ 8 ≤ (Q : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) :=
      pow_le_pow_right₀ hQ1 (by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity :
      (0 : ℝ) ≤ (Q : ℝ) ^ c)
    have h4 : (Q : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) * (Q : ℝ) ^ c ≤
        2 * (p : ℝ) ^ s * (Q : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) * (Q : ℝ) ^ c := by
      have hps : (1 : ℝ) ≤ (p : ℝ) ^ s := one_le_pow₀ hp1
      have h0 : (0 : ℝ) ≤ (Q : ℝ) ^ (40 + 8 * shape.base fixed.reference.2.1) * (Q : ℝ) ^ c := by
        positivity
      nlinarith
    linarith

end GelfondSarnak.AutomaticOrbits
