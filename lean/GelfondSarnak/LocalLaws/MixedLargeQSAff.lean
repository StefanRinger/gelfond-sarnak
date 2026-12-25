import GelfondSarnak.LocalLaws.MixedLargeQSDefs

/-!
# Mixed character bounds, case Q: the exact congruence `cllt:jointlow`

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Affine relations and
inactive lower windows", case Q: "the ordinary lower input satisfies the exact relation
`P_{i0}(z+dt) ≡ P_{i0}(z) + Ω_i(x) t (mod M_b)`, `Ω_i(x) = d P_{i0}'(x)`, `z ≡ x mod R_0`.
For `s = 1` this is an equality. Otherwise all terms of order at least two in `dt` are multiples
of `D_0²`, since `B_0 P_{i0} ∈ ℤ[x]`. This suffices as `M_b ∣ D_0²`. The change from `z` to `x`
in the derivative costs a multiple of `D_0 R_0 = M_b`."

* `mixedQIntPoly`: the integer polynomial `B₀ P`;
* `mixedQOmega_cast`: `Ω = B₀ D₀ u m P'(m(y + x))` exactly;
* `mixedQ_jointlow_rat`: the congruence over `ℚ` for `d = B₀ D₀ u`;
* `mixedQPoly`: the data polynomial `P_{i0}(z) = P(m(y + z))` over `ℝ`;
* `mixedQ_Mb_dvd`: `M_b ∣ D₀²` and `M_b = D₀ R₀` for `s ≥ 2`;
* `mixedQ_jointlow`: the congruence in the form of `MixedLocalHypQ.congr`;
* `mixedQPoly_integral`: integral values at integers.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Polynomial

/-! ## 1. The integer polynomial `B₀ P` -/

/-- The integer polynomial `B₀ P` (coefficients `num(B₀ c_i)`). -/
def mixedQIntPoly (P : Polynomial ℚ) (B₀ : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((B₀ : ℚ) * P.coeff i).num * X ^ i

theorem mixedQIntPoly_map {P : Polynomial ℚ} {B₀ : ℕ} (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) :
    (mixedQIntPoly P B₀).map (Int.castRingHom ℚ) = C (B₀ : ℚ) * P := by
  ext i
  rw [coeff_map, coeff_C_mul]
  unfold mixedQIntPoly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · simp only [eq_intCast]
    exact Rat.coe_int_num_of_den_eq_one (hB i)
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    simp

theorem mixedQIntPoly_eval {P : Polynomial ℚ} {B₀ : ℕ} (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    (w : ℤ) : (((mixedQIntPoly P B₀).eval w : ℤ) : ℚ) = (B₀ : ℚ) * P.eval (w : ℚ) := by
  have h := eval_intCast_map (Int.castRingHom ℚ) (mixedQIntPoly P B₀) w
  rw [mixedQIntPoly_map hB, eval_mul, eval_C] at h
  rw [h]
  simp

theorem mixedQIntPoly_deriv_eval {P : Polynomial ℚ} {B₀ : ℕ}
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (w : ℤ) :
    (((mixedQIntPoly P B₀).derivative.eval w : ℤ) : ℚ) = (B₀ : ℚ) * P.derivative.eval (w : ℚ) := by
  have h := eval_intCast_map (Int.castRingHom ℚ) (mixedQIntPoly P B₀).derivative w
  rw [← derivative_map, mixedQIntPoly_map hB, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_mul, eval_C] at h
  rw [h]
  simp

/-- `Ω = B₀ D₀ u m P'(m(y + x))` exactly (the value is integral). -/
theorem mixedQOmega_cast {P : Polynomial ℚ} {B₀ : ℕ} (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    (D₀ : ℕ) (u m y x : ℤ) :
    ((mixedQOmega P B₀ D₀ u m y x : ℤ) : ℚ) =
      (B₀ : ℚ) * D₀ * u * m * P.derivative.eval ((m : ℚ) * ((y : ℚ) + x)) := by
  have hw : ((m : ℚ) * ((y : ℚ) + x)) = ((m * (y + x) : ℤ) : ℚ) := by push_cast; ring
  have he : (B₀ : ℚ) * D₀ * u * m * P.derivative.eval ((m : ℚ) * ((y : ℚ) + x)) =
      ((D₀ * u * m * (mixedQIntPoly P B₀).derivative.eval (m * (y + x)) : ℤ) : ℚ) := by
    push_cast
    rw [mixedQIntPoly_deriv_eval hB, ← hw]
    ring
  unfold mixedQOmega
  rw [he, Int.floor_intCast]

/-! ## 2. The congruence over `ℚ` -/

/-- Paper: eq. `cllt:jointlow` over `ℚ`, `d = B₀ D₀ u`: for `z ≡ x (mod R₀)`,
`P(m(y + z) + m d t) = P(m(y + z)) + Ω t + k M_b` with integral `k`, provided `deg P ≤ 1`
(then `k = 0`) or `M_b ∣ D₀²` and `M_b ∣ D₀ R₀`. -/
theorem mixedQ_jointlow_rat {P : Polynomial ℚ} {B₀ : ℕ} (hB₀ : 1 ≤ B₀)
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (D₀ R₀ Mb : ℕ)
    (hdeg : P.natDegree ≤ 1 ∨ ((Mb : ℤ) ∣ (D₀ : ℤ) ^ 2 ∧ (Mb : ℤ) ∣ (D₀ : ℤ) * R₀))
    (u m y x z t : ℤ) (hzx : z ≡ x [ZMOD (R₀ : ℤ)]) :
    ∃ k : ℤ, P.eval ((m : ℚ) * ((y : ℚ) + z) + (m : ℚ) * ((B₀ : ℚ) * D₀ * u) * t) =
      P.eval ((m : ℚ) * ((y : ℚ) + z)) + (mixedQOmega P B₀ D₀ u m y x : ℚ) * t + k * Mb := by
  rw [mixedQOmega_cast hB]
  rcases hdeg with h1 | ⟨hD2, hDR⟩
  · refine ⟨0, ?_⟩
    have hP := eq_X_add_C_of_natDegree_le_one h1
    set c1 := P.coeff 1 with hc1
    set c0 := P.coeff 0 with hc0
    have hev : ∀ w, P.eval w = c1 * w + c0 := fun w => by rw [hP]; simp
    have hd : P.derivative = C c1 := by rw [hP]; simp
    simp only [hev, hd, eval_C]
    push_cast
    ring
  · have hB0 : (B₀ : ℚ) ≠ 0 := by exact_mod_cast (by omega : B₀ ≠ 0)
    obtain ⟨κ, hκ⟩ := binomExpansion (mixedQIntPoly P B₀) (m * (y + z)) (B₀ * D₀ * u * m * t)
    obtain ⟨r, hr⟩ : (R₀ : ℤ) ∣ z - x := Int.ModEq.dvd hzx.symm
    obtain ⟨j, hj⟩ := Polynomial.sub_dvd_eval_sub (m * (y + z)) (m * (y + x))
      (mixedQIntPoly P B₀).derivative
    obtain ⟨k₁, hk₁⟩ := hDR
    obtain ⟨k₂, hk₂⟩ := hD2
    set K : ℤ := u * m * t * j * m * r * k₁ + κ * B₀ * (u * m * t) ^ 2 * k₂ with hK
    have hint : (mixedQIntPoly P B₀).eval (m * (y + z) + B₀ * D₀ * u * m * t) =
        (mixedQIntPoly P B₀).eval (m * (y + z)) +
          B₀ * (D₀ * u * m * (mixedQIntPoly P B₀).derivative.eval (m * (y + x))) * t +
          B₀ * (K * Mb) := by
      rw [hK]
      linear_combination hκ + ((B₀ : ℤ) * D₀ * u * m * t) * hj +
        ((B₀ : ℤ) * D₀ * u * m * t * j * m) * hr + ((B₀ : ℤ) * u * m * t * j * m * r) * hk₁ +
        (κ * (B₀ : ℤ) ^ 2 * (u * m * t) ^ 2) * hk₂
    refine ⟨K, ?_⟩
    have e1 : (((mixedQIntPoly P B₀).eval (m * (y + z) + B₀ * D₀ * u * m * t) : ℤ) : ℚ) =
        B₀ * P.eval ((m : ℚ) * ((y : ℚ) + z) + (m : ℚ) * ((B₀ : ℚ) * D₀ * u) * t) := by
      rw [mixedQIntPoly_eval hB]; congr 2; push_cast; ring
    have e2 : (((mixedQIntPoly P B₀).eval (m * (y + z)) : ℤ) : ℚ) =
        B₀ * P.eval ((m : ℚ) * ((y : ℚ) + z)) := by
      rw [mixedQIntPoly_eval hB]; push_cast; ring_nf
    have e3 : (((mixedQIntPoly P B₀).derivative.eval (m * (y + x)) : ℤ) : ℚ) =
        B₀ * P.derivative.eval ((m : ℚ) * ((y : ℚ) + x)) := by
      rw [mixedQIntPoly_deriv_eval hB]; push_cast; ring_nf
    have hq := congrArg (fun n : ℤ => (n : ℚ)) hint
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hq
    apply mul_left_cancel₀ hB0
    linear_combination -e1 + hq + e2 + ((B₀ : ℚ) * D₀ * u * m * t) * e3

/-! ## 3. The data polynomial -/

/-- The data polynomial `P_{i0}(z) = P(m(y + z))` over `ℝ`. -/
def mixedQPoly (P : Polynomial ℚ) (m y : ℤ) : Polynomial ℝ :=
  (P.map (algebraMap ℚ ℝ)).comp (C ((m : ℝ) * y) + C (m : ℝ) * X)

theorem mixedQPoly_eval (P : Polynomial ℚ) (m y : ℤ) (r : ℝ) :
    (mixedQPoly P m y).eval r = (P.map (algebraMap ℚ ℝ)).eval ((m : ℝ) * y + m * r) := by
  simp [mixedQPoly, eval_comp]

theorem mixedQ_eval_map_rat (P : Polynomial ℚ) (r : ℚ) :
    (P.map (algebraMap ℚ ℝ)).eval (r : ℝ) = ((P.eval r : ℚ) : ℝ) := by
  rw [eval_map]
  have := Polynomial.eval₂_at_apply (p := P) (algebraMap ℚ ℝ) r
  simpa using this

theorem mixedQPoly_eval_int (P : Polynomial ℚ) (m y w : ℤ) :
    (mixedQPoly P m y).eval (w : ℝ) = ((P.eval ((m : ℚ) * ((y : ℚ) + w)) : ℚ) : ℝ) := by
  rw [mixedQPoly_eval]
  have e : (m : ℝ) * y + m * w = ((((m : ℚ) * ((y : ℚ) + w)) : ℚ) : ℝ) := by push_cast; ring
  rw [e, mixedQ_eval_map_rat]

theorem mixedQPoly_natDegree {P : Polynomial ℚ} {m : ℤ} (hm : m ≠ 0) (y : ℤ) :
    (mixedQPoly P m y).natDegree = P.natDegree := by
  unfold mixedQPoly
  have hlin : (C ((m : ℝ) * y) + C (m : ℝ) * X).natDegree = 1 := by
    rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ (by exact_mod_cast hm)]
  rw [natDegree_comp, hlin, mul_one, natDegree_map]

theorem mixedQPoly_leadingCoeff {P : Polynomial ℚ} {m : ℤ} (hm : m ≠ 0) (y : ℤ) :
    (mixedQPoly P m y).leadingCoeff = (P.leadingCoeff : ℝ) * (m : ℝ) ^ P.natDegree := by
  unfold mixedQPoly
  have hlin : (C ((m : ℝ) * y) + C (m : ℝ) * X).natDegree = 1 := by
    rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ (by exact_mod_cast hm)]
  have hl : (C ((m : ℝ) * y) + C (m : ℝ) * X).leadingCoeff = (m : ℝ) := by
    rw [leadingCoeff_add_of_degree_lt]
    · exact leadingCoeff_C_mul_X _
    · rw [degree_C_mul_X (by exact_mod_cast hm)]
      exact lt_of_le_of_lt degree_C_le (by norm_num)
  rw [leadingCoeff_comp (by rw [hlin]; norm_num), leadingCoeff_map, natDegree_map, hl]
  simp

/-- Integral values at integers: `P_{i0}(z) = P(m(y + z))` is integral when `P` is integral at
the positive integers and `m(y + z) ≥ 1`. -/
theorem mixedQPoly_integral {P : Polynomial ℚ} (hP : IntValuedPos P) (m y z : ℤ)
    (hpos : 1 ≤ m * (y + z)) : ∃ k : ℤ, (mixedQPoly P m y).eval (z : ℝ) = k := by
  rw [mixedQPoly_eval_int]
  obtain ⟨k, hk⟩ := hP (m * (y + z)).toNat (by omega)
  refine ⟨k, ?_⟩
  have e : ((m : ℚ) * ((y : ℚ) + z)) = (((m * (y + z)).toNat : ℕ) : ℚ) := by
    have : (((m * (y + z)).toNat : ℕ) : ℤ) = m * (y + z) := Int.toNat_of_nonneg (by omega)
    have h2 : ((((m * (y + z)).toNat : ℕ) : ℤ) : ℚ) = ((m * (y + z) : ℤ) : ℚ) := by rw [this]
    push_cast at h2
    rw [h2]
  rw [e, hk]
  simp

/-! ## 4. The moduli -/

/-- For `s ≥ 2`: `M_b ∣ D₀²` and `M_b ∣ D₀ R₀` (in fact `M_b = D₀ R₀`). -/
theorem mixedQ_Mb_dvd {q s : ℕ} (hs : 2 ≤ s) {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    (mixedQMb q s ε N : ℤ) ∣ (mixedQD0 q s ε N : ℤ) ^ 2 ∧
      (mixedQMb q s ε N : ℤ) ∣ (mixedQD0 q s ε N : ℤ) * (mixedQR0 q s ε N) := by
  have hm := mixedQ_exp_mono (a := 1 / 4) (b := 3 / 4) hε (by norm_num) (by norm_num) h
  set e14 := mixedQExp q ε N (1 / 4)
  set e34 := mixedQExp q ε N (3 / 4)
  set e15 := mixedQExp q ε N (1 / 5)
  have hs1 : s ≠ 1 := by omega
  have hH : mixedQH1 q s ε N = (s + 1) * e34 + e15 - e14 := by simp [mixedQH1, hs1, e14, e34, e15]
  have hh : mixedQHstar q s ε N = s * e34 + e15 := by simp [mixedQHstar, hs1, e34, e15]
  have hR : mixedQR0 q s ε N = mixedQRadix q ε N ^ e34 := by simp [mixedQR0, hs1, e34]
  set Q := mixedQRadix q ε N
  have hD : mixedQD0 q s ε N = Q ^ (s * e34 + e15 - e14) := by
    simp only [mixedQD0, hh]; rfl
  have hMb : mixedQMb q s ε N = Q ^ ((s + 1) * e34 + e15 - e14) := by
    simp only [mixedQMb, hH]; rfl
  have hse : 2 * e34 ≤ s * e34 := Nat.mul_le_mul_right _ hs
  constructor
  · rw [hMb, hD]
    push_cast
    rw [← pow_mul]
    refine pow_dvd_pow _ ?_
    have : (s + 1) * e34 = s * e34 + e34 := by ring
    omega
  · rw [hMb, hD, hR]
    push_cast
    rw [← pow_add]
    refine pow_dvd_pow _ ?_
    have : (s + 1) * e34 = s * e34 + e34 := by ring
    omega

/-- Paper: eq. `cllt:jointlow` in the form of `MixedLocalHypQ.congr`, for the data polynomial
`P_{i0} = mixedQPoly P m y`, the step `d = B₀ D₀ u` and the slope `mixedQOmega`. -/
theorem mixedQ_jointlow {P : Polynomial ℚ} {B₀ : ℕ} (hB₀ : 1 ≤ B₀)
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    {q : ℕ} {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) (u m y x z t : ℤ)
    (hzx : z ≡ x [ZMOD (mixedQR0 q P.natDegree ε N : ℤ)]) :
    ∃ k : ℤ, (mixedQPoly P m y).eval ((z : ℝ) +
        ((B₀ * mixedQD0 q P.natDegree ε N * u : ℤ) : ℝ) * t) =
      (mixedQPoly P m y).eval (z : ℝ) +
        ((mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m y x : ℤ) : ℝ) * t +
        (k : ℝ) * (mixedQMb q P.natDegree ε N : ℝ) := by
  have hdeg : P.natDegree ≤ 1 ∨ ((mixedQMb q P.natDegree ε N : ℤ) ∣
      (mixedQD0 q P.natDegree ε N : ℤ) ^ 2 ∧ (mixedQMb q P.natDegree ε N : ℤ) ∣
        (mixedQD0 q P.natDegree ε N : ℤ) * (mixedQR0 q P.natDegree ε N)) := by
    by_cases h1 : P.natDegree ≤ 1
    · exact Or.inl h1
    · exact Or.inr (mixedQ_Mb_dvd (by omega) hε h)
  obtain ⟨k, hk⟩ := mixedQ_jointlow_rat hB₀ hB (mixedQD0 q P.natDegree ε N)
    (mixedQR0 q P.natDegree ε N) (mixedQMb q P.natDegree ε N) hdeg u m y x z t hzx
  refine ⟨k, ?_⟩
  rw [mixedQPoly_eval_int, mixedQPoly_eval]
  have e : (m : ℝ) * y + m * ((z : ℝ) + ((B₀ * mixedQD0 q P.natDegree ε N * u : ℤ) : ℝ) * t) =
      ((((m : ℚ) * ((y : ℚ) + z) + (m : ℚ) * ((B₀ : ℚ) * (mixedQD0 q P.natDegree ε N) * u) * t :
        ℚ)) : ℝ) := by
    push_cast; ring
  rw [e, mixedQ_eval_map_rat, hk]
  push_cast
  ring

end GelfondSarnak.LocalLaws
