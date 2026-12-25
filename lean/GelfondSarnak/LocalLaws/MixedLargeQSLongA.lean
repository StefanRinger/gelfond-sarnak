import GelfondSarnak.LocalLaws.MixedLargeQSHypI

/-!
# Mixed character bounds, case Q: the readings `R_i(z)` and the actual summand

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q: the integer
readings `R_i(z) = P(m_i z)` of the data polynomials, the identification of the summand
`f(m_1 y)` (resp. `f(m_1 y) conj f(m_2 y)`) with `mixedQAct`, and the Diophantine gap of the
leading coefficient `φ A m_1^s` used in the arc count (Type I, Liouville bound for `1/φ`).

* `mixedQ_intEval_toNat`: `(intEval P n).toNat = ⌊P(n)⌋₊` at positive integers;
* `mixedQ_VN_eq`, `mixedQ_VN_int`: the readings are the values at nonnegative values;
* `mixedQVR_eq_R`: `R_i(z) = B_p^{-1} ∑ a_l (m_i z)^l`;
* `mixedQ_act_typeI`, `mixedQ_act_typeII`: the summand is `mixedQAct`;
* `mixedQ_circleNorm_div`: `‖x‖ ≤ B ‖x / B‖`;
* `mixedQ_gap_typeI`: the gap hypothesis of `mixedQ_smoothbad_card` in Type I.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open scoped ComplexConjugate

/-- `(intEval P n).toNat = ⌊P(n)⌋₊` at the positive integers. -/
theorem mixedQ_intEval_toNat {P : Polynomial ℚ} (hP : IntValuedPos P) {n : ℕ} (hn : 1 ≤ n) :
    (intEval P n).toNat = ⌊(P.map (algebraMap ℚ ℝ)).eval (n : ℝ)⌋₊ := by
  obtain ⟨k, hk⟩ := hP n hn
  have h1 : intEval P n = k := by
    unfold intEval; rw [hk]; exact Int.floor_intCast k
  have h2 : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) = (k : ℝ) := by
    have := mixedQ_eval_map_rat P (n : ℚ)
    push_cast at this
    rw [this, hk]; push_cast; rfl
  rw [h1, h2, ← Int.floor_toNat, Int.floor_intCast]

section readings

variable {sh : MixedQShape} (pp : MixedQSPoly sh)

/-- `R_i(z) = B_p^{-1} ∑ a_l (m_i z)^l`. -/
theorem mixedQVR_eq_R (i : Fin sh.ng) (z : ℝ) :
    mixedQVR pp i z = csmp2PolyR pp.P.natDegree (csmp4A pp.P) (csmp4Bp pp.P) ((pp.mm i : ℝ) * z) := by
  unfold mixedQVR
  rw [mixedQPoly_eval_R]
  congr 1; push_cast; ring

/-- The reading is the value when the value is nonnegative. -/
theorem mixedQ_VN_eq (hP : IntValuedPos pp.P) (i : Fin sh.ng) (z : ℤ)
    (h0 : 0 ≤ mixedQVR pp i z) : ((mixedQVN pp i z : ℕ) : ℝ) = mixedQVR pp i z := by
  obtain ⟨k, hk⟩ := mixedQPoly_integral_all hP (pp.mm i) 0 z
  have hk' : mixedQVR pp i z = k := hk
  rw [hk'] at h0 ⊢
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast h0
  unfold mixedQVN
  rw [hk', ← Int.floor_toNat, Int.floor_intCast]
  exact_mod_cast Int.toNat_of_nonneg hk0

/-- The reading of a positive argument is `⌊P(m_i z)⌋₊`. -/
theorem mixedQ_VN_int (hP : IntValuedPos pp.P) (i : Fin sh.ng) (m : ℕ) (hm : pp.mm i = m)
    (y : ℕ) (hy : 1 ≤ m * y) :
    mixedQVN pp i (y : ℤ) = (intEval pp.P (m * y)).toNat := by
  rw [mixedQ_intEval_toNat hP hy]
  unfold mixedQVN mixedQVR
  rw [mixedQPoly_eval, hm]
  congr 2
  push_cast; ring

end readings

/-- Paper: `cllt:mixed-translation`, Type I: the summand `f(m_1 y)` is the actual product
`mixedQAct` of the data with `m_1`. -/
theorem mixedQ_act_typeI {P : Polynomial ℚ} {q : ℕ} (hP : IntValuedPos P) {sh : MixedQShape}
    (pp : MixedQSPoly sh) (hPP : pp.P = P) (hng : sh.ng = 1) (hq : sh.q = q) (θ α : ℝ)
    (D : Polynomial ℝ) (m₁ : ℕ) (hm : ∀ i, pp.mm i = m₁) (y : ℕ) (hy : 1 ≤ m₁ * y) :
    mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α) D (m₁ * y) =
      mixedQAct pp θ α D (y : ℤ) := by
  subst hPP
  unfold mixedPhase mixedQAct
  have h0 : ∀ i : Fin sh.ng, i = ⟨0, by omega⟩ := fun i => Fin.ext (by have := i.2; omega)
  letI : Unique (Fin sh.ng) := ⟨⟨⟨0, by omega⟩⟩, h0⟩
  rw [Fintype.prod_unique]
  set i₀ : Fin sh.ng := default
  have hs : ccharSign i₀ = 1 := by
    unfold ccharSign; rw [if_pos]; exact congrArg Fin.val (h0 i₀)
  have hVN := mixedQ_VN_int pp hP i₀ m₁ (hm i₀) y hy
  rw [hs, one_mul, eR_eq_e, Finset.sum_singleton, Fin.sum_univ_one, Finset.sum_singleton,
    add_zero, hm i₀, hq]
  unfold zeckZ ordZ
  rw [← hVN]
  push_cast
  ring_nf

/-- Paper: `cllt:mixed-translation`, Type II: the summand `f(m_1 y) conj f(m_2 y)` is the
actual product `mixedQAct` of the data with `(m_1, m_2)` (signs `+1, −1`). -/
theorem mixedQ_act_typeII {P : Polynomial ℚ} {q : ℕ} (hP : IntValuedPos P) {sh : MixedQShape}
    (pp : MixedQSPoly sh) (hPP : pp.P = P) (hng : sh.ng = 2) (hq : sh.q = q) (θ α : ℝ)
    (D : Polynomial ℝ) (m₁ m₂ : ℕ) (hm1 : pp.mm ⟨0, by omega⟩ = m₁)
    (hm2 : pp.mm ⟨1, by omega⟩ = m₂) (y : ℕ) (hy1 : 1 ≤ m₁ * y) (hy2 : 1 ≤ m₂ * y) :
    mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α) D (m₁ * y) *
      conj (mixedPhase P (fun _ : Fin 1 => q) {0} (fun _ => {0}) (fun _ => θ) (fun _ _ => α) D
        (m₂ * y)) = mixedQAct pp θ α D (y : ℤ) := by
  subst hPP
  have hV1 := mixedQ_VN_int pp hP ⟨0, by omega⟩ m₁ hm1 y hy1
  have hV2 := mixedQ_VN_int pp hP ⟨1, by omega⟩ m₂ hm2 y hy2
  unfold mixedQAct
  have hprod : ∀ F : Fin sh.ng → ℂ, ∏ i, F i = F ⟨0, by omega⟩ * F ⟨1, by omega⟩ := by
    intro F
    rw [Fintype.prod_equiv (finCongr hng) F (F ∘ (finCongr hng).symm) (fun i => by simp),
      Fin.prod_univ_two]
    rfl
  rw [hprod]
  have hs0 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by unfold ccharSign; simp
  have hs1 : ccharSign (⟨1, by omega⟩ : Fin sh.ng) = -1 := by unfold ccharSign; simp
  rw [hs0, hs1, hm1, hm2, hq]
  unfold mixedPhase
  rw [eR_eq_e, eR_eq_e, Finset.sum_singleton, Fin.sum_univ_one, Finset.sum_singleton,
    Finset.sum_singleton, Fin.sum_univ_one, Finset.sum_singleton, add_zero, add_zero]
  unfold zeckZ ordZ
  rw [← hV1, ← hV2]
  rw [← GelfondSarnak.e_neg]
  congr 2 <;> push_cast <;> ring

/-- `‖x‖ ≤ B ‖x / B‖` for positive integers `B`. -/
theorem mixedQ_circleNorm_div (x : ℝ) {B : ℕ} (hB : 0 < B) :
    circleNorm x ≤ B * circleNorm (x / B) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have := circleNorm_nat_mul_le B (x / B)
  rwa [mul_div_cancel₀ x hB0] at this

/-- Paper: `cllt:mixed-translation`, case Q, Type I: the gap of the leading coefficient
`φ A m_1^s` (`A = lc P`, `B_p A ∈ ℤ_{>0}`): Liouville's bound `‖g/φ‖ ≥ 1/(8|g|)` for the golden
ratio gives `‖f φ A m_1^s‖ ≥ N^{-2K^4}` for `1 ≤ |f| ≤ N^{2K}` once `8 B_p (B_p A) ≤ N` and
`m_1^s ≤ N`. -/
theorem mixedQ_gap_typeI {P : Polynomial ℚ} (hlead : 0 < P.leadingCoeff) {K : ℕ} (hK : 2 ≤ K)
    {N : ℝ} (hN : 1 ≤ N) (m₁ : ℕ) (hm₁ : 1 ≤ m₁)
    (hmN : (m₁ : ℝ) ^ P.natDegree ≤ N)
    (hBN : 8 * (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N) :
    ∀ f : ℤ, 1 ≤ |(f : ℝ)| → |(f : ℝ)| ≤ N ^ (2 * (K : ℝ)) →
      N ^ (-(2 * (K : ℝ) ^ 4)) ≤
        circleNorm ((f : ℝ) * (mixedPhi * ((P.leadingCoeff : ℝ) * ((m₁ : ℤ) : ℝ) ^ P.natDegree))) := by
  intro f hf1 hfN
  set s := P.natDegree
  set Bp := csmp4Bp P
  set n : ℤ := csmp4A P s with hn
  have hBp : 0 < Bp := csmp4Bp_pos P
  have hBr : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hn0 : 0 < n := csmp4_A_pos hlead
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hlc : (P.leadingCoeff : ℝ) = n / Bp := by
    have h := csmp4A_eq P (le_refl s)
    rw [eq_div_iff hBr.ne']
    have h2 : ((csmp4A P s : ℚ) : ℝ) = ((P.coeff s * (csmp4Bp P : ℚ) : ℚ) : ℝ) := by rw [h]
    push_cast at h2
    rw [hn, h2, Polynomial.leadingCoeff]
  set g : ℤ := f * n * (m₁ : ℤ) ^ s with hg
  have hgr : (g : ℝ) = f * n * (m₁ : ℝ) ^ s := by rw [hg]; push_cast; ring
  have hx : (f : ℝ) * (mixedPhi * ((P.leadingCoeff : ℝ) * ((m₁ : ℤ) : ℝ) ^ s)) =
      ((g : ℝ) * mixedPhi) / Bp := by
    rw [hlc, hgr]; push_cast; field_simp
  rw [hx]
  have hm1 : (1 : ℝ) ≤ (m₁ : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hm₁)
  have hg1 : (1 : ℝ) ≤ |(g : ℝ)| := by
    rw [hgr, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n),
      abs_of_pos (by linarith : (0 : ℝ) < (m₁ : ℝ) ^ s)]
    have := mul_le_mul hf1 hnr zero_le_one (abs_nonneg _)
    nlinarith
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hg1; simp at hg1; linarith
  -- Liouville
  have hL := mixeds_liouville (fun _ => g) (by
    intro h; exact hg0 (congrFun h 0))
  have hnorm : ‖(fun _ : Fin 1 => g)‖ = |(g : ℝ)| := by
    rw [pi_norm_const, Int.norm_eq_abs]
  rw [hnorm, pow_one, Fin.sum_univ_one] at hL
  have hphi : circleNorm ((g : ℝ) * costsAlpha mixedZeckA 0) = circleNorm ((g : ℝ) * mixedPhi) := by
    unfold costsAlpha
    rw [mixedZeckA_alpha, mul_sub, mul_one, circleNorm_sub_int]
  rw [hphi] at hL
  have hgp : 0 < |(g : ℝ)| := by linarith
  have h1 : 1 / (8 * |(g : ℝ)|) ≤ circleNorm ((g : ℝ) * mixedPhi) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / (4 * ((1 : ℕ) + 1 : ℝ)) = 1 / 8 := by norm_num
    rw [this] at hL
    nlinarith
  have h2 := mixedQ_circleNorm_div ((g : ℝ) * mixedPhi) hBp
  have h3 : 1 / (8 * Bp * |(g : ℝ)|) ≤ circleNorm ((g : ℝ) * mixedPhi / Bp) := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  refine le_trans ?_ h3
  -- `8 B_p |g| ≤ N^{2K^4}`
  have hN0 : 0 < N := by linarith
  have hgN : |(g : ℝ)| ≤ N ^ (2 * (K : ℝ)) * n * N := by
    rw [hgr, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n),
      abs_of_pos (by linarith : (0 : ℝ) < (m₁ : ℝ) ^ s)]
    have := mul_le_mul hfN (le_refl (n : ℝ)) (by linarith) (by positivity)
    exact mul_le_mul this hmN (by linarith) (by positivity)
  have hK4 : 2 * (K : ℝ) + 2 ≤ 2 * (K : ℝ) ^ 4 := by
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK2 3]
  have hbig : 8 * Bp * |(g : ℝ)| ≤ N ^ (2 * (K : ℝ) ^ 4) := by
    calc 8 * (Bp : ℝ) * |(g : ℝ)| ≤ 8 * Bp * (N ^ (2 * (K : ℝ)) * n * N) :=
          mul_le_mul_of_nonneg_left hgN (by positivity)
      _ = (8 * Bp * n) * N * N ^ (2 * (K : ℝ)) := by ring
      _ ≤ N * N * N ^ (2 * (K : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hBN hN0.le
          have h' : 0 ≤ N ^ (2 * (K : ℝ)) := by positivity
          nlinarith
      _ = N ^ (2 * (K : ℝ) + 2) := by
          rw [Real.rpow_add hN0, Real.rpow_two]; ring
      _ ≤ N ^ (2 * (K : ℝ) ^ 4) := Real.rpow_le_rpow_of_exponent_le hN hK4
  rw [Real.rpow_neg hN0.le, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hbig

end GelfondSarnak.LocalLaws
