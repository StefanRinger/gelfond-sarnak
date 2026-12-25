import GelfondSarnak.LocalLaws.MixedLargeQSIIHyp

/-!
# Case Q, Type II: the gap of the smoothing count from the row independence

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, "For the original
`y` we claim arc discrepancy `O(N^{-2A_*})` for `φR_{i0}(y)` … the leading coefficient is a
nonzero integer multiple of `φ/B_0` … The lower bounds … are at least `N^{-K^6}`": in Type II
the multipliers `m_i` are large, so Liouville's bound for `1/φ` (used in Type I,
`mixedQ_gap_typeI`) is too weak. The gap comes from the row independence at one retained point:
the row `(i, c = 0, l = s, ρ = 0)` of `ℬ_2` has the value `α m_i^s` (independent of `y`), and
the coefficient `f · (B_p A)` (`A = lc P`, `B_p A ∈ ℤ`) gives `‖f B_p A α m_i^s‖ ≥ N^{-K^4}`;
since `B_p · f φ A m_i^s = f (B_p A) m_i^s + f (B_p A) α m_i^s`, `mixedQ_circleNorm_div` gives
`‖f φ A m_i^s‖ ≥ N^{-K^4}/B_p ≥ N^{-2K^4}`.

* `mixedQII_gap`: the gap hypothesis of `mixedQ_smoothbad_card` in Type II.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Transfer Finset

/-- Paper: `cllt:mixed-translation`, case Q, Type II: the gap `‖f φ A m_i^s‖ ≥ N^{-2K^4}`
(`1 ≤ |f| ≤ N^{2K}`) from the row independence of `ℬ_2` at one point, once
`B_p (B_p A) ≤ N` and `K ≥ 3`. -/
theorem mixedQII_gap {P : Polynomial ℚ} (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    {K : ℕ} (hK : 3 ≤ K) {N : ℝ} (hN : 1 ≤ N) {g : ℕ} (mm : Fin g → ℤ) (y : ℝ)
    (hind : CSampRowIndep g 1 (P.natDegree + 1) (Finset.Icc 1 P.natDegree)
      (costsAlpha mixedZeckA) mm N K y)
    (hBN : (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N) (i : Fin g) :
    ∀ f : ℤ, 1 ≤ |(f : ℝ)| → |(f : ℝ)| ≤ N ^ (2 * (K : ℝ)) →
      N ^ (-(2 * (K : ℝ) ^ 4)) ≤
        circleNorm ((f : ℝ) * (mixedPhi * ((P.leadingCoeff : ℝ) * (mm i : ℝ) ^ P.natDegree))) := by
  classical
  intro f hf1 hfN
  set s := P.natDegree with hs
  set Bp := csmp4Bp P with hBpd
  set n : ℤ := csmp4A P s with hn
  have hBp : 0 < Bp := csmp4Bp_pos P
  have hBr : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hB1 : (1 : ℝ) ≤ Bp := by exact_mod_cast hBp
  have hn0 : 0 < n := csmp4_A_pos hlead
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hN0 : 0 < N := by linarith
  have hlc : (P.leadingCoeff : ℝ) = n / Bp := by
    have h := csmp4A_eq P (le_refl s)
    rw [eq_div_iff hBr.ne']
    have h2 : ((csmp4A P s : ℚ) : ℝ) = ((P.coeff s * (csmp4Bp P : ℚ) : ℚ) : ℝ) := by rw [h]
    push_cast at h2
    rw [hn, h2, Polynomial.leadingCoeff]
  -- the row `(i, 0, s, 0)`
  let R₀ : CSampRowIdx g 1 (s + 1) (Finset.Icc 1 s) :=
    ⟨(i, 0, ⟨s, by omega⟩, ⟨0, by omega⟩), Finset.mem_Icc.mpr ⟨hP1, le_rfl⟩,
      by show 0 < s; omega⟩
  set F : ℤ := f * n with hF
  have hF0 : F ≠ 0 := by
    have hf0 : f ≠ 0 := by
      intro h; rw [h] at hf1; simp at hf1; linarith
    exact mul_ne_zero hf0 hn0.ne'
  set fR : CSampRowIdx g 1 (s + 1) (Finset.Icc 1 s) → ℤ := fun R => if R = R₀ then F else 0
    with hfR
  have hfR0 : fR ≠ 0 := by
    intro h
    have := congr_fun h R₀
    simp only [hfR, if_pos rfl, Pi.zero_apply] at this
    exact hF0 this
  have hFb : |(F : ℝ)| ≤ N ^ ((K : ℝ) ^ 2) := by
    have hK1 : (3 : ℝ) ≤ K := by exact_mod_cast hK
    have hnN : (n : ℝ) ≤ N := by
      calc (n : ℝ) = 1 * n := (one_mul _).symm
        _ ≤ Bp * n := mul_le_mul_of_nonneg_right hB1 (by linarith)
        _ ≤ N := hBN
    rw [hF, Int.cast_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
    calc |(f : ℝ)| * n ≤ N ^ (2 * (K : ℝ)) * N := mul_le_mul hfN hnN (by linarith) (by positivity)
      _ = N ^ (2 * (K : ℝ) + 1) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ N ^ ((K : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
  have hbd : ∀ R, |(fR R : ℝ)| ≤ N ^ ((K : ℝ) ^ 2) := by
    intro R
    simp only [hfR]
    split_ifs
    · exact hFb
    · simp only [Int.cast_zero, abs_zero]; positivity
  have hrow := hind fR hfR0 hbd
  have hsum : ∑ R, (fR R : ℝ) * csampRowValue (costsAlpha mixedZeckA) mm R y =
      (F : ℝ) * (costsAlpha mixedZeckA 0 * (mm i : ℝ) ^ s) := by
    rw [Finset.sum_eq_single R₀]
    · simp only [hfR, if_pos rfl]
      simp only [csampRowValue, CSampRowIdx.coord, CSampRowIdx.grp, CSampRowIdx.pw,
        CSampRowIdx.deg, R₀, pow_zero, mul_one]
    · intro R _ hR
      simp only [hfR, if_neg hR, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at hrow
  -- `B_p x = F m^s + F α m^s`
  have hα : costsAlpha mixedZeckA 0 = mixedPhi - 1 := by
    unfold costsAlpha; rw [mixedZeckA_alpha]
  set x : ℝ := (f : ℝ) * (mixedPhi * ((P.leadingCoeff : ℝ) * (mm i : ℝ) ^ s)) with hx
  have hBx : (Bp : ℝ) * x = (F : ℝ) * (costsAlpha mixedZeckA 0 * (mm i : ℝ) ^ s) +
      ((F * (mm i) ^ s : ℤ) : ℝ) := by
    rw [hx, hlc, hα, hF]; push_cast; field_simp; ring
  have h1 : circleNorm ((Bp : ℝ) * x) =
      circleNorm ((F : ℝ) * (costsAlpha mixedZeckA 0 * (mm i : ℝ) ^ s)) := by
    rw [hBx, circleNorm_add_int]
  have h2 := mixedQ_circleNorm_div ((Bp : ℝ) * x) hBp
  rw [mul_div_cancel_left₀ x hBr.ne', h1] at h2
  -- `N^{-K^4} / B_p ≥ N^{-2K^4}`
  have hK0 : (0 : ℝ) ≤ (K : ℝ) ^ 4 := by positivity
  have hBpN : (Bp : ℝ) ≤ N ^ ((K : ℝ) ^ 4) := by
    have : (Bp : ℝ) ≤ N := by
      calc (Bp : ℝ) = Bp * 1 := (mul_one _).symm
        _ ≤ Bp * n := mul_le_mul_of_nonneg_left hnr hBr.le
        _ ≤ N := hBN
    refine this.trans ?_
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ ((K : ℝ) ^ 4) := Real.rpow_le_rpow_of_exponent_le hN (by
          have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hK1 4])
  have e : N ^ (-(2 * (K : ℝ) ^ 4)) * N ^ ((K : ℝ) ^ 4) = N ^ (-((K : ℝ) ^ 4)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h3 : N ^ (-(2 * (K : ℝ) ^ 4)) * Bp ≤ N ^ (-((K : ℝ) ^ 4)) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hBpN (by positivity)
  have h4 : N ^ (-(2 * (K : ℝ) ^ 4)) * Bp ≤ Bp * circleNorm x := by linarith
  rw [mul_comm] at h4
  exact le_of_mul_le_mul_left h4 hBr

end GelfondSarnak.LocalLaws
