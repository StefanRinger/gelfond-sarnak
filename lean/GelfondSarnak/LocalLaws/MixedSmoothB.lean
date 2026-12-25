import GelfondSarnak.LocalLaws.MixedSmoothA
import GelfondSarnak.LocalLaws.MixedDigits

/-!
# Mixed laws: the Zeckendorf digit cells at `α = 1/φ`

Paper, Section `cllt:jointcentral`, Paragraph "Smoothed digits and absolute Fourier sums":
"Their integrals are `m_h = F_{h-2} φ^{1-h} = μ_z + O(φ^{-2h})` [...] The vectors have bounded
length and determinant bounded away from zero for all retained `h`. [...] Summing over
`‖ℓ‖_∞ ≤ D₁` gives absolute sum `O((1 + log D₁)²)`."

At `α = 1/φ` (`fibOneA`) the Ostrowski digit `d_i` is the Zeckendorf digit
`δ_{i+1}` (`fib_digit`). For the digit readout `ostDigitRd fibOneA 1 i` on `𝕋²` this file proves
* `mixed_zeck_mean`: its mean is `F_i φ^{-(i+1)}`, and `|F_i φ^{-(i+1)} - μ_z| ≤ φ^{-2i}`;
* `mixed_zeck_mass`: `∑_{‖k‖_∞ ≤ K} |f̂(k)| ≤ C (1 + log(4K + 3))²` with an absolute `C`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-! ### Fibonacci numbers and powers of `φ` -/

theorem mixed_r_pos : (0 : ℝ) < φ⁻¹ := inv_pos.2 Real.goldenRatio_pos

theorem mixed_r_lt_one : φ⁻¹ < (1 : ℝ) := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

theorem mixed_zpow_neg (n : ℕ) : φ ^ (-(n : ℤ)) = φ⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem mixed_zpow_neg_sub_one (n : ℕ) : φ ^ (-(n : ℤ) - 1) = φ⁻¹ ^ (n + 1) := by
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, mixed_zpow_neg]

theorem mixed_phi_inv_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]

theorem mixed_fib_succ_le_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ φ ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · show (Nat.fib 2 : ℝ) ≤ φ ^ 1
      rw [Nat.fib_two, Nat.cast_one, pow_one]
      exact Real.one_lt_goldenRatio.le
    · rw [show n + 1 + 1 + 1 = (n + 1) + 2 by ring, Nat.fib_add_two]
      push_cast
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      have e : φ ^ (n + 1 + 1) = φ ^ (n + 1) + φ ^ n := by
        rw [pow_succ, pow_succ, mul_assoc, ← sq, Real.goldenRatio_sq]; ring
      rw [e]; linarith

theorem mixed_pow_le_fib_mul (i : ℕ) (hi : 1 ≤ i) : φ ^ i ≤ (Nat.fib i : ℝ) * φ ^ 2 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · have : i = 1 := by omega
    subst this
    simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one]
    have := Real.one_lt_goldenRatio
    nlinarith
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    rw [pow_add]
    have := mixed_phi_pow_le_fib n
    rw [mixedPhi_eq_goldenRatio] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)

theorem mixed_phi_inv_add_one : 1 + φ⁻¹ = φ := by
  rw [mixed_phi_inv_eq]; ring

theorem mixed_phi_inv_pow_mul_pow (n : ℕ) : φ⁻¹ ^ n * φ ^ n = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]

/-! ### The cells at `α = 1/φ` -/

theorem mixed_fib_topWords {i M : ℕ} (hM : M ∈ topWords fibOneA i (i + 1)) :
    M = 0 ∨ M = Nat.fib (i + 1) := by
  obtain ⟨v, -, rfl⟩ := hM
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton, fib_digit, fib_q]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (fibDigit_le_one (i + 1) v) with h | h <;>
    rw [h] <;> simp

theorem mixed_fib_digit_fib (i : ℕ) (hi : 1 ≤ i) : digit fibOneA i (Nat.fib (i + 1)) = 1 := by
  rw [fib_digit]
  have hrep : List.IsZeckendorfRep [i + 1] := by
    simp [List.IsZeckendorfRep]; omega
  have := Nat.zeckendorf_sum_fib hrep
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
  rw [fibDigit, this]; simp

theorem mixed_fib_mem_ostWords (i : ℕ) (hi : 1 ≤ i) : Nat.fib (i + 1) ∈ ostWords fibOneA i := by
  rw [ost_mem_words fibOneA_bounded]
  refine ⟨Nat.fib (i + 1), ?_, ?_⟩
  · rw [fib_q]; exact Nat.fib_lt_fib_succ (by omega)
  · rw [Nat.Ico_succ_singleton, Finset.sum_singleton, mixed_fib_digit_fib i hi, fib_q, one_mul]

theorem mixed_fib_ostWords_sub (i : ℕ) : ostWords fibOneA i ⊆ {0, Nat.fib (i + 1)} := by
  intro M hM
  rw [ost_mem_words fibOneA_bounded] at hM
  rcases mixed_fib_topWords hM with h | h <;> simp [h]

theorem mixed_fib_ostWords_card (i : ℕ) : (ostWords fibOneA i).card ≤ 2 :=
  (Finset.card_le_card (mixed_fib_ostWords_sub i)).trans (Finset.card_le_two)

theorem mixed_fib_cflag_le (h M : ℕ) : cflag fibOneA h M ≤ 1 := by
  unfold cflag; split_ifs <;> omega

/-- The length of the circle arc of a cell. -/
theorem mixed_fib_J_len (h c : ℕ) :
    Jright fibOneA h c - Jleft fibOneA h c = φ⁻¹ ^ h + (1 - (c : ℝ)) * φ⁻¹ ^ (h + 1) := by
  unfold Jright Jleft
  rw [fib_t, fib_tPrev, mixed_zpow_neg, mixed_zpow_neg_sub_one]
  split_ifs <;> ring

theorem mixed_fib_J_len_bounds (i : ℕ) {c : ℕ} (hc : c ≤ 1) :
    φ⁻¹ ^ (i + 1) ≤ Jright fibOneA (i + 1) c - Jleft fibOneA (i + 1) c ∧
      Jright fibOneA (i + 1) c - Jleft fibOneA (i + 1) c ≤ φ⁻¹ ^ i := by
  rw [mixed_fib_J_len]
  have hr := mixed_r_pos
  have hc' : (0 : ℝ) ≤ 1 - c ∧ 1 - (c : ℝ) ≤ 1 := by
    have : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    constructor <;> [linarith; linarith [Nat.cast_nonneg (α := ℝ) c]]
  have hp := pow_pos hr (i + 1 + 1)
  constructor
  · have := mul_nonneg hc'.1 hp.le; linarith
  · have key : φ⁻¹ + φ⁻¹ ^ 2 = 1 := by
      rw [mixed_phi_inv_eq]; linear_combination Real.goldenRatio_sq
    have e : φ⁻¹ ^ i = φ⁻¹ ^ (i + 1) + φ⁻¹ ^ (i + 1 + 1) := by
      calc φ⁻¹ ^ i = φ⁻¹ ^ i * (φ⁻¹ + φ⁻¹ ^ 2) := by rw [key, mul_one]
        _ = _ := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hc'.2 hp.le
    linarith

theorem mixed_fib_J_le_one (i : ℕ) (hi : 1 ≤ i) :
    ∀ M ∈ topWords fibOneA i (i + 1),
      Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
        Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M) ≤ 1 := by
  intro M _
  refine (mixed_fib_J_len_bounds i (mixed_fib_cflag_le _ _)).2.trans ?_
  exact pow_le_one₀ mixed_r_pos.le mixed_r_lt_one.le

theorem mixed_fib_lowerCount (i M : ℕ) :
    lowerCount fibOneA i M = Nat.fib i ∨ lowerCount fibOneA i M = Nat.fib (i + 1) := by
  unfold lowerCount
  split_ifs
  · left; exact fib_qPrev i
  · right; exact fib_q i

theorem mixed_fib_bvec (i : ℕ) :
    bvec fibOneA (i + 1) = ![(-1) ^ i * φ⁻¹ ^ (i + 1), (-1) ^ (i + 1) * φ⁻¹ ^ (i + 2)] := by
  rw [bvec, fib_ePrev (i + 1) (by omega), fib_e, Nat.add_sub_cancel, mixed_zpow_neg,
    mixed_zpow_neg_sub_one]

theorem mixed_fib_lvec (i : ℕ) :
    lvec fibOneA (i + 1) = ![(Nat.fib (i + 1) : ℝ), (Nat.fib (i + 2) : ℝ)] := by
  rw [lvec, fib_qPrev, fib_q]

/-! ### The mean of the digit readout -/

theorem mixed_cell_integral_zero (lo h M : ℕ) (hJle : Jleft fibOneA h (cflag fibOneA h M) ≤
    Jright fibOneA h (cflag fibOneA h M)) :
    ∫ y in torusCell fibOneA lo h M, mixedCellPhase 0 y =
      ((lowerCount fibOneA lo M : ℝ) *
        (Jright fibOneA h (cflag fibOneA h M) - Jleft fibOneA h (cflag fibOneA h M)) : ℝ) := by
  rw [mixed_cell_integral]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero]
  have e0 : eR 0 = 1 := by unfold eR; simp
  rw [e0, J, setIntegral_const, setIntegral_const, Measure.real, Measure.real, Real.volume_Ico,
    Real.volume_Ico, ENNReal.toReal_ofReal (by
      have := Nat.cast_nonneg (α := ℝ) (lowerCount fibOneA lo M); linarith),
    ENNReal.toReal_ofReal (by linarith)]
  simp only [Complex.real_smul, mul_one]
  push_cast; ring

/-- Paper: `m_h = F_{h-2} φ^{1-h}`: the mean of the digit readout `d_i = δ_{i+1}`
(`h = i + 2`) is `F_i φ^{-(i+1)}`. -/
theorem mixed_zeck_mean (i : ℕ) (hi : 1 ≤ i) :
    mFourierCoeff (ostDigitRd fibOneA 1 i) 0 = ((Nat.fib i * φ⁻¹ ^ (i + 1) : ℝ) : ℂ) := by
  rw [mixed_digitRd_coeff fibOneA_bounded hi (mixed_fib_J_le_one i hi)]
  rw [Finset.sum_eq_single (Nat.fib (i + 1))]
  · have hM := mixed_fib_mem_ostWords i hi
    have hd := mixed_fib_digit_fib i hi
    have hc : cflag fibOneA (i + 1) (Nat.fib (i + 1)) = 1 := by
      unfold cflag; simp [hd]
    have hR : lowerCount fibOneA i (Nat.fib (i + 1)) = Nat.fib i := by
      unfold lowerCount; rw [hd]; simp [fibOneA, fib_qPrev]
    have hb := (mixed_fib_J_len_bounds i (mixed_fib_cflag_le (i + 1) (Nat.fib (i + 1)))).1
    rw [mixed_cell_integral_zero _ _ _ (by
      have := pow_pos mixed_r_pos (i + 1); linarith), hd, hR, hc, mixed_fib_J_len]
    push_cast; ring
  · intro M hM hne
    rcases mixed_fib_topWords ((ost_mem_words fibOneA_bounded).1 hM) with h | h
    · subst h
      have : digit fibOneA i 0 = 0 := by rw [fib_digit]; simp [fibDigit]
      rw [this]; simp
    · exact absurd h hne
  · intro h; exact absurd (mixed_fib_mem_ostWords i hi) h

/-- `|F_i φ^{-(i+1)} - μ_z| ≤ φ^{-2i}`. -/
theorem mixed_zeck_mean_close (i : ℕ) :
    |(Nat.fib i : ℝ) * φ⁻¹ ^ (i + 1) - mixedMuZ| ≤ φ⁻¹ ^ (2 * i) := by
  have hs5 : Real.sqrt 5 = 2 * φ - 1 := by rw [Real.goldenRatio]; ring
  have hs5pos : 0 < Real.sqrt 5 := by positivity
  have hψ : ψ = -φ⁻¹ := by rw [Real.inv_goldenRatio]; ring
  have hmu : mixedMuZ = φ⁻¹ / Real.sqrt 5 := by
    have hφ := Real.goldenRatio_pos
    rw [mixedMuZ, mixedPhi_eq_goldenRatio, Real.goldenRatio_sq,
      div_eq_div_iff (by positivity) hs5pos.ne', one_mul, hs5, mixed_phi_inv_eq]
    linear_combination (-1 : ℝ) * Real.goldenRatio_sq
  have hfib := Real.coe_fib_eq i
  have hpow : φ ^ i * φ⁻¹ ^ (i + 1) = φ⁻¹ := by
    rw [pow_succ, ← mul_assoc, mul_comm (φ ^ i), mixed_phi_inv_pow_mul_pow, one_mul]
  have e : (Nat.fib i : ℝ) * φ⁻¹ ^ (i + 1) - mixedMuZ =
      -(ψ ^ i * φ⁻¹ ^ (i + 1)) / Real.sqrt 5 := by
    rw [hfib, hmu, sub_div, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, hpow]
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_mul, abs_pow, hψ, abs_neg, abs_of_pos mixed_r_pos,
    abs_of_pos (pow_pos mixed_r_pos _), abs_of_pos hs5pos, div_le_iff₀ hs5pos,
    pow_succ φ⁻¹ i, two_mul, pow_add]
  have h1 : 1 ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hp := pow_pos mixed_r_pos i
  have h2 : φ⁻¹ ^ i * (φ⁻¹ ^ i * φ⁻¹) ≤ φ⁻¹ ^ i * φ⁻¹ ^ i * 1 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left mixed_r_lt_one.le (mul_nonneg hp.le hp.le)
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp.le hp.le)
  linarith

/-! ### The absolute Fourier sum of the digit readout -/

/-- The per-coefficient bound in the lattice form. -/
theorem mixed_zeck_coeff_le (i : ℕ) (hi : 1 ≤ i) (k : Fin 2 → ℤ) :
    ‖mFourierCoeff (ostDigitRd fibOneA 1 i) k‖ ≤
      ∑ M ∈ ostWords fibOneA i, 4 * (1 / ((1 + |∑ m, (k m : ℝ) *
          ((lowerCount fibOneA i M : ℝ) * bvec fibOneA (i + 1) m)|) *
        (1 + |∑ m, (k m : ℝ) * ((Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
          Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M)) * lvec fibOneA (i + 1) m)|))) := by
  rw [mixed_digitRd_coeff fibOneA_bounded hi (mixed_fib_J_le_one i hi)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun M hM => ?_)
  have hM' := (ost_mem_words fibOneA_bounded).1 hM
  set R : ℝ := ((lowerCount fibOneA i M : ℕ) : ℝ)
  set ℓ : ℝ := Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
    Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M)
  have hℓ := mixed_fib_J_len_bounds i (mixed_fib_cflag_le (i + 1) M)
  have hℓ0 : 0 ≤ ℓ := le_trans (pow_pos mixed_r_pos _).le hℓ.1
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hRℓ : R * ℓ ≤ 1 := by
    have hR : R ≤ Nat.fib (i + 1) := by
      rcases mixed_fib_lowerCount i M with h | h <;> simp only [R, h] <;>
        exact_mod_cast Nat.fib_mono (by omega)
    have h1 := mixed_fib_succ_le_pow i
    calc R * ℓ ≤ φ ^ i * φ⁻¹ ^ i :=
          mul_le_mul (hR.trans h1) hℓ.2 hℓ0 (by positivity)
      _ = 1 := by rw [mul_comm, mixed_phi_inv_pow_mul_pow]
  have hd : (digit fibOneA i M : ℝ) ≤ 1 := by
    rw [fib_digit]; exact_mod_cast fibDigit_le_one _ _
  have hcell := mixed_cell_integral_le (a := fibOneA) i (i + 1) M k (by linarith)
  have hsu : |∑ m, (k m : ℝ) * (R * bvec fibOneA (i + 1) m)| =
      R * |∑ m, (k m : ℝ) * bvec fibOneA (i + 1) m| := by
    rw [← abs_of_nonneg hR0, ← abs_mul, abs_of_nonneg hR0, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_; ring
  have hsv : |∑ m, (k m : ℝ) * (ℓ * lvec fibOneA (i + 1) m)| =
      ℓ * |∑ m, (k m : ℝ) * lvec fibOneA (i + 1) m| := by
    rw [← abs_of_nonneg hℓ0, ← abs_mul, abs_of_nonneg hℓ0, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_; ring
  rw [hsu, hsv, norm_mul, norm_div, Complex.norm_natCast, Nat.cast_one, norm_one, div_one]
  calc (digit fibOneA i M : ℝ) * ‖∫ y in torusCell fibOneA i (i + 1) M, mixedCellPhase k y‖
      ≤ 1 * (2 * R / (1 + R * |∑ m, (k m : ℝ) * bvec fibOneA (i + 1) m|) *
          (2 * ℓ / (1 + ℓ * |∑ m, (k m : ℝ) * lvec fibOneA (i + 1) m|))) :=
        mul_le_mul hd hcell (norm_nonneg _) zero_le_one
    _ = 4 * (R * ℓ) * (1 / ((1 + R * |∑ m, (k m : ℝ) * bvec fibOneA (i + 1) m|) *
          (1 + ℓ * |∑ m, (k m : ℝ) * lvec fibOneA (i + 1) m|))) := by
        field_simp; ring
    _ ≤ 4 * 1 * (1 / ((1 + R * |∑ m, (k m : ℝ) * bvec fibOneA (i + 1) m|) *
          (1 + ℓ * |∑ m, (k m : ℝ) * lvec fibOneA (i + 1) m|))) := by
        gcongr
    _ = _ := by ring

/-- The side vectors of a cell are bounded and span area at least `φ^{-3} ≥ 1/5`. -/
theorem mixed_zeck_sides (i : ℕ) (hi : 1 ≤ i) (M : ℕ) :
    let R : ℝ := ((lowerCount fibOneA i M : ℕ) : ℝ)
    let ℓ : ℝ := Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
      Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M)
    (∀ m, |R * bvec fibOneA (i + 1) m| ≤ 2) ∧ (∀ m, |ℓ * lvec fibOneA (i + 1) m| ≤ 2) ∧
      1 / 5 ≤ |R * bvec fibOneA (i + 1) 0 * (ℓ * lvec fibOneA (i + 1) 1) -
        R * bvec fibOneA (i + 1) 1 * (ℓ * lvec fibOneA (i + 1) 0)| := by
  intro R ℓ
  have hℓ := mixed_fib_J_len_bounds i (mixed_fib_cflag_le (i + 1) M)
  have hr := mixed_r_pos
  have hr1 := mixed_r_lt_one
  have hℓ0 : 0 ≤ ℓ := le_trans (pow_pos hr _).le hℓ.1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hRup : R ≤ Nat.fib (i + 1) := by
    rcases mixed_fib_lowerCount i M with h | h <;> simp only [R, h] <;>
      exact_mod_cast Nat.fib_mono (by omega)
  have hRlo : (Nat.fib i : ℝ) ≤ R := by
    rcases mixed_fib_lowerCount i M with h | h <;> simp only [R, h] <;>
      exact_mod_cast Nat.fib_mono (by omega)
  have hF1 := mixed_fib_succ_le_pow i
  have hF2 := mixed_fib_succ_le_pow (i + 1)
  have hφ := Real.goldenRatio_pos
  have hφ2 : φ < 2 := Real.goldenRatio_lt_two
  have hRφ : R * φ⁻¹ ^ i ≤ 1 := by
    calc R * φ⁻¹ ^ i ≤ φ ^ i * φ⁻¹ ^ i := mul_le_mul_of_nonneg_right (hRup.trans hF1) (by positivity)
      _ = 1 := by rw [mul_comm, mixed_phi_inv_pow_mul_pow]
  refine ⟨fun m => ?_, fun m => ?_, ?_⟩
  · rw [mixed_fib_bvec]
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rw [abs_mul, abs_of_nonneg hR0, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos (pow_pos hr _)]
    · have : φ⁻¹ ^ (i + 1) ≤ φ⁻¹ ^ i := pow_le_pow_of_le_one hr.le hr1.le (by omega)
      nlinarith
    · have : φ⁻¹ ^ (i + 2) ≤ φ⁻¹ ^ i := pow_le_pow_of_le_one hr.le hr1.le (by omega)
      nlinarith
  · rw [mixed_fib_lvec]
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rw [abs_mul, abs_of_nonneg hℓ0, abs_of_nonneg (Nat.cast_nonneg _)]
    · calc ℓ * Nat.fib (i + 1) ≤ φ⁻¹ ^ i * φ ^ i :=
            mul_le_mul hℓ.2 hF1 (Nat.cast_nonneg _) (by positivity)
        _ ≤ 2 := by rw [mixed_phi_inv_pow_mul_pow]; norm_num
    · calc ℓ * Nat.fib (i + 1 + 1) ≤ φ⁻¹ ^ i * φ ^ (i + 1) :=
            mul_le_mul hℓ.2 hF2 (Nat.cast_nonneg _) (by positivity)
        _ = φ := by rw [pow_succ, ← mul_assoc, mixed_phi_inv_pow_mul_pow, one_mul]
        _ ≤ 2 := hφ2.le
  · have hdet := cost_key_det (a := fibOneA) (i + 1)
    have e : R * bvec fibOneA (i + 1) 0 * (ℓ * lvec fibOneA (i + 1) 1) -
        R * bvec fibOneA (i + 1) 1 * (ℓ * lvec fibOneA (i + 1) 0) =
        R * ℓ * (-(-1) ^ (i + 1)) := by
      rw [← hdet]; simp only [bvec, lvec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [e, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (mul_nonneg hR0 hℓ0)]
    have hfi := mixed_pow_le_fib_mul i hi
    have h1 : φ⁻¹ ^ 3 ≤ R * ℓ := by
      calc φ⁻¹ ^ 3 = (φ ^ i * φ⁻¹ ^ (i + 1)) * φ⁻¹ ^ 2 := by
            rw [pow_succ φ⁻¹ i, ← mul_assoc, mul_comm (φ ^ i), mixed_phi_inv_pow_mul_pow]; ring
        _ ≤ ((Nat.fib i : ℝ) * φ ^ 2 * φ⁻¹ ^ (i + 1)) * φ⁻¹ ^ 2 := by gcongr
        _ = (Nat.fib i : ℝ) * φ⁻¹ ^ (i + 1) := by
            rw [mul_comm ((Nat.fib i : ℝ) * φ ^ 2), mul_assoc, mul_assoc,
              show φ ^ 2 * φ⁻¹ ^ 2 = 1 by rw [mul_comm]; exact mixed_phi_inv_pow_mul_pow 2]
            ring
        _ ≤ R * ℓ := mul_le_mul hRlo hℓ.1 (by positivity) hR0
    have h2 : (1 : ℝ) / 5 ≤ φ⁻¹ ^ 3 := by
      rw [inv_pow, one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      have : φ ^ 3 = 2 * φ + 1 := by
        rw [pow_succ, Real.goldenRatio_sq]; nlinarith [Real.goldenRatio_sq]
      rw [this]; linarith
    linarith

/-- Paper: the absolute Fourier sum of the digit readout is `O((1 + log K)²)`. -/
theorem mixed_zeck_mass (i : ℕ) (hi : 1 ≤ i) (K : ℕ) :
    ∑ k ∈ torusBox K, ‖mFourierCoeff (ostDigitRd fibOneA 1 i) k‖ ≤
      8 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2) := by
  have hstep : ∀ M ∈ ostWords fibOneA i,
      ∑ k ∈ torusBox K, 4 * (1 / ((1 + |∑ m, (k m : ℝ) *
          ((lowerCount fibOneA i M : ℝ) * bvec fibOneA (i + 1) m)|) *
        (1 + |∑ m, (k m : ℝ) * ((Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
          Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M)) * lvec fibOneA (i + 1) m)|))) ≤
      4 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2) := by
    intro M _
    obtain ⟨hu, hv, hdet⟩ := mixed_zeck_sides i hi M
    rw [← Finset.mul_sum]
    have hL := mixed_lattice_sum (C₁ := 2) (δ₀ := 1 / 5) (by norm_num) hu hv (by norm_num)
      hdet K
    have h20 : ⌊2 * (2 : ℝ) / (1 / 5)⌋₊ = 20 := by norm_num
    rw [h20, show 2 * (2 : ℝ) * K + 3 = 4 * K + 3 by ring] at hL
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  calc ∑ k ∈ torusBox K, ‖mFourierCoeff (ostDigitRd fibOneA 1 i) k‖
      ≤ ∑ k ∈ torusBox K, ∑ M ∈ ostWords fibOneA i, 4 * (1 / ((1 + |∑ m, (k m : ℝ) *
          ((lowerCount fibOneA i M : ℝ) * bvec fibOneA (i + 1) m)|) *
        (1 + |∑ m, (k m : ℝ) * ((Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
          Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M)) * lvec fibOneA (i + 1) m)|))) :=
        Finset.sum_le_sum fun k _ => mixed_zeck_coeff_le i hi k
    _ = ∑ M ∈ ostWords fibOneA i, ∑ k ∈ torusBox K, 4 * (1 / ((1 + |∑ m, (k m : ℝ) *
          ((lowerCount fibOneA i M : ℝ) * bvec fibOneA (i + 1) m)|) *
        (1 + |∑ m, (k m : ℝ) * ((Jright fibOneA (i + 1) (cflag fibOneA (i + 1) M) -
          Jleft fibOneA (i + 1) (cflag fibOneA (i + 1) M)) * lvec fibOneA (i + 1) m)|))) :=
        Finset.sum_comm
    _ ≤ (ostWords fibOneA i).card •
          (4 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2)) :=
        Finset.sum_le_card_nsmul _ _ _ hstep
    _ ≤ 2 • (4 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 * (2 * (1 + Real.log (4 * K + 3))) ^ 2)) := by
        have h0 : (0 : ℝ) ≤ 4 * (4 * ((2 * 20 + 1 : ℕ) : ℝ) ^ 2 *
            (2 * (1 + Real.log (4 * K + 3))) ^ 2) := by positivity
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast mixed_fib_ostWords_card i) h0
    _ = _ := by rw [nsmul_eq_mul]; push_cast; ring

end GelfondSarnak.LocalLaws
