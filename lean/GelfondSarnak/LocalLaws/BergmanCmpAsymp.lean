import GelfondSarnak.LocalLaws.BergmanCmpTuple
import GelfondSarnak.Arithmetic.PrimeBounds

/-!
# Elementary asymptotics for Lemma `cllt:bgcompare`

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`, choice of the parameters: with
`ℓ = log L`, half-width `R = 12⌈ℓ³⌉ + 12`, Fejér order `K = ⌈exp(400(ℓ³ + 1))⌉`, and the scale
`w = ℓ⁶` in Lemma `cllt:blockmodeslemma`, all error terms are `O(exp(−c ℓ³))`.

The numerical inequalities are elementary; the only arithmetic input is the explicit Chebyshev
lower bound `primeCount_lower` (Paper, `a:glob-prime-bounds`) for the size of the prime
sample.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter Asymptotics GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## The golden ratio -/

theorem bgca_phi_bounds : 1.6 < φ ∧ φ < 1.62 := by
  have h1 : (2.2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · show (1.6 : ℝ) < (1 + √5) / 2; linarith
  · show (1 + √5) / 2 < (1.62 : ℝ); linarith

theorem bgca_logphi : 1 / 4 ≤ Real.log φ ∧ Real.log φ ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := bgca_phi_bounds
  have hφ : 0 < φ := Real.goldenRatio_pos
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  constructor
  · have h4 : Real.exp 1 ≤ φ ^ 4 := by
      have h2' : (2.56 : ℝ) ≤ φ ^ 2 := by nlinarith
      have := pow_le_pow_left₀ (by norm_num) h2' 2
      have e : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
      rw [e]; norm_num at this ⊢; linarith
    have := Real.log_le_log (Real.exp_pos 1) h4
    rw [Real.log_exp, Real.log_pow] at this
    push_cast at this; linarith
  · have h4 : φ ^ 2 ≤ Real.exp 1 := by nlinarith
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_exp, Real.log_pow] at this
    push_cast at this; linarith

theorem bgca_phi_pow (n : ℕ) : φ ^ n = Real.exp (n * Real.log φ) := by
  rw [Real.exp_nat_mul, Real.exp_log Real.goldenRatio_pos]

theorem bgca_phi_zpow (n : ℕ) : φ ^ (-(n : ℤ)) = Real.exp (-(n * Real.log φ)) := by
  rw [zpow_neg, zpow_natCast, bgca_phi_pow, Real.exp_neg]

/-! ## Growth of `L` and the scale `w` -/

theorem bgca_L_eq (P : Polynomial ℚ) (X : ℝ) :
    bgL P X = (P.natDegree / Real.log φ) * Real.log X := by
  unfold bgL Real.logb; ring

theorem bgca_L_tendsto (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) :
    Tendsto (bgL P) atTop atTop := by
  have hlφ : 0 < Real.log φ := by linarith [bgca_logphi.1]
  have hs : (0 : ℝ) < P.natDegree / Real.log φ := by
    have : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
    positivity
  have : bgL P = fun X => (P.natDegree / Real.log φ) * Real.log X := funext (bgca_L_eq P)
  rw [this]
  exact Real.tendsto_log_atTop.const_mul_atTop hs

theorem bgca_logX_le_L (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) {X : ℝ} (hX : 1 ≤ X) :
    Real.log X ≤ bgL P X := by
  rw [bgca_L_eq]
  have hlφ := bgca_logphi
  have h0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have hs : (1 : ℝ) ≤ P.natDegree / Real.log φ := by
    rw [le_div_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
    linarith
  nlinarith

/-- `w = (log L)^6 = o(log X)`. -/
theorem bgca_w_small (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) :
    (fun X => Real.log (bgL P X) ^ 6) =o[atTop] Real.log := by
  have a := (Real.isLittleO_pow_log_id_atTop (n := 6)).comp_tendsto (bgca_L_tendsto P hdeg)
  have b : (bgL P) =O[atTop] Real.log := by
    have : bgL P = fun X => (P.natDegree / Real.log φ) * Real.log X := funext (bgca_L_eq P)
    rw [this]
    exact (isBigO_refl Real.log atTop).const_mul_left _
  exact a.trans_isBigO b

/-- `log log X = o(w)`. -/
theorem bgca_w_large (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) :
    (fun X => Real.log (Real.log X)) =o[atTop] fun X => Real.log (bgL P X) ^ 6 := by
  have hlog : Tendsto (fun X => Real.log (bgL P X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (bgca_L_tendsto P hdeg)
  have c2 := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (p := 1) (q := 6) (by norm_num)).comp_tendsto
    hlog
  simp only [Function.comp_def, pow_one] at c2
  refine IsBigO.trans_isLittleO ?_ c2
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  have hX1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hX
  have hX0 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp 1]) hX
  have h1 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hX1
  have h2 : Real.log (Real.log X) ≤ Real.log (bgL P X) :=
    Real.log_le_log (by linarith) (bgca_logX_le_L P hdeg hX0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (h1.trans h2), one_mul]
  exact h2

/-! ## Negative values and the sample size -/

theorem bgca_neg (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ n₀ : ℕ, ∀ (primes : Bool) (X : ℝ), bgcNeg P primes X ≤ n₀ := by
  have hdeg' : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have ht := (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 0)
  refine ⟨n₀, fun primes X => ?_⟩
  unfold bgcNeg
  calc ((bgSample primes X).filter fun n => intEval P n < 0).card ≤ (range n₀).card := by
        refine Finset.card_le_card fun n hn => ?_
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_range]
        by_contra h
        have := hn₀ n (by omega)
        simp only [Function.comp_apply] at this
        have : 0 ≤ intEval P n := Int.floor_nonneg.mpr this
        omega
    _ = n₀ := Finset.card_range n₀

theorem bgca_sample_size (primes : Bool) {X : ℝ} (hX : 4 ≤ X) :
    √X / 14 ≤ bgSampleSize primes X := by
  set N := ⌊X⌋₊ with hN
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNX : X - 1 ≤ N := by have := Nat.lt_floor_add_one X; linarith
  have hNX2 : X / 2 ≤ (N : ℝ) := by linarith
  have hsX : √X / 14 ≤ √(N : ℝ) / 9 := by
    have h1 : √X ≤ √2 * √(N : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : √(2 : ℝ) ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    nlinarith
  unfold bgSampleSize bgSample
  cases primes
  · simp only [Bool.false_eq_true, if_false, Nat.card_Icc, add_tsub_cancel_right]
    refine hsX.trans ?_
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have : √(N : ℝ) ≤ N := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    linarith [Real.sqrt_nonneg (N : ℝ)]
  · simp only [if_true]
    have hpc := GelfondSarnak.Arithmetic.primeCount_lower N (by omega)
    have hpc' : (GelfondSarnak.Targets.primeCount N : ℝ) =
        (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) := rfl
    rw [hpc'] at hpc
    refine hsX.trans (le_trans ?_ hpc)
    have hNpos : (0 : ℝ) < N := by positivity
    have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hlogN : Real.log N ≤ 2 * √(N : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsN
      rw [Real.log_sqrt hNpos.le] at this
      linarith
    have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hl2 := Real.log_two_gt_d9
    rw [le_div_iff₀ hlogpos]
    have hsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le
    have := mul_le_mul_of_nonneg_left hlogN (by positivity : (0 : ℝ) ≤ √(N : ℝ) / 9)
    nlinarith

/-! ## The parameters -/

/-- The half-width `R = 12⌈ℓ³⌉ + 12`. -/
def bgcParR (ℓ : ℝ) : ℕ := 12 * ⌈ℓ ^ 3⌉₊ + 12

/-- The Fejér order `K = ⌈exp(400(ℓ³ + 1))⌉`. -/
def bgcParK (ℓ : ℝ) : ℕ := ⌈Real.exp (400 * (ℓ ^ 3 + 1))⌉₊

theorem bgca_R_even (ℓ : ℝ) : Even (bgcParR ℓ) := ⟨6 * ⌈ℓ ^ 3⌉₊ + 6, by unfold bgcParR; ring⟩

theorem bgca_R_two (ℓ : ℝ) : 2 ≤ bgcParR ℓ := by unfold bgcParR; omega

theorem bgca_R_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : (bgcParR ℓ : ℝ) ≤ 12 * ℓ ^ 3 + 24 := by
  unfold bgcParR
  have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ℓ ^ 3)
  push_cast; linarith

theorem bgca_R_six (ℓ : ℝ) : ℓ ^ 3 ≤ ((bgcParR ℓ / 6 - 1 : ℕ) : ℝ) := by
  have e : bgcParR ℓ / 6 - 1 = 2 * ⌈ℓ ^ 3⌉₊ + 1 := by unfold bgcParR; omega
  rw [e]
  have := Nat.le_ceil (ℓ ^ 3)
  push_cast
  have : (0 : ℝ) ≤ ⌈ℓ ^ 3⌉₊ := Nat.cast_nonneg _
  linarith

theorem bgca_K_bounds {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    Real.exp (400 * (ℓ ^ 3 + 1)) ≤ bgcParK ℓ ∧
      (bgcParK ℓ : ℝ) ≤ 2 * Real.exp (400 * (ℓ ^ 3 + 1)) := by
  unfold bgcParK
  have he := Real.exp_pos (400 * (ℓ ^ 3 + 1))
  refine ⟨Nat.le_ceil _, ?_⟩
  have h1 := Nat.ceil_lt_add_one he.le
  have h2 : (1 : ℝ) ≤ Real.exp (400 * (ℓ ^ 3 + 1)) := Real.one_le_exp (by positivity)
  linarith

theorem bgca_K_two {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 2 ≤ bgcParK ℓ := by
  have h := (bgca_K_bounds hℓ).1
  have h2 : (2 : ℝ) ≤ Real.exp (400 * (ℓ ^ 3 + 1)) := by
    have := Real.add_one_le_exp (400 * (ℓ ^ 3 + 1))
    have : (0 : ℝ) ≤ ℓ ^ 3 := by positivity
    linarith
  exact_mod_cast h2.trans h

/-- The smoothing error: `φ^{2R} K^{−1/8} ≤ exp(−ℓ³)`. -/
theorem bgca_Q1 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    φ ^ (2 * bgcParR ℓ) * (bgcParK ℓ : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(ℓ ^ 3)) := by
  have hR := bgca_R_le hℓ
  have hlφ := bgca_logphi
  have hA : (0 : ℝ) ≤ ℓ ^ 3 := by positivity
  have h1 : φ ^ (2 * bgcParR ℓ) ≤ Real.exp (12 * ℓ ^ 3 + 24) := by
    rw [bgca_phi_pow]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  have h2 : (bgcParK ℓ : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(50 * (ℓ ^ 3 + 1))) := by
    have hK := (bgca_K_bounds hℓ).1
    calc (bgcParK ℓ : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Real.exp (400 * (ℓ ^ 3 + 1)) ^ (-(1 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hK (by norm_num)
      _ = Real.exp (-(50 * (ℓ ^ 3 + 1))) := by
          rw [← Real.exp_mul]; congr 1; ring
  calc _ ≤ Real.exp (12 * ℓ ^ 3 + 24) * Real.exp (-(50 * (ℓ ^ 3 + 1))) :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (12 * ℓ ^ 3 + 24 - 50 * (ℓ ^ 3 + 1)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(ℓ ^ 3)) := Real.exp_le_exp.mpr (by linarith)

theorem bgca_jK {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {j : ℕ} (hj : (j : ℝ) ≤ ℓ ^ 2) :
    2 * (j : ℝ) * bgcParK ℓ ≤ Real.exp (804 * ℓ ^ 3) := by
  have hK := (bgca_K_bounds (by linarith : (0 : ℝ) ≤ ℓ)).2
  have h4 : 4 * ℓ ^ 2 + 1 ≤ Real.exp (4 * ℓ ^ 2) := Real.add_one_le_exp _
  have hℓ3 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
  have hℓ1 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  calc 2 * (j : ℝ) * bgcParK ℓ ≤ 2 * ℓ ^ 2 * (2 * Real.exp (400 * (ℓ ^ 3 + 1))) := by
        gcongr
    _ ≤ Real.exp (4 * ℓ ^ 2) * Real.exp (400 * (ℓ ^ 3 + 1)) := by
        have := Real.exp_pos (400 * (ℓ ^ 3 + 1))
        nlinarith
    _ = Real.exp (4 * ℓ ^ 2 + 400 * (ℓ ^ 3 + 1)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (804 * ℓ ^ 3) := Real.exp_le_exp.mpr (by nlinarith)

/-- The Fourier sum: `(2K + 1)^{2j} ≤ exp(1604 ℓ⁵)` for `j ≤ ℓ²`. -/
theorem bgca_Q2 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {j : ℕ} (hj : (j : ℝ) ≤ ℓ ^ 2) :
    (2 * (bgcParK ℓ : ℝ) + 1) ^ (2 * j) ≤ Real.exp (1604 * ℓ ^ 5) := by
  have hK := (bgca_K_bounds (by linarith : (0 : ℝ) ≤ ℓ)).2
  have he2 : (6 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hb : 2 * (bgcParK ℓ : ℝ) + 1 ≤ Real.exp (402 + 400 * ℓ ^ 3) := by
    have h1 : (1 : ℝ) ≤ Real.exp (400 * (ℓ ^ 3 + 1)) := Real.one_le_exp (by positivity)
    have : Real.exp (402 + 400 * ℓ ^ 3) = Real.exp 2 * Real.exp (400 * (ℓ ^ 3 + 1)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; nlinarith
  have hℓ5 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ (by norm_num)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  calc (2 * (bgcParK ℓ : ℝ) + 1) ^ (2 * j) ≤ Real.exp (402 + 400 * ℓ ^ 3) ^ (2 * j) :=
        pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp ((2 * j : ℕ) * (402 + 400 * ℓ ^ 3)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (1604 * ℓ ^ 5) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have : ℓ ^ 2 * ℓ ^ 3 = ℓ ^ 5 := by ring
        have h3 : 0 ≤ ℓ ^ 3 := by positivity
        nlinarith

/-- The window failure of the Haar cells: `(φ²)^{−n} ≤ exp(−n/2)`. -/
theorem bgca_Q3 (n : ℕ) : (φ ^ 2)⁻¹ ^ n ≤ Real.exp (-(n / 2)) := by
  have hlφ := bgca_logphi
  rw [inv_pow, ← pow_mul, bgca_phi_pow, ← Real.exp_neg]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem bgca_Q4 {ℓ : ℝ} (hℓ : 8 ≤ ℓ) {j : ℕ} (hj : (j : ℝ) ≤ ℓ ^ 2) {E : ℕ}
    (hE : ℓ ^ 7 ≤ E) : 2 * (j : ℝ) * bgcParK ℓ * φ ^ (-(E : ℤ)) < 1 := by
  have hlφ := bgca_logphi
  have h1 := bgca_jK (by linarith) hj
  rw [bgca_phi_zpow]
  have hℓ4 : (4096 : ℝ) ≤ ℓ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hℓ 4; norm_num at this; linarith
  have hℓ3 : (0 : ℝ) < ℓ ^ 3 := by positivity
  have hE' : (ℓ ^ 7 / 4 : ℝ) ≤ E * Real.log φ := by nlinarith
  calc 2 * (j : ℝ) * bgcParK ℓ * Real.exp (-(E * Real.log φ)) ≤
      Real.exp (804 * ℓ ^ 3) * Real.exp (-(ℓ ^ 7 / 4)) := by
        refine mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (Real.exp_pos _).le
    _ = Real.exp (804 * ℓ ^ 3 - ℓ ^ 7 / 4) := by rw [← Real.exp_add]; ring_nf
    _ < Real.exp 0 := by
        refine Real.exp_lt_exp.mpr ?_
        have : ℓ ^ 7 = ℓ ^ 4 * ℓ ^ 3 := by ring
        nlinarith
    _ = 1 := Real.exp_zero

/-- The range of the frequencies in Lemma `cllt:blockmodeslemma`:
`j K φ^{R + 2 − ℓ⁷} ≤ φ^{−ℓ⁶/2}`. -/
theorem bgca_Q5 {ℓ : ℝ} (hℓ : 9 ≤ ℓ) {j : ℕ} (hj : (j : ℝ) ≤ ℓ ^ 2) :
    (j : ℝ) * bgcParK ℓ * Real.exp ((bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ) ≤
      Real.exp (Real.log φ * (-(ℓ ^ 6 / 2))) := by
  have hlφ := bgca_logphi
  have h1 := bgca_jK (by linarith) hj
  have hR := bgca_R_le (by linarith : (0 : ℝ) ≤ ℓ)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ bgcParK ℓ := Nat.cast_nonneg _
  have hjK : (j : ℝ) * bgcParK ℓ ≤ Real.exp (804 * ℓ ^ 3) := by nlinarith
  have hℓ4 : (6561 : ℝ) ≤ ℓ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hℓ 4; norm_num at this; linarith
  have hℓ3 : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ (by linarith)
  have hℓ76 : ℓ ^ 6 ≤ ℓ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h7 : ℓ ^ 7 = ℓ ^ 4 * ℓ ^ 3 := by ring
  have hneg : (bgcParR ℓ + 2 - ℓ ^ 7 + ℓ ^ 6 / 2 : ℝ) ≤ 0 := by nlinarith
  calc (j : ℝ) * bgcParK ℓ * Real.exp ((bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ) ≤
      Real.exp (804 * ℓ ^ 3) * Real.exp ((bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ) :=
        mul_le_mul_of_nonneg_right hjK (Real.exp_pos _).le
    _ = Real.exp (804 * ℓ ^ 3 + (bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ) := by rw [← Real.exp_add]
    _ ≤ Real.exp (Real.log φ * (-(ℓ ^ 6 / 2))) := by
        refine Real.exp_le_exp.mpr ?_
        have : (bgcParR ℓ + 2 - ℓ ^ 7 + ℓ ^ 6 / 2) * Real.log φ ≤
            (bgcParR ℓ + 2 - ℓ ^ 7 + ℓ ^ 6 / 2) * (1 / 4) :=
          mul_le_mul_of_nonpos_left hlφ.1 hneg
        nlinarith

/-- `(2K + 1)^{2j} exp(−c w) ≤ exp(−ℓ³)` once `c ℓ ≥ 1605`. -/
theorem bgca_Q6 {ℓ cbm : ℝ} (hℓ : 1 ≤ ℓ) (hc : 1605 ≤ cbm * ℓ) :
    Real.exp (1604 * ℓ ^ 5) * Real.exp (-(cbm * ℓ ^ 6)) ≤ Real.exp (-(ℓ ^ 3)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h53 : ℓ ^ 3 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ (by norm_num)
  have h5 : 0 ≤ ℓ ^ 5 := by positivity
  have : cbm * ℓ ^ 6 = (cbm * ℓ) * ℓ ^ 5 := by ring
  nlinarith

/-- The chain failure: `(1 − φ^{−5})^{R/6 − 1} ≤ exp(−κ ℓ³)`. -/
theorem bgca_Q7 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (1 - (φ ^ 5)⁻¹) ^ (bgcParR ℓ / 6 - 1) ≤
      Real.exp (-(-Real.log (1 - (φ ^ 5)⁻¹) * ℓ ^ 3)) := by
  have hq1 : (φ ^ 5)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num))
  have hq0 : 0 < (φ ^ 5)⁻¹ := by positivity
  set q := 1 - (φ ^ 5)⁻¹ with hq
  have hqpos : 0 < q := by linarith
  have hlq : Real.log q < 0 := Real.log_neg hqpos (by linarith)
  rw [← Real.exp_log hqpos, ← Real.exp_nat_mul, Real.exp_log hqpos]
  refine Real.exp_le_exp.mpr ?_
  have := bgca_R_six ℓ
  nlinarith

end GelfondSarnak.LocalLaws
