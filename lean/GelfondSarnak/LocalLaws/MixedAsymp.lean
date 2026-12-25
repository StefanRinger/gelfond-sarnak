import GelfondSarnak.LocalLaws.MixedBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Polynomial.Basic

/-!
# Mixed laws: eventual bounds, negative inputs, digit-sum congruences

* integer-valued polynomials with positive leading coefficient are nonnegative from some `N₀` on,
  so negative inputs change sample means by `O(1/B(X))`;
* `s_q(y) ≡ y (mod q − 1)`;
* the residue classes modulo `d` partition the integers;
* eventual comparisons of `1/B(X)`, powers of `L = s log X` and of `log L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets Filter Asymptotics
open scoped BigOperators

/-! ## Negative inputs -/

/-- An integer-valued polynomial of positive degree with positive leading coefficient is
nonnegative at all large natural numbers. -/
theorem mixed_intEval_nonneg_eventually {P : Polynomial ℚ} (hP : IntValuedPos P)
    (hdeg : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 ≤ intEval P n := by
  have hdeg' : 0 < (mixedRealPoly P).degree := by
    rw [mixedRealPoly, Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlc : 0 ≤ (mixedRealPoly P).leadingCoeff := by
    rw [mixedRealPoly, Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    simpa using (show (0 : ℝ) ≤ (P.leadingCoeff : ℝ) by exact_mod_cast hlead.le)
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdeg' hlc).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (0 : ℝ)))
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have h2 := hN n (le_trans (le_max_left _ _) hn)
  simp only [Function.comp] at h2
  have : (0 : ℝ) ≤ ((intEval P n : ℤ) : ℝ) := by rw [mixed_intEval_cast_real hP h1]; exact h2
  exact_mod_cast this

/-- Two bounded functions that agree from `N₀` on have sample means within `2N₀/B(X)`. -/
theorem mixed_sampleMean_sub_le (b : Bool) (X : ℝ) (N₀ : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hfg : ∀ n, N₀ ≤ n → f n = g n) :
    ‖sampleMean b X f - sampleMean b X g‖ ≤ 2 * N₀ / sampleSize b X := by
  classical
  unfold sampleMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mixed_sampleSize_nonneg b X), div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (mixed_sampleSize_nonneg b X))
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ‖((sampleWeight b).value n : ℂ) * f n - ((sampleWeight b).value n : ℂ) * g n‖ ≤
        if n < N₀ then 2 else 0 := by
    intro n _
    split_ifs with h
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mixed_sampleWeight_nonneg b n)]
      have h1 := mixed_sampleWeight_le_one b n
      have h2 : ‖f n - g n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf n, hg n])
      nlinarith [norm_nonneg (f n - g n), mixed_sampleWeight_nonneg b n]
    · rw [hfg n (by omega), sub_self, norm_zero]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < N₀)).card ≤ N₀ := by
    calc ((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < N₀)).card
        ≤ (Finset.range N₀).card := Finset.card_le_card (fun n hn => by
          simp only [Finset.mem_filter] at hn; simpa using hn.2)
      _ = N₀ := Finset.card_range N₀
  have : (((Finset.Icc 1 ⌊X⌋₊).filter (fun n => n < N₀)).card : ℝ) ≤ N₀ := by
    exact_mod_cast hcard
  linarith

/-- Real version of `mixed_sampleMean_sub_le`. -/
theorem mixed_sampleMeanR_sub_le (b : Bool) (X : ℝ) (N₀ : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hfg : ∀ n, N₀ ≤ n → f n = g n) :
    |sampleMeanR b X f - sampleMeanR b X g| ≤ 2 * N₀ / sampleSize b X := by
  have h := mixed_sampleMean_sub_le b X N₀ (fun n => (f n : ℂ)) (fun n => (g n : ℂ))
    (fun n => by simpa using hf n) (fun n => by simpa using hg n)
    (fun n hn => by simp [hfg n hn])
  have hc : sampleMean b X (fun n => (f n : ℂ)) - sampleMean b X (fun n => (g n : ℂ)) =
      ((sampleMeanR b X f - sampleMeanR b X g : ℝ) : ℂ) := by
    unfold sampleMean sampleMeanR
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- `sampleProb` with an arbitrary decidability instance. -/
theorem mixed_sampleProb_eq (b : Bool) (X : ℝ) (E : ℕ → Prop) [DecidablePred E] :
    sampleProb b X E = sampleMeanR b X (fun n => if E n then 1 else 0) := by
  unfold sampleProb
  congr 1
  funext n
  by_cases h : E n <;> simp [h]

/-- Linearity of the sample mean over finite sums. -/
theorem mixed_sampleMean_sum {ι : Type} (b : Bool) (X : ℝ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    sampleMean b X (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, sampleMean b X (f i) := by
  unfold sampleMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ## Digit sums and residues -/

/-- `s_q(y) ≡ y (mod q − 1)` for completed values `y ≥ 0`. -/
theorem mixed_ordZ_modEq {q : ℕ} (hq : 2 ≤ q) {v : ℤ} (hv : 0 ≤ v) :
    ((ordZ q v : ℕ) : ℤ) ≡ v [ZMOD ((q : ℤ) - 1)] := by
  rcases Nat.lt_or_ge q 3 with h | h
  · have : q = 2 := by omega
    subst this
    norm_num [Int.modEq_one]
  · have hmod : q % (q - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega), show q - (q - 1) = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    have h1 := Nat.modEq_digits_sum (q - 1) q hmod v.toNat
    have h2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
    rw [ordZ, GelfondSarnak.digitSum]
    have := (Int.ModEq.symm ((Int.natCast_modEq_iff).mpr h1))
    rw [h2, Int.toNat_of_nonneg hv] at this
    exact this

/-- The residues `0 ≤ b < d` partition the integers. -/
theorem mixed_sum_residue_indicator (d : ℕ) (hd : 1 ≤ d) (v : ℤ) :
    ∑ b ∈ Finset.range d, (if v ≡ (b : ℤ) [ZMOD (d : ℤ)] then (1 : ℂ) else 0) = 1 := by
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
  have key : ∀ b ∈ Finset.range d, (v ≡ (b : ℤ) [ZMOD (d : ℤ)] ↔ b = (v % d).toNat) := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [Int.ModEq, Int.emod_eq_of_lt (a := (b : ℤ)) (by positivity) (by exact_mod_cast hb)]
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h, Int.toNat_of_nonneg (Int.emod_nonneg _ hdpos.ne')]
  rw [Finset.sum_congr rfl (fun b hb => by rw [if_congr (key b hb) rfl rfl])]
  rw [Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr (fun h => absurd ?_ h)]
  rw [Finset.mem_range]
  have h1 := Int.emod_lt_of_pos v hdpos
  have h2 := Int.emod_nonneg v hdpos.ne'
  omega

/-! ## Eventual comparisons -/

theorem mixed_tendsto_L {s : ℕ} (hs : 1 ≤ s) : Tendsto (mixedL s) atTop atTop := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  exact Real.tendsto_log_atTop.const_mul_atTop this

/-- `(log L)^a ≤ L^b` eventually, for `b > 0`. -/
theorem mixed_eventually_logpow_le (a b : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ a ≤ L ^ b := by
  have h := (isLittleO_log_rpow_rpow_atTop a hb).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with L hL hL1
  have hlog : 0 < Real.log L := Real.log_pos hL1
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog.le _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hL
  exact hL

/-- `1/B(X) ≤ L^{-M}` eventually, `L = s log X`. -/
theorem mixed_eventually_inv_sampleSize_le (b : Bool) {s : ℕ} (hs : 1 ≤ s) (M : ℝ) :
    ∀ᶠ X : ℝ in atTop, (sampleSize b X)⁻¹ ≤ mixedL s X ^ (-M) := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 6 / Real.log 2 * (s : ℝ) ^ M with hK
  have hKpos : 0 < K := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (M + 1) (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < K⁻¹ by positivity)
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with X hX hX3
  have hX2 : (2 : ℝ) ≤ X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hB := mixed_sampleSize_pos b hX2
  have hBl := mixed_sampleSize_lower b hX2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (show (0 : ℝ) ≤ X by linarith),
    abs_of_nonneg (Real.rpow_nonneg hlogX.le _)] at hX
  -- `(log X)^{M+1} ≤ X / K`
  have hL : mixedL s X = (s : ℝ) * Real.log X := rfl
  have hLpos : 0 < mixedL s X := by rw [hL]; positivity
  rw [Real.rpow_neg hLpos.le, hL, Real.mul_rpow hspos.le hlogX.le]
  rw [inv_le_comm₀ hB (by positivity)]
  refine le_trans ?_ hBl
  rw [inv_inv, le_div_iff₀ hlogX]
  have hpow : Real.log X ^ (M + 1) = Real.log X ^ M * Real.log X := by
    rw [Real.rpow_add hlogX, Real.rpow_one]
  rw [hpow] at hX
  have hsM : 0 < (s : ℝ) ^ M := by positivity
  calc (s : ℝ) ^ M * Real.log X ^ M * Real.log X
      = (s : ℝ) ^ M * (Real.log X ^ M * Real.log X) := by ring
    _ ≤ (s : ℝ) ^ M * (K⁻¹ * X) := by gcongr
    _ = Real.log 2 / 6 * X := by rw [hK]; field_simp

end GelfondSarnak.LocalLaws
