import GelfondSarnak.LocalLimit.NearZero
import GelfondSarnak.Transfer.PolynomialGlobalConclusion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# One-place local limit theorem for base-`q` digit sums of integer-valued polynomials

Proves:
- `localLimitMain` (Paper Proposition `b:thm-llt-statement`,
  `appendices/integer-laws.tex`, including Remark `b:thm-llt-statement`);
- `localLimitMain_of_nonneg` (the literal nonnegative-on-`ℕ` specialization);
- `integerDigitLocalLimit` (Paper Theorem `b:thm-llt-statement`,
  `sections/integer.tex`, via `Transfer.polynomial_uniformDigitalEstimate`, without GRH or
  any other hypothesis);
- `binary_digit_sum_attained` (every sufficiently large natural number occurs
  as `s_2(⌊P(n)⌋)` and as `s_2(⌊P(p)⌋)`).
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open scoped BigOperators Interval
open Filter MeasureTheory Polynomial Targets

noncomputable section

/-- Exact digit-sum count `∑_{n ≤ N, n ≡ a (d), P(n) ≥ 0, s_q(⌊P(n)⌋) = k} h(n)`
for `h = 1` (`primeStarts = false`) or `h = 1_prime` (`primeStarts = true`). -/
def originalDigitSumCount (q : ℕ) (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d : ℕ) (a k : ℤ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    originalLocalLimitRawWeight P primeStarts d a n *
      (if (Targets.floorDigitSum q P.eval n : ℤ) = k then 1 else 0)

/-- Exact digit-sum exponential sum `S_h(θ)`. -/
def originalDigitSumExpSum (q : ℕ) (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (originalLocalLimitRawWeight P primeStarts d a n : ℂ) *
      e (θ * (Targets.floorDigitSum q P.eval n : ℝ))

/-- Uniform digital exponential-sum hypothesis (eq. (416) of the paper `b:thm-llt-statement`). -/
def LocalLimitDigitalInput (q : ℕ) (P : Polynomial ℝ) (primeStarts : Bool)
    (d : ℕ) (a : ℤ) (C A κ : ℝ) : Prop :=
  0 < C ∧ 0 < A ∧ 0 < κ ∧
  ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ,
    ‖originalDigitSumExpSum q P N primeStarts d a θ‖ ≤
      C * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ A *
        Real.exp (-κ * (circleNorm (((q : ℝ) - 1) * θ)) ^ 2 * Real.log (N : ℝ))

/-- Integer Fourier orthogonality: `∫_0^1 e((m - k) θ) dθ = 1_{m = k}`. -/
theorem integral_e_int_sub (m k : ℤ) :
    (∫ θ in (0 : ℝ)..1, e (θ * ((m - k : ℤ) : ℝ))) = if m = k then (1 : ℂ) else 0 := by
  by_cases h : m = k
  · subst h; simp
  · rw [if_neg h]
    let c : ℂ := ((2 * Real.pi * ((m - k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) ?_)) Complex.I_ne_zero
      exact_mod_cast (sub_ne_zero.mpr h)
    have hderiv (θ : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (θ : ℂ))) θ := by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 := ((Complex.hasDerivAt_exp (c * (θ : ℂ))).comp θ h1).div_const c
      exact h2.congr_deriv (by field_simp [hc])
    have hfn (θ : ℝ) : e (θ * ((m - k : ℤ) : ℝ)) = Complex.exp (c * (θ : ℂ)) := by
      rw [e_eq_exp]; congr 1; dsimp [c]; push_cast; ring
    simp_rw [hfn]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (c * (θ : ℂ))).intervalIntegrable 0 1)]
    have he1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← hfn 1, one_mul, e_intCast]
    rw [he1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Exact Fourier inversion formula for `originalDigitSumCount`. -/
theorem originalDigitSumCount_eq_integral (q : ℕ) (P : Polynomial ℝ) (N : ℕ)
    (primeStarts : Bool) (d : ℕ) (a k : ℤ) :
    (originalDigitSumCount q P N primeStarts d a k : ℂ) =
      ∫ θ in (0 : ℝ)..1, originalDigitSumExpSum q P N primeStarts d a θ * e (-θ * (k : ℝ)) := by
  unfold originalDigitSumExpSum
  have hrew (θ : ℝ) :
      (∑ n ∈ Finset.Icc 1 N,
        (originalLocalLimitRawWeight P primeStarts d a n : ℂ) *
          e (θ * (Targets.floorDigitSum q P.eval n : ℝ))) * e (-θ * (k : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N,
        (originalLocalLimitRawWeight P primeStarts d a n : ℂ) *
          e (θ * (((Targets.floorDigitSum q P.eval n : ℤ) - k : ℤ) : ℝ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n _
    rw [mul_assoc, ← e_add]; congr 2; push_cast; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_finset_sum]
  · unfold originalDigitSumCount
    push_cast
    apply Finset.sum_congr rfl; intro n _
    have hi := integral_e_int_sub (Targets.floorDigitSum q P.eval n : ℤ) k
    push_cast at hi
    rw [intervalIntegral.integral_const_mul, hi]
    split_ifs <;> simp
  · intro n _
    have hcont : Continuous (fun θ : ℝ =>
        (originalLocalLimitRawWeight P primeStarts d a n : ℂ) *
          e (θ * (((Targets.floorDigitSum q P.eval n : ℤ) - k : ℤ) : ℝ))) := by
      simp_rw [e_eq_exp]; fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Partition of the circle integral into `G` arcs centered at `b / G`. -/
theorem integral_partition_arcs (G : ℕ) (hG : 1 ≤ G) (f : ℝ → ℂ)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    (∫ θ in (0 : ℝ)..1, f θ) =
      ∑ b ∈ Finset.range G,
        ∫ t in (-(1 / (2 * (G : ℝ))))..(1 / (2 * (G : ℝ))), f ((b : ℝ) / (G : ℝ) + t) := by
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  let δ : ℝ := 1 / (2 * (G : ℝ))
  have hshift := hf_per.intervalIntegral_add_eq (t := -δ) (s := 0)
  rw [show (-δ : ℝ) + 1 = 1 - δ by ring, zero_add] at hshift
  rw [← hshift]
  have hsum : (∫ θ in (-δ)..(1 - δ), f θ) =
      ∑ b ∈ Finset.range G,
        ∫ θ in ((b : ℝ) / (G : ℝ) - δ)..(((b + 1 : ℕ) : ℝ) / (G : ℝ) - δ), f θ := by
    have hgen (m : ℕ) :
        (∫ θ in (-δ)..((m : ℝ) / (G : ℝ) - δ), f θ) =
          ∑ b ∈ Finset.range m,
            ∫ θ in ((b : ℝ) / (G : ℝ) - δ)..(((b + 1 : ℕ) : ℝ) / (G : ℝ) - δ), f θ := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have h := hgen G
    rw [div_self hGR.ne'] at h
    exact h
  rw [hsum]
  apply Finset.sum_congr rfl; intro b _
  have hcomp := intervalIntegral.integral_comp_add_left f ((b : ℝ) / (G : ℝ)) (a := -δ) (b := δ)
  have hb1 : (b : ℝ) / (G : ℝ) + (-δ) = (b : ℝ) / (G : ℝ) - δ := by ring
  have hb2 : (b : ℝ) / (G : ℝ) + δ = ((b + 1 : ℕ) : ℝ) / (G : ℝ) - δ := by
    dsimp [δ]; push_cast; field_simp [hGR.ne']; ring
  rw [hb1, hb2] at hcomp
  exact hcomp.symm

/-- Exact Gaussian Fourier transform:
`∫ t : ℝ, e(t * (μ - k)) * exp(-2π² v L t²) = (2π v L)^(-1/2) * exp(-(k - μ)² / (2 v L))`. -/
theorem gaussian_fourier_transform {v L : ℝ} (hv : 0 < v) (hL : 0 < L) (μ k : ℝ) :
    (∫ t : ℝ, e (t * (μ - k)) *
        Complex.exp ((-(2 * Real.pi ^ 2 * v * L * t ^ 2) : ℝ) : ℂ)) =
      (((1 / Real.sqrt (2 * Real.pi * v * L)) *
        Real.exp (-((k - μ) ^ 2 / (2 * v * L))) : ℝ) : ℂ) := by
  let a : ℝ := 2 * Real.pi ^ 2 * v * L
  have ha : 0 < a := by dsimp [a]; positivity
  let y : ℝ := μ - k
  let c : ℝ := -(Real.pi * y / a)
  have hb : 0 < (a : ℂ).re := by simpa using ha
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c
  have hrew (t : ℝ) :
      e (t * y) * Complex.exp ((-(a * t ^ 2) : ℝ) : ℂ) =
        Complex.exp ((-(y ^ 2 / (2 * v * L)) : ℝ) : ℂ) *
          Complex.exp (-(a : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    rw [e_eq_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [c, a]
    push_cast
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hvC, hLC, hpiC]
    ring_nf
    rw [Complex.I_sq]
    ring
  change (∫ t : ℝ, e (t * y) * Complex.exp ((-(a * t ^ 2) : ℝ) : ℂ)) = _
  simp_rw [hrew]
  rw [integral_const_mul, hG]
  have hsqrt : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) =
      ((1 / Real.sqrt (2 * Real.pi * v * L) : ℝ) : ℂ) := by
    have hpos : 0 ≤ Real.pi / a := by positivity
    rw [show ((Real.pi : ℂ) / (a : ℂ)) = ((Real.pi / a : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos, ← Real.sqrt_eq_rpow]
    congr 1
    have heq : Real.pi / a = 1 / (2 * Real.pi * v * L) := by
      dsimp [a]; field_simp [Real.pi_ne_zero, hv.ne', hL.ne']
    rw [heq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsqrt, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  have hy2 : y ^ 2 = (k - μ) ^ 2 := by dsimp [y]; ring
  rw [hy2]; ring

/-- Elementary Gaussian tail bound: for `a > 0`, `T₀ > 0`,
`∫_{|t| > T₀} exp(-a t²) dt ≤ 2 * exp(-a T₀²) / (a T₀)`. -/
theorem gaussian_tail_le {a T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀) :
    (∫ t in Set.Ioi T₀, Real.exp (-a * t ^ 2)) ≤ Real.exp (-a * T₀ ^ 2) / (a * T₀) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(a * T₀) * t)) (Set.Ioi T₀) := by
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (mul_pos ha hT₀)) T₀
  have hle : ∀ t ∈ Set.Ioi T₀, Real.exp (-a * t ^ 2) ≤ Real.exp (-(a * T₀) * t) := by
    intro t ht
    apply Real.exp_le_exp.mpr
    have htt : T₀ < t := ht
    have hle' : a * T₀ * t ≤ a * t ^ 2 := by
      calc a * T₀ * t = a * (T₀ * t) := by ring
        _ ≤ a * (t * t) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right htt.le (by linarith only [hT₀, htt])) ha.le
        _ = a * t ^ 2 := by ring
    linarith only [hle']
  have hlin : IntegrableOn (fun t : ℝ => Real.exp (-a * t ^ 2)) (Set.Ioi T₀) :=
    hdom.mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle t ht)
  calc (∫ t in Set.Ioi T₀, Real.exp (-a * t ^ 2))
      ≤ ∫ t in Set.Ioi T₀, Real.exp (-(a * T₀) * t) :=
        setIntegral_mono_on hlin hdom measurableSet_Ioi hle
    _ = -Real.exp (-(a * T₀) * T₀) / (-(a * T₀)) :=
        integral_exp_mul_Ioi (neg_neg_of_pos (mul_pos ha hT₀)) T₀
    _ = Real.exp (-a * T₀ ^ 2) / (a * T₀) := by
          rw [neg_div_neg_eq]; congr 2; ring

/-- Paper: Proposition `b:thm-llt-statement` (`appendices/integer-laws.tex`) together with Remark
`b:thm-llt-statement` (`integer-laws.tex`): from the uniform digital exponential-sum bound
(416), both integer and prime digit-sum counts satisfy the uniform Gaussian local limit formula with
error `O(B_h(N) * (log L)^4 / L)` uniformly for all `k : ℤ`. -/
theorem localLimitMain {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (d : ℕ) (hd : 1 ≤ d) (aProg : ℤ) (primeStarts : Bool)
    {C A κ : ℝ} (hdigital : LocalLimitDigitalInput q P primeStarts d aProg C A κ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ k : ℤ,
          |originalDigitSumCount q P N primeStarts d aProg k -
            (((q : ℝ) - 1) *
              @originalResonanceCount P N primeStarts d aProg (q - 1) ⟨by omega⟩ k /
                Real.sqrt (2 * Real.pi * varQ q * lltLength q P.natDegree N)) *
              Real.exp (-((k : ℝ) - muQ q * lltLength q P.natDegree N) ^ 2 /
                (2 * varQ q * lltLength q P.natDegree N))| ≤
            K * (mainBaseline N primeStarts : ℝ) *
              (Real.log (lltLength q P.natDegree N)) ^ 4 / lltLength q P.natDegree N := by
  let g := P.natDegree
  let G : ℕ := q - 1
  have hG_ge1 : 1 ≤ G := by omega
  haveI : NeZero G := ⟨by omega⟩
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG_ge1
  have hGR_eq : (G : ℝ) = (q : ℝ) - 1 := by
    rw [show G = q - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  let M : ℕ := g.factorial * Nat.lcm d G
  have hM_ge1 : 1 ≤ M := Nat.mul_pos (Nat.factorial_pos g) (Nat.lcm_pos (by omega) (by omega))
  haveI : NeZero M := ⟨by omega⟩
  have hdM : d ∣ M := dvd_mul_of_dvd_right (Nat.dvd_lcm_left d G) g.factorial
  have hgGM : g.factorial * G ∣ M := Nat.mul_dvd_mul_left g.factorial (Nat.dvd_lcm_right d G)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hv_pos : 0 < varQ q := varQ_pos hq
  obtain ⟨hC, hA, hκ, hdig_ev⟩ := hdigital
  -- Choose C₁ large enough for both the digital tail and the Gaussian tail
  let κ' : ℝ := κ * (G : ℝ) ^ 2 * Real.log (q : ℝ) / (g : ℝ)
  have hκ'_pos : 0 < κ' := by dsimp [κ']; positivity
  let C₁ : ℝ := max (Real.sqrt ((A + 5) / κ')) (Real.sqrt (4 / (2 * Real.pi ^ 2 * varQ q)))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  have hκ'C₁ : A + 5 ≤ κ' * C₁ ^ 2 := by
    have h1 : Real.sqrt ((A + 5) / κ') ≤ C₁ := le_max_left _ _
    have h2 : (A + 5) / κ' ≤ C₁ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    exact ((div_le_iff₀ hκ'_pos).mp h2).trans_eq (mul_comm _ _)
  have hgaussC₁ : 4 ≤ 2 * Real.pi ^ 2 * varQ q * C₁ ^ 2 := by
    have h1 : Real.sqrt (4 / (2 * Real.pi ^ 2 * varQ q)) ≤ C₁ := le_max_right _ _
    have h2 : 4 / (2 * Real.pi ^ 2 * varQ q) ≤ C₁ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    exact ((div_le_iff₀ (by positivity : 0 < 2 * Real.pi ^ 2 * varQ q)).mp h2).trans_eq (mul_comm _ _)
  obtain ⟨Cnz, hCnz_pos, hnz_ev⟩ :=
    near_zero_char_estimate hq P hg hlead hInt d M hd hM_ge1 hdM aProg primeStarts hC₁_pos
  let C_dig : ℝ := C * (3 / Real.log 2) * (2 * Real.log (q : ℝ) / (g : ℝ)) ^ (A + 1)
  let K : ℝ := C_dig + (G : ℝ) * (M : ℝ) * Cnz * (2 * C₁ ^ 2 + 2 * C₁) + 2 * (G : ℝ)
  have hK_pos : 0 < K := by dsimp [K, C_dig]; positivity
  have hL_ev : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧
      Real.exp 1 ≤ lltLength q g N ∧
      lltNearZeroWidth q g N C₁ ≤ 1 / (2 * (G : ℝ)) ∧
      lltNearZeroWidth q g N C₁ ≤ 1 ∧
      (lltWidth q g N : ℝ) ≤ 2 * (Real.log (lltLength q g N)) ^ 3 ∧
      1 ≤ 2 * Real.pi ^ 2 * varQ q * lltLength q g N * lltNearZeroWidth q g N C₁ ∧
      (Real.log (lltLength q g N)) ^ 4 / lltLength q g N ≥
        (lltLength q g N) ^ (-3 : ℝ) := by
    have hL := tendsto_lltLength_atTop (g := g) hq (by omega)
    have hlogL := Real.tendsto_log_atTop.comp hL
    have hT0_zero : Tendsto (fun N : ℕ => lltNearZeroWidth q g N C₁) atTop (nhds 0) := by
      have ht : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.congr
          (fun x => by simp)
      have hsq := ((Real.continuous_sqrt.tendsto 0).comp (ht.comp hL)).const_mul C₁
      simpa [lltNearZeroWidth] using hsq
    have hT0_large : Tendsto (fun N : ℕ => lltLength q g N * lltNearZeroWidth q g N C₁) atTop atTop := by
      have ht : Tendsto (fun N : ℕ => C₁ * Real.sqrt (lltLength q g N)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp hL).const_mul_atTop hC₁_pos
      refine tendsto_atTop_mono' _ ?_ ht
      filter_upwards [hL.eventually (eventually_ge_atTop (Real.exp 1))] with N hLe
      have hLpos : 0 < lltLength q g N := lt_of_lt_of_le (Real.exp_pos 1) hLe
      have hu1 : 1 ≤ Real.log (lltLength q g N) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLe
      dsimp [lltNearZeroWidth]
      rw [Real.sqrt_div (by linarith)]
      have hmul : lltLength q g N / Real.sqrt (lltLength q g N) = Real.sqrt (lltLength q g N) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hLpos).ne', Real.mul_self_sqrt hLpos.le]
      calc C₁ * Real.sqrt (lltLength q g N)
          ≤ C₁ * (Real.sqrt (Real.log (lltLength q g N)) * Real.sqrt (lltLength q g N)) := by
            apply mul_le_mul_of_nonneg_left _ hC₁_pos.le
            exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hu1)
        _ = C₁ * Real.sqrt (Real.log (lltLength q g N)) *
              (lltLength q g N / Real.sqrt (lltLength q g N)) := by rw [hmul]; ring
        _ = lltLength q g N * (C₁ * (Real.sqrt (Real.log (lltLength q g N)) /
              Real.sqrt (lltLength q g N))) := by ring
    filter_upwards [eventually_ge_atTop 3,
      hL.eventually (eventually_ge_atTop (Real.exp 1)),
      hT0_zero.eventually (ge_mem_nhds (lt_min (show (0 : ℝ) < 1 / (2 * (G : ℝ)) by positivity) one_pos)),
      hlogL.eventually (eventually_ge_atTop (1 : ℝ)),
      hT0_large.eventually (eventually_ge_atTop (1 / (2 * Real.pi ^ 2 * varQ q)))]
      with N hN3 hLe hT0m hu1 hTL
    dsimp only [Function.comp_apply] at hu1
    refine ⟨hN3, hLe, hT0m.trans (min_le_left _ _), hT0m.trans (min_le_right _ _), ?_, ?_, ?_⟩
    · have hw : (lltWidth q g N : ℝ) ≤ (Real.log (lltLength q g N)) ^ 3 + 1 :=
        (Nat.ceil_lt_add_one (pow_nonneg (by linarith only [hu1] : 0 ≤ Real.log (lltLength q g N)) 3)).le
      have hp : (1 : ℝ) ≤ (Real.log (lltLength q g N)) ^ 3 := one_le_pow₀ hu1
      linarith only [hw, hp]
    · have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi ^ 2 * varQ q)).mp hTL
      linarith
    · have hLpos : 0 < lltLength q g N := lt_of_lt_of_le (Real.exp_pos 1) hLe
      have hL1 : 1 ≤ lltLength q g N := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow4 : 1 ≤ (Real.log (lltLength q g N)) ^ 4 := one_le_pow₀ hu1
      rw [show (lltLength q g N) ^ (-3 : ℝ) = ((lltLength q g N) ^ (3 : ℝ))⁻¹ by
        exact Real.rpow_neg hLpos.le 3]
      calc ((lltLength q g N) ^ (3 : ℝ))⁻¹
          ≤ (lltLength q g N)⁻¹ := inv_anti₀ hLpos (by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 : ℝ) ≤ 3))
        _ = 1 / lltLength q g N := (one_div _).symm
        _ ≤ (Real.log (lltLength q g N)) ^ 4 / lltLength q g N :=
            div_le_div_of_nonneg_right hpow4 hLpos.le
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [hdig_ev, hnz_ev, hL_ev] with N hdig hnz ⟨hN3, hLe, hT0_G, hT0_1, hw_le, haT0_1, hL3_le⟩
  intro k
  set L := lltLength q g N
  set w := lltWidth q g N
  set T₀ := lltNearZeroWidth q g N C₁
  set δ : ℝ := 1 / (2 * (G : ℝ))
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hLe
  have hlogL_ge1 : 1 ≤ Real.log L := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLe
  have hT0_pos : 0 < T₀ := by dsimp [T₀, lltNearZeroWidth]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hbasePos : (0 : ℝ) < (mainBaseline N primeStarts : ℝ) := by
    cases primeStarts with
    | false => simpa [mainBaseline] using hNpos
    | true =>
      simp only [mainBaseline, ite_true]
      exact lt_of_lt_of_le (by positivity) (Arithmetic.primeCount_lower N hN3)
  let B : ℝ := (mainBaseline N primeStarts : ℝ)
  have hB_pos : 0 < B := hbasePos
  let S (θ : ℝ) : ℂ := originalDigitSumExpSum q P N primeStarts d aProg θ
  let f (θ : ℝ) : ℂ := S θ * e (-θ * (k : ℝ))
  have hf_cont : Continuous f := by
    dsimp [f, S, originalDigitSumExpSum]; simp_rw [e_eq_exp]; fun_prop
  have hf_per : Function.Periodic f 1 := by
    intro θ
    dsimp [f, S, originalDigitSumExpSum]
    have h1 (m : ℤ) : e ((θ + 1) * (m : ℝ)) = e (θ * (m : ℝ)) := by
      rw [add_mul, one_mul, e_add_int]
    have h2 : e (-(θ + 1) * (k : ℝ)) = e (-θ * (k : ℝ)) := by
      rw [show -(θ + 1) * (k : ℝ) = -θ * (k : ℝ) + ((-k : ℤ) : ℝ) by push_cast; ring, e_add_int]
    rw [h2]; congr 1
    apply Finset.sum_congr rfl; intro n _
    congr 1
    simpa [Int.cast_natCast] using h1 (Targets.floorDigitSum q P.eval n : ℤ)
  -- Partition the integral over [0, 1] into G arcs around b/G
  have hpart : (originalDigitSumCount q P N primeStarts d aProg k : ℂ) =
      ∑ b ∈ Finset.range G, ∫ t in (-δ)..δ, f ((b : ℝ) / (G : ℝ) + t) := by
    rw [originalDigitSumCount_eq_integral]
    exact integral_partition_arcs G hG_ge1 f hf_cont hf_per
  -- Split each arc into central [-T₀, T₀] and tails [-δ, -T₀] ∪ [T₀, δ]
  have harc_split (b : ℕ) :
      (∫ t in (-δ)..δ, f ((b : ℝ) / (G : ℝ) + t)) =
        (∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
        (∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) +
        (∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t)) := by
    have hci (u v : ℝ) : IntervalIntegrable (fun t => f ((b : ℝ) / (G : ℝ) + t)) volume u v :=
      (hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci (-δ) (-T₀)) (hci (-T₀) δ),
      ← intervalIntegral.integral_add_adjacent_intervals (hci (-T₀) T₀) (hci T₀ δ), add_assoc]
  -- Tail bound via the digital exponential-sum hypothesis
  have htail_pt (b : ℕ) (t : ℝ) (ht1 : T₀ ≤ |t|) (ht2 : |t| ≤ δ) :
      ‖f ((b : ℝ) / (G : ℝ) + t)‖ ≤ C_dig * B * L ^ (-3 : ℝ) := by
    have hnorm : ‖f ((b : ℝ) / (G : ℝ) + t)‖ = ‖S ((b : ℝ) / (G : ℝ) + t)‖ := by
      dsimp [f]; rw [norm_mul, norm_e, mul_one]
    rw [hnorm]
    have hcn : circleNorm (((q : ℝ) - 1) * ((b : ℝ) / (G : ℝ) + t)) = (G : ℝ) * |t| := by
      rw [← hGR_eq, mul_add, mul_div_cancel₀ _ hGR.ne',
        show (b : ℝ) + (G : ℝ) * t = (G : ℝ) * t + (b : ℤ) by push_cast; ring,
        circleNorm_add_int, circleNorm_eq_abs_sub_round]
      have hhalf : |(G : ℝ) * t| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hGR]
        have := mul_le_mul_of_nonneg_left ht2 hGR.le
        simpa [δ, hGR.ne'] using this
      by_cases heq : (G : ℝ) * t = 1 / 2
      · rw [show (G : ℝ) * |t| = |(G : ℝ) * t| by rw [abs_mul, abs_of_pos hGR],
          heq, show round (1 / 2 : ℝ) = 1 by rw [round_eq]; norm_num]; norm_num
      · have hround : round ((G : ℝ) * t) = 0 := by
          rw [round_eq_zero_iff]
          rw [abs_le] at hhalf
          exact ⟨hhalf.1, lt_of_le_of_ne hhalf.2 heq⟩
        rw [hround, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hGR]
    have hN_le_B : (N : ℝ) ≤ (3 / Real.log 2) * B * Real.log (2 * (N : ℝ)) := by
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hNpos (by linarith)
      have hlb : (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) ≤ B := by
        cases primeStarts with
        | false =>
          simp only [B, mainBaseline, Bool.false_eq_true, ite_false]
          have hlog1 : 1 ≤ Real.log (N : ℝ) := by
            have : Real.exp 1 ≤ (N : ℝ) := by
              have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
              exact ((Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
                (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)).trans hN3r
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
          exact (div_le_self (by positivity) hlog1).trans
            (mul_le_of_le_one_left hNpos.le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
        | true =>
          simp only [B, mainBaseline, ite_true]
          exact Arithmetic.primeCount_lower N hN3
      have h1 := (div_le_iff₀ hlogN_pos).mp hlb
      have h2 : (N : ℝ) ≤ (3 / Real.log 2) * B * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 / Real.log 2 by positivity)
        convert this using 1 <;> field_simp [hlog2.ne']
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ (2 * Real.log (q : ℝ) / (g : ℝ)) * L := by
      have h1 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast (by omega : 2 ≤ N))]
      have h2 : (2 * Real.log (q : ℝ) / (g : ℝ)) * L = 2 * Real.log (N : ℝ) := by
        dsimp [L, lltLength]; field_simp [hlogq.ne', hgR.ne']
      linarith
    have hexp_bound :
        Real.exp (-κ * (circleNorm (((q : ℝ) - 1) * ((b : ℝ) / (G : ℝ) + t))) ^ 2 * Real.log (N : ℝ)) ≤
          Real.exp (-(A + 5) * Real.log L) := by
      rw [hcn]
      apply Real.exp_le_exp.mpr
      have ht2_lb : C₁ ^ 2 * (Real.log L / L) ≤ t ^ 2 := by
        have h1 := pow_le_pow_left₀ hT0_pos.le ht1 2
        rw [sq_abs] at h1
        dsimp [T₀, lltNearZeroWidth] at h1
        rwa [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL_pos.le)] at h1
      have heq_logN : Real.log (N : ℝ) = (Real.log (q : ℝ) / (g : ℝ)) * L := by
        dsimp [L, lltLength]; field_simp [hlogq.ne', hgR.ne']
      have harg : κ * ((G : ℝ) * |t|) ^ 2 * Real.log (N : ℝ) = κ' * (t ^ 2 * L) := by
        rw [mul_pow, sq_abs, heq_logN]; dsimp [κ']; ring
      have hlb : κ' * C₁ ^ 2 * Real.log L ≤ κ' * (t ^ 2 * L) := by
        have htl := mul_le_mul_of_nonneg_right ht2_lb hL_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at htl
        exact (mul_assoc κ' (C₁ ^ 2) (Real.log L)).symm ▸ (mul_le_mul_of_nonneg_left htl hκ'_pos.le)
      linarith [harg, hlb, mul_le_mul_of_nonneg_right hκ'C₁ (by linarith : 0 ≤ Real.log L)]
    have h2N1 : (1 : ℝ) < 2 * N := by
      have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith only [hN3r]
    have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos h2N1
    have hd := hdig ((b : ℝ) / (G : ℝ) + t)
    calc ‖S ((b : ℝ) / (G : ℝ) + t)‖
        ≤ C * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ A *
            Real.exp (-(A + 5) * Real.log L) :=
          hd.trans (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
      _ ≤ C * ((3 / Real.log 2) * B * Real.log (2 * (N : ℝ))) *
            Real.log (2 * (N : ℝ)) ^ A * Real.exp (-(A + 5) * Real.log L) := by gcongr
      _ = C * (3 / Real.log 2) * B * Real.log (2 * (N : ℝ)) ^ (A + 1) *
            Real.exp (-(A + 5) * Real.log L) := by
          rw [Real.rpow_add hlog2N_pos, Real.rpow_one]; ring
      _ ≤ C * (3 / Real.log 2) * B * ((2 * Real.log (q : ℝ) / (g : ℝ)) * L) ^ (A + 1) *
            Real.exp (-(A + 5) * Real.log L) := by gcongr
      _ = C_dig * B * (L ^ (A + 1) * Real.exp (-(A + 5) * Real.log L)) := by
          rw [Real.mul_rpow (by positivity) hL_pos.le]; dsimp [C_dig]; ring
      _ = C_dig * B * L ^ (-4 : ℝ) := by
          congr 1
          rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_add, Real.rpow_def_of_pos hL_pos]
          congr 1; ring
      _ ≤ C_dig * B * L ^ (-3 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp [C_dig]; positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 ≤ L) (by norm_num)
  have htail_sum :
      ‖∑ b ∈ Finset.range G,
          ((∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
           (∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t)))‖ ≤
        C_dig * B * L ^ (-3 : ℝ) := by
    have hcont_f (b : ℕ) : Continuous (fun t => f ((b : ℝ) / (G : ℝ) + t)) :=
      hf_cont.comp (continuous_const.add continuous_id)
    calc _ ≤ ∑ b ∈ Finset.range G,
            ((∫ t in (-δ)..(-T₀), C_dig * B * L ^ (-3 : ℝ)) +
             (∫ t in T₀..δ, C_dig * B * L ^ (-3 : ℝ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
            apply intervalIntegral.integral_mono_on (by linarith)
              ((hcont_f b).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            intro t ht
            exact htail_pt b t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
              (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1])
          · refine (intervalIntegral.norm_integral_le_integral_norm hT0_G).trans ?_
            apply intervalIntegral.integral_mono_on hT0_G
              ((hcont_f b).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            intro t ht
            exact htail_pt b t (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
              (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2)
      _ = (G : ℝ) * (2 * (δ - T₀)) * (C_dig * B * L ^ (-3 : ℝ)) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (G : ℝ) * (2 * δ) * (C_dig * B * L ^ (-3 : ℝ)) := by
          have : 0 ≤ C_dig * B * L ^ (-3 : ℝ) := by dsimp [C_dig]; positivity
          gcongr
          linarith only [hT0_pos]
      _ = C_dig * B * L ^ (-3 : ℝ) := by dsimp [δ]; field_simp [hGR.ne']
  -- Central contribution: decompose by residue classes r mod M and apply near_zero_char_estimate
  let resMass (r : ZMod M) : ℝ := lltClassMass P N primeStarts d M aProg r
  let gKer (t : ℝ) : ℂ :=
    e (t * (muQ q * L - (k : ℝ))) *
      Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * L * t ^ 2) : ℝ) : ℂ)
  have hS_split (b : ℕ) (t : ℝ) :
      f ((b : ℝ) / (G : ℝ) + t) =
        (B : ℂ) * ∑ r : ZMod M,
          ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
            (e (-t * (k : ℝ)) *
              lltClassExpect P N primeStarts d M aProg r
                (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ)))) := by
    dsimp [f, S, originalDigitSumExpSum]
    have hclass :
        (∑ n ∈ Finset.Icc 1 N,
            (originalLocalLimitRawWeight P primeStarts d aProg n : ℂ) *
              e (((b : ℝ) / (G : ℝ) + t) * (Targets.floorDigitSum q P.eval n : ℝ))) =
          (B : ℂ) * ∑ r : ZMod M,
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) *
                e (((b : ℝ) / (G : ℝ) + t) * (Targets.floorDigitSum q P.eval n : ℝ)) := by
      have hpart_r := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.Icc 1 N) (t := (Finset.univ : Finset (ZMod M)))
        (g := fun n : ℕ => (n : ZMod M)) (fun _ _ => Finset.mem_univ _)
        (fun n => (originalLocalLimitRawWeight P primeStarts d aProg n : ℂ) *
          e (((b : ℝ) / (G : ℝ) + t) * (Targets.floorDigitSum q P.eval n : ℝ)))).symm
      rw [hpart_r, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      have hBne : (mainBaseline N primeStarts : ℂ) ≠ 0 := by
        exact_mod_cast (by
          have : (0 : ℝ) < (mainBaseline N primeStarts : ℝ) := hB_pos
          exact_mod_cast this.ne')
      simp only [B, originalLocalLimitWeight, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      rw [← mul_assoc (mainBaseline N primeStarts : ℂ), ← mul_assoc (mainBaseline N primeStarts : ℂ),
        mul_inv_cancel₀ hBne, one_mul]
    rw [hclass, mul_assoc, Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro r _
    unfold lltClassExpect
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n hn
    by_cases hnn : nonnegativeArgument P.eval n
    · have hnr : (n : ZMod M) = r := (Finset.mem_filter.mp hn).2
      have hmodM : Int.ModEq (M : ℤ) (n : ℤ) (r.val : ℤ) := by
        rw [Int.modEq_iff_dvd]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by push_cast; simp [hnr])
      have hmodP : Int.ModEq (G : ℤ) (Int.floor (P.eval (n : ℝ))) (Int.floor (P.eval (r.val : ℝ))) :=
        int_valued_poly_floor_modEq hInt hG_ge1 (hmodM.of_dvd (by exact_mod_cast hgGM))
      have hds_mod : Int.ModEq (G : ℤ) (Targets.floorDigitSum q P.eval n : ℤ)
          (Int.floor (P.eval (n : ℝ))) := by
        have hnat := digitSum_modEq hq (Int.floor (P.eval (n : ℝ))).toNat
        have h1 : Int.ModEq (G : ℤ) (Targets.floorDigitSum q P.eval n : ℤ)
            ((Int.floor (P.eval (n : ℝ))).toNat : ℤ) := by
          unfold Targets.floorDigitSum; exact_mod_cast hnat
        rwa [Int.toNat_of_nonneg hnn] at h1
      have hcong : ((Targets.floorDigitSum q P.eval n : ℤ) : ZMod G) =
          (Int.floor (P.eval (r.val : ℝ)) : ZMod G) :=
        (ZMod.intCast_eq_intCast_iff _ _ G).mpr (hds_mod.trans hmodP)
      have hchar_eq :
          e (((b : ℝ) / (G : ℝ)) * (Targets.floorDigitSum q P.eval n : ℝ)) *
            e (-(((b : ℝ) / (G : ℝ)) * (k : ℝ))) =
          ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) := by
        have hb_eq : e (((b : ℝ) / (G : ℝ)) * (((Targets.floorDigitSum q P.eval n : ℤ) - k : ℤ) : ℝ)) =
            ZMod.stdAddChar ((b : ZMod G) * (((Targets.floorDigitSum q P.eval n : ℤ) : ZMod G) - (k : ZMod G))) := by
          let m : ℤ := (b : ℤ) * ((Targets.floorDigitSum q P.eval n : ℤ) - k)
          have hz : ((b : ZMod G) * (((Targets.floorDigitSum q P.eval n : ℤ) : ZMod G) - (k : ZMod G))) =
              (m : ZMod G) := by dsimp [m]; push_cast; ring
          have hval : ((m : ZMod G).val : ℝ) / (G : ℝ) =
              (m : ℝ) / (G : ℝ) - ((m / (G : ℤ) : ℤ) : ℝ) := by
            have h1 : ((m : ZMod G).val : ℤ) = m % (G : ℤ) := ZMod.val_intCast m
            have hdiv := Int.emod_add_mul_ediv m (G : ℤ)
            have h1R : ((m : ZMod G).val : ℝ) = ((m % (G : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
            have hdivR : ((m % (G : ℤ) : ℤ) : ℝ) + (G : ℝ) * ((m / (G : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
              exact_mod_cast hdiv
            field_simp [hGR.ne']; linarith
          rw [hz, stdAddChar_eq_e, hval, e_sub_int]
          congr 1; dsimp [m]; push_cast; ring
        rw [← hcong, ← hb_eq, ← e_add]; congr 1; push_cast; ring
      rw [add_mul, e_add, show -((b : ℝ) / (G : ℝ) + t) * (k : ℝ) =
          -(((b : ℝ) / (G : ℝ)) * (k : ℝ)) + (-t * (k : ℝ)) by ring, e_add]
      calc _ = (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) *
            ((e (((b : ℝ) / (G : ℝ)) * (Targets.floorDigitSum q P.eval n : ℝ)) *
              e (-(((b : ℝ) / (G : ℝ)) * (k : ℝ)))) *
             (e (-t * (k : ℝ)) * e (t * (Targets.floorDigitSum q P.eval n : ℝ)))) := by ring
        _ = _ := by rw [hchar_eq]; ring
    · have hz : originalLocalLimitWeight P N primeStarts d aProg n = 0 := by
        simp [originalLocalLimitWeight, originalLocalLimitRawWeight, hnn]
      simp [hz]
  -- Sum the main term over b and r using original_residue_classes_resonance_sum
  have hmain_coeff :
      (B : ℂ) * (∑ b ∈ Finset.range G, ∑ r : ZMod M,
        ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
          (resMass r : ℂ)) =
        (((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) := by
    have hres_sum := original_residue_classes_resonance_sum P N primeStarts d aProg M G k
    have heq_sum :
        (∑ b ∈ Finset.range G, ∑ r : ZMod M,
          ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
            (resMass r : ℂ)) =
        (∑ r : ZMod M, ∑ b : ZMod G,
          ∫ n, ZMod.stdAddChar (b * ((Int.floor (P.eval (n.val : ℝ)) : ZMod G) - (k : ZMod G)))
            ∂originalResidueClassMeasure P N primeStarts d aProg M r) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      have hb_eq :
          (∑ b ∈ Finset.range G,
            ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              (resMass r : ℂ)) =
          ∑ b : ZMod G,
            ZMod.stdAddChar (b * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              (resMass r : ℂ) := by
        refine (Finset.sum_bij (fun (b : ℕ) _ => (b : ZMod G)) ?_ ?_ ?_ ?_)
        · intro _ _; exact Finset.mem_univ _
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 : b₁ < G := Finset.mem_range.mp hb₁
          have h2 : b₂ < G := Finset.mem_range.mp hb₂
          have := congrArg ZMod.val heq
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
        · intro b _; exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
        · intro b _; rfl
      rw [hb_eq]
      apply Finset.sum_congr rfl; intro b _
      rw [originalResidueClassMeasure_complex P N primeStarts d aProg M r
        (fun m : ℕ => ZMod.stdAddChar (b * ((Int.floor (P.eval (m : ℝ)) : ZMod G) - (k : ZMod G))))]
      have hres_def : (resMass r : ℂ) =
          ∑ n : OriginalPositiveSample N,
            (originalResidueClassWeight P N primeStarts d aProg M r n : ℂ) := by
        dsimp [resMass, lltClassMass, lltClassExpectR]
        rw [Finset.sum_filter, ← Finset.sum_attach (Finset.Icc 1 N)]
        simp only [originalResidueClassWeight, mul_one, Complex.ofReal_sum,
          apply_ite, Complex.ofReal_zero]
      rw [hres_def, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      by_cases hnr : (n.val : ZMod M) = r
      · have hmodM : Int.ModEq (M : ℤ) (n.val : ℤ) (r.val : ℤ) := by
          rw [Int.modEq_iff_dvd]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by push_cast; simp [hnr])
        have hmodP := int_valued_poly_floor_modEq hInt hG_ge1 (hmodM.of_dvd (by exact_mod_cast hgGM))
        have hc : (Int.floor (P.eval (n.val : ℝ)) : ZMod G) = (Int.floor (P.eval (r.val : ℝ)) : ZMod G) :=
          (ZMod.intCast_eq_intCast_iff _ _ G).mpr hmodP
        rw [hc, mul_comm]
      · simp [originalResidueClassWeight, hnr]
    rw [heq_sum, hres_sum]
    have hBne : (mainBaseline N primeStarts : ℂ) ≠ 0 := by
      exact_mod_cast (show (mainBaseline N primeStarts : ℝ) ≠ 0 from hB_pos.ne')
    dsimp [B]; push_cast; field_simp [hBne]
  -- Central integral approximation error
  have hcentral_err :
      ‖(∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) -
        (((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
          (∫ t in (-T₀)..T₀, gKer t)‖ ≤
        (G : ℝ) * (M : ℝ) * Cnz * (2 * C₁ ^ 2 + 2 * C₁) * B *
          ((Real.log L) ^ 4 / L) := by
    have hmain_int :
        (((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
          (∫ t in (-T₀)..T₀, gKer t) =
        ∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀,
          (B : ℂ) * ∑ r : ZMod M,
            ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              ((resMass r : ℂ) * gKer t) := by
      have hpull : (∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀,
          (B : ℂ) * ∑ r : ZMod M,
            ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              ((resMass r : ℂ) * gKer t)) =
          ((B : ℂ) * ∑ b ∈ Finset.range G, ∑ r : ZMod M,
            ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              (resMass r : ℂ)) * (∫ t in (-T₀)..T₀, gKer t) := by
        have h1 (b : ℕ) : (∫ t in (-T₀)..T₀,
            (B : ℂ) * ∑ r : ZMod M,
              ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                ((resMass r : ℂ) * gKer t)) =
            (B : ℂ) * (∑ r : ZMod M,
              ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                (resMass r : ℂ)) * (∫ t in (-T₀)..T₀, gKer t) := by
          have : (fun t : ℝ => (B : ℂ) * ∑ r : ZMod M,
              ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                ((resMass r : ℂ) * gKer t)) =
            fun t : ℝ => ((B : ℂ) * ∑ r : ZMod M,
              ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                (resMass r : ℂ)) * gKer t := by
            funext t; rw [mul_assoc, Finset.sum_mul]; congr 1
            apply Finset.sum_congr rfl; intro r _; ring
          rw [this, intervalIntegral.integral_const_mul]
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hpull, hmain_coeff]
    rw [hmain_int, ← Finset.sum_sub_distrib]
    have hcont_g : Continuous gKer := by dsimp [gKer]; simp_rw [e_eq_exp]; fun_prop
    have hcont_diff (b : ℕ) : Continuous (fun t =>
        f ((b : ℝ) / (G : ℝ) + t) -
          (B : ℂ) * ∑ r : ZMod M,
            ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              ((resMass r : ℂ) * gKer t)) :=
      (hf_cont.comp (continuous_const.add continuous_id)).sub (continuous_const.mul
        (continuous_finset_sum _ fun _ _ => continuous_const.mul (continuous_const.mul hcont_g)))
    have hpt_err (b : ℕ) (t : ℝ) (ht : |t| ≤ T₀) :
        ‖f ((b : ℝ) / (G : ℝ) + t) -
          (B : ℂ) * ∑ r : ZMod M,
            ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
              ((resMass r : ℂ) * gKer t)‖ ≤
          B * (M : ℝ) * Cnz * (|t| * (w : ℝ) + L ^ (-3 : ℝ)) := by
      rw [hS_split b t, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hB_pos]
      rw [show B * (M : ℝ) * Cnz * (|t| * (w : ℝ) + L ^ (-3 : ℝ)) =
          B * ((M : ℝ) * Cnz * (|t| * (w : ℝ) + L ^ (-3 : ℝ))) by ring]
      apply mul_le_mul_of_nonneg_left _ hB_pos.le
      calc _ ≤ ∑ r : ZMod M,
              ‖ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                (e (-t * (k : ℝ)) *
                  (lltClassExpect P N primeStarts d M aProg r
                    (fun n => e (t * (Targets.floorDigitSum q P.eval n : ℝ))) -
                   (resMass r : ℂ) * e (t * muQ q * L) *
                     Complex.exp ((-(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) : ℝ) : ℂ)))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => le_of_eq ?_)
            congr 1; dsimp [gKer]
            have hphase : e (-t * (k : ℝ)) * e (t * muQ q * L) = e (t * (muQ q * L - (k : ℝ))) := by
              rw [← e_add]; congr 1; ring
            have hpow_eq : -(2 * Real.pi ^ 2 * varQ q * t ^ 2 * L) =
                -(2 * Real.pi ^ 2 * varQ q * L * t ^ 2) := by ring
            rw [hpow_eq, ← hphase]; ring
        _ ≤ ∑ _r : ZMod M, Cnz * (|t| * (w : ℝ) + L ^ (-3 : ℝ)) := by
            apply Finset.sum_le_sum; intro r _
            rw [norm_mul, norm_mul, show ‖ZMod.stdAddChar _‖ = 1 by rw [stdAddChar_eq_e, norm_e],
              norm_e, one_mul, one_mul]
            exact hnz r t ht
        _ = (M : ℝ) * Cnz * (|t| * (w : ℝ) + L ^ (-3 : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    have hint_err : (∫ t in (-T₀)..T₀, (|t| * (w : ℝ) + L ^ (-3 : ℝ))) ≤
        (2 * C₁ ^ 2 + 2 * C₁) * ((Real.log L) ^ 4 / L) := by
      have hi1 : (∫ t in (-T₀)..T₀, |t|) = T₀ ^ 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (continuous_abs.intervalIntegrable (-T₀) 0) (continuous_abs.intervalIntegrable 0 T₀)]
        have hl : (∫ t in (-T₀)..0, |t|) = T₀ ^ 2 / 2 := by
          calc _ = ∫ t in (-T₀)..0, (-t) := by
                apply intervalIntegral.integral_congr; intro t ht
                rw [Set.uIcc_of_le (by linarith : -T₀ ≤ 0)] at ht
                exact abs_of_nonpos ht.2
            _ = T₀ ^ 2 / 2 := by
                rw [intervalIntegral.integral_neg, integral_id]; ring
        have hr : (∫ t in 0..T₀, |t|) = T₀ ^ 2 / 2 := by
          calc _ = ∫ t in 0..T₀, t := by
                apply intervalIntegral.integral_congr; intro t ht
                rw [Set.uIcc_of_le hT0_pos.le] at ht
                exact abs_of_nonneg ht.1
            _ = T₀ ^ 2 / 2 := by rw [integral_id]; ring
        linarith
      have hint1 : IntervalIntegrable (fun t : ℝ => |t| * (w : ℝ)) volume (-T₀) T₀ :=
        (continuous_abs.mul continuous_const).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun _ : ℝ => L ^ (-3 : ℝ)) volume (-T₀) T₀ :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_mul_const, hi1, intervalIntegral.integral_const, smul_eq_mul]
      have hT0_sq : T₀ ^ 2 = C₁ ^ 2 * (Real.log L / L) := by
        dsimp [T₀, lltNearZeroWidth]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL_pos.le)]
      have hT0_term1 : T₀ ^ 2 * (w : ℝ) ≤ 2 * C₁ ^ 2 * ((Real.log L) ^ 4 / L) := by
        rw [hT0_sq]
        calc C₁ ^ 2 * (Real.log L / L) * (w : ℝ)
            ≤ C₁ ^ 2 * (Real.log L / L) * (2 * (Real.log L) ^ 3) := by gcongr
          _ = 2 * C₁ ^ 2 * ((Real.log L) ^ 4 / L) := by ring
      have hT0_term2 : (T₀ - (-T₀)) * L ^ (-3 : ℝ) ≤ 2 * C₁ * ((Real.log L) ^ 4 / L) := by
        calc (T₀ - (-T₀)) * L ^ (-3 : ℝ) = 2 * T₀ * L ^ (-3 : ℝ) := by ring
          _ ≤ 2 * C₁ * ((Real.log L) ^ 4 / L) := by
              have : T₀ ≤ C₁ := by
                dsimp [T₀, lltNearZeroWidth]
                exact mul_le_of_le_one_right hC₁_pos.le (by
                  have h1 : Real.log L ≤ L := by
                    have := Real.log_le_sub_one_of_pos hL_pos; linarith
                  exact (Real.sqrt_le_one).mpr ((div_le_one hL_pos).mpr h1))
              exact mul_le_mul (by linarith only [this]) hL3_le
                (Real.rpow_pos_of_pos hL_pos (-3 : ℝ)).le (by positivity)
      linarith
    calc _ ≤ ∑ b ∈ Finset.range G,
            ∫ t in (-T₀)..T₀, B * (M : ℝ) * Cnz * (|t| * (w : ℝ) + L ^ (-3 : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          have hsub_eq : (∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) -
              (∫ t in (-T₀)..T₀, (B : ℂ) * ∑ r : ZMod M,
                ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                  ((resMass r : ℂ) * gKer t)) =
              ∫ t in (-T₀)..T₀, (f ((b : ℝ) / (G : ℝ) + t) -
                (B : ℂ) * ∑ r : ZMod M,
                  ZMod.stdAddChar ((b : ZMod G) * ((Int.floor (P.eval (r.val : ℝ)) : ZMod G) - (k : ZMod G))) *
                    ((resMass r : ℂ) * gKer t)) :=
            (intervalIntegral.integral_sub
              ((hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
              ((continuous_const.mul (continuous_finset_sum _ fun _ _ =>
                continuous_const.mul (continuous_const.mul hcont_g))).intervalIntegrable _ _)).symm
          rw [hsub_eq]
          refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
          apply intervalIntegral.integral_mono_on (by linarith)
            ((hcont_diff b).norm.intervalIntegrable _ _)
            ((continuous_const.mul ((continuous_abs.mul continuous_const).add continuous_const)).intervalIntegrable _ _)
          intro t ht
          exact hpt_err b t (abs_le.mpr ht)
      _ = (G : ℝ) * (B * (M : ℝ) * Cnz) *
            ∫ t in (-T₀)..T₀, (|t| * (w : ℝ) + L ^ (-3 : ℝ)) := by
          simp_rw [intervalIntegral.integral_const_mul]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (G : ℝ) * (B * (M : ℝ) * Cnz) * ((2 * C₁ ^ 2 + 2 * C₁) * ((Real.log L) ^ 4 / L)) :=
          mul_le_mul_of_nonneg_left hint_err (by positivity)
      _ = _ := by ring
  -- Extend Gaussian integral from [-T₀, T₀] to ℝ
  have hgauss_ext :
      ‖(((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
          (∫ t in (-T₀)..T₀, gKer t) -
        ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ)‖ ≤
        2 * (G : ℝ) * B * L ^ (-3 : ℝ) := by
    let aG : ℝ := 2 * Real.pi ^ 2 * varQ q * L
    have haG_pos : 0 < aG := by dsimp [aG]; positivity
    have hgt := gaussian_fourier_transform hv_pos hL_pos (muQ q * L) (k : ℝ)
    have hint_g : Integrable gKer := by
      have hdom : Integrable (fun t : ℝ => Real.exp (-aG * t ^ 2)) := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq haG_pos
      refine hdom.mono' (by dsimp [gKer]; simp_rw [e_eq_exp]; fun_prop) (Eventually.of_forall fun t => ?_)
      dsimp [gKer]
      rw [norm_mul, norm_e, one_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by dsimp [aG]; ring_nf)
    have hR_le_B : 0 ≤ originalResonanceCount P N primeStarts d aProg G k ∧
        originalResonanceCount P N primeStarts d aProg G k ≤ B := by
      constructor
      · unfold originalResonanceCount
        apply Finset.sum_nonneg; intro n _
        have hraw : 0 ≤ originalLocalLimitRawWeight P primeStarts d aProg n := by
          unfold originalLocalLimitRawWeight; split_ifs
          · cases primeStarts <;>
              simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
                ArithmeticWeight.value] <;> split_ifs <;> norm_num
          · exact le_rfl
        exact mul_nonneg hraw (by split_ifs <;> norm_num)
      · calc originalResonanceCount P N primeStarts d aProg G k
            ≤ ∑ n ∈ Finset.Icc 1 N, (mainSamplingWeight primeStarts).value n := by
              unfold originalResonanceCount
              apply Finset.sum_le_sum; intro n _
              have hw : originalLocalLimitRawWeight P primeStarts d aProg n ≤
                  (mainSamplingWeight primeStarts).value n := by
                unfold originalLocalLimitRawWeight; split_ifs
                · exact le_rfl
                · cases primeStarts <;>
                    simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
                      ArithmeticWeight.value] <;> split_ifs <;> norm_num
              have hnn : 0 ≤ (mainSamplingWeight primeStarts).value n := by
                cases primeStarts <;>
                  simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
                    ArithmeticWeight.value] <;> split_ifs <;> norm_num
              split_ifs <;> linarith
          _ = B := by
              have hsum := congrArg Complex.re (mainSamplingWeight_sum N primeStarts)
              simpa [B] using hsum
    have hdiff_int : ‖(∫ t in (-T₀)..T₀, gKer t) - ∫ t : ℝ, gKer t‖ ≤ 2 * L ^ (-3 : ℝ) := by
      have hdom : Integrable (fun t : ℝ => Real.exp (-aG * t ^ 2)) := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq haG_pos
      have hcompl : (∫ t : ℝ, gKer t) - (∫ t in (-T₀)..T₀, gKer t) =
          ∫ t in (Set.Ioc (-T₀) T₀)ᶜ, gKer t := by
        rw [intervalIntegral.integral_of_le (by linarith : -T₀ ≤ T₀)]
        have h := integral_add_compl (s := Set.Ioc (-T₀) T₀) measurableSet_Ioc hint_g
        exact (eq_sub_of_add_eq' h).symm
      have hcompl_sub : (Set.Ioc (-T₀) T₀)ᶜ ⊆ Set.Iic (-T₀) ∪ Set.Ioi T₀ := by
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        exact ht
      rw [norm_sub_rev, hcompl]
      calc ‖∫ t in (Set.Ioc (-T₀) T₀)ᶜ, gKer t‖
          ≤ ∫ t in (Set.Ioc (-T₀) T₀)ᶜ, ‖gKer t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in (Set.Ioc (-T₀) T₀)ᶜ, Real.exp (-aG * t ^ 2) := by
            apply setIntegral_mono_on hint_g.norm.integrableOn hdom.integrableOn measurableSet_Ioc.compl
            intro t _; dsimp [gKer]
            rw [norm_mul, norm_e, one_mul, ← Complex.ofReal_exp, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact le_of_eq (by dsimp [aG]; ring_nf)
        _ ≤ ∫ t in Set.Iic (-T₀) ∪ Set.Ioi T₀, Real.exp (-aG * t ^ 2) :=
            setIntegral_mono_set hdom.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)
              hcompl_sub.eventuallyLE
        _ = (∫ t in Set.Iic (-T₀), Real.exp (-aG * t ^ 2)) +
            (∫ t in Set.Ioi T₀, Real.exp (-aG * t ^ 2)) :=
            setIntegral_union
              (Set.disjoint_left.mpr fun x hx1 hx2 => by
                have h1 : x ≤ -T₀ := hx1
                have h2 : T₀ < x := hx2
                linarith only [hT0_pos, h1, h2])
              measurableSet_Ioi hdom.integrableOn hdom.integrableOn
        _ = 2 * ∫ t in Set.Ioi T₀, Real.exp (-aG * t ^ 2) := by
            have hsym : (∫ t in Set.Iic (-T₀), Real.exp (-aG * t ^ 2)) =
                ∫ t in Set.Ioi T₀, Real.exp (-aG * t ^ 2) := by
              have h := integral_comp_neg_Iic (c := -T₀) (fun t : ℝ => Real.exp (-aG * t ^ 2))
              simpa [neg_sq] using h
            rw [hsym]; ring
        _ ≤ 2 * (Real.exp (-aG * T₀ ^ 2) / (aG * T₀)) :=
            mul_le_mul_of_nonneg_left (gaussian_tail_le haG_pos hT0_pos) (by norm_num)
        _ ≤ 2 * L ^ (-3 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have h1 : Real.exp (-aG * T₀ ^ 2) / (aG * T₀) ≤ Real.exp (-aG * T₀ ^ 2) :=
              div_le_self (Real.exp_pos _).le haT0_1
            have h2 : Real.exp (-aG * T₀ ^ 2) ≤ L ^ (-3 : ℝ) := by
              have hT0_sq : T₀ ^ 2 = C₁ ^ 2 * (Real.log L / L) := by
                dsimp [T₀, lltNearZeroWidth]
                rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hL_pos.le)]
              have haT2 : 4 * Real.log L ≤ aG * T₀ ^ 2 := by
                dsimp [aG]; rw [hT0_sq]
                have heq : 2 * Real.pi ^ 2 * varQ q * L * (C₁ ^ 2 * (Real.log L / L)) =
                    (2 * Real.pi ^ 2 * varQ q * C₁ ^ 2) * Real.log L := by field_simp [hL_pos.ne']
                rw [heq]
                have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [Real.add_one_le_exp (1 : ℝ), hLe])
                exact mul_le_mul_of_nonneg_right hgaussC₁ hlogL_nn
              rw [Real.rpow_def_of_pos hL_pos]
              apply Real.exp_le_exp.mpr; linarith
            exact h1.trans h2
    have hpull : ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ) =
        (((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
          (∫ t : ℝ, gKer t) := by
      have hg' : (∫ t : ℝ, gKer t) = (((1 / Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ) := by
        simpa only [gKer, neg_div] using hgt
      rw [hg', ← Complex.ofReal_mul]; congr 1; ring
    rw [hpull, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hGR.le hR_le_B.1)]
    calc _ ≤ ((G : ℝ) * B) * (2 * L ^ (-3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR_le_B.2 hGR.le) hdiff_int (norm_nonneg _) (by positivity)
      _ = 2 * (G : ℝ) * B * L ^ (-3 : ℝ) := by ring
  -- Combine tail, central, and Gaussian-extension errors
  have hreal_eq :
      |originalDigitSumCount q P N primeStarts d aProg k -
        (((q : ℝ) - 1) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L))| =
      ‖(originalDigitSumCount q P N primeStarts d aProg k : ℂ) -
        ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ)‖ := by
    rw [← hGR_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal_eq, hpart]
  simp_rw [harc_split, Finset.sum_add_distrib]
  have hrearr :
      (∑ b ∈ Finset.range G, ∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
        (∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) +
        (∑ b ∈ Finset.range G, ∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t)) =
      (∑ b ∈ Finset.range G,
          ((∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
           (∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t)))) +
        (∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hrearr]
  have htri :
      ‖((∑ b ∈ Finset.range G,
            ((∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
             (∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t)))) +
          (∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t))) -
        ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ)‖ ≤
      ‖∑ b ∈ Finset.range G,
          ((∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
           (∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t)))‖ +
      ‖(∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) -
        (((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
          (∫ t in (-T₀)..T₀, gKer t)‖ +
      ‖(((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
          (∫ t in (-T₀)..T₀, gKer t) -
        ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ)‖ := by
    have h1 := norm_add_le
      (∑ b ∈ Finset.range G,
        ((∫ t in (-δ)..(-T₀), f ((b : ℝ) / (G : ℝ) + t)) +
         (∫ t in T₀..δ, f ((b : ℝ) / (G : ℝ) + t))))
      ((∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t)) -
        ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ))
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (∑ b ∈ Finset.range G, ∫ t in (-T₀)..T₀, f ((b : ℝ) / (G : ℝ) + t))
      ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k : ℝ) : ℂ) *
        (∫ t in (-T₀)..T₀, gKer t))
      ((((G : ℝ) * originalResonanceCount P N primeStarts d aProg G k /
            Real.sqrt (2 * Real.pi * varQ q * L)) *
          Real.exp (-((k : ℝ) - muQ q * L) ^ 2 / (2 * varQ q * L)) : ℝ) : ℂ)
    rw [add_sub_assoc]
    linarith
  have h1 := htail_sum.trans (mul_le_mul_of_nonneg_left hL3_le (by dsimp [C_dig]; positivity))
  have h3 := hgauss_ext.trans (mul_le_mul_of_nonneg_left hL3_le (by positivity))
  calc _ ≤ C_dig * B * (Real.log L ^ 4 / L) +
          (G : ℝ) * (M : ℝ) * Cnz * (2 * C₁ ^ 2 + 2 * C₁) * B * (Real.log L ^ 4 / L) +
          2 * (G : ℝ) * B * (Real.log L ^ 4 / L) := by linarith only [htri, h1, hcentral_err, h3]
    _ = K * B * Real.log L ^ 4 / L := by dsimp [K]; ring

/-- Paper: Theorem `b:thm-llt-statement` (`sections/integer.tex`). One-place Gaussian local limit
theorem for base-`q` digit sums along any integer-valued real polynomial `P` of degree `g ≥ 2` with
positive leading coefficient, on any arithmetic progression `n ≡ a (mod d)`, for both ordinary
integer starts (`primeStarts = false`) and prime starts (`primeStarts = true`). The hypothesis of
`localLimitMain` is supplied by `Transfer.polynomial_uniformDigitalEstimate`, without GRH. -/
theorem integerDigitLocalLimit {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (d : ℕ) (hd : 1 ≤ d) (aProg : ℤ) (primeStarts : Bool) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ k : ℤ,
          |originalDigitSumCount q P N primeStarts d aProg k -
            (((q : ℝ) - 1) *
              @originalResonanceCount P N primeStarts d aProg (q - 1) ⟨by omega⟩ k /
                Real.sqrt (2 * Real.pi * varQ q * lltLength q P.natDegree N)) *
              Real.exp (-((k : ℝ) - muQ q * lltLength q P.natDegree N) ^ 2 /
                (2 * varQ q * lltLength q P.natDegree N))| ≤
            K * (mainBaseline N primeStarts : ℝ) *
              (Real.log (lltLength q P.natDegree N)) ^ 4 / lltLength q P.natDegree N := by
  let data : GlobalData :=
    { bases := ⟨1, le_rfl, fun _ => q, fun _ => hq, fun x y _ => Subsingleton.elim x y⟩
      positionCount := fun _ => 1
      positionCount_pos := fun _ => le_rfl
      twistDegree := 1
      twistDegree_pos := le_rfl }
  let g := P.natDegree
  let coeffPow : ℝ := 1 + ∑ i ∈ Finset.range g, |P.coeff i|
  have hcoeffPow_pos : 0 < coeffPow := by
    dsimp [coeffPow]
    linarith [Finset.sum_nonneg (s := Finset.range g) (fun i _ => abs_nonneg (P.coeff i))]
  obtain ⟨ε, cGain, C₀, C₁, N₀, hε, hcGain, hC₀, hC₁, hN₀2, hunif⟩ :=
    Transfer.polynomial_uniformDigitalEstimate data g hg P.leadingCoeff 1 hlead one_pos
  have hdig : LocalLimitDigitalInput q P primeStarts d aProg C₀ (C₁ + 1) cGain := by
    refine ⟨hC₀, by linarith, hcGain, ?_⟩
    have hcoeff_ev : ∀ᶠ N : ℕ in atTop,
        CoefficientBounds g P.leadingCoeff 1 ε N P := by
      have h1 : ∀ᶠ N : ℕ in atTop, P.leadingCoeff ≤ (N : ℝ) ^ ε :=
        ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop P.leadingCoeff)
      have h2 : ∀ᶠ N : ℕ in atTop, ∀ i < g, |P.coeff i| ≤ (N : ℝ) ^ (1 : ℝ) := by
        filter_upwards [eventually_ge_atTop (Nat.ceil coeffPow)] with N hN i hi
        rw [Real.rpow_one]
        have hsum : |P.coeff i| ≤ ∑ j ∈ Finset.range g, |P.coeff j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (P.coeff j)) (Finset.mem_range.mpr hi)
        have hceil : coeffPow ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
        dsimp [coeffPow] at hceil; linarith
      filter_upwards [h1, h2] with N h1N h2N
      exact ⟨rfl, le_rfl, h1N, h2N⟩
    filter_upwards [eventually_ge_atTop N₀, hcoeff_ev] with N hN hcb
    intro θ
    let pos : GlobalPosition data := fun _ _ => 0
    let freq : GlobalFrequency data := fun _ _ => θ
    let cut : ProgressionCut := ⟨1, (N : ℝ), aProg, d, hd⟩
    let wt : ArithmeticWeight := mainSamplingWeight primeStarts
    have hpos_adm : GlobalPosition.admissible data pos N ε :=
      ⟨fun _ x y _ => Subsingleton.elim x y,
       fun _ _ => by dsimp [pos]; simpa using Real.rpow_nonneg (Nat.cast_nonneg N) ε⟩
    have hest := hunif N hN P hcb pos hpos_adm freq 0 (by simp) cut wt
    have hsum_eq : globalWeightedSum data P.eval pos freq 0 cut wt N =
        originalDigitSumExpSum q P N primeStarts d aProg θ := by
      unfold globalWeightedSum originalDigitSumExpSum ProgressionCut.indices
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      unfold originalLocalLimitRawWeight globalPhase
      by_cases hmod : Int.ModEq (d : ℤ) (n : ℤ) aProg
      · have hcond : cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper ∧
            Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue := ⟨hn1, hnN, hmod⟩
        rw [if_pos hcond]
        by_cases hnn : nonnegativeArgument P.eval n
        · rw [if_pos (fun _ _ => by simpa [pos] using hnn), if_pos ⟨hmod, hnn⟩]
          congr 1; simp [pos, freq, data, wt]
        · have hneg : ¬ ∀ (i : Fin data.bases.count) (j : Fin (data.positionCount i)),
              nonnegativeArgument P.eval (n + pos i j) :=
            fun h => hnn (by simpa [pos] using h ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)
          rw [if_neg hneg, if_neg (by tauto)]; simp
      · have hcond : ¬ (cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper ∧
            Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue) := fun h => hmod h.2.2
        rw [if_neg hcond, if_neg (by tauto)]; simp
    have hdef : globalDefect data freq = circleNorm (((q : ℝ) - 1) * θ) := by
      unfold globalDefect
      have hrange : (Set.range fun label : (Σ i : Fin data.bases.count,
            Fin (data.positionCount i)) =>
          circleNorm (((data.bases.base label.1 : ℝ) - 1) * freq label.1 label.2)) =
          {circleNorm (((q : ℝ) - 1) * θ)} := by
        ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨i, j⟩, rfl⟩; rfl
        · intro hx; exact ⟨⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩, hx.symm⟩
      rw [hrange, csSup_singleton]
    have hloss : globalLogLoss wt C₁ N ≤ Real.log (2 * (N : ℝ)) ^ (C₁ + 1) := by
      have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN₀2.trans hN
        have : Real.exp 1 ≤ 2 * (N : ℝ) := by
          have he3 : Real.exp 1 ≤ 3 :=
            (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
              (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
          linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
      unfold globalLogLoss
      split_ifs
      · exact Real.one_le_rpow hlog1 (by linarith)
      · exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    rw [hsum_eq, hdef] at hest
    exact hest.trans (by gcongr)
  exact localLimitMain hq P hg hlead hInt d hd aProg primeStarts hdig

/-- Specialization of `localLimitMain` when `P(n) ≥ 0` for all `n : ℕ`. -/
theorem localLimitMain_of_nonneg {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (hnn : ∀ n : ℕ, 0 ≤ P.eval (n : ℝ))
    (d : ℕ) (hd : 1 ≤ d) (aProg : ℤ) (primeStarts : Bool)
    {C A κ : ℝ} (hdigital : LocalLimitDigitalInput q P primeStarts d aProg C A κ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ k : ℤ,
          |(∑ n ∈ Finset.Icc 1 N,
              (if Int.ModEq (d : ℤ) (n : ℤ) aProg then (mainSamplingWeight primeStarts).value n else 0) *
                (if (Targets.floorDigitSum q P.eval n : ℤ) = k then 1 else 0)) -
            (((q : ℝ) - 1) *
              (∑ n ∈ Finset.Icc 1 N,
                (if Int.ModEq (d : ℤ) (n : ℤ) aProg then (mainSamplingWeight primeStarts).value n else 0) *
                  (if (Int.floor (P.eval (n : ℝ)) : ZMod (q - 1)) = (k : ZMod (q - 1)) then 1 else 0)) /
                Real.sqrt (2 * Real.pi * varQ q * lltLength q P.natDegree N)) *
              Real.exp (-((k : ℝ) - muQ q * lltLength q P.natDegree N) ^ 2 /
                (2 * varQ q * lltLength q P.natDegree N))| ≤
            K * (mainBaseline N primeStarts : ℝ) *
              (Real.log (lltLength q P.natDegree N)) ^ 4 / lltLength q P.natDegree N := by
  have hraw (n : ℕ) : originalLocalLimitRawWeight P primeStarts d aProg n =
      if Int.ModEq (d : ℤ) (n : ℤ) aProg then (mainSamplingWeight primeStarts).value n else 0 := by
    have hfl : nonnegativeArgument P.eval n := Int.floor_nonneg.mpr (hnn n)
    simp [originalLocalLimitRawWeight, hfl]
  obtain ⟨K, hK, hev⟩ := localLimitMain hq P hg hlead hInt d hd aProg primeStarts hdigital
  refine ⟨K, hK, hev.mono fun N hN k => ?_⟩
  simpa only [originalDigitSumCount, originalResonanceCount, hraw] using hN k

/-- Paper: binary consequence of Theorem `b:thm-llt-statement`
(`appendices/integer-laws.tex`): for any integer-valued real polynomial
`P` of degree `g ≥ 2` with positive leading coefficient, every sufficiently large
natural number `k` occurs as `s_2(⌊P(n)⌋)` for some `n ≥ 1` with `0 ≤ P(n)` and
as `s_2(⌊P(p)⌋)` for some prime `p` with `0 ≤ P(p)`. -/
theorem binary_digit_sum_attained (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P) :
    ∀ᶠ k : ℕ in atTop,
      (∃ n : ℕ, 1 ≤ n ∧ nonnegativeArgument P.eval n ∧
        Targets.floorDigitSum 2 P.eval n = k) ∧
      (∃ p : ℕ, Nat.Prime p ∧ nonnegativeArgument P.eval p ∧
        Targets.floorDigitSum 2 P.eval p = k) := by
  have hsingle (primeStarts : Bool) :
      ∀ᶠ k : ℕ in atTop,
        ∃ n : ℕ, 1 ≤ n ∧ (if primeStarts then Nat.Prime n else True) ∧
          nonnegativeArgument P.eval n ∧ Targets.floorDigitSum 2 P.eval n = k := by
    haveI : NeZero (2 - 1) := ⟨by decide⟩
    obtain ⟨K, hK, hllt⟩ := integerDigitLocalLimit (by decide : 2 ≤ 2) P hg hlead hInt 1 le_rfl 0 primeStarts
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hllt
    obtain ⟨start, hstart⟩ := (Targets.AdmissibleInput.polynomial P hg hlead).eventually_nonnegative
    let g := P.natDegree
    have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hv2_pos : 0 < varQ 2 := varQ_pos (by decide)
    let Nof (k : ℕ) : ℕ := Nat.floor ((2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ)))
    have hNof_top : Tendsto Nof atTop atTop := by
      have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ))) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hgR)
      exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun k =>
        by have := Nat.lt_floor_add_one ((2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ))); linarith)
        (tendsto_atTop_add_const_right _ (-1) ht))
    have hL_top : Tendsto (fun k : ℕ => lltLength 2 g (Nof k)) atTop atTop :=
      (tendsto_lltLength_atTop (q := 2) (g := g) (by decide) (by omega)).comp hNof_top
    have hbase_top : Tendsto (fun N : ℕ => (mainBaseline N primeStarts : ℝ)) atTop atTop := by
      cases primeStarts with
      | false => simpa [mainBaseline] using (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
      | true =>
        have hsqrt : Tendsto (fun N : ℕ => (Real.log 2 / 3) * Real.sqrt (N : ℝ)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
        have hlog_le_sqrt : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
            (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
          filter_upwards [(ht.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos),
            eventually_ge_atTop 1] with N hN hN1
          have hpos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
          have := (div_lt_one hpos).mp hN
          simpa [Real.sqrt_eq_rpow] using this.le
        refine tendsto_atTop_mono' _ ?_ hsqrt
        filter_upwards [eventually_ge_atTop 3, hlog_le_sqrt] with N hN3 hls
        simp only [mainBaseline, ite_true]
        have hlb := Arithmetic.primeCount_lower N hN3
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
        have hdiv : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
          rw [le_div_iff₀ hlog_pos]
          calc Real.sqrt (N : ℝ) * Real.log (N : ℝ)
              ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left hls (Real.sqrt_nonneg _)
            _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans (by simpa [mul_div_assoc] using hlb)
    have herr_small : ∀ᶠ k : ℕ in atTop,
        K * (Real.log (lltLength 2 g (Nof k))) ^ 4 / Real.sqrt (lltLength 2 g (Nof k)) <
          1 / (8 * Real.sqrt (2 * Real.pi * varQ 2)) := by
      have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 8 : ℝ)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
      have h4 := (ht.pow 4).const_mul K
      simp only [zero_pow (by omega : 4 ≠ 0), mul_zero] at h4
      have hcomp := h4.comp hL_top
      filter_upwards [hcomp.eventually (gt_mem_nhds (by positivity : 0 < 1 / (8 * Real.sqrt (2 * Real.pi * varQ 2)))),
        hL_top.eventually (eventually_ge_atTop (1 : ℝ))] with k hk hL1
      have hLpos : 0 < lltLength 2 g (Nof k) := lt_of_lt_of_le zero_lt_one hL1
      have hpow : (Real.log (lltLength 2 g (Nof k)) / (lltLength 2 g (Nof k)) ^ (1 / 8 : ℝ)) ^ 4 =
          (Real.log (lltLength 2 g (Nof k))) ^ 4 / Real.sqrt (lltLength 2 g (Nof k)) := by
        rw [div_pow, ← Real.rpow_natCast ((lltLength 2 g (Nof k)) ^ (1 / 8 : ℝ)) 4,
          ← Real.rpow_mul hLpos.le, show (1 / 8 : ℝ) * (4 : ℕ) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
      rwa [mul_div_assoc, ← hpow]
    filter_upwards [hNof_top.eventually (eventually_ge_atTop (max N0 3)),
      (hbase_top.comp hNof_top).eventually (eventually_ge_atTop (2 * (start : ℝ))),
      hL_top.eventually (eventually_ge_atTop (max (Real.exp 1) ((g : ℝ) ^ 2 / (8 * varQ 2 * Real.log 2)))),
      eventually_ge_atTop g,
      herr_small] with k hkN hkBase hkL hkg hkErr
    set N := Nof k
    set L := lltLength 2 g N
    have hNgeN0 : N0 ≤ N := (le_max_left _ _).trans hkN
    have hNge3 : 3 ≤ N := (le_max_right _ _).trans hkN
    have hkLe : Real.exp 1 ≤ L := (le_max_left _ _).trans hkL
    have hkLg : (g : ℝ) ^ 2 / (8 * varQ 2 * Real.log 2) ≤ L := (le_max_right _ _).trans hkL
    have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hkLe
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hBpos : (0 : ℝ) < (mainBaseline N primeStarts : ℝ) := by
      cases primeStarts with
      | false => simpa [mainBaseline] using hNpos
      | true =>
        simp only [mainBaseline, ite_true]
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
        exact lt_of_lt_of_le (by positivity) (Arithmetic.primeCount_lower N hNge3)
    have hR_lb : (mainBaseline N primeStarts : ℝ) / 2 ≤
        originalResonanceCount P N primeStarts 1 0 (2 - 1) (k : ℤ) := by
      have hfull : (∑ n ∈ Finset.Icc 1 N, (mainSamplingWeight primeStarts).value n) =
          (mainBaseline N primeStarts : ℝ) := by
        simpa using congrArg Complex.re (mainSamplingWeight_sum N primeStarts)
      have hdiff : (mainBaseline N primeStarts : ℝ) -
          originalResonanceCount P N primeStarts 1 0 (2 - 1) (k : ℤ) ≤ (start : ℝ) := by
        rw [← hfull]; unfold originalResonanceCount; rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ n ∈ Finset.Icc 1 N, if n < start then (1 : ℝ) else 0 := by
              apply Finset.sum_le_sum; intro n _
              have hmod1 : (Int.floor (P.eval (n : ℝ)) : ZMod (2 - 1)) = ((k : ℤ) : ZMod (2 - 1)) := by
                change (Int.floor (P.eval (n : ℝ)) : ZMod 1) = ((k : ℤ) : ZMod 1)
                exact Subsingleton.elim _ _
              rw [if_pos hmod1, mul_one]
              unfold originalLocalLimitRawWeight
              have hpm : Int.ModEq (1 : ℤ) (n : ℤ) 0 := Int.modEq_one
              by_cases hlt : n < start
              · rw [if_pos hlt]
                have hval : (mainSamplingWeight primeStarts).value n ≤ 1 := by
                  cases primeStarts <;>
                    simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
                      ArithmeticWeight.value] <;> split_ifs <;> norm_num
                split_ifs <;> linarith
              · rw [if_neg hlt, if_pos ⟨hpm, hstart n (by omega)⟩, sub_self]
          _ ≤ (start : ℝ) := by
              have hsum_card : (∑ n ∈ Finset.Icc 1 N, if n < start then (1 : ℝ) else 0) =
                  (((Finset.Icc 1 N).filter (fun n => n < start)).card : ℝ) := by simp [Finset.sum_boole]
              rw [hsum_card]
              exact_mod_cast (Finset.card_le_card (fun n hn =>
                Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans_eq (Finset.card_range start)
      dsimp only [Function.comp_apply] at hkBase
      linarith only [hdiff, hkBase]
    have hmu : |(k : ℝ) - muQ 2 * L| ≤ (g : ℝ) / 2 := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ)) := Nat.floor_le (by positivity)
      have h2 : (2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ)) - 1 < (N : ℝ) :=
        by have := Nat.lt_floor_add_one ((2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ))); linarith
      have hlog_ub : L ≤ 2 * (k : ℝ) := by
        dsimp [L, lltLength]
        have := Real.log_le_log hNpos h1
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at this
        calc (g : ℝ) * Real.log (N : ℝ) / Real.log 2
            ≤ (g : ℝ) * (2 * (k : ℝ) / (g : ℝ) * Real.log 2) / Real.log 2 := by gcongr
          _ = 2 * (k : ℝ) := by field_simp [hlog2.ne', hgR.ne']
      have hlog_lb : 2 * (k : ℝ) - (g : ℝ) ≤ L := by
        have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ)) := by
          have hexp : (1 : ℝ) ≤ 2 * (k : ℝ) / (g : ℝ) := by
            rw [le_div_iff₀ hgR]
            have : (g : ℝ) ≤ k := by exact_mod_cast hkg
            linarith
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        have hhalf : (2 : ℝ) ^ (2 * (k : ℝ) / (g : ℝ)) / 2 ≤ (N : ℝ) := by linarith
        have hlogh := Real.log_le_log (by positivity) hhalf
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlogh
        dsimp [L, lltLength]
        rw [le_div_iff₀ hlog2]
        have hm := mul_le_mul_of_nonneg_left hlogh hgR.le
        have heq : (g : ℝ) * (2 * (k : ℝ) / (g : ℝ) * Real.log 2 - Real.log 2) =
            (2 * (k : ℝ) - (g : ℝ)) * Real.log 2 := by field_simp [hgR.ne']
        linarith
      have hmu2 : muQ 2 = 1 / 2 := by norm_num [muQ]
      rw [hmu2, abs_le]; constructor <;> linarith
    have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-((k : ℝ) - muQ 2 * L) ^ 2 / (2 * varQ 2 * L)) := by
      have hsq : ((k : ℝ) - muQ 2 * L) ^ 2 ≤ (g : ℝ) ^ 2 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hmu 2
        rw [sq_abs] at this; linarith
      have hfrac : ((k : ℝ) - muQ 2 * L) ^ 2 / (2 * varQ 2 * L) ≤ Real.log 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (by positivity : 0 < 8 * varQ 2 * Real.log 2)).mp hkLg
        linarith
      have hneg : -Real.log 2 ≤ -((k : ℝ) - muQ 2 * L) ^ 2 / (2 * varQ 2 * L) := by
        rw [neg_div]; exact neg_le_neg hfrac
      have h := Real.exp_le_exp.mpr hneg
      rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at h
    have hcount_pos : 0 < originalDigitSumCount 2 P N primeStarts 1 0 (k : ℤ) := by
      have h := (abs_le.mp (hN0 N hNgeN0 (k : ℤ))).1
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * varQ 2 * L) := Real.sqrt_pos.mpr (by positivity)
      have hmain : (mainBaseline N primeStarts : ℝ) / (4 * Real.sqrt (2 * Real.pi * varQ 2 * L)) ≤
          (((2 : ℝ) - 1) * originalResonanceCount P N primeStarts 1 0 (2 - 1) (k : ℤ) /
            Real.sqrt (2 * Real.pi * varQ 2 * L)) *
          Real.exp (-((k : ℝ) - muQ 2 * L) ^ 2 / (2 * varQ 2 * L)) := by
        calc (mainBaseline N primeStarts : ℝ) / (4 * Real.sqrt (2 * Real.pi * varQ 2 * L))
            = (((mainBaseline N primeStarts : ℝ) / 2) / Real.sqrt (2 * Real.pi * varQ 2 * L)) * (1 / 2) := by ring
          _ ≤ (((2 : ℝ) - 1) * originalResonanceCount P N primeStarts 1 0 (2 - 1) (k : ℤ) /
                Real.sqrt (2 * Real.pi * varQ 2 * L)) *
              Real.exp (-((k : ℝ) - muQ 2 * L) ^ 2 / (2 * varQ 2 * L)) := by
              apply mul_le_mul
              · norm_num; exact div_le_div_of_nonneg_right hR_lb hsqrt_pos.le
              · exact hexp_lb
              · norm_num
              · have hR_nn : 0 ≤ originalResonanceCount P N primeStarts 1 0 (2 - 1) (k : ℤ) := by
                  linarith only [hR_lb, hBpos]
                positivity
      have herr_lt : K * (mainBaseline N primeStarts : ℝ) * (Real.log L) ^ 4 / L <
          (mainBaseline N primeStarts : ℝ) / (8 * Real.sqrt (2 * Real.pi * varQ 2 * L)) := by
        have hLsplit : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
        have hsq_split : Real.sqrt (2 * Real.pi * varQ 2 * L) =
            Real.sqrt (2 * Real.pi * varQ 2) * Real.sqrt L :=
          Real.sqrt_mul (by positivity) L
        have hrew : K * (mainBaseline N primeStarts : ℝ) * (Real.log L) ^ 4 / L =
            (K * (Real.log L) ^ 4 / Real.sqrt L) * ((mainBaseline N primeStarts : ℝ) / Real.sqrt L) := by
          have hsne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
          field_simp [hLpos.ne', hsne]
          rw [Real.sq_sqrt hLpos.le]
        have hrew2 : (mainBaseline N primeStarts : ℝ) / (8 * Real.sqrt (2 * Real.pi * varQ 2 * L)) =
            (1 / (8 * Real.sqrt (2 * Real.pi * varQ 2))) * ((mainBaseline N primeStarts : ℝ) / Real.sqrt L) := by
          rw [hsq_split]; ring
        rw [hrew, hrew2]
        exact mul_lt_mul_of_pos_right hkErr (div_pos hBpos (Real.sqrt_pos.mpr hLpos))
      have h48 : (mainBaseline N primeStarts : ℝ) / (4 * Real.sqrt (2 * Real.pi * varQ 2 * L)) -
          (mainBaseline N primeStarts : ℝ) / (8 * Real.sqrt (2 * Real.pi * varQ 2 * L)) =
          (mainBaseline N primeStarts : ℝ) / (8 * Real.sqrt (2 * Real.pi * varQ 2 * L)) := by ring
      have h' : -(K * (mainBaseline N primeStarts : ℝ) * (Real.log L) ^ 4 / L) ≤
          originalDigitSumCount 2 P N primeStarts 1 0 (k : ℤ) -
            (((2 : ℝ) - 1) * originalResonanceCount P N primeStarts 1 0 (2 - 1) (k : ℤ) /
              Real.sqrt (2 * Real.pi * varQ 2 * L)) *
            Real.exp (-((k : ℝ) - muQ 2 * L) ^ 2 / (2 * varQ 2 * L)) := by
        have hraw := neg_le_of_abs_le (hN0 N hNgeN0 (k : ℤ))
        dsimp only [L, g]
        simpa only [Nat.cast_ofNat, Int.cast_natCast] using hraw
      linarith only [h', hmain, herr_lt, h48,
        div_pos hBpos (show 0 < 8 * Real.sqrt (2 * Real.pi * varQ 2 * L) by positivity)]
    by_contra hnone; push Not at hnone
    have hz : originalDigitSumCount 2 P N primeStarts 1 0 (k : ℤ) = 0 := by
      unfold originalDigitSumCount
      apply Finset.sum_eq_zero; intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hnn : nonnegativeArgument P.eval n
      · by_cases hp : if primeStarts then Nat.Prime n else True
        · have hne := hnone n hn1 hp hnn
          simp [show (Targets.floorDigitSum 2 P.eval n : ℤ) ≠ (k : ℤ) by exact_mod_cast hne]
        · cases primeStarts <;> simp_all [originalLocalLimitRawWeight, mainSamplingWeight, ArithmeticWeight.value]
      · simp [originalLocalLimitRawWeight, hnn]
    linarith
  filter_upwards [hsingle false, hsingle true] with k ⟨n, hn1, _, hnn, hds⟩ ⟨p, _, hp, hpnn, hpds⟩
  exact ⟨⟨n, hn1, hnn, hds⟩, ⟨p, by simpa using hp, hpnn, hpds⟩⟩

end

end GelfondSarnak.LocalLimit
