import GelfondSarnak.AutomaticOrbits.Densities.WeightedMeans
import Mathlib.NumberTheory.Chebyshev
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.Jacobsthal.Primes.HighPrimeRemoval

/-!
# Regular variation of the prime counting function

For `cor:adm-densities`. The prime number theorem in the form `#{p < K} / #{p < N} - K / N → 0`,
uniformly in `K ≤ N`, as `N → ∞`. The input is the classical prime number theorem with error
term of de la Vallée Poussin; no hypothesis on zeros of `L`-functions enters.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset Asymptotics
open scoped BigOperators
open LambertDigits.ThirdParty.Arithmetic.Erdos970.ErdosPrimeInputs

/-- The prime number theorem for the first Chebyshev function. -/
theorem theta_div_tendsto_one :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨c, hc, h⟩ := StrongChebyshev.theta_strong
  have hsmall : StrongChebyshev.errorScale c =o[atTop] fun x : ℝ => x := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Tendsto.const_mul_atTop_of_neg (by linarith) ?_
      exact Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have h2 : (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x))) =o[atTop]
        fun _ : ℝ => (1 : ℝ) := (isLittleO_one_iff ℝ).mpr h1
    have h3 := (isBigO_refl (fun x : ℝ => x) atTop).mul_isLittleO h2
    simp only [mul_one] at h3
    exact h3
  have h4 := (h.trans_isLittleO hsmall).tendsto_div_nhds_zero
  have h5 := h4.add_const 1
  rw [zero_add] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp
  ring

/-- The prime number theorem for the number of primes below `N`. -/
theorem count_prime_mul_log_div_tendsto_one :
    Tendsto (fun N : ℕ => (Nat.count Nat.Prime N : ℝ) * Real.log N / N) atTop (𝓝 1) := by
  have hlogTop : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h1 : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) -
      Chebyshev.theta x / Real.log x) * Real.log x / x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
    have hlim : Tendsto (fun x : ℝ => C * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using hlogTop.const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with x h2 hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hx
    rw [norm_div, norm_mul, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hx0.le,
      div_le_iff₀ hx0]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ x / Real.log x ^ 2)] at h2
    calc _ ≤ C * (x / Real.log x ^ 2) * Real.log x := mul_le_mul_of_nonneg_right h2 hl.le
      _ = C * (Real.log x)⁻¹ * x := by field_simp
  have h2 : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop
      (𝓝 1) := by
    have h3 := h1.add theta_div_tendsto_one
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp
    ring
  have h3 := h2.comp tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h5 : Tendsto (fun N : ℕ => (if Nat.Prime N then (1 : ℝ) else 0) * (Real.log N / N)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) h4
    have : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [norm_mul, Real.norm_of_nonneg this]
    split_ifs <;> simp [this]
  have h6 := h3.sub h5
  rw [sub_zero] at h6
  refine h6.congr fun N => ?_
  have h7 : (Nat.primeCounting N : ℝ) = Nat.count Nat.Prime N + if Nat.Prime N then 1 else 0 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    push_cast; rfl
  simp only [Function.comp_apply, Nat.floor_natCast, h7]
  ring

/-- `#{p < K} log N = K + o(N)`, uniformly in `K ≤ N`. -/
theorem count_prime_mul_log_uniform {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ K ≤ N, |(Nat.count Nat.Prime K : ℝ) * Real.log N - K| ≤ η * N := by
  set C : ℕ → ℝ := fun K => (Nat.count Nat.Prime K : ℝ) with hCdef
  have hC0 : ∀ K, 0 ≤ C K := fun K => Nat.cast_nonneg _
  have hCle : ∀ K, C K ≤ K := fun K => by
    simp only [hCdef]; exact_mod_cast Nat.count_le _
  obtain ⟨A, hA0, hA⟩ := exists_affine_bound (F := fun K : ℕ => (K : ℝ))
    (S := fun K : ℕ => C K * Real.log K - K) (fun K => Nat.cast_nonneg K)
    (fun K hK => by
      have : K = 0 := by exact_mod_cast hK
      subst this; simp [hCdef])
    (by
      have h1 := count_prime_mul_log_div_tendsto_one.sub_const 1
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [hCdef]; field_simp)
    (η := min (η / 4) 1) (by positivity)
  have hlogTop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrtlog : ∀ᶠ N : ℕ in atTop, Real.sqrt N * Real.log N ≤ η / 4 * N := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h2 := h1.bound (by positivity : 0 < η / 4)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop 1] with N h3 hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg hN1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h3
    calc Real.sqrt N * Real.log N ≤ Real.sqrt N * (η / 4 * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = η / 4 * (Real.sqrt N * Real.sqrt N) := by ring
      _ = η / 4 * N := by rw [Real.mul_self_sqrt (by linarith)]
  filter_upwards [hsqrtlog, hlogTop.eventually (eventually_ge_atTop (8 * (2 + A) / η)),
    hlogTop.eventually (eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * A / η)),
    eventually_ge_atTop 1] with N h1 h2 h3 h4 hN K hK
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp; positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKr
  have hlogKN : Real.log K ≤ Real.log N := Real.log_le_log (by linarith) hKN
  have hAK := hA K
  have hmin1 : min (η / 4) 1 ≤ η / 4 := min_le_left _ _
  have hmin2 : min (η / 4) 1 ≤ 1 := min_le_right _ _
  have hAη : A ≤ η / 4 * N := by
    rw [div_le_iff₀ hη] at h4; linarith
  have hfirst : |C K * Real.log K - K| ≤ η / 2 * N := by
    refine hAK.trans ?_
    have : min (η / 4) 1 * (K : ℝ) ≤ η / 4 * N :=
      mul_le_mul hmin1 hKN (by linarith) (by positivity)
    linarith
  have hsecond : C K * (Real.log N - Real.log K) ≤ η / 4 * N := by
    by_cases hs : (K : ℝ) ≤ Real.sqrt N
    · calc C K * (Real.log N - Real.log K) ≤ Real.sqrt N * Real.log N :=
            mul_le_mul ((hCle K).trans hs) (by linarith) (by linarith) (Real.sqrt_nonneg _)
        _ ≤ η / 4 * N := h1
    · push Not at hs
      have hlogHalf : Real.log N / 2 ≤ Real.log K := by
        rw [← Real.log_sqrt hNr.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hNr) hs.le
      have hCK : C K * (Real.log N / 2) ≤ (2 + A) * K := by
        have h5 := (abs_le.mp hAK).2
        have h6 : C K * (Real.log N / 2) ≤ C K * Real.log K :=
          mul_le_mul_of_nonneg_left hlogHalf (hC0 K)
        have h7 : min (η / 4) 1 * (K : ℝ) ≤ 1 * K := mul_le_mul_of_nonneg_right hmin2 (by linarith)
        have h8 : A ≤ A * K := le_mul_of_one_le_right hA0 hKr
        linarith
      have hdiff : Real.log N - Real.log K ≤ N / K := by
        rw [← Real.log_div hNr.ne' (by linarith)]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N / K)
        linarith
      have h9 : C K * (Real.log N - Real.log K) * Real.log N ≤ 2 * (2 + A) * N := by
        calc _ = 2 * (C K * (Real.log N / 2)) * (Real.log N - Real.log K) := by ring
          _ ≤ 2 * ((2 + A) * K) * (N / K) := by
              refine mul_le_mul (by linarith) hdiff (by linarith) (by positivity)
          _ = 2 * (2 + A) * N := by field_simp
      rw [div_le_iff₀ hη] at h2
      have h10 : 2 * (2 + A) * N ≤ η / 4 * N * Real.log N := by nlinarith
      exact le_of_mul_le_mul_right (h9.trans h10) h3
  have hsecond0 : 0 ≤ C K * (Real.log N - Real.log K) := mul_nonneg (hC0 K) (by linarith)
  have hident : C K * Real.log N - K =
      (C K * Real.log K - K) + C K * (Real.log N - Real.log K) := by ring
  change |C K * Real.log N - K| ≤ η * N
  rw [hident]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ η / 2 * N + η / 4 * N := add_le_add hfirst (by rwa [abs_of_nonneg hsecond0])
    _ ≤ η * N := by nlinarith

/-- The prime number theorem as uniform regular variation: `#{p < K} / #{p < N}` is `K / N + o(1)`,
uniformly in `K ≤ N`. -/
theorem count_prime_regular {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ K ≤ N,
      |(Nat.count Nat.Prime K : ℝ) / Nat.count Nat.Prime N - (K : ℝ) / N| ≤ η := by
  filter_upwards [count_prime_mul_log_uniform (η := min (η / 4) (1 / 2)) (by positivity),
    eventually_ge_atTop 3] with N h hN K hK
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hmin1 : min (η / 4) (1 / 2) ≤ η / 4 := min_le_left _ _
  have hmin2 : min (η / 4) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have h1 := h K hK
  have h2 := h N le_rfl
  have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
  set C : ℝ := (Nat.count Nat.Prime K : ℝ)
  set C' : ℝ := (Nat.count Nat.Prime N : ℝ)
  have h3 : (N : ℝ) / 2 ≤ C' * Real.log N := by
    have := (abs_le.mp h2).1
    nlinarith
  have hC' : 0 < C' := by
    by_contra hneg
    push Not at hneg
    have : C' * Real.log N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hlog.le
    linarith
  have h4 : C / C' - (K : ℝ) / N =
      ((C * Real.log N - K) - K / N * (C' * Real.log N - N)) / (C' * Real.log N) := by
    field_simp; ring
  have h5 : (K : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact hKN
  have h6 : 0 ≤ (K : ℝ) / N := by positivity
  rw [h4, abs_div, abs_of_pos (mul_pos hC' hlog), div_le_iff₀ (mul_pos hC' hlog)]
  calc _ ≤ |C * Real.log N - K| + |K / N * (C' * Real.log N - N)| := abs_sub _ _
    _ ≤ η / 4 * N + 1 * (η / 4 * N) := by
        refine add_le_add (h1.trans (mul_le_mul_of_nonneg_right hmin1 hN0.le)) ?_
        rw [abs_mul, abs_of_nonneg h6]
        exact mul_le_mul h5 (h2.trans (mul_le_mul_of_nonneg_right hmin1 hN0.le)) (abs_nonneg _)
          zero_le_one
    _ = η * (N / 2) := by ring
    _ ≤ η * (C' * Real.log N) := mul_le_mul_of_nonneg_left h3 hη.le

/-- Lower bound used for dyadic blocks: `(N / 2) / log (N / 2) ≤ 4 #{p < N}` for large `N`. -/
theorem half_div_log_le_count_prime :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) / 2 / Real.log ((N : ℝ) / 2) ≤ 4 * Nat.count Nat.Prime N := by
  filter_upwards [count_prime_mul_log_uniform (η := 1 / 2) (by norm_num),
    eventually_ge_atTop 6] with N h hN
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := (abs_le.mp (h N le_rfl)).1
  have hhalf : 0 < Real.log ((N : ℝ) / 2) := Real.log_pos (by linarith)
  have hlog : Real.log N ≤ 2 * Real.log ((N : ℝ) / 2) := by
    rw [show 2 * Real.log ((N : ℝ) / 2) = Real.log (((N : ℝ) / 2) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by nlinarith)
  rw [div_le_iff₀ hhalf]
  have h2 : (0 : ℝ) ≤ Nat.count Nat.Prime N := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hlog h2]

end GelfondSarnak.AutomaticOrbits.Densities
