import GelfondSarnak.PisotResidues.ResShared
import GelfondSarnak.PisotNumeration.CFPrmPrimeAvg
import GelfondSarnak.PisotNumeration.CFPrTCl3
import GelfondSarnak.Unconditional.GRHProved

/-!
# Class weights of the resonance laws

Paper, proof of Proposition `c:pisot-resonance`: "At fixed `w`, the elementary class count and
the prime number theorem on fixed progressions replace the class weights by the stated ones.
[...] For integers at growing `w` the class-count error is `O(T/X)`. For primes, using Dirichlet
GRH, take `H ≍ X^ε` and decrease `ε` so that `T ≤ X^{1/40000}` and use Lemma a:grh-progression."

For a function `p` on the classes modulo `T` with `|p| ≤ 1`:

* `rgc_unit_class`: `|∑_{n ≤ N} p(n mod T) − N T^{−1}∑_u p(u)| ≤ 2T`;
* `rgc_mangoldt_class`: `|∑_{n ≤ N} Λ(n)p(n mod T) − N φ(T)^{−1}∑_{(u,T)=1} p(u)| ≤ TC₁N^{1−γ}`
  for all `N ≥ 2` (Lemma `a:grh-progression`, `GRH.progressionEstimate_of_GRH`, uniform in
  `T ≤ N^γ`; trivial bound otherwise);
* `rgc_prime_class`: the unweighted prime version
  `|∑_{p ≤ X} p(p mod T) − π(X)φ(T)^{−1}∑_{(u,T)=1} p(u)| ≤ K T X^{1−η}` (partial summation,
  `cfprm_primeAvg_of`, applied to `p/(T(C₁ + 1))`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets GelfondSarnak.Arithmetic
  Finset

/-- `#{1 ≤ n ≤ N : n ≡ u (T)}` is `N/T + O(1)`. -/
theorem rgc_count {T : ℕ} (hT : 0 < T) {u : ℕ} (hu : u < T) (N : ℕ) :
    |(((Icc 1 N).filter (fun n => n % T = u)).card : ℝ) - N / T| ≤ 2 := by
  have hlow := cfprt_count_mod_ge hT hu N
  have h1 := (cfprm_count_bounds (M := T) hT (u : ZMod T) (N + 1)).2
  unfold Automata.progressionCount at h1
  have hsub : (Icc 1 N).filter (fun n => n % T = u) ⊆
      (range (N + 1)).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T)) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]
    exact hn.2
  have hc : (((Icc 1 N).filter (fun n => n % T = u)).card : ℝ) ≤
      (((range (N + 1)).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T))).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTi : ((N + 1 : ℕ) : ℝ) / T ≤ N / T + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    have : (1 : ℝ) / T ≤ 1 := by rw [div_le_one (by linarith)]; exact hT1
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Paper: c:pisot-resonance, "the elementary class count": the integer class weights. -/
theorem rgc_unit_class {T : ℕ} (hT : 0 < T) (p : ℕ → ℝ) (hp : ∀ u, |p u| ≤ 1) (N : ℕ) :
    |∑ n ∈ Icc 1 N, p (n % T) - N * ((T : ℝ)⁻¹ * ∑ u ∈ range T, p u)| ≤ 2 * T := by
  have hfib : ∑ n ∈ Icc 1 N, p (n % T) =
      ∑ u ∈ range T, ∑ n ∈ (Icc 1 N).filter (fun n => n % T = u), p (n % T) :=
    (sum_fiberwise_of_maps_to (g := fun n => n % T)
      (fun n _ => mem_range.2 (Nat.mod_lt n hT)) _).symm
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have e : ∑ n ∈ Icc 1 N, p (n % T) - N * ((T : ℝ)⁻¹ * ∑ u ∈ range T, p u) =
      ∑ u ∈ range T, p u * ((((Icc 1 N).filter (fun n => n % T = u)).card : ℝ) - N / T) := by
    rw [hfib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    have : ∑ n ∈ (Icc 1 N).filter (fun n => n % T = u), p (n % T) =
        ∑ _n ∈ (Icc 1 N).filter (fun n => n % T = u), p u :=
      sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]
    rw [this, sum_const, nsmul_eq_mul]
    field_simp
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ u ∈ range T, |p u * ((((Icc 1 N).filter (fun n => n % T = u)).card : ℝ) - N / T)| ≤
      ∑ _u ∈ range T, (2 : ℝ) := by
        refine sum_le_sum fun u hu => ?_
        rw [abs_mul]
        calc |p u| * |(((Icc 1 N).filter (fun n => n % T = u)).card : ℝ) - N / T| ≤ 1 * 2 :=
              mul_le_mul (hp u) (rgc_count hT (mem_range.1 hu) N) (abs_nonneg _) zero_le_one
          _ = 2 := one_mul 2
    _ = 2 * T := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The number of reduced classes is `φ(T)`. -/
theorem rgc_card_coprime (T : ℕ) :
    ((range T).filter (fun u => Nat.Coprime u T)).card = Nat.totient T := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext u
  simp only [mem_filter, mem_range, Nat.coprime_comm]

/-- The prime class average is bounded by one. -/
theorem rgc_primeLaw_le {T : ℕ} (hT : 0 < T) (p : ℕ → ℝ) (hp : ∀ u, |p u| ≤ 1) :
    |((Nat.totient T : ℕ) : ℝ)⁻¹ * ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u| ≤
      1 := by
  have htot : (0 : ℝ) < Nat.totient T := by exact_mod_cast Nat.totient_pos.2 hT
  rw [abs_mul, abs_inv, abs_of_pos htot, inv_mul_le_iff₀ htot, mul_one]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), |p u| ≤
      ∑ _u ∈ (range T).filter (fun u => Nat.Coprime u T), (1 : ℝ) := sum_le_sum fun u _ => hp u
    _ = Nat.totient T := by rw [sum_const, nsmul_eq_mul, mul_one, rgc_card_coprime]

/-- The integer class average is bounded by one. -/
theorem rgc_intLaw_le {T : ℕ} (hT : 0 < T) (p : ℕ → ℝ) (hp : ∀ u, |p u| ≤ 1) :
    |(T : ℝ)⁻¹ * ∑ u ∈ range T, p u| ≤ 1 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  rw [abs_mul, abs_inv, abs_of_pos hT0, inv_mul_le_iff₀ hT0, mul_one]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ u ∈ range T, |p u| ≤ ∑ _u ∈ range T, (1 : ℝ) := sum_le_sum fun u _ => hp u
    _ = T := by rw [sum_const, nsmul_eq_mul, mul_one, card_range]

/-- `ψ(N) ≤ (1 + C_p)N`. -/
theorem rgc_psi_le : ∃ Cp : ℝ, 0 < Cp ∧ ∀ N : ℕ,
    ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ Cp * N := by
  obtain ⟨C₀, hC₀, hpnt⟩ := cfprm_pnt Unconditional.grhDirichlet
  refine ⟨C₀ + 2, by linarith, fun N => ?_⟩
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp
    · simp; linarith
  · have h := hpnt N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by norm_num) hN
    have hpow : (N : ℝ) ^ (1 - GRH.progressionExponent) ≤ N := by
      calc (N : ℝ) ^ (1 - GRH.progressionExponent) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by unfold GRH.progressionExponent; norm_num)
        _ = N := Real.rpow_one _
    have e : mangoldtSum (fun _ => 1) N - (N : ℂ) =
        ((∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n - N : ℝ) : ℂ) := by
      unfold mangoldtSum
      push_cast
      simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le] at h
    nlinarith

/-- Paper: c:pisot-resonance with Lemma a:grh-progression: the von Mangoldt class weights,
uniformly in the modulus. -/
theorem rgc_mangoldt_class : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T : ℕ, 0 < T → ∀ p : ℕ → ℝ,
    (∀ u, |p u| ≤ 1) → ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * p (n % T) -
        N * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
          ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u)| ≤
        T * C₁ * (N : ℝ) ^ (1 - GRH.progressionExponent) := by
  classical
  obtain ⟨C₀, hC₀, hest⟩ := GRH.progressionEstimate_of_GRH Unconditional.grhDirichlet
  obtain ⟨Cp, hCp, hpsi⟩ := rgc_psi_le
  refine ⟨C₀ + Cp + 1, by linarith, fun T hT p hp N hN => ?_⟩
  set γ := GRH.progressionExponent with hγ
  have hγ0 : 0 < γ := GRH.progressionExponent_pos
  have hγ1 : γ < 1 := by rw [hγ]; unfold GRH.progressionExponent; norm_num
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have htot : (0 : ℝ) < Nat.totient T := by exact_mod_cast Nat.totient_pos.2 hT
  have hNpow0 : 0 ≤ (N : ℝ) ^ (1 - γ) := Real.rpow_nonneg hN0.le _
  have hΛ0 : ∀ n, 0 ≤ ArithmeticFunction.vonMangoldt n := fun n =>
    ArithmeticFunction.vonMangoldt_nonneg
  by_cases hTN : (T : ℝ) ≤ (N : ℝ) ^ γ
  · -- Lemma a:grh-progression on each class
    have hcls : ∀ u ∈ range T, |∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
        ArithmeticFunction.vonMangoldt n -
          (if Nat.Coprime u T then (N : ℝ) / Nat.totient T else 0)| ≤ C₀ * (N : ℝ) ^ (1 - γ) := by
      intro u hu
      have hu' := mem_range.1 hu
      have h := hest N hN2 T hT (by exact_mod_cast hTN) (u : ZMod T) 1 N le_rfl le_rfl
        .vonMangoldt (Or.inr rfl)
      have hfil : (Icc 1 N).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T)) =
          (Icc 1 N).filter (fun n => n % T = u) := by
        ext n
        simp only [mem_filter]
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu']
      have hsum : GRH.progressionSum .vonMangoldt 1 N T (u : ZMod T) =
          ((∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
            ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
        unfold GRH.progressionSum
        rw [Complex.ofReal_sum]
        rw [hfil]
        rfl
      have hmain : GRH.progressionMainTerm .vonMangoldt 1 N T (u : ZMod T) =
          (((if Nat.Coprime u T then (N : ℝ) / Nat.totient T else 0) : ℝ) : ℂ) := by
        unfold GRH.progressionMainTerm
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        by_cases hc : Nat.Coprime u T
        · have hu : IsUnit (u : ZMod T) := (ZMod.isUnit_iff_coprime u T).2 hc
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hu⟩),
            ite_eq_left_of_eq_true _ _ (eq_true hc)]
          push_cast
          rfl
        · have hu : ¬ IsUnit (u : ZMod T) := fun h => hc ((ZMod.isUnit_iff_coprime u T).1 h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hu h.2),
            ite_eq_right_of_eq_false _ _ (eq_false hc)]
          simp
      rw [hsum, hmain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    have hfib : ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * p (n % T) =
        ∑ u ∈ range T, p u * ∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
          ArithmeticFunction.vonMangoldt n := by
      rw [← sum_fiberwise_of_maps_to (g := fun n => n % T)
        (fun n _ => mem_range.2 (Nat.mod_lt n hT))]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2, mul_comm]
    have hmainsum : (N : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
        ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u) =
        ∑ u ∈ range T, p u * (if Nat.Coprime u T then (N : ℝ) / Nat.totient T else 0) := by
      rw [sum_filter, mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · field_simp
      · simp
    rw [hfib, hmainsum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u ∈ range T, |p u * ∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
          ArithmeticFunction.vonMangoldt n -
          p u * (if Nat.Coprime u T then (N : ℝ) / Nat.totient T else 0)| ≤
        ∑ _u ∈ range T, C₀ * (N : ℝ) ^ (1 - γ) := by
          refine sum_le_sum fun u hu => ?_
          rw [← mul_sub, abs_mul]
          calc |p u| * |∑ n ∈ (Icc 1 N).filter (fun n => n % T = u),
                ArithmeticFunction.vonMangoldt n -
                (if Nat.Coprime u T then (N : ℝ) / Nat.totient T else 0)| ≤
              1 * (C₀ * (N : ℝ) ^ (1 - γ)) :=
                mul_le_mul (hp u) (hcls u hu) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = T * C₀ * (N : ℝ) ^ (1 - γ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ T * (C₀ + Cp + 1) * (N : ℝ) ^ (1 - γ) := by gcongr; linarith
  · -- large modulus: the trivial bound
    push Not at hTN
    have h1 : |∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * p (n % T)| ≤ Cp * N := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => ?_).trans (hpsi N))
      rw [abs_mul, abs_of_nonneg (hΛ0 n)]
      exact mul_le_of_le_one_right (hΛ0 n) (hp _)
    have h2 : |(N : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
        ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u)| ≤ N := by
      rw [abs_mul, abs_of_pos hN0]
      exact mul_le_of_le_one_right hN0.le (rgc_primeLaw_le hT p hp)
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (1 - γ) * (N : ℝ) ^ γ := by
      rw [← Real.rpow_add hN0]; simp
    have h3 : (N : ℝ) ≤ T * (N : ℝ) ^ (1 - γ) := by
      calc (N : ℝ) = (N : ℝ) ^ (1 - γ) * (N : ℝ) ^ γ := hNsplit
        _ ≤ (N : ℝ) ^ (1 - γ) * T := mul_le_mul_of_nonneg_left hTN.le hNpow0
        _ = _ := mul_comm _ _
    calc _ ≤ |∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * p (n % T)| +
          |(N : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
            ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u)| := abs_sub _ _
      _ ≤ Cp * N + N := add_le_add h1 h2
      _ ≤ (Cp + 1) * (T * (N : ℝ) ^ (1 - γ)) := by nlinarith
      _ ≤ T * (C₀ + Cp + 1) * (N : ℝ) ^ (1 - γ) := by
          have : 0 ≤ T * (N : ℝ) ^ (1 - γ) := by positivity
          nlinarith

/-- Paper: c:pisot-resonance, "Prime powers cost `O(√X log²(2X))`; partial summation, omitting
prefixes below `√X`, transfers the estimate to unweighted primes. The sum over `T` classes still
saves a power": the prime class weights, with the modulus entering linearly. -/
theorem rgc_prime_class : ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ T : ℕ, 0 < T → ∀ p : ℕ → ℝ,
    (∀ u, |p u| ≤ 1) → ∀ X : ℝ, 2 ≤ X →
      |∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, p (q % T) -
        (((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
          ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u)| ≤ K * T * X ^ (1 - η) := by
  obtain ⟨C₁, hC₁, hcls⟩ := rgc_mangoldt_class
  obtain ⟨η', K', hη', havg⟩ := cfprm_primeAvg_of Unconditional.grhDirichlet
    GRH.progressionExponent 1 GRH.progressionExponent_pos
  refine ⟨η', (C₁ + 1) * max K' 0, hη', by positivity, fun T hT p hp X hX => ?_⟩
  set I : ℝ := ((Nat.totient T : ℕ) : ℝ)⁻¹ *
    ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T), p u with hI
  have hI1 : |I| ≤ 1 := rgc_primeLaw_le hT p hp
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set κ : ℝ := T * C₁ + 1 with hκ
  have hκ1 : 1 ≤ κ := by have : 0 ≤ T * C₁ := by positivity
                         linarith
  have hκ0 : 0 < κ := by linarith
  have hκT : κ ≤ (C₁ + 1) * T := by nlinarith
  set g : ℕ → ℂ := fun n => ((p (n % T) / κ : ℝ) : ℂ) with hg
  set C : ℂ := ((I / κ : ℝ) : ℂ) with hC
  have hg1 : ∀ n, ‖g n‖ ≤ 1 := by
    intro n
    rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hκ0, div_le_one hκ0]
    linarith [hp (n % T)]
  have hC1 : ‖C‖ ≤ 1 := by
    rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hκ0, div_le_one hκ0]
    linarith
  have hrate : ∀ N : ℕ, 2 ≤ N → ‖mangoldtSum g N - (N : ℂ) * C‖ ≤
      1 * (N : ℝ) ^ (1 - GRH.progressionExponent) := by
    intro N hN
    have e : mangoldtSum g N - (N : ℂ) * C =
        (((∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * p (n % T) - N * I) / κ : ℝ) : ℂ) := by
      unfold mangoldtSum
      rw [hg, hC]
      push_cast
      rw [sub_div, sum_div]
      congr 1
      · exact sum_congr rfl fun n _ => by ring
      · ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]
    have h := hcls T hT p hp N hN
    have hNp : 0 ≤ (N : ℝ) ^ (1 - GRH.progressionExponent) := by positivity
    nlinarith
  have hX' := havg g C hg1 hC1 hrate X hX
  set π := ((Icc 1 ⌊X⌋₊).filter Nat.Prime).card with hπ
  have hπ1 : 1 ≤ π := by
    rw [hπ, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero]
    intro h
    have h2 : 2 ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime :=
      mem_filter.2 ⟨mem_Icc.2 ⟨by norm_num, Nat.le_floor (by exact_mod_cast hX)⟩, Nat.prime_two⟩
    rw [h] at h2
    exact absurd h2 (by simp)
  have hπ0 : (0 : ℝ) < π := by exact_mod_cast hπ1
  have hπX : (π : ℝ) ≤ X := by
    have h1 : π ≤ ⌊X⌋₊ := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have h2 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (by linarith)
    have : (π : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h1
    linarith
  have hid : cfprmPrimeAvg g X - C = ((((∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, p (q % T) -
      π * I) / (π * κ)) : ℝ) : ℂ) := by
    unfold cfprmPrimeAvg
    rw [← hπ, hg, hC]
    have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast hπ0.ne'
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
    push_cast
    rw [← sum_div]
    field_simp
  have hπκ : (0 : ℝ) < π * κ := mul_pos hπ0 hκ0
  rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hπκ,
    div_le_iff₀ hπκ] at hX'
  have hXη : 0 ≤ X ^ (-η') := by positivity
  have hK'm : K' * X ^ (-η') ≤ max K' 0 * X ^ (-η') :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hXη
  have hpowX : X * X ^ (-η') = X ^ (1 - η') := by
    rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_one]
  calc _ ≤ K' * X ^ (-η') * (π * κ) := hX'
    _ ≤ max K' 0 * X ^ (-η') * (X * ((C₁ + 1) * T)) := by
        have : 0 ≤ max K' 0 * X ^ (-η') := by positivity
        have h2 : π * κ ≤ X * ((C₁ + 1) * T) := mul_le_mul hπX hκT hκ0.le (by linarith)
        nlinarith
    _ = (C₁ + 1) * max K' 0 * T * (X * X ^ (-η')) := by ring
    _ = _ := by rw [hpowX]

end GelfondSarnak.PisotResidues
