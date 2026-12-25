import GelfondSarnak.PisotResidues.RankResonant
import GelfondSarnak.PisotNumeration.MasterCRowAssembly
import GelfondSarnak.PisotNumeration.COstRFourier
import GelfondSarnak.PisotNumeration.CFPrmPrimeAvg
import GelfondSarnak.Barge.Main

/-!
# The rank congruence (c:rank-congruence)

Paper, Proposition `c:rank-resonance`, criterion (c:rank-congruence): in the standard
convention, with (c:rank-trace) from `i₀ = 0`, if `(gcd(m, D), N_β) = 1` and `g₁ = (m, H₀)`,
then at a polynomial input `v = P(n) + b`, on integers or primes,
`Pr_X(z_G(v) ≡ a (mod m)) = (g₁/m) Pr_X(v ≡ a (mod g₁)) + O_m(X^{−c_m})`, uniformly in `b ≥ 0`.

Proof (as in the paper): Fourier expansion modulo `m`. The frequencies `k` with `m ∣ H₀k` give
`(g₁/m)1_{z_G(v) ≡ a (g₁)}`, and `z_G(v) ≡ v (mod H₀)` (`rk_score_modEq`). A frequency with
`m ∤ Dk` is nonresonant: Theorem `c:rank-character` (`rankCharacter_holds`) gives a power saving.
A frequency with `m ∣ Dk`, `m ∤ H₀k` is `k/m = κ/g₀`, `g₀ = (m, D)`, with
`κ(G_i − 1) ≢ 0 (mod g₀)` for some `i`; then `rank_resonant_bound` gives a power saving.

The final statement is `rankCongruenceInput_holds : LocalLaws.RankCongruenceInput`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:rank-resonance (proof). A frequency `k` with `m ∣ Dk` and `m ∤ H₀k` is
`k/m = κ/g₀`, `g₀ = (m, D)`, with `κ(G_i − 1) ≢ 0 (mod g₀)` for some `i`. -/
theorem rc_freq (hβ : 1 < β) (c : Fld β)
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {m k : ℕ} (hm : 1 ≤ m) (hmk : (m : ℤ) ∣ (resonanceD β : ℤ) * k)
    (hk : ¬ (m : ℤ) ∣ (rankH0Std β : ℤ) * k) :
    ∃ κ : ℕ, k * Nat.gcd m (resonanceD β) = κ * m ∧
      ∃ i, ¬ ((Nat.gcd m (resonanceD β) : ℕ) : ℤ) ∣
        (κ : ℤ) * ((crankG β (fun _ => 1) i : ℤ) - 1) := by
  set D := resonanceD β with hD
  set H₀ := rankH0Std β with hH₀
  set g₀ := Nat.gcd m D with hg₀
  set g₁ := Nat.gcd m H₀ with hg₁
  have hg₀0 : 0 < g₀ := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m D
  obtain ⟨D', hD'⟩ := Nat.gcd_dvd_right m D
  rw [← hg₀] at hm' hD'
  have hcop : Nat.Coprime m' D' := by
    have := Nat.coprime_div_gcd_div_gcd (m := m) (n := D) hg₀0
    rw [← hg₀] at this
    have e1 : m / g₀ = m' := by rw [hm', Nat.mul_div_cancel_left _ hg₀0]
    have e2 : D / g₀ = D' := by
      conv_lhs => rw [hD']
      rw [Nat.mul_div_cancel_left _ hg₀0]
    rwa [e1, e2] at this
  have hmk' : m ∣ D * k := by exact_mod_cast hmk
  have hm'k : m' ∣ D' * k := by
    rw [hm'] at hmk'
    conv at hmk' => rhs; rw [hD', mul_assoc]
    exact Nat.dvd_of_mul_dvd_mul_left hg₀0 hmk'
  obtain ⟨κ, hκ⟩ := hcop.dvd_of_dvd_mul_left hm'k
  refine ⟨κ, by rw [hκ, hm']; ring, ?_⟩
  by_contra hall
  push Not at hall
  -- every `G_i − 1` is divisible by `g₀/(g₀, κ)`
  set t := Nat.gcd g₀ κ with ht
  have ht0 : 0 < t := Nat.gcd_pos_of_pos_left _ hg₀0
  obtain ⟨g'', hg''⟩ := Nat.gcd_dvd_left g₀ κ
  obtain ⟨κ'', hκ''⟩ := Nat.gcd_dvd_right g₀ κ
  rw [← ht] at hg'' hκ''
  have hcop2 : Nat.Coprime g'' κ'' := by
    have := Nat.coprime_div_gcd_div_gcd (m := g₀) (n := κ) ht0
    rw [← ht] at this
    have e1 : g₀ / t = g'' := by
      conv_lhs => rw [hg'']
      rw [Nat.mul_div_cancel_left _ ht0]
    have e2 : κ / t = κ'' := by
      conv_lhs => rw [hκ'']
      rw [Nat.mul_div_cancel_left _ ht0]
    rwa [e1, e2] at this
  have hG : ∀ i, ((g'' : ℕ) : ℤ) ∣ (crankG β (fun _ => 1) i : ℤ) - 1 := by
    intro i
    have h := hall i
    rw [← rk_cast_sub hβ i] at h ⊢
    have h' : g₀ ∣ κ * (crankG β (fun _ => 1) i - 1) := by exact_mod_cast h
    rw [hg'', hκ'', mul_assoc] at h'
    have h'' := Nat.dvd_of_mul_dvd_mul_left ht0 h'
    exact_mod_cast hcop2.dvd_of_dvd_mul_left h''
  have hgH : g'' ∣ H₀ := (rk_dvd_iff hβ c htr g'').1 hG
  have hgm : g'' ∣ m := (Dvd.intro_left t hg''.symm).trans (Nat.gcd_dvd_left m D)
  have hg1 : g'' ∣ g₁ := Nat.dvd_gcd hgm hgH
  -- hence `m ∣ H₀ k`
  have h1 : g₀ ∣ κ * g₁ := by
    rw [hg'', hκ'', mul_assoc]
    exact Nat.mul_dvd_mul_left t (Dvd.dvd.mul_left hg1 κ'')
  have h2 : m ∣ g₁ * k := by
    rw [hm', hκ]
    have : g₁ * (m' * κ) = κ * g₁ * m' := by ring
    rw [this]
    exact Nat.mul_dvd_mul_right h1 m'
  have h3 : m ∣ H₀ * k := h2.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right m H₀) k)
  exact hk (by exact_mod_cast h3)

/-- The weights of the two samples are bounded by one. -/
theorem rc_weight_le (ps : Bool) (n : ℕ) :
    |(Targets.mainSamplingWeight ps).value n| ≤ 1 := by
  cases ps <;> simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
    Targets.ArithmeticWeight.value] <;> split_ifs <;> simp

theorem rc_weight_nonneg (ps : Bool) (n : ℕ) : 0 ≤ (Targets.mainSamplingWeight ps).value n := by
  cases ps <;> simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
    Targets.ArithmeticWeight.value] <;> split_ifs <;> simp

/-- The baselines `⌊X⌋` and `π(X)` are `≥ (log 2/6) X/log X`. -/
theorem rc_baseline_lower (ps : Bool) {X : ℝ} (hX : 2 ≤ X) :
    (Real.log 2 / 6) * X / Real.log X ≤ (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
  have hX0 : 0 < X := by linarith
  set N := ⌊X⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hNX2 : X / 2 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one X
    rw [← hN] at this
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlogX : Real.log (N : ℝ) ≤ Real.log X :=
    Real.log_le_log (by positivity) hNX
  have hlogN0 : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN
  have hlogX0 : 0 < Real.log X := lt_of_lt_of_le hlogN0 hlogX
  have hprime := cfprm_primeCount_lower N hN2
  have hstep : (Real.log 2 / 6) * X / Real.log X ≤ (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_le_div_iff₀ hlogX0 hlogN0]
    have h1 : Real.log 2 / 6 * X ≤ Real.log 2 / 3 * N := by nlinarith
    have h2 : 0 ≤ Real.log 2 / 3 * N := by positivity
    calc Real.log 2 / 6 * X * Real.log (N : ℝ) ≤ Real.log 2 / 3 * N * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlogN0.le
      _ ≤ Real.log 2 / 3 * N * Real.log X := mul_le_mul_of_nonneg_left hlogX h2
  refine hstep.trans ?_
  cases ps
  · simp only [Targets.mainBaseline, Bool.false_eq_true, ite_false]
    rw [div_le_iff₀ hlogN0]
    have : Real.log 2 / 3 ≤ Real.log (N : ℝ) := by linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  · simp only [Targets.mainBaseline, ite_true]
    exact hprime

/-- The nonresonant frequencies: Theorem `c:rank-character`. -/
theorem rc_nonres (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (c : Fld β) (hc : 0 < (c : ℝ))
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {m : ℕ} (hm : 1 ≤ m) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ k : ℕ, ¬ (m : ℤ) ∣ (resonanceD β : ℤ) * k →
      ∀ X : ℝ, 2 ≤ X → ∀ (weight : Targets.ArithmeticWeight) (b : ℕ),
        ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * eR ((k : ℝ) *
          (crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) : ℝ) / m)‖ ≤
          K * X ^ (1 - η) := by
  have hm1 : ∀ a ∈ caps β, 0 < (fun _ : ℝ => (1 : ℕ)) a := fun _ _ => Nat.one_pos
  obtain ⟨c₂, hc₂, Cc, hCc, hbound⟩ := rankCharacter_holds Barge.weakFiniteness_holds β hP hβZ
    (fun _ => 1) hm1 (fun _ _ => 0) c hc ⟨0, fun i _ => htr i⟩ P hPint hP1 hlead {0}
    (Finset.singleton_nonempty 0) (fun _ => Finset.card_singleton 0) 0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set e : ℝ := c₂ / (m : ℝ) ^ 2 with he
  have he0 : 0 < e := by positivity
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound 6 (b := min (e / 2) 1) (lt_min (by positivity)
    one_pos) (min_le_right _ _)
  set η : ℝ := min (e / 2) 1 with hη
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hηe : η ≤ e / 2 := min_le_left _ _
  refine ⟨η, Cc * CA, hη0, by positivity, fun k hk X hX weight b => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hb := hbound X hX weight (Targets.fullProgressionCut ⌊X⌋₊) le_rfl
    (Nat.floor_le hX0.le) (fun _ => b) (fun _ => (k : ℝ) / m) 0
    (by rw [Polynomial.natDegree_zero]) 0 (Finset.mem_singleton_self 0)
  rw [Targets.fullProgressionCut_indices] at hb
  have hsum : ∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * eR ((k : ℝ) *
      (crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) : ℝ) / m) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * eR ((0 : Polynomial ℝ).eval (n : ℝ) +
        ∑ j ∈ ({0} : Finset ℕ), (fun _ => (k : ℝ) / m) j *
          (crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P (n + j) + (fun _ => b) j) : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    simp only [Polynomial.eval_zero, zero_add, Finset.sum_singleton, Nat.add_zero]
    ring
  rw [hsum]
  refine hb.trans ?_
  have hdist := costr_nonres_dist hm hk
  have hdist2 : e ≤ c₂ * distZ ((resonanceD β : ℝ) * ((k : ℝ) / m)) ^ 2 := by
    have h1 : (1 / (m : ℝ)) ^ 2 ≤ distZ ((resonanceD β : ℝ) * ((k : ℝ) / m)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdist 2
    rw [he, div_eq_mul_one_div, show (1 : ℝ) / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left h1 hc₂.le
  have hpow : X ^ (-(c₂ * distZ ((resonanceD β : ℝ) * ((k : ℝ) / m)) ^ 2)) ≤ X ^ (-e) :=
    crank_rpow_anti hX1 hdist2
  have hlog := hCA X hX
  have hL6 : Real.log (2 * X) ^ 6 ≤ (1 + Real.log (2 * X)) ^ 6 := by
    have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    exact pow_le_pow_left₀ h0 (by linarith) 6
  calc Cc * X * Real.log (2 * X) ^ 6 *
        X ^ (-(c₂ * distZ ((resonanceD β : ℝ) * ((k : ℝ) / m)) ^ 2)) ≤
      Cc * X * (CA * X ^ η) * X ^ (-e) := by
        gcongr
        exact hL6.trans hlog
    _ = Cc * CA * (X * (X ^ η * X ^ (-e))) := by ring
    _ ≤ Cc * CA * X ^ (1 - η) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e1 : X * (X ^ η * X ^ (-e)) = X ^ (1 + η + -e) := by
          rw [Real.rpow_add hX0 (1 + η) (-e), Real.rpow_add hX0 1 η, Real.rpow_one]; ring
        rw [e1]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)

/-- Every frequency `k` with `m ∤ H₀k` has a power saving. -/
theorem rc_freq_bound (hP : IsPisot β) (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (c : Fld β)
    (hc : 0 < (c : ℝ))
    (htr : ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
      ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime (Nat.gcd m (resonanceD β)) (cfprmNβ β))
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ k : ℕ, ¬ (m : ℤ) ∣ (rankH0Std β : ℤ) * k →
      ∀ X : ℝ, 2 ≤ X → ∀ (weight : Targets.ArithmeticWeight) (b : ℕ),
        ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * eR ((k : ℝ) *
          (crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) : ℝ) / m)‖ ≤
          K * X ^ (1 - η) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨η₁, K₁, hη₁, hK₁, hnon⟩ := rc_nonres hP hβZ c hc htr P hPint hP1 hlead hm
  set g₀ := Nat.gcd m (resonanceD β) with hg₀
  have hg₀0 : 0 < g₀ := Nat.gcd_pos_of_pos_left _ hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hg₀R : (g₀ : ℝ) ≠ 0 := by exact_mod_cast hg₀0.ne'
  -- the resonant frequencies, one at a time
  have hex : ∀ k : ℕ, ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ((m : ℤ) ∣ (resonanceD β : ℤ) * k → ¬ (m : ℤ) ∣ (rankH0Std β : ℤ) * k →
        ∀ X : ℝ, 2 ≤ X → ∀ (weight : Targets.ArithmeticWeight) (b : ℕ),
          ‖∑ n ∈ Icc 1 ⌊X⌋₊, (weight.value n : ℂ) * eR ((k : ℝ) *
            (crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) : ℝ) / m)‖ ≤
            K * X ^ (1 - η)) := by
    intro k
    by_cases hk : (m : ℤ) ∣ (resonanceD β : ℤ) * k ∧ ¬ (m : ℤ) ∣ (rankH0Std β : ℤ) * k
    · obtain ⟨κ, hκ, i, hi⟩ := rc_freq hβ c htr hm hk.1 hk.2
      obtain ⟨η, K, hη, hK, hb⟩ := rank_resonant_bound Barge.weakFiniteness_holds hP hβZ
        (fun _ _ => 0) c hc htr P hPint hP1 hlead hg₀0 (Nat.gcd_dvd_right m _) hcop
        (κ : ℤ) i hi
      refine ⟨η, K, hη, hK, fun _ _ X hX weight b => ?_⟩
      have e : ∀ z : ℝ, (k : ℝ) * z / m = ((κ : ℤ) : ℝ) * z / g₀ := by
        intro z
        have hκR : (k : ℝ) * g₀ = κ * m := by exact_mod_cast hκ
        rw [div_eq_div_iff hmR hg₀R]
        push_cast
        linear_combination z * hκR
      simp_rw [e]
      exact hb X hX weight b
    · exact ⟨1, 0, one_pos, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose ηf Kf hηf hKf hbf using hex
  set η : ℝ := min η₁ ((range m).inf' ⟨0, mem_range.2 (by omega)⟩ ηf) with hη
  set K : ℝ := K₁ + ∑ k ∈ range m, Kf k with hK
  have hη0 : 0 < η := lt_min hη₁ ((Finset.lt_inf'_iff _).2 fun k _ => hηf k)
  have hK0 : 0 ≤ K := add_nonneg hK₁ (Finset.sum_nonneg fun k _ => hKf k)
  refine ⟨η, K, hη0, hK0, fun k hk X hX weight b => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  -- reduce `k` modulo `m`
  have hkmod : ∀ z : ℤ, eR ((k : ℝ) * (z : ℝ) / m) = eR (((k % m : ℕ) : ℝ) * (z : ℝ) / m) := by
    intro z
    have hdiv : (k : ℝ) = ((k % m : ℕ) : ℝ) + m * ((k / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div k m).symm
    have : (k : ℝ) * (z : ℝ) / m =
        ((k % m : ℕ) : ℝ) * (z : ℝ) / m + ((((k / m : ℕ) : ℤ) * z : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, hdiv]
      field_simp
    rw [this, ts_eR_add_int]
  simp_rw [hkmod]
  set k' := k % m with hk'
  have hk'm : k' < m := Nat.mod_lt _ (by omega)
  have hmodH : ∀ d : ℕ, ((m : ℤ) ∣ (d : ℤ) * k ↔ (m : ℤ) ∣ (d : ℤ) * k') := by
    intro d
    have hkz : (k : ℤ) = (k' : ℤ) + (m : ℤ) * ((k / m : ℕ) : ℤ) := by
      rw [hk']; exact_mod_cast (Nat.mod_add_div k m).symm
    have : (d : ℤ) * k = (d : ℤ) * k' + m * (d * ((k / m : ℕ) : ℤ)) := by rw [hkz]; ring
    rw [this, Int.dvd_add_left (dvd_mul_right _ _)]
  have hk2 : ¬ (m : ℤ) ∣ (rankH0Std β : ℤ) * k' := (hmodH _).not.1 hk
  by_cases hres : (m : ℤ) ∣ (resonanceD β : ℤ) * k'
  · have hb := hbf k' hres hk2 X hX weight b
    have hη' : η ≤ ηf k' := (min_le_right _ _).trans (Finset.inf'_le _ (mem_range.2 hk'm))
    refine hb.trans ?_
    have hK' : Kf k' ≤ K := by
      rw [hK]
      have := Finset.single_le_sum (f := Kf) (fun k _ => hKf k) (mem_range.2 hk'm)
      linarith
    exact mul_le_mul hK' (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
      (by positivity) (by linarith [hKf k'])
  · have hb := hnon k' hres X hX weight b
    refine hb.trans ?_
    have hK' : K₁ ≤ K := by
      rw [hK]
      have : 0 ≤ ∑ k ∈ range m, Kf k := Finset.sum_nonneg fun k _ => hKf k
      linarith
    have hη1 : η ≤ η₁ := min_le_left _ _
    exact mul_le_mul hK' (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)
      (by linarith)

/-! ### Assembly -/

open Classical in
theorem rc_count_cast (ps : Bool) (X : ℝ) (E : ℕ → Prop) :
    ((LocalLaws.plawCount ps X E : ℝ) : ℂ) = ∑ n ∈ Icc 1 ⌊X⌋₊,
      ((Targets.mainSamplingWeight ps).value n : ℂ) * (if E n then 1 else 0) := by
  unfold LocalLaws.plawCount
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

theorem rc_costrInd_iff (g : ℕ) (z a : ℤ) :
    costrInd g z a = if (g : ℤ) ∣ z - a then 1 else 0 := by
  unfold costrInd
  exact if_congr (Int.modEq_iff_dvd.trans dvd_sub_comm) rfl rfl

/-- The split of the Fourier expansion modulo `m` at the frequencies with `m ∣ Hk`. -/
theorem rc_ind_split {m : ℕ} (hm : 1 ≤ m) (H : ℕ) (z a : ℤ) :
    costrInd m z a = ((Nat.gcd m H : ℂ) / m) * costrInd (Nat.gcd m H) z a +
      (m : ℂ)⁻¹ * ∑ k ∈ range m \ costrRes m H, eR ((k : ℝ) * ((z - a : ℤ) : ℝ) / m) := by
  have hsub : costrRes m H ⊆ range m := Finset.filter_subset _ _
  rw [costr_ind_fourier hm, ← Finset.sum_sdiff hsub, mul_add, costr_res_sum hm, rc_costrInd_iff]
  ring

/-- Paper: Proposition `c:rank-resonance`, criterion (c:rank-congruence), in the form of
`LocalLaws.RankCongruenceInput`: standard convention, (c:rank-trace) from `i₀ = 0`; if
`(gcd(m, D), N_β) = 1` and `g₁ = (m, H₀)`, then at one polynomial input `v = P(n) + b`, on
integers or primes, `Pr_X(z_G(v) ≡ a (mod m)) = (g₁/m) Pr_X(v ≡ a (mod g₁)) + O_m(X^{−c_m})`,
uniformly in `b ≥ 0` and `a`. -/
theorem rankCongruenceInput_holds : LocalLaws.RankCongruenceInput := by
  intro β _ hP hβZ c hc htr m hm hcop P hPint hP1 hlead
  classical
  have hβ : 1 < β := hP.2.1
  obtain ⟨η, K, hη, hK, hbound⟩ := rc_freq_bound hP hβZ c hc htr hm hcop P hPint hP1 hlead
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  set η' : ℝ := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' ≤ 1 := min_le_right _ _
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound 1 (b := η' / 2) (by positivity) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 6 * (n0 + K) * CA / Real.log 2 with hC
  refine ⟨η' / 2, C, by positivity, fun ps X hX b a => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N := ⌊X⌋₊ with hN
  set H₀ := LocalLaws.rankH0 β (fun _ => 1) with hH₀
  set g₁ := Nat.gcd m H₀ with hg₁
  set wt : ℕ → ℝ := (Targets.mainSamplingWeight ps).value with hwt
  set z : ℕ → ℤ := fun n => crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) with hz
  set v : ℕ → ℤ := fun n => intEval P n + b with hv
  set Count1 := LocalLaws.plawCount ps X (fun n => z n ≡ a [ZMOD (m : ℤ)]) with hC1
  set Count2 := LocalLaws.plawCount ps X (fun n => v n ≡ a [ZMOD (g₁ : ℤ)]) with hC2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hg₁m : (g₁ : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_left m H₀)
  -- the counts in Fourier form
  have hc1 : (Count1 : ℂ) = ∑ n ∈ Icc 1 N, (wt n : ℂ) * costrInd m (z n) a := by
    rw [hC1, rc_count_cast]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold costrInd
    congr 1
    by_cases h : z n ≡ a [ZMOD (m : ℤ)] <;> simp [h]
  have hc2 : (Count2 : ℂ) = ∑ n ∈ Icc 1 N, (wt n : ℂ) * costrInd g₁ (v n) a := by
    rw [hC2, rc_count_cast]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold costrInd
    congr 1
    by_cases h : v n ≡ a [ZMOD (g₁ : ℤ)] <;> simp [h]
  set E1 : ℂ := ((g₁ : ℂ) / m) *
    ∑ n ∈ Icc 1 N, (wt n : ℂ) * (costrInd g₁ (z n) a - costrInd g₁ (v n) a) with hE1
  set E2 : ℂ := (m : ℂ)⁻¹ * ∑ k ∈ range m \ costrRes m H₀,
    ∑ n ∈ Icc 1 N, (wt n : ℂ) * eR ((k : ℝ) * ((z n - a : ℤ) : ℝ) / m) with hE2
  have hE2' : E2 = ∑ n ∈ Icc 1 N, (m : ℂ)⁻¹ * ((wt n : ℂ) *
      ∑ k ∈ range m \ costrRes m H₀, eR ((k : ℝ) * ((z n - a : ℤ) : ℝ) / m)) := by
    rw [hE2, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum]
  have hd1 : (Count1 : ℂ) - ((g₁ : ℂ) / m) * (Count2 : ℂ) = ∑ n ∈ Icc 1 N,
      ((wt n : ℂ) * costrInd m (z n) a - (g₁ : ℂ) / m * ((wt n : ℂ) * costrInd g₁ (v n) a)) := by
    rw [hc1, hc2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hd2 : E1 + E2 = ∑ n ∈ Icc 1 N,
      ((g₁ : ℂ) / m * ((wt n : ℂ) * (costrInd g₁ (z n) a - costrInd g₁ (v n) a)) +
        (m : ℂ)⁻¹ * ((wt n : ℂ) *
          ∑ k ∈ range m \ costrRes m H₀, eR ((k : ℝ) * ((z n - a : ℤ) : ℝ) / m))) := by
    rw [hE2', hE1, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hdecomp : (Count1 : ℂ) - ((g₁ : ℂ) / m) * (Count2 : ℂ) = E1 + E2 := by
    rw [hd1, hd2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [rc_ind_split hm H₀, ← hg₁]
    ring
  -- the low inputs
  have hE1b : ‖E1‖ ≤ n0 := by
    have hterm : ∀ n ∈ Icc 1 N, n0 ≤ n → costrInd g₁ (z n) a - costrInd g₁ (v n) a = 0 := by
      intro n _ hn
      have hv0 : 0 ≤ v n := by
        have := hn0 n hn
        simp only [hv]
        positivity
      have hmod := rk_score_modEq hβ c htr (v n).toNat
      rw [Int.toNat_of_nonneg hv0] at hmod
      have hmod' : z n ≡ v n [ZMOD (g₁ : ℤ)] :=
        Int.ModEq.of_dvd (by exact_mod_cast Nat.gcd_dvd_right m H₀) hmod
      have hiff : z n ≡ a [ZMOD (g₁ : ℤ)] ↔ v n ≡ a [ZMOD (g₁ : ℤ)] :=
        ⟨fun h => hmod'.symm.trans h, fun h => hmod'.trans h⟩
      unfold costrInd
      rw [if_congr hiff rfl rfl, sub_self]
    have hsplit : ∑ n ∈ Icc 1 N, (wt n : ℂ) * (costrInd g₁ (z n) a - costrInd g₁ (v n) a) =
        ∑ n ∈ (Icc 1 N).filter (fun n => n < n0),
          (wt n : ℂ) * (costrInd g₁ (z n) a - costrInd g₁ (v n) a) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      split_ifs with h
      · rfl
      · rw [hterm n hn (by omega), mul_zero]
    have hind : ∀ y w : ℤ, ‖costrInd g₁ y a - costrInd g₁ w a‖ ≤ 1 := by
      intro y w
      unfold costrInd
      split_ifs <;> simp
    have hsum : ‖∑ n ∈ (Icc 1 N).filter (fun n => n < n0),
        (wt n : ℂ) * (costrInd g₁ (z n) a - costrInd g₁ (v n) a)‖ ≤ n0 := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _n ∈ (Icc 1 N).filter (fun n => n < n0), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 := rc_weight_le ps n
            have h2 := hind (z n) (v n)
            calc |wt n| * ‖costrInd g₁ (z n) a - costrInd g₁ (v n) a‖ ≤ 1 * 1 :=
                  mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (((Icc 1 N).filter (fun n => n < n0)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ n0 := by
            have : ((Icc 1 N).filter (fun n => n < n0)).card ≤ n0 := by
              calc _ ≤ (range n0).card := Finset.card_le_card fun n hn =>
                    mem_range.2 (mem_filter.1 hn).2
                _ = n0 := card_range n0
            exact_mod_cast this
    rw [hE1, norm_mul, hsplit]
    have hgm : ‖((g₁ : ℂ) / m)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (div_le_one hmR).2 hg₁m
    calc ‖((g₁ : ℂ) / m)‖ * _ ≤ 1 * n0 := mul_le_mul hgm hsum (norm_nonneg _) zero_le_one
      _ = n0 := one_mul _
  -- the remaining frequencies
  have hE2b : ‖E2‖ ≤ K * X ^ (1 - η) := by
    have hk : ∀ k ∈ range m \ costrRes m H₀,
        ‖∑ n ∈ Icc 1 N, (wt n : ℂ) * eR ((k : ℝ) * ((z n - a : ℤ) : ℝ) / m)‖ ≤
          K * X ^ (1 - η) := by
      intro k hk
      have hk' : ¬ (m : ℤ) ∣ (rankH0Std β : ℤ) * k := by
        intro h
        rw [Finset.mem_sdiff] at hk
        exact hk.2 (mem_filter.2 ⟨hk.1, h⟩)
      have hb := hbound k hk' X hX (Targets.mainSamplingWeight ps) b
      have e : ∑ n ∈ Icc 1 N, (wt n : ℂ) * eR ((k : ℝ) * ((z n - a : ℤ) : ℝ) / m) =
          eR (-((k : ℝ) * a / m)) * ∑ n ∈ Icc 1 N, (wt n : ℂ) * eR ((k : ℝ) *
            (crankScore β (fun _ => 1) (fun _ _ => 0) (intEval P n + b) : ℝ) / m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_left_comm, ← ts_eR_add]
        congr 2
        simp only [hz]
        push_cast
        ring
      rw [e, norm_mul, cchar_norm_eR, one_mul]
      exact hb
    rw [hE2, norm_mul, norm_inv, Complex.norm_natCast]
    have hcard : ((range m \ costrRes m H₀).card : ℝ) ≤ m := by
      have : (range m \ costrRes m H₀).card ≤ m :=
        (Finset.card_le_card Finset.sdiff_subset).trans (card_range m).le
      exact_mod_cast this
    calc (m : ℝ)⁻¹ * ‖∑ k ∈ range m \ costrRes m H₀, _‖ ≤
        (m : ℝ)⁻¹ * ∑ _k ∈ range m \ costrRes m H₀, K * X ^ (1 - η) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hk))
            (by positivity)
      _ = (m : ℝ)⁻¹ * ((range m \ costrRes m H₀).card * (K * X ^ (1 - η))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ)⁻¹ * (m * (K * X ^ (1 - η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
            (by positivity)
      _ = K * X ^ (1 - η) := by field_simp
  -- the count difference
  have hdiff : |Count1 - (g₁ : ℝ) / m * Count2| ≤ n0 + K * X ^ (1 - η) := by
    have h : ((Count1 - (g₁ : ℝ) / m * Count2 : ℝ) : ℂ) = E1 + E2 := by
      rw [← hdecomp]; push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
    exact (norm_add_le _ _).trans (add_le_add hE1b hE2b)
  -- normalization
  have hB := rc_baseline_lower ps hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hBpos : 0 < (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := lt_of_lt_of_le (by positivity) hB
  have hprob : LocalLaws.plawProb ps X (fun n => z n ≡ a [ZMOD (m : ℤ)]) -
      (g₁ : ℝ) / m * LocalLaws.plawProb ps X (fun n => v n ≡ a [ZMOD (g₁ : ℤ)]) =
      (Count1 - (g₁ : ℝ) / m * Count2) / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
    unfold LocalLaws.plawProb
    rw [← hC1, ← hC2]
    ring
  show |LocalLaws.plawProb ps X (fun n => z n ≡ a [ZMOD (m : ℤ)]) -
      (g₁ : ℝ) / m * LocalLaws.plawProb ps X (fun n => v n ≡ a [ZMOD (g₁ : ℤ)])| ≤ C * X ^ (-(η' / 2))
  rw [hprob, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
  have hnum : (n0 : ℝ) + K * X ^ (1 - η) ≤ (n0 + K) * X ^ (1 - η') := by
    have h1 : (1 : ℝ) ≤ X ^ (1 - η') := Real.one_le_rpow hX1 (by linarith)
    have h2 : X ^ (1 - η) ≤ X ^ (1 - η') := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
    nlinarith
  have hlog := hCA X hX
  rw [pow_one] at hlog
  have hlogX' : Real.log X ≤ CA * X ^ (η' / 2) := by
    have : Real.log X ≤ 1 + Real.log (2 * X) := by
      have := Real.log_le_log hX0 (show X ≤ 2 * X by linarith)
      linarith
    linarith
  -- `(n0 + K) X^{1−η'} ≤ C X^{−η'/2} · (log 2/6) X/log X`
  have hXe : X ^ (1 - η') = X * X ^ (-η') := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have hXe2 : X ^ (-η') = X ^ (-(η' / 2)) * X ^ (-(η' / 2)) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hXe3 : X ^ (η' / 2) * X ^ (-(η' / 2)) = 1 := by
    rw [← Real.rpow_add hX0]; simp
  have hkey : (n0 + K) * X ^ (1 - η') ≤ C * X ^ (-(η' / 2)) *
      ((Real.log 2 / 6) * X / Real.log X) := by
    rw [hC, hXe, hXe2]
    rw [show 6 * ((n0 : ℝ) + K) * CA / Real.log 2 * X ^ (-(η' / 2)) *
        (Real.log 2 / 6 * X / Real.log X) =
        ((n0 : ℝ) + K) * X * X ^ (-(η' / 2)) * (CA / Real.log X) by field_simp]
    have hY : 0 ≤ ((n0 : ℝ) + K) * X * X ^ (-(η' / 2)) := by positivity
    rw [show ((n0 : ℝ) + K) * (X * (X ^ (-(η' / 2)) * X ^ (-(η' / 2)))) =
        ((n0 : ℝ) + K) * X * X ^ (-(η' / 2)) * X ^ (-(η' / 2)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hY
    rw [le_div_iff₀ hlogX]
    calc X ^ (-(η' / 2)) * Real.log X ≤ X ^ (-(η' / 2)) * (CA * X ^ (η' / 2)) :=
          mul_le_mul_of_nonneg_left hlogX' (by positivity)
      _ = CA * (X ^ (η' / 2) * X ^ (-(η' / 2))) := by ring
      _ = CA := by rw [hXe3, mul_one]
  calc |Count1 - (g₁ : ℝ) / m * Count2| ≤ n0 + K * X ^ (1 - η) := hdiff
    _ ≤ (n0 + K) * X ^ (1 - η') := hnum
    _ ≤ C * X ^ (-(η' / 2)) * ((Real.log 2 / 6) * X / Real.log X) := hkey
    _ ≤ C * X ^ (-(η' / 2)) * (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)

end GelfondSarnak.PisotResidues
