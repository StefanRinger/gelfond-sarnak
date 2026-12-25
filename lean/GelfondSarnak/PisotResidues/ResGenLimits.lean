import GelfondSarnak.PisotResidues.ResGenFixed

/-!
# The limits of the resonance laws (part (6) of `ResonanceLaw`)

Paper, proof of Proposition `c:pisot-resonance`: "Comparing two values `w, w'` with the same
sample and then taking an upper limit gives `|H_w(a) − H_{w'}(a)| ≪ β^{−c₄w} + β^{−c₄w'}`
uniformly in the shifts. This proves the claimed uniform limits. For integers at growing `w` the
class-count error is `O(T/X)`. For primes, using Dirichlet GRH, take `H ≍ X^ε` and decrease `ε`
so that `T ≤ X^{1/40000}` [...]. The sum over `T` classes still saves a power."

* `rl_limit`: a sequence with `|L_w − L_{w'}| ≤ E_w + E_{w'}`, `E_w → 0`, has a limit `L` with
  `|L_w − L| ≤ E_w`;
* `rl_compare`: two widths compared through the fixed-width formula `rf_fixed`;
* `res_limits_gen`: `ResLimits` for every reading with the properties (1)–(5).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets Finset Filter Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
/-- A sequence with `|L_w − L_{w'}| ≤ E_w + E_{w'}` and `E_w → 0` converges, with rate `E_w`. -/
theorem rl_limit {L E : ℕ → ℝ} {w₁ : ℕ} (hE : Tendsto E atTop (𝓝 0))
    (hL : ∀ w, w₁ ≤ w → ∀ w', w₁ ≤ w' → |L w - L w'| ≤ E w + E w') :
    ∃ Lim : ℝ, ∀ w, w₁ ≤ w → |L w - Lim| ≤ E w := by
  have hc : CauchySeq L := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hE.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨max N w₁, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h0 := hL n (le_trans (le_max_right _ _) hn) (max N w₁) (le_max_right _ _)
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    have h2 := hN (max N w₁) (le_max_left _ _)
    linarith
  obtain ⟨Lim, hLim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Lim, fun w hw => ?_⟩
  have h1 : Tendsto (fun w' => |L w - L w'|) atTop (𝓝 |L w - Lim|) :=
    (tendsto_const_nhds.sub hLim).abs
  have h2 : Tendsto (fun w' => E w + E w') atTop (𝓝 (E w + 0)) := tendsto_const_nhds.add hE
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.2 ⟨w₁, fun w' hw' => hL w hw w' hw'⟩)

omit [Fact (IsIntegral ℤ β)] in
/-- Two main terms of the same count, both with error `(e + η)N` for all `η` and large `N`. -/
theorem rl_two_mains {F : ℕ → ℝ} {L L' e e' : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |F N - N * L| ≤ (e + η) * N)
    (h' : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |F N - N * L'| ≤ (e' + η) * N) :
    |L - L'| ≤ e + e' := by
  by_contra hcon
  push Not at hcon
  set η := (|L - L'| - (e + e')) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨N₀, hN₀⟩ := h η hη0
  obtain ⟨N₀', hN₀'⟩ := h' η hη0
  set N := max N₀ N₀' + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h1 := hN₀ N (by omega)
  have h2 := hN₀' N (by omega)
  have h3 : |(N : ℝ) * (L - L')| ≤ (e + η) * N + (e' + η) * N := by
    calc |(N : ℝ) * (L - L')| = |(F N - N * L') - (F N - N * L)| := by ring_nf
      _ ≤ |F N - N * L'| + |F N - N * L| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [abs_mul, abs_of_pos (by linarith)] at h3
  have : |L - L'| ≤ e + e' + 2 * η := by
    have h4 : (N : ℝ) * |L - L'| ≤ (e + e' + 2 * η) * N := by linarith
    nlinarith
  linarith

/-- The class weights as a sum over `n`. -/
theorem rl_fiber {T : ℕ} (hT : 0 < T) (p : ℕ → ℝ) (f : ℕ → ℝ) (lo up : ℕ) :
    ∑ u ∈ range T, p u * ∑ n ∈ (Icc lo up).filter (fun n => n % T = u), f n =
      ∑ n ∈ Icc lo up, f n * p (n % T) := by
  rw [← sum_fiberwise_of_maps_to (s := Icc lo up) (g := fun n => n % T)
    (fun n _ => mem_range.2 (Nat.mod_lt n hT)) (fun n => f n * p (n % T))]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2, mul_comm]

open Classical in
/-- The trivial bound of a residue count with a weight bounded by one. -/
theorem rl_count_le (z : ℤ → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ) (g : ℕ)
    (tgt : ℕ → ℤ) (wt : ArithmeticWeight) (hwt : ∀ n, |wt.value n| ≤ 1) (N : ℕ) :
    |resCount z P S b g tgt wt 1 N| ≤ N := by
  unfold resCount
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ Icc 1 N, |wt.value n * ∏ j ∈ S,
        (if z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g] then (1 : ℝ) else 0)| ≤
      ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        rw [abs_mul]
        have h1 : |∏ j ∈ S, (if z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g] then (1 : ℝ)
            else 0)| ≤ 1 := by
          rw [prod_boole]
          split_ifs <;> simp
        calc _ ≤ 1 * 1 := mul_le_mul (hwt n) h1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = N := by simp

theorem rl_unit_le (n : ℕ) : |ArithmeticWeight.unit.value n| ≤ 1 := by
  unfold ArithmeticWeight.value; split_ifs <;> simp

theorem rl_prime_le (n : ℕ) : |ArithmeticWeight.prime.value n| ≤ 1 := by
  unfold ArithmeticWeight.value; split_ifs <;> simp

set_option maxHeartbeats 3000000 in
open Classical in
/-- Paper: c:pisot-resonance, part (6) of the resonance law for a generic reading: the uniform
limits of the integer and prime class averages with error `O(H^{−c₄})`, and the power rates for
integers and (Dirichlet GRH) primes. -/
theorem res_limits_gen (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hP : IsPisot β)
    (hβZ : ∀ m : ℤ, β ≠ m) (hDz : 0 < Rd.Dz) (hD₀ : 0 < Rd.D₀) (hC : 0 < Cβc)
    (hrepEx : ∀ R : ℕ, ∃ a U, ResRep β Rd.c Rd.D₀ Cβc R a U)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) (hag : ResAgrees Rd z)
    (hpw : ResPiecewise Rd Cβc) (hfail : ResFailure Rd) (hform : ResFormula Rd z Cβc) :
    ResLimits Rd z Cβc := by
  intro P hPint hP1 hlead S g hg hgD
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  choose aR UR hR using hrepEx
  have hM : ∀ R, 0 < resM β Rd.D₀ Cβc R := fun R => by
    have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
    exact Nat.mul_pos (Nat.mul_pos hC hD₀) (pow_pos hN _)
  have hTpos : ∀ w, 0 < resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) := fun w =>
    Nat.mul_pos (Nat.factorial_pos _) (hM _)
  obtain ⟨c₄, Cc, hc₄, hCc, w₁, hfix⟩ := rf_fixed Rd z Cβc hP hβZ hDz hD₀ hC hpt htor hag hpw
    hfail hPint hP1 hlead S hgD
  set E : ℕ → ℝ := fun w => Cc * (β ^ w) ^ (-c₄) with hE
  have hEt : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℕ => β ^ w) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hβ
    have h2 := ((tendsto_rpow_neg_atTop hc₄).comp h1).const_mul Cc
    rw [mul_zero] at h2
    exact h2
  have hE1 : ∀ w, E w ≤ Cc := fun w => by
    have : (β ^ w) ^ (-c₄) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hβ.le) (by linarith)
    simp only [hE]
    nlinarith
  have hlimI : ∀ (b : ℕ → ℕ) (tgt : ℕ → ℤ), ∃ Lim : ℝ, ∀ w, w₁ ≤ w →
      |resIntLaw Rd Cβc (aR (cTermR β P.natDegree w)) (UR (cTermR β P.natDegree w)) P S b g tgt w -
        Lim| ≤ E w := fun b tgt =>
    rl_limit hEt fun w hw w' hw' =>
      rl_two_mains (F := fun N => resCount z P S b g tgt .unit 1 N)
        (fun η hη => by
          obtain ⟨N₀, hN₀⟩ := hfix w hw _ _ (hR _) b tgt η hη
          exact ⟨N₀, fun N hN => (hN₀ N hN).1⟩)
        (fun η hη => by
          obtain ⟨N₀, hN₀⟩ := hfix w' hw' _ _ (hR _) b tgt η hη
          exact ⟨N₀, fun N hN => (hN₀ N hN).1⟩)
  have hlimP : ∀ (b : ℕ → ℕ) (tgt : ℕ → ℤ), ∃ Lim : ℝ, ∀ w, w₁ ≤ w →
      |resPrimeLaw Rd Cβc (aR (cTermR β P.natDegree w)) (UR (cTermR β P.natDegree w)) P S b g tgt
        w - Lim| ≤ E w := fun b tgt =>
    rl_limit hEt fun w hw w' hw' =>
      rl_two_mains (F := fun N => resCount z P S b g tgt .vonMangoldt 1 N)
        (fun η hη => by
          obtain ⟨N₀, hN₀⟩ := hfix w hw _ _ (hR _) b tgt η hη
          exact ⟨N₀, fun N hN => (hN₀ N hN).2⟩)
        (fun η hη => by
          obtain ⟨N₀, hN₀⟩ := hfix w' hw' _ _ (hR _) b tgt η hη
          exact ⟨N₀, fun N hN => (hN₀ N hN).2⟩)
  choose Lint hLint using hlimI
  choose Lpr hLpr using hlimP
  refine ⟨Lint, Lpr, ⟨c₄, Cc, hc₄, w₁, fun w hw a U hrep b tgt => ?_⟩, ?_⟩
  · obtain ⟨rfl, rfl⟩ := rs_rep_unique (hM _) (hR (cTermR β P.natDegree w)) hrep
    exact ⟨hLint b tgt w hw, hLpr b tgt w hw⟩
  -- the rates
  have hprobw : ∀ w (b : ℕ → ℕ) (tgt : ℕ → ℤ) u,
      |resClassProb Rd Cβc (aR (cTermR β P.natDegree w)) (UR (cTermR β P.natDegree w)) P S b g
        tgt w u| ≤ 1 := fun w b tgt u => by
    obtain ⟨h0, h1⟩ := rg_classProb_le Rd Cβc (aR (cTermR β P.natDegree w))
      (UR (cTermR β P.natDegree w)) P S b g tgt w u
    rw [abs_of_nonneg h0]; exact h1
  have hLb : ∀ b tgt, |Lint b tgt| ≤ 1 + Cc ∧ |Lpr b tgt| ≤ 1 + Cc := by
    intro b tgt
    have h1 := hLint b tgt w₁ le_rfl
    have h2 := hLpr b tgt w₁ le_rfl
    have h3 := rgc_intLaw_le (hTpos w₁) _ (hprobw w₁ b tgt)
    have h4 := rgc_primeLaw_le (hTpos w₁) _ (hprobw w₁ b tgt)
    have h5 := hE1 w₁
    unfold resIntLaw at h1
    unfold resPrimeLaw at h2
    constructor
    · have := abs_sub_abs_le_abs_sub (Lint b tgt) ((resT β P.natDegree Rd.D₀ Cβc
        (cTermR β P.natDegree w₁) : ℝ)⁻¹ * ∑ u ∈ range (resT β P.natDegree Rd.D₀ Cβc
          (cTermR β P.natDegree w₁)), resClassProb Rd Cβc (aR (cTermR β P.natDegree w₁))
            (UR (cTermR β P.natDegree w₁)) P S b g tgt w₁ u)
      rw [abs_sub_comm] at this
      linarith
    · have := abs_sub_abs_le_abs_sub (Lpr b tgt) (((Nat.totient (resT β P.natDegree Rd.D₀ Cβc
        (cTermR β P.natDegree w₁)) : ℕ) : ℝ)⁻¹ * ∑ u ∈ (range (resT β P.natDegree Rd.D₀ Cβc
          (cTermR β P.natDegree w₁))).filter (fun u => Nat.Coprime u (resT β P.natDegree Rd.D₀
            Cβc (cTermR β P.natDegree w₁))), resClassProb Rd Cβc (aR (cTermR β P.natDegree w₁))
              (UR (cTermR β P.natDegree w₁)) P S b g tgt w₁ u)
      rw [abs_sub_comm] at this
      linarith
  obtain ⟨ε₀, hε₀, hF⟩ := hform P hPint hP1 hlead S
  obtain ⟨CT, hCT⟩ := rg_T_bound hP P.natDegree Rd.D₀ Cβc hD₀ hC
  obtain ⟨ηp, Kp, hηp, hKp, hprime⟩ := rgc_prime_class
  set ε : ℝ := min ε₀ (min (1 / (2 * ((CT : ℝ) + 1))) (ηp / (2 * ((CT : ℝ) + 1)))) with hε
  have hε0 : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  have hεCT1 : ε * CT ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * ((CT : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [(Nat.cast_nonneg CT : (0 : ℝ) ≤ CT)]
  have hεCT2 : ε * CT ≤ ηp / 2 := by
    have h1 : ε ≤ ηp / (2 * ((CT : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [(Nat.cast_nonneg CT : (0 : ℝ) ≤ CT)]
  obtain ⟨c₃, C₃, hc₃, hF'⟩ := hF ε hε0 (min_le_left _ _) g hg hgD
  set c : ℝ := min (min c₃ (1 / 2)) (min (ηp / 2) (ε * c₄)) with hc
  have hc0 : 0 < c := lt_min (lt_min hc₃ (by norm_num)) (lt_min (by positivity) (by positivity))
  have hcc₃ : c ≤ c₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hc12 : c ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcηp : c ≤ ηp / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcεc : c ≤ ε * c₄ := (min_le_right _ _).trans (min_le_right _ _)
  set wm : ℕ := w₁ + 1 with hwm
  set X1 : ℝ := β ^ ((wm : ℝ) / ε) with hX1
  have hX11 : 1 ≤ X1 := Real.one_le_rpow hβ.le (by positivity)
  refine ⟨c, C₃ + 2 + Cc * β ^ c₄ + Kp + (2 + Cc) * X1, hc0, fun X hX b tgt => ?_⟩
  have hX1' : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXc : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1' (by linarith)
  have hmono : ∀ e : ℝ, e ≤ 1 - c → X ^ e ≤ X ^ (1 - c) := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hX1' he
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
  have hπX : (resPrimeCount X : ℝ) ≤ X := by
    have h1 : resPrimeCount X ≤ ⌊X⌋₊ :=
      (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    have : (resPrimeCount X : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h1
    linarith
  have hCβ : 0 ≤ Cc * β ^ c₄ := by positivity
  have hX1C : 0 ≤ (2 + Cc) * X1 := by positivity
  set w := resW β ε X with hw
  by_cases hsmall : w < wm
  · have hXX1 : X < X1 := by
      by_contra hcon
      push Not at hcon
      have h1 : β ^ wm ≤ X ^ ε := by
        calc β ^ wm = X1 ^ ε := by
              rw [hX1, ← Real.rpow_mul hβ0.le, div_mul_cancel₀ _ hε0.ne', Real.rpow_natCast]
          _ ≤ X ^ ε := Real.rpow_le_rpow (by positivity) hcon hε0.le
      have h2 := rg_resW_ge hβ hε0 hX1'
      have h3 : β ^ wm < β ^ (w + 1) := lt_of_le_of_lt h1 h2
      have := (pow_lt_pow_iff_right₀ hβ).1 h3
      omega
    have hu := rl_count_le z P S b g tgt .unit rl_unit_le ⌊X⌋₊
    have hp := rl_count_le z P S b g tgt .prime rl_prime_le ⌊X⌋₊
    obtain ⟨hL1, hL2⟩ := hLb b tgt
    have hsm : (2 + Cc) * X ≤ (C₃ + 2 + Cc * β ^ c₄ + Kp + (2 + Cc) * X1) * X ^ (1 - c) := by
      have h0 : 0 ≤ C₃ + 2 + Cc * β ^ c₄ + Kp := by
        have : 0 ≤ C₃ := by
          have := hF' 2 le_rfl (aR (cTermR β P.natDegree (resW β ε 2)))
            (UR (cTermR β P.natDegree (resW β ε 2))) (hR _) .unit 1 1 le_rfl (by norm_num) b tgt
          have h2 : 0 ≤ (2 : ℝ) ^ (1 - c₃) := by positivity
          by_contra hneg
          push Not at hneg
          have : C₃ * (2 : ℝ) ^ (1 - c₃) < 0 :=
            mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by norm_num) _)
          linarith [abs_nonneg (resCount z P S b g tgt .unit 1 1 -
            ∑ u ∈ range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree (resW β ε 2))),
              resClassProb Rd Cβc (aR (cTermR β P.natDegree (resW β ε 2)))
                (UR (cTermR β P.natDegree (resW β ε 2))) P S b g tgt (resW β ε 2) u *
              ∑ n ∈ (Icc 1 1).filter (fun n => n % resT β P.natDegree Rd.D₀ Cβc
                (cTermR β P.natDegree (resW β ε 2)) = u), ArithmeticWeight.unit.value n)]
        positivity
      calc (2 + Cc) * X ≤ (2 + Cc) * X1 := by nlinarith
        _ ≤ (2 + Cc) * X1 * X ^ (1 - c) := le_mul_of_one_le_right hX1C hXc
        _ ≤ _ := by nlinarith
    constructor
    · calc _ ≤ |resCount z P S b g tgt .unit 1 ⌊X⌋₊| + |(⌊X⌋₊ : ℝ) * Lint b tgt| := abs_sub _ _
        _ ≤ X + X * (1 + Cc) := by
            refine add_le_add (hu.trans hfl) ?_
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul hfl hL1 (abs_nonneg _) hX0.le
        _ = (2 + Cc) * X := by ring
        _ ≤ _ := hsm
    · calc _ ≤ |resCount z P S b g tgt .prime 1 ⌊X⌋₊| + |(resPrimeCount X : ℝ) * Lpr b tgt| :=
            abs_sub _ _
        _ ≤ X + X * (1 + Cc) := by
            refine add_le_add (hp.trans hfl) ?_
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul hπX hL2 (abs_nonneg _) hX0.le
        _ = (2 + Cc) * X := by ring
        _ ≤ _ := hsm
  push Not at hsmall
  have hw1 : w₁ ≤ w := by omega
  have hw1' : 1 ≤ w := by omega
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  set a := aR (cTermR β P.natDegree w) with ha
  set U := UR (cTermR β P.natDegree w) with hU
  have hT0 : 0 < T := hTpos w
  have hHε : β ^ w ≤ X ^ ε := rg_resW_le hβ hε0 hX1'
  have hTX : (T : ℝ) ≤ X ^ (ε * CT) := by
    calc (T : ℝ) ≤ (β ^ w) ^ CT := hCT w hw1'
      _ ≤ (X ^ ε) ^ CT := pow_le_pow_left₀ (by positivity) hHε CT
      _ = X ^ (ε * CT) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
  have hHneg : (β ^ w) ^ (-c₄) ≤ β ^ c₄ * X ^ (-(ε * c₄)) := rg_Hneg hβ hε0 hX1' hc₄.le
  have hEw : E w ≤ Cc * β ^ c₄ * X ^ (-(ε * c₄)) := by
    simp only [hE]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hHneg hCc
  have hXE : X * (Cc * β ^ c₄ * X ^ (-(ε * c₄))) ≤ Cc * β ^ c₄ * X ^ (1 - c) := by
    have e : X * (Cc * β ^ c₄ * X ^ (-(ε * c₄))) = Cc * β ^ c₄ * X ^ (1 - ε * c₄) := by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hmono _ (by linarith)) hCβ
  have hpr := hprobw w b tgt
  constructor
  · have h1 := hF' X hX a U (hR _) .unit 1 ⌊X⌋₊ le_rfl hfl b tgt
    rw [rl_fiber hT0] at h1
    have h2 : |∑ n ∈ Icc 1 ⌊X⌋₊, ArithmeticWeight.unit.value n *
        resClassProb Rd Cβc a U P S b g tgt w (n % T) -
        ⌊X⌋₊ * resIntLaw Rd Cβc a U P S b g tgt w| ≤ 2 * T := by
      have e : ∑ n ∈ Icc 1 ⌊X⌋₊, ArithmeticWeight.unit.value n *
          resClassProb Rd Cβc a U P S b g tgt w (n % T) =
          ∑ n ∈ Icc 1 ⌊X⌋₊, resClassProb Rd Cβc a U P S b g tgt w (n % T) := by
        refine sum_congr rfl fun n hn => ?_
        have : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
        simp [ArithmeticWeight.value, this]
      rw [e]
      exact rgc_unit_class hT0 _ hpr _
    have h3 : |(⌊X⌋₊ : ℝ) * resIntLaw Rd Cβc a U P S b g tgt w - ⌊X⌋₊ * Lint b tgt| ≤
        X * (Cc * β ^ c₄ * X ^ (-(ε * c₄))) := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      exact mul_le_mul hfl ((hLint b tgt w hw1).trans hEw) (abs_nonneg _) hX0.le
    have h4 : 2 * (T : ℝ) ≤ 2 * X ^ (1 - c) := by
      have := hmono (ε * CT) (by linarith)
      linarith
    have h5 : C₃ * X ^ (1 - c₃) ≤ C₃ * X ^ (1 - c) := by
      have hC₃ : 0 ≤ C₃ := by
        by_contra hneg; push Not at hneg
        have : C₃ * X ^ (1 - c₃) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
        linarith [abs_nonneg (resCount z P S b g tgt .unit 1 ⌊X⌋₊ -
          ∑ n ∈ Icc 1 ⌊X⌋₊, ArithmeticWeight.unit.value n *
            resClassProb Rd Cβc a U P S b g tgt w (n % T))]
      exact mul_le_mul_of_nonneg_left (hmono _ (by linarith)) hC₃
    calc _ ≤ |resCount z P S b g tgt .unit 1 ⌊X⌋₊ - ∑ n ∈ Icc 1 ⌊X⌋₊,
          ArithmeticWeight.unit.value n * resClassProb Rd Cβc a U P S b g tgt w (n % T)| +
          |∑ n ∈ Icc 1 ⌊X⌋₊, ArithmeticWeight.unit.value n *
            resClassProb Rd Cβc a U P S b g tgt w (n % T) -
            ⌊X⌋₊ * resIntLaw Rd Cβc a U P S b g tgt w| +
          |(⌊X⌋₊ : ℝ) * resIntLaw Rd Cβc a U P S b g tgt w - ⌊X⌋₊ * Lint b tgt| := by
          have := abs_sub_le (resCount z P S b g tgt .unit 1 ⌊X⌋₊)
            (∑ n ∈ Icc 1 ⌊X⌋₊, ArithmeticWeight.unit.value n *
              resClassProb Rd Cβc a U P S b g tgt w (n % T))
            ((⌊X⌋₊ : ℝ) * resIntLaw Rd Cβc a U P S b g tgt w)
          have := abs_sub_le (resCount z P S b g tgt .unit 1 ⌊X⌋₊)
            ((⌊X⌋₊ : ℝ) * resIntLaw Rd Cβc a U P S b g tgt w) ((⌊X⌋₊ : ℝ) * Lint b tgt)
          linarith
      _ ≤ C₃ * X ^ (1 - c) + 2 * X ^ (1 - c) + Cc * β ^ c₄ * X ^ (1 - c) := by
          linarith
      _ ≤ _ := by nlinarith
  · have h1 := hF' X hX a U (hR _) .prime 1 ⌊X⌋₊ le_rfl hfl b tgt
    rw [rl_fiber hT0] at h1
    have e : ∑ n ∈ Icc 1 ⌊X⌋₊, ArithmeticWeight.prime.value n *
        resClassProb Rd Cβc a U P S b g tgt w (n % T) =
        ∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, resClassProb Rd Cβc a U P S b g tgt w (q % T) := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold ArithmeticWeight.value
      split_ifs <;> simp
    rw [e] at h1
    have h2 := hprime T hT0 _ hpr X hX
    have h2' : Kp * T * X ^ (1 - ηp) ≤ Kp * X ^ (1 - c) := by
      have h6 : (T : ℝ) * X ^ (1 - ηp) ≤ X ^ (1 - c) := by
        calc (T : ℝ) * X ^ (1 - ηp) ≤ X ^ (ε * CT) * X ^ (1 - ηp) :=
              mul_le_mul_of_nonneg_right hTX (by positivity)
          _ = X ^ (ε * CT + (1 - ηp)) := (Real.rpow_add hX0 _ _).symm
          _ ≤ X ^ (1 - c) := hmono _ (by linarith)
      calc Kp * T * X ^ (1 - ηp) = Kp * (T * X ^ (1 - ηp)) := by ring
        _ ≤ Kp * X ^ (1 - c) := mul_le_mul_of_nonneg_left h6 hKp
    have h3 : |(resPrimeCount X : ℝ) * resPrimeLaw Rd Cβc a U P S b g tgt w -
        resPrimeCount X * Lpr b tgt| ≤ X * (Cc * β ^ c₄ * X ^ (-(ε * c₄))) := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      exact mul_le_mul hπX ((hLpr b tgt w hw1).trans hEw) (abs_nonneg _) hX0.le
    have hC₃ : 0 ≤ C₃ := by
      by_contra hneg; push Not at hneg
      have : C₃ * X ^ (1 - c₃) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith [abs_nonneg (resCount z P S b g tgt .prime 1 ⌊X⌋₊ -
        ∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, resClassProb Rd Cβc a U P S b g tgt w (q % T))]
    have h5 : C₃ * X ^ (1 - c₃) ≤ C₃ * X ^ (1 - c) :=
      mul_le_mul_of_nonneg_left (hmono _ (by linarith)) hC₃
    have hπdef : (resPrimeCount X : ℝ) = (((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) := rfl
    unfold resPrimeLaw at h3
    rw [hπdef] at h3 ⊢
    calc _ ≤ |resCount z P S b g tgt .prime 1 ⌊X⌋₊ - ∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
          resClassProb Rd Cβc a U P S b g tgt w (q % T)| +
          |∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, resClassProb Rd Cβc a U P S b g tgt w (q % T) -
            (((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
              ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
                resClassProb Rd Cβc a U P S b g tgt w u)| +
          |(((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
              ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
                resClassProb Rd Cβc a U P S b g tgt w u) -
            (((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * Lpr b tgt| := by
          have := abs_sub_le (resCount z P S b g tgt .prime 1 ⌊X⌋₊)
            (∑ q ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime, resClassProb Rd Cβc a U P S b g tgt w (q % T))
            ((((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
              ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
                resClassProb Rd Cβc a U P S b g tgt w u))
          have := abs_sub_le (resCount z P S b g tgt .prime 1 ⌊X⌋₊)
            ((((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * (((Nat.totient T : ℕ) : ℝ)⁻¹ *
              ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
                resClassProb Rd Cβc a U P S b g tgt w u))
            ((((Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ) * Lpr b tgt)
          linarith
      _ ≤ C₃ * X ^ (1 - c) + Kp * X ^ (1 - c) + Cc * β ^ c₄ * X ^ (1 - c) := by
          linarith
      _ ≤ _ := by nlinarith

end GelfondSarnak.PisotResidues
