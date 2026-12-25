import GelfondSarnak.PisotNumeration.CFPrmCalib

/-!
# The level estimate from the comparison and the terminal input

Paper, Theorem `c:finite-state-primes`, proof ("For a rate take `H ≍ X^ε`"): at a level
`R ≤ ε₁ log_β X` the `Λ`-weighted cylinder sum along `P(n) + b` over an interval in `[1, X]` is
`|I| C_R(b) + O(X log(2X) β^{−c₂R} + X^{1−η})`. Here this is derived from

* Proposition `c:finite-state-comparison` (`CFCmpStatement`) with the von Mangoldt weight and zero
  twist along `P(n) + b`, which replaces the central output by its orbit expectation, and with
  weight one along `P(n) = n` inside the calibration (`cfprm_calibration`);
* the terminal input `CFPrmTerminalHyp`: off the lower failure set the cylinder is the central
  output; the weighted failure bound; the evaluation of the prime class modes of the orbit
  expectation on successful high intervals; the table and failure laws; the averaged failure
  mass (`c:averaged-calibration`).

Averaging (`c:terminal-calibration`) over reduced classes and using (`c:averaged-calibration`)
"replaces the result by `|J'| C_R(b)` at cost `O(|J'| H^{−c₀})`, independently of terminal image
and residue". The main results are `cfprmLevelHyp_of_terminal` and
`finiteStatePrimesCase1_of_terminal`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- A polynomial of positive degree that is nonnegative on the positive integers has positive
leading coefficient. -/
theorem cfprm_leadingCoeff_pos {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) : 0 < P.leadingCoeff := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  by_contra hneg
  have hle : P.leadingCoeff ≤ 0 := le_of_not_gt hneg
  have hd : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP0]; exact_mod_cast hdeg
  have ht := (P.tendsto_atBot_of_leadingCoeff_nonpos hd hle).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ht.eventually_lt_atBot 0).and (eventually_ge_atTop 1))
  have h := hN N le_rfl
  exact absurd (hnn N h.2) (not_le.2 h.1)

/-- The interval cut `[m₁, m₂]` (modulus one) has the indices `[m₁, m₂]`. -/
theorem cfprm_cut_Icc {X : ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X) :
    (ProgressionCut.mk (m₁ : ℝ) (m₂ : ℝ) 0 1 le_rfl).indices ⌊X⌋₊ = Finset.Icc m₁ m₂ := by
  ext n
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc]
  have hfl : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  constructor
  · rintro ⟨-, h1, h2, -⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, by omega⟩, by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
    simp [Int.ModEq]

/-- A reduced-class average of differences. -/
theorem cfprm_class_avg_le (s : Finset ℕ) (t : ℕ) (g₁ g₂ : ℕ → ℂ) (d : ℕ → ℝ)
    (h : ∀ u ∈ s, ‖g₁ u - g₂ u‖ ≤ d u) :
    ‖((t : ℂ))⁻¹ * ∑ u ∈ s, g₁ u - ((t : ℂ))⁻¹ * ∑ u ∈ s, g₂ u‖ ≤
      (t : ℝ)⁻¹ * ∑ u ∈ s, d u := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h))
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- A nonnegative combination of values each within `D` of `B`. -/
theorem cfprm_lam_le {m : ℕ} (lam : Fin m → ℝ) (hlam : ∀ k, 0 ≤ lam k) (A : Fin m → ℂ) (B : ℂ)
    (D : ℝ) (h : ∀ k, ‖A k - B‖ ≤ D) :
    ‖∑ k, (lam k : ℂ) * A k - ((∑ k, lam k : ℝ) : ℂ) * B‖ ≤ (∑ k, lam k) * D := by
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam k)]
  exact mul_le_mul_of_nonneg_left (h k) (hlam k)

/-- `T_R/φ(T_R)` is bounded: the prime factors of `T_R = s! M₀ N^R` divide the fixed integer
`s! M₀ N` (proof of `c:averaged-calibration`). -/
theorem cfprm_totient_bound (P : Polynomial ℚ) {M₀ N : ℕ} (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ R, cfprmT P M₀ N R ≤ B * Nat.totient (cfprmT P M₀ N R) := by
  set F := (P.natDegree.factorial * M₀ * N).primeFactors with hF
  refine ⟨∏ p ∈ F, p, Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos,
    fun R => ?_⟩
  set T := cfprmT P M₀ N R with hT
  have hsub : T.primeFactors ⊆ F := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hpp, hpd, -⟩ := hp
    refine ⟨hpp, ?_, Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (by omega))
      (by omega)⟩
    rw [hT, cfprmT, cfprmM] at hpd
    rcases (Nat.Prime.dvd_mul hpp).1 hpd with h1 | h1
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
    · rcases (Nat.Prime.dvd_mul hpp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 _) _
      · exact Dvd.dvd.mul_left (hpp.dvd_of_dvd_pow h2) _
  have hkey := Nat.totient_mul_prod_primeFactors T
  have hpos : 0 < ∏ p ∈ T.primeFactors, (p - 1) :=
    Finset.prod_pos fun p (hp : p ∈ T.primeFactors) => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hdvd : (∏ p ∈ T.primeFactors, p) ≤ ∏ p ∈ F, p :=
    Nat.le_of_dvd (Finset.prod_pos fun p (hp : p ∈ F) => (Nat.prime_of_mem_primeFactors hp).pos)
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  calc T ≤ T * ∏ p ∈ T.primeFactors, (p - 1) := Nat.le_mul_of_pos_right T hpos
    _ = Nat.totient T * ∏ p ∈ T.primeFactors, p := hkey.symm
    _ ≤ Nat.totient T * ∏ p ∈ F, p := Nat.mul_le_mul_left _ hdvd
    _ = (∏ p ∈ F, p) * Nat.totient T := mul_comm _ _

/-- Paper: c:averaged-calibration. Restriction of the all-class failure average to reduced
classes costs at most `T/φ(T) ≤ B`. -/
theorem cfprm_reduced_avg {T B : ℕ} (hT : 1 ≤ T) (hB : T ≤ B * Nat.totient T) (g : ℕ → ℝ)
    (hg : ∀ u, 0 ≤ g u) :
    ((Nat.totient T : ℕ) : ℝ)⁻¹ * ∑ u ∈ (Finset.range T).filter (fun u => Nat.Coprime u T), g u ≤
      B * (((T : ℕ) : ℝ)⁻¹ * ∑ u ∈ Finset.range T, g u) := by
  have hφ : (0 : ℝ) < Nat.totient T := by exact_mod_cast Nat.totient_pos.2 hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : ∑ u ∈ (Finset.range T).filter (fun u => Nat.Coprime u T), g u ≤
      ∑ u ∈ Finset.range T, g u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => hg u
  have hs0 : 0 ≤ ∑ u ∈ Finset.range T, g u := Finset.sum_nonneg fun u _ => hg u
  have hBr : (T : ℝ) ≤ B * Nat.totient T := by exact_mod_cast hB
  rw [inv_mul_le_iff₀ hφ]
  calc ∑ u ∈ (Finset.range T).filter (fun u => Nat.Coprime u T), g u
      ≤ ∑ u ∈ Finset.range T, g u := hs
    _ = (T : ℝ) * ((T : ℝ)⁻¹ * ∑ u ∈ Finset.range T, g u) := by field_simp
    _ ≤ (B * Nat.totient T) * ((T : ℝ)⁻¹ * ∑ u ∈ Finset.range T, g u) :=
        mul_le_mul_of_nonneg_right hBr (by positivity)
    _ = (Nat.totient T : ℝ) * (B * ((T : ℝ)⁻¹ * ∑ u ∈ Finset.range T, g u)) := by ring

theorem cfprm_one_le_log {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.log (2 * X) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- Paper: c:finite-state-primes (proof, the growing scale). The level estimate follows from
the centred comparison (`CFCmpStatement`, with weight `Λ` and with weight one along `P(n) = n`)
and the terminal input `CFPrmTerminalHyp`. -/
theorem cfprmLevelHyp_of_terminal_pisot
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFCmpStatement β)
    (hT : CFPrmTerminalHyp) : CFPrmLevelHyp := by
  intro β hP hnon c hc S _ _ A o dir z h Φ hΦ hmeans P hPint hdeg hPnn
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ : 1 < β := hP.2.1
  obtain ⟨M₀, hM₀, Q, _, _, Nm, Fr, nτ, τ, D₁, hD₁, hint, ε₁, c₂, η, K, κ, hε₁, hc₂, hη, hκ,
    hK, R₀, hR⟩ := hT β hP hnon c hc S A o dir z h Φ hΦ P hPint hdeg hPnn
  obtain ⟨ζ, ηc, Cc, hζ, hηc, hCc⟩ := hCmp β hP hnon c hc Q Nm Fr P hPint hdeg
    (cfprm_leadingCoeff_pos hdeg hPnn) 0 nτ τ D₁ hD₁ hint
  have hf1 : ∀ v, ‖cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ v‖ ≤ 1 := cfprm_cyl_norm_le _ hΦ
  obtain ⟨B, hB1, hB⟩ := cfprm_totient_bound P hM₀ (cfprmNβ_pos hP)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  refine ⟨M₀, hM₀, min ε₁ (ζ / κ), c₂, min η ηc,
    (4 + 3 * K ^ 2 * B) * K + |Cc| + 3 * K ^ 2 * B,
    lt_min hε₁ (div_pos hζ hκ), hc₂, lt_min hη hηc, R₀, ?_⟩
  intro X hX R hR₀ hRX b m₁ m₂ hm₁ hm₂
  obtain ⟨L, ℛ, E, Ix, I, δ, hLκ, hℛ, hrep, hlin, hδ0, havg, hgrow⟩ := hR R hR₀
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hlogX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX1
  have hRX1 : (R : ℝ) ≤ ε₁ * Real.logb β X :=
    hRX.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogX)
  have hL : (L : ℝ) ≤ ζ * Real.logb β X := by
    have h1 : (R : ℝ) ≤ ζ / κ * Real.logb β X :=
      hRX.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogX)
    calc (L : ℝ) ≤ κ * R := hLκ
      _ ≤ κ * (ζ / κ * Real.logb β X) := mul_le_mul_of_nonneg_left h1 hκ.le
      _ = ζ * Real.logb β X := by field_simp
  obtain ⟨hfail, m, lam, ιs, hlam0, hlamsum, horb⟩ := hgrow X hX hRX1 b m₁ m₂ hm₁ hm₂
  have hM : 1 ≤ cfprmM M₀ (cfprmNβ β) R := cfprmM_pos hM₀ (cfprmNβ_pos hP) R
  -- the calibration at every class
  have hcal : ∀ (ι : Ix) (r : ZMod (cfprmM M₀ (cfprmNβ β) R)),
      ‖cfprmMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) (cfprmM M₀ (cfprmNβ β) R) r -
        I ι r‖ ≤ 3 * (K * δ r) := fun ι r =>
    cfprm_calibration (hCmp β hP hnon) hβ hc Nm Fr τ hD₁ hint hf1 hM r (hmeans _ hM r) L ℛ hℛ E hrep
      (I ι r) (δ r) K (hlin ι r)
  -- the error terms
  set err := cfprmErr β K c₂ η X R with herr
  set Y := X * Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) with hY
  set Z := X ^ (1 - min η ηc) with hZ
  have hβR0 : 0 ≤ β ^ (-(c₂ * (R : ℝ))) := Real.rpow_nonneg (by linarith) _
  have hβR1 : β ^ (-(c₂ * (R : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hβ.le
      (by have : (0 : ℝ) ≤ R := Nat.cast_nonneg R; nlinarith)
  have hlog1 := cfprm_one_le_log hX
  have hY0 : 0 ≤ Y := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hXY : X * β ^ (-(c₂ * (R : ℝ))) ≤ Y := by
    rw [hY, mul_assoc]
    have : β ^ (-(c₂ * (R : ℝ))) ≤ Real.log (2 * X) * β ^ (-(c₂ * (R : ℝ))) := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hZη : X ^ (1 - η) ≤ Z :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left η ηc])
  have hZc : X ^ (1 - ηc) ≤ Z :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right η ηc])
  have herr0 : 0 ≤ err := by rw [herr, cfprmErr]; positivity
  have herrle : err ≤ K * (Y + Z) := by
    rw [herr, cfprmErr]; exact mul_le_mul_of_nonneg_left (by linarith) hK
  -- (1) the cylinder against the central output, off the lower failure set
  have h1 : ‖cfprmSum (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P b m₁ m₂ -
      ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
        cfcmpF c Nm ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ))‖ ≤ 2 * err := by
    unfold cfprmSum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans
      (le_of_eq_of_le (Finset.mul_sum _ _ _).symm (mul_le_mul_of_nonneg_left hfail
        (by norm_num))))
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.1 hn).1
    have hnn : 0 ≤ intEval P n + (b : ℤ) := by
      have := cfprm_intEval_nonneg hPnn hn1; omega
    have hv : (((intEval P n + b).toNat : ℕ) : ℝ) = ((intEval P n + b : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ]
    by_cases hvE : (intEval P n + b).toNat ∈ E
    · have : cfprmIndR E (intEval P n + b).toNat = 1 := by unfold cfprmIndR; simp [hvE]
      rw [this, mul_one, mul_comm 2]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hΛ
      have h3 : ‖cfcmpF c Nm ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ))‖ ≤ 1 := by
        unfold cfcmpF; exact hℛ _ _ _
      linarith [hf1 (intEval P n + b).toNat]
    · rw [hrep _ hvE, hv, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hΛ (cfprm_indR_nonneg E _))
  -- (2) the centred comparison with weight `Λ`
  have h2 : ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
        cfcmpF c Nm ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) -
      ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
        cfcmpOrb c Fr ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ))‖ ≤ |Cc| * Z := by
    have hb := hCc X hX ArithmeticWeight.vonMangoldt
      (ProgressionCut.mk (m₁ : ℝ) (m₂ : ℝ) 0 1 le_rfl)
      (show (1 : ℝ) ≤ (m₁ : ℝ) by exact_mod_cast hm₁) hm₂ L hL b ℛ hℛ 0 (by simp)
    rw [cfprm_cut_Icc hm₁ hm₂] at hb
    have hs : ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpF c Nm ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) -
        ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpOrb c Fr ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) =
        ∑ n ∈ Finset.Icc m₁ m₂, ((ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
          cfcmpSummand c Fr ℛ τ D₁ L P b 0 n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [ArithmeticWeight.value, cfcmpSummand, cfcmpDiff, eR, mul_sub]
    rw [hs]
    refine hb.trans ?_
    calc Cc * X ^ (1 - ηc) ≤ |Cc| * X ^ (1 - ηc) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cc| * Z := mul_le_mul_of_nonneg_left hZc (abs_nonneg _)
  -- (4) calibration averaged over reduced classes
  have h4 := cfprm_lam_le lam hlam0 (fun k =>
    ((Nat.totient (cfprmT P M₀ (cfprmNβ β) R) : ℕ) : ℂ)⁻¹ *
      ∑ u ∈ (Finset.range (cfprmT P M₀ (cfprmNβ β) R)).filter
          (fun u => Nat.Coprime u (cfprmT P M₀ (cfprmNβ β) R)),
        I (ιs k) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R)))
    (cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀
    (cfprmNβ β) R b) (3 * K * (B * (K * β ^ (-(c₂ * (R : ℝ)))))) fun k => by
      unfold cfprmCR
      refine (cfprm_class_avg_le _ _ _ _ (fun u => 3 * (K * δ ((intEval P u + b : ℤ) :
        ZMod (cfprmM M₀ (cfprmNβ β) R)))) fun u _ => ?_).trans ?_
      · rw [norm_sub_rev]; exact hcal _ _
      · calc _ = 3 * K * (((Nat.totient (cfprmT P M₀ (cfprmNβ β) R) : ℕ) : ℝ)⁻¹ *
              ∑ u ∈ (Finset.range (cfprmT P M₀ (cfprmNβ β) R)).filter
                (fun u => Nat.Coprime u (cfprmT P M₀ (cfprmNβ β) R)),
              δ ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R))) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ((cfprm_reduced_avg (cfprmT_pos P hM₀
                (cfprmNβ_pos hP) R) (hB R) _ fun u => hδ0 _).trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (havg b) hB0
  -- (5) the lengths of the successful high intervals
  have hCR := cfprm_CR_norm_le hf1 hmeans P hM₀ (cfprmNβ_pos hP) R b
  have h5 : ‖(((∑ k, lam k : ℝ) : ℂ) - ((Finset.Icc m₁ m₂).card : ℂ)) *
      cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) R b‖ ≤ err := by
    rw [norm_mul]
    have : ‖((∑ k, lam k : ℝ) : ℂ) - ((Finset.Icc m₁ m₂).card : ℂ)‖ ≤ err := by
      have e : ((∑ k, lam k : ℝ) : ℂ) - ((Finset.Icc m₁ m₂).card : ℂ) =
          (((∑ k, lam k) - ((Finset.Icc m₁ m₂).card : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact hlamsum
    calc _ ≤ err * 1 := mul_le_mul this hCR (norm_nonneg _) herr0
      _ = err := mul_one _
  -- the total length
  have hcard : ((Finset.Icc m₁ m₂).card : ℝ) ≤ X := by
    rw [Nat.card_Icc]
    have : m₂ + 1 - m₁ ≤ m₂ := by omega
    exact le_trans (by exact_mod_cast this) hm₂
  have hlamS : (∑ k, lam k) ≤ X + err := by
    have := (abs_le.1 hlamsum).2; linarith
  have hlam4 : (∑ k, lam k) * (3 * K * (B * (K * β ^ (-(c₂ * (R : ℝ)))))) ≤
      3 * K ^ 2 * B * Y + 3 * K ^ 2 * B * err := by
    have hD0 : 0 ≤ 3 * K * (B * (K * β ^ (-(c₂ * (R : ℝ))))) := by positivity
    calc (∑ k, lam k) * (3 * K * (B * (K * β ^ (-(c₂ * (R : ℝ))))))
        ≤ (X + err) * (3 * K * (B * (K * β ^ (-(c₂ * (R : ℝ)))))) :=
          mul_le_mul_of_nonneg_right hlamS hD0
      _ = 3 * K ^ 2 * B * (X * β ^ (-(c₂ * (R : ℝ)))) +
            3 * K ^ 2 * B * (β ^ (-(c₂ * (R : ℝ))) * err) := by ring
      _ ≤ 3 * K ^ 2 * B * Y + 3 * K ^ 2 * B * (1 * err) := by
          gcongr
      _ = 3 * K ^ 2 * B * Y + 3 * K ^ 2 * B * err := by ring
  -- assembly
  have hsplit : cfprmSum (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P b m₁ m₂ -
      ((Finset.Icc m₁ m₂).card : ℂ) *
        cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) R b =
      (cfprmSum (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P b m₁ m₂ -
        ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpF c Nm ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ))) +
      (∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpF c Nm ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) -
        ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpOrb c Fr ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ))) +
      (∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpOrb c Fr ℛ τ D₁ L (((intEval P n + b : ℤ) : ℝ)) -
        ∑ k, (lam k : ℂ) * (((Nat.totient (cfprmT P M₀ (cfprmNβ β) R) : ℕ) : ℂ)⁻¹ *
          ∑ u ∈ (Finset.range (cfprmT P M₀ (cfprmNβ β) R)).filter
              (fun u => Nat.Coprime u (cfprmT P M₀ (cfprmNβ β) R)),
            I (ιs k) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R)))) +
      (∑ k, (lam k : ℂ) * (((Nat.totient (cfprmT P M₀ (cfprmNβ β) R) : ℕ) : ℂ)⁻¹ *
          ∑ u ∈ (Finset.range (cfprmT P M₀ (cfprmNβ β) R)).filter
              (fun u => Nat.Coprime u (cfprmT P M₀ (cfprmNβ β) R)),
            I (ιs k) ((intEval P u + b : ℤ) : ZMod (cfprmM M₀ (cfprmNβ β) R))) -
        ((∑ k, lam k : ℝ) : ℂ) *
          cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) R b) +
      (((∑ k, lam k : ℝ) : ℂ) - ((Finset.Icc m₁ m₂).card : ℂ)) *
        cfprmCR (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) R b := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add le_rfl h5).trans ?_
  refine (add_le_add norm_add₄_le le_rfl).trans ?_
  have hfin : 2 * err + |Cc| * Z + err + (3 * K ^ 2 * B * Y + 3 * K ^ 2 * B * err) + err ≤
      ((4 + 3 * K ^ 2 * B) * K + |Cc| + 3 * K ^ 2 * B) * (Y + Z) := by
    have e1 : (4 + 3 * K ^ 2 * B) * err ≤ (4 + 3 * K ^ 2 * B) * (K * (Y + Z)) :=
      mul_le_mul_of_nonneg_left herrle (by positivity)
    have e2 : 0 ≤ |Cc| * Y := mul_nonneg (abs_nonneg _) hY0
    have e3 : 0 ≤ 3 * K ^ 2 * B * Z := by positivity
    nlinarith
  linarith [h1, h2, horb, h4.trans hlam4]

/-- Paper: c:finite-state-primes (proof, the growing scale), with the centred comparison
assumed for every algebraic integer; a special case of `cfprmLevelHyp_of_terminal_pisot`. -/
theorem cfprmLevelHyp_of_terminal
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], CFCmpStatement β) (hT : CFPrmTerminalHyp) :
    CFPrmLevelHyp :=
  cfprmLevelHyp_of_terminal_pisot (fun β _ _ _ => hCmp β) hT

/-- Paper: c:finite-state-primes, case 1 (fixed automaton on the genuine nonnegative greedy
digits of `v/c`): all assertions of the theorem, from Dirichlet GRH, the centred comparison
(Proposition `c:finite-state-comparison`) and the terminal input `CFPrmTerminalHyp`. -/
theorem finiteStatePrimesCase1_of_terminal
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], CFCmpStatement β) (hT : CFPrmTerminalHyp) :
    FiniteStatePrimesCase1 :=
  finiteStatePrimesCase1_of_level hGRH (cfprmLevelHyp_of_terminal hCmp hT)

/-- Paper: c:finite-state-primes, case 1, with the centred comparison
(Proposition `c:finite-state-comparison`) required only for nonintegral Pisot bases, as in the
paper's standing assumption; this is the form `cfcmp_comparison` supplies. -/
theorem finiteStatePrimesCase1_of_terminal_pisot
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFCmpStatement β)
    (hT : CFPrmTerminalHyp) : FiniteStatePrimesCase1 :=
  finiteStatePrimesCase1_of_level hGRH (cfprmLevelHyp_of_terminal_pisot hCmp hT)

end GelfondSarnak.PisotNumeration
