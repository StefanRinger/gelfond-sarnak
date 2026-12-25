import GelfondSarnak.PisotNumeration.CFPrmLevel
import GelfondSarnak.PisotNumeration.CFPrVStmt

/-!
# The level estimate and the cylinder part with a uniform modulus constant

Paper, Theorem `c:finite-state-primes`, proof ("For a rate take `H ≍ X^ε`"). The level
estimate `CFPrmLevelEstimate` at the moduli `M_R = M₀N_β^R` follows, for one cylinder and one
polynomial, from the centred comparison (Proposition `c:finite-state-comparison`,
`CFCmpStatement`) and the terminal data `CFPrVTermData … M₀` *for the same* `M₀`
(`cfprv_level_of_data`; the argument of `cfprmLevelHyp_of_terminal_pisot`, `CFPrmLevel.lean`,
with `M₀` an input instead of an output). Hence

* `cfprvLevelHyp_of_terminal_pisot`: `CFPrmTerminalHypUnif → CFPrmLevelHypUnif`;
* `finiteStatePrimesCylUnif_of_level`: with Dirichlet GRH, `CFPrmLevelHypUnif` gives the
  uniform cylinder part `FiniteStatePrimesCylCase1Unif` (`cfprm_cyl_of_level` takes `M₀` as an
  input and is reused directly).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- Paper: c:finite-state-primes (proof, the growing scale), for one cylinder `Φ`, one
polynomial `P` and a given modulus constant `M₀`: the level estimate at the moduli
`M_R = M₀N_β^R` follows from the centred comparison (`CFCmpStatement`, with weight `Λ` and with
weight one along `P(n) = n`) and the terminal data `CFPrVTermData` for the same `M₀`. -/
theorem cfprv_level_of_data
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFCmpStatement β)
    {β : ℝ} [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hnon : ∀ m : ℤ, β ≠ m)
    {c : Fld β} (hc : 0 < (c : ℝ)) {S : Type} [Fintype S] [DecidableEq S]
    (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir) (z : Option ℂ)
    {h : ℕ} {Φ : (Fin h → ℂ) → ℂ} (hΦ : ∀ u, ‖Φ u‖ ≤ 1)
    (hmeans : ∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M,
      HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r)
    {P : Polynomial ℚ} (hPint : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hPnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hD : CFPrVTermData β c A o dir z Φ P M₀) :
    CFPrmLevelEstimate β (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨Q, _, _, Nm, Fr, nτ, τ, D₁, hD₁, hint, ε₁, c₂, η, K, κ, hε₁, hc₂, hη, hκ,
    hK, R₀, hR⟩ := hD
  obtain ⟨ζ, ηc, Cc, hζ, hηc, hCc⟩ := hCmp β hP hnon c hc Q Nm Fr P hPint hdeg
    (cfprm_leadingCoeff_pos hdeg hPnn) 0 nτ τ D₁ hD₁ hint
  have hf1 : ∀ v, ‖cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ v‖ ≤ 1 := cfprm_cyl_norm_le _ hΦ
  obtain ⟨B, hB1, hB⟩ := cfprm_totient_bound P hM₀ (cfprmNβ_pos hP)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  refine ⟨min ε₁ (ζ / κ), c₂, min η ηc,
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

/-- Paper: c:finite-state-primes (proof, the growing scale), uniform form: the terminal input
with `M₀` chosen before the cylinder and the polynomial gives the level estimate with the same
`M₀`. -/
theorem cfprvLevelHyp_of_terminal_pisot
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFCmpStatement β)
    (hT : CFPrmTerminalHypUnif) : CFPrmLevelHypUnif := by
  intro β hP hnon c hc S _ _ A o dir z
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  obtain ⟨M₀, hM₀, hT'⟩ := hT β hP hnon c hc S A o dir z
  exact ⟨M₀, hM₀, fun h Φ hΦ hmeans P hPint hdeg hPnn =>
    cfprv_level_of_data hCmp hP hnon hc A o dir z hΦ hmeans hPint hdeg hPnn hM₀
      (hT' h Φ hΦ P hPint hdeg hPnn)⟩

/-- Paper: c:finite-state-primes, case 1, the cylinder part with the uniform modulus constant
`M₀`, from the uniform level estimate and Dirichlet GRH. -/
theorem finiteStatePrimesCylUnif_of_level
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hLev : CFPrmLevelHypUnif) :
    FiniteStatePrimesCylCase1Unif := by
  intro β hP hβ c hc S _ _ A o dir z
  obtain ⟨M₀, hM₀, hL⟩ := hLev β hP hβ c hc S A o dir z
  exact ⟨M₀, hM₀, fun h Φ hΦ hmeans P hPint hdeg hPnn =>
    cfprm_cyl_of_level hGRH hP.2.1 (cfprm_creadSeq_finite _ A o dir z) hΦ hmeans hPnn hM₀
      (cfprmNβ_pos hP) (hL h Φ hΦ hmeans P hPint hdeg hPnn)⟩

end GelfondSarnak.PisotNumeration
