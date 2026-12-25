import GelfondSarnak.PisotNumeration.CFPrmTail
import GelfondSarnak.PisotNumeration.CPrimMeans
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Assembly of Theorem `c:finite-state-primes`, case 1, from the level estimate

Paper, Theorem `c:finite-state-primes`, case 1. The terminal part of the proof (Section
`c:terminal`, the comparison `c:finite-state-comparison` with `h = 1` and `h = Λ`, the
calibrations (c:terminal-calibration), (c:averaged-calibration), (c:prime-terminal-limsup), the
cut shifts and the growing scale `H ≍ X^ε`) is collected in the level estimate
`CFPrmLevelEstimate` for the cylinder sequences of case 1 (`CFPrmLevelHyp`). This file proves

* `finiteStatePrimesCyl_of_level`: `CFPrmLevelHyp` and Dirichlet GRH give the cylinder part
  `FiniteStatePrimesCylCase1` (limit `C(b)`, uniform convergence, unit base, power estimate,
  normalized prime averages, continuous extension to `X_a`);
* `finiteStatePrimesCont_of_cyl`: the cylinder part gives the continuous part
  `FiniteStatePrimesContCase1` by uniform cylinder approximation ("since normalized positive
  prime mass is bounded"), and the constant-`P` clause of master:C (iii);
* `finiteStatePrimesMeans_holds`: the progression-mean clause, from Lemma `c:primitive-means`
  (`primitive_progression_means`);
* `finiteStatePrimesCase1_of_level`: the conjunction.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata

/-- Paper, proof of c:finite-state-primes: the level estimate for every cylinder sequence of
case 1 (the terminal part of the proof), with the modulus `M_R = M₀N_β^R`. -/
def CFPrmLevelHyp : Prop :=
  ∀ β : ℝ, IsPisot β → (∀ m : ℤ, β ≠ m) →
  ∀ c : Fld β, 0 < (c : ℝ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (dir : CReadDir) (z : Option ℂ),
  ∀ (h : ℕ) (Φ : (Fin h → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ 1) →
  (∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M,
    HasProgressionMean (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) M r) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
  ∃ M₀ : ℕ, 0 < M₀ ∧
    CFPrmLevelEstimate β (cfprmCyl (creadSeq β (c : ℝ) A o dir z) Φ) P M₀ (cfprmNβ β)

theorem cfprmNβ_pos {β : ℝ} (hP : IsPisot β) : 1 ≤ cfprmNβ β := by
  unfold cfprmNβ
  refine Int.natAbs_pos.2 fun h => ?_
  have hβ0 : β ≠ 0 := by have := hP.2.1; positivity
  have hint : IsIntegral ℚ β := hP.1.tower_top
  have h2 := minpoly.coeff_zero_ne_zero (A := ℚ) hint hβ0
  apply h2
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hP.1, Polynomial.coeff_map, h]
  simp

/-- Paper: c:finite-state-primes, case 1, the cylinder part, from the level estimate and
Dirichlet GRH. -/
theorem finiteStatePrimesCyl_of_level
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hLev : CFPrmLevelHyp) :
    FiniteStatePrimesCylCase1 := by
  intro β hP hβ c hc S _ _ A o dir z h Φ hΦ hmeans P hPint hdeg hPnn
  obtain ⟨M₀, hM₀, hL⟩ := hLev β hP hβ c hc S A o dir z h Φ hΦ hmeans P hPint hdeg hPnn
  exact ⟨M₀, hM₀, cfprm_cyl_of_level hGRH hP.2.1 (cfprm_creadSeq_finite _ A o dir z) hΦ hmeans
    hPnn hM₀ (cfprmNβ_pos hP) hL⟩

/-! ### Continuous observables -/

theorem cfprm_primeCount_pos {X : ℝ} (hX : 2 ≤ X) :
    0 < ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card := by
  refine Finset.card_pos.2 ⟨2, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by norm_num, ?_⟩,
    Nat.prime_two⟩⟩
  exact Nat.le_floor (by exact_mod_cast hX)

/-- Prime averages of functions within `δ` of each other are within `δ`. -/
theorem cfprm_primeAvg_sub_le {g g' : ℕ → ℂ} {X δ : ℝ} (hX : 2 ≤ X)
    (h : ∀ p, ‖g p - g' p‖ ≤ δ) : ‖cfprmPrimeAvg g X - cfprmPrimeAvg g' X‖ ≤ δ := by
  have hπ := cfprm_primeCount_pos hX
  set s := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hπr : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hπ
  unfold cfprmPrimeAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ p ∈ s, (g p - g' p)‖ ≤ s.card * δ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ s, ‖g p - g' p‖ ≤ ∑ _p ∈ s, δ := Finset.sum_le_sum fun p _ => h p
      _ = s.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ)⁻¹ * ‖∑ p ∈ s, (g p - g' p)‖ ≤ (s.card : ℝ)⁻¹ * (s.card * δ) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = δ := by field_simp

theorem cfprm_primeAvg_smul (κ : ℂ) (g : ℕ → ℂ) (X : ℝ) :
    cfprmPrimeAvg (fun p => κ * g p) X = κ * cfprmPrimeAvg g X := by
  unfold cfprmPrimeAvg
  rw [← Finset.mul_sum]; ring

theorem cfprm_primeAvg_const {g : ℕ → ℂ} {κ : ℂ} {X : ℝ} (hX : 2 ≤ X)
    (h : ∀ p, 1 ≤ p → g p = κ) : cfprmPrimeAvg g X = κ := by
  have hπ := cfprm_primeCount_pos hX
  unfold cfprmPrimeAvg
  rw [Finset.sum_congr rfl fun p hp => h p (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1,
    Finset.sum_const, nsmul_eq_mul]
  have : (((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  field_simp

/-- Paper: c:finite-state-primes ("Uniform cylinder approximation extends the qualitative
claim since normalized positive prime mass is bounded") and master:C (iii) for a constant `P`:
the continuous part follows from the cylinder part. -/
theorem finiteStatePrimesCont_of_cyl (hCyl : FiniteStatePrimesCylCase1) :
    FiniteStatePrimesContCase1 := by
  intro β hP hβ c hc S _ _ A o dir z hmeans P hPint hPnn F hF
  set a := creadSeq β (c : ℝ) A o dir z with ha_def
  have ha : (Set.range a).Finite := cfprm_creadSeq_finite _ A o dir z
  set Xa := cfprmClosure a
  have hmaps : ∀ m, Set.MapsTo (cfprmShift m) Xa Xa := fun m x hx => cfprm_shift_mem hx m
  -- the prime averages of `F`
  set AF : ℝ → (ℕ → ℂ) → ℂ := fun X x =>
    cfprmPrimeAvg (fun p => F (cfprmShift (intEval P p).toNat x)) X with hAF
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg | hdeg
  · -- constant `P`
    have hPc : ∀ p, intEval P p = intEval P 1 := by
      intro p
      unfold intEval
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      simp
    refine ⟨fun x => F (cfprmShift (intEval P 1).toNat x),
      hF.comp (cfprm_continuous_shift _).continuousOn (hmaps _), fun _ x _ => rfl,
      fun ε hε => ⟨2, fun X hX x _ => ?_⟩⟩
    rw [cfprm_primeAvg_const hX (fun p _ => by rw [hPc p]), sub_self, norm_zero]
    exact hε.le
  -- nonconstant `P`: uniform cylinder approximation
  obtain ⟨B, hB0, hB⟩ := cfprm_bounded ha hF
  have happrox : ∀ k : ℕ, ∃ (H : ℕ) (Φ : (Fin H → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ B) ∧
      ∀ x ∈ Xa, ‖F x - cfprmObs Φ x‖ ≤ 1 / ((k : ℝ) + 1) :=
    fun k => cfprm_cyl_approx ha hF hB hB0 (by positivity)
  choose Hk Φk hΦkb hΦk using happrox
  have hB1 : (0 : ℝ) < B + 1 := by linarith
  have hB1C : ((B + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB1.ne'
  -- the normalized cylinders
  set Φ' : (k : ℕ) → (Fin (Hk k) → ℂ) → ℂ := fun k u => Φk k u / ((B + 1 : ℝ) : ℂ)
  have hΦ'b : ∀ k u, ‖Φ' k u‖ ≤ 1 := by
    intro k u
    simp only [Φ', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB1]
    rw [div_le_one hB1]; linarith [hΦkb k u]
  have hcyl : ∀ k, ∃ Ψ : (ℕ → ℂ) → ℂ, ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ Xa,
      ‖cfprmPrimeAvg (fun p => cfprmObs (Φ' k) (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
        K * X ^ (-η) := by
    intro k
    obtain ⟨M₀, -, C, -, -, -, -, Ψ, -, -, η, K, hη, hΨ⟩ :=
      hCyl β hP hβ c hc S A o dir z (Hk k) (Φ' k) (hΦ'b k) (fun M hM r => hmeans _ _ M hM r) P
        hPint hdeg hPnn
    exact ⟨Ψ, η, K, hη, fun X hX x hx => (hΨ X hX x hx).1⟩
  choose Ψk ηk Kk hηk hΨk using hcyl
  -- `|A^F_X(x) − (B+1)Ψ_k(x)| ≤ 1/(k+1) + (B+1)K_k X^{−η_k}`
  have hcomp : ∀ k, ∀ X : ℝ, 2 ≤ X → ∀ x ∈ Xa,
      ‖AF X x - ((B + 1 : ℝ) : ℂ) * Ψk k x‖ ≤ 1 / ((k : ℝ) + 1) + (B + 1) * (Kk k * X ^ (-ηk k)) := by
    intro k X hX x hx
    have h1 : ‖AF X x - cfprmPrimeAvg (fun p => ((B + 1 : ℝ) : ℂ) *
        cfprmObs (Φ' k) (cfprmShift (intEval P p).toNat x)) X‖ ≤ 1 / ((k : ℝ) + 1) := by
      refine cfprm_primeAvg_sub_le hX fun p => ?_
      have e : ((B + 1 : ℝ) : ℂ) * cfprmObs (Φ' k) (cfprmShift (intEval P p).toNat x) =
          cfprmObs (Φk k) (cfprmShift (intEval P p).toNat x) := by
        simp only [cfprmObs, Φ']; field_simp
      rw [e]
      exact hΦk k _ (hmaps _ hx)
    rw [cfprm_primeAvg_smul] at h1
    have h2 := hΨk k X hX x hx
    calc ‖AF X x - ((B + 1 : ℝ) : ℂ) * Ψk k x‖
        = ‖(AF X x - ((B + 1 : ℝ) : ℂ) * cfprmPrimeAvg (fun p =>
            cfprmObs (Φ' k) (cfprmShift (intEval P p).toNat x)) X) +
          ((B + 1 : ℝ) : ℂ) * (cfprmPrimeAvg (fun p =>
            cfprmObs (Φ' k) (cfprmShift (intEval P p).toNat x)) X - Ψk k x)‖ := by ring_nf
      _ ≤ _ := by
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB1]
          exact mul_le_mul_of_nonneg_left h2 hB1.le
  -- uniform Cauchy property of `A^F`
  have hUC : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X X' : ℝ, X₀ ≤ X → X₀ ≤ X' →
      ∀ x ∈ Xa, ‖AF X x - AF X' x‖ ≤ ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
    have hk1 : 1 / ((k : ℝ) + 1) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 4 / ε < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hε] at this; linarith
    have ht : Tendsto (fun X : ℝ => (B + 1) * (Kk k * X ^ (-ηk k))) atTop (𝓝 ((B + 1) * (Kk k * 0))) :=
      ((tendsto_rpow_neg_atTop (hηk k)).const_mul _).const_mul _
    simp only [mul_zero] at ht
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
    refine ⟨max X₁ 2, le_max_right _ _, fun X X' hX hX' x hx => ?_⟩
    have h1 := hcomp k X (le_trans (le_max_right _ _) hX) x hx
    have h2 := hcomp k X' (le_trans (le_max_right _ _) hX') x hx
    have h3 := hX₁ X (le_trans (le_max_left _ _) hX)
    have h4 := hX₁ X' (le_trans (le_max_left _ _) hX')
    calc ‖AF X x - AF X' x‖ = ‖(AF X x - ((B + 1 : ℝ) : ℂ) * Ψk k x) -
          (AF X' x - ((B + 1 : ℝ) : ℂ) * Ψk k x)‖ := by ring_nf
      _ ≤ ‖AF X x - ((B + 1 : ℝ) : ℂ) * Ψk k x‖ + ‖AF X' x - ((B + 1 : ℝ) : ℂ) * Ψk k x‖ :=
          norm_sub_le _ _
      _ ≤ ε := by linarith
  -- the limit along the integers
  set u : ℕ → (ℕ → ℂ) → ℂ := fun n x => AF (n : ℝ) x
  have hcauchy : ∀ x ∈ Xa, CauchySeq fun n => u n x := by
    intro x hx
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨X₀, -, hX₀⟩ := hUC (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge X₀
    refine ⟨N₀, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hX₀ _ _ (le_trans hN₀ (by exact_mod_cast hn)) hN₀ x hx)
      (half_lt_self hε)
  set Ψ : (ℕ → ℂ) → ℂ := fun x => limUnder atTop fun n => u n x
  have hlim : ∀ x ∈ Xa, Tendsto (fun n => u n x) atTop (𝓝 (Ψ x)) := fun x hx =>
    (hcauchy x hx).tendsto_limUnder
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ x ∈ Xa,
      ‖AF X x - Ψ x‖ ≤ ε := by
    intro ε hε
    obtain ⟨X₀, hX₀2, hX₀⟩ := hUC ε hε
    refine ⟨X₀, hX₀2, fun X hX x hx => ?_⟩
    have ht : Tendsto (fun n => ‖AF X x - u n x‖) atTop (𝓝 ‖AF X x - Ψ x‖) :=
      ((hlim x hx).const_sub _).norm
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge X₀
    refine le_of_tendsto ht (eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
    exact hX₀ _ _ hX (le_trans hN₀ (by exact_mod_cast hn)) x hx
  have hucont : ∀ n, ContinuousOn (u n) Xa := by
    intro n
    simp only [u, hAF, cfprmPrimeAvg]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ => ?_)
    exact hF.comp (cfprm_continuous_shift _).continuousOn (hmaps _)
  have hunif : TendstoUniformlyOn u Ψ atTop Xa := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨X₀, -, hX₀⟩ := hclose (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge X₀
    filter_upwards [eventually_ge_atTop N₀] with n hn x hx
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hX₀ _ (le_trans hN₀ (by exact_mod_cast hn)) x hx) (half_lt_self hε)
  refine ⟨Ψ, hunif.continuousOn (Frequently.of_forall hucont), fun h0 => absurd h0 hdeg.ne',
    fun ε hε => ?_⟩
  obtain ⟨X₀, -, hX₀⟩ := hclose ε hε
  exact ⟨X₀, fun X hX x hx => hX₀ X hX x hx⟩

/-- Paper: c:finite-state-primes, last sentence, from Lemma `c:primitive-means`:
the progression-mean assumption holds for word-morphism images of points of primitive
substitution subshifts. -/
theorem finiteStatePrimesMeans_holds : FiniteStatePrimesMeansCase1 := by
  intro β _ _ c _ S _ _ A o dir z 𝒜 _ _ τ hτ π hπ v hv hout h Φ M hM r
  exact ((primitive_progression_means 𝒜 ℂ τ hτ π hπ v hv).2.2 _ hout h Φ M hM).1 r

/-- Paper: c:finite-state-primes, case 1 (all clauses), from the level estimate and Dirichlet
GRH. -/
theorem finiteStatePrimesCase1_of_level
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) (hLev : CFPrmLevelHyp) :
    FiniteStatePrimesCase1 :=
  ⟨finiteStatePrimesCyl_of_level hGRH hLev,
    finiteStatePrimesCont_of_cyl (finiteStatePrimesCyl_of_level hGRH hLev),
    finiteStatePrimesMeans_holds⟩

end GelfondSarnak.PisotNumeration
