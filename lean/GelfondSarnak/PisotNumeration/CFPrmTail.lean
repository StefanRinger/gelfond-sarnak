import GelfondSarnak.PisotNumeration.CFPrmPower
import GelfondSarnak.PisotNumeration.CFPrmPrimeAvg
import GelfondSarnak.PisotNumeration.CFPrmOrbit

/-!
# The cylinder conclusions from the level estimate

Paper, proof of Theorem `c:finite-state-primes`, from "Comparing two `R` against the full
dyadic sample …" to "… giving a continuous uniform limit there", for one cylinder sequence
`a₀ = cfprmCyl a Φ` of a finitely-valued `a`: from the level estimate `CFPrmLevelEstimate` and
Dirichlet GRH (modulus-one prime number theorem) we obtain the limit `C(b)`, its uniform
convergence, the unit-base remark, the power estimate, the normalized prime averages and the
continuous extension to `X_a` (`cfprm_cyl_of_level`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Automata GelfondSarnak.Arithmetic

theorem cfprm_cyl_norm_le (a : ℕ → ℂ) {h : ℕ} {Φ : (Fin h → ℂ) → ℂ} (hΦ : ∀ u, ‖Φ u‖ ≤ 1)
    (v : ℕ) : ‖cfprmCyl a Φ v‖ ≤ 1 := hΦ _

theorem cfprm_intEval_nonneg {P : Polynomial ℚ} (hP : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ intEval P n :=
  Int.floor_nonneg.2 (hP n hn)

/-- `F(T^{P(n)} T^b a) = a₀(P(n) + b)` for `n ≥ 1`. -/
theorem cfprm_obs_shift (a : ℕ → ℂ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {P : Polynomial ℚ}
    (hP : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfprmObs Φ (cfprmShift (intEval P n).toNat (cfprmShift b a)) =
      cfprmCyl a Φ (intEval P n + b).toNat := by
  have h0 := cfprm_intEval_nonneg hP hn
  have e : (intEval P n + b).toNat = b + (intEval P n).toNat := by omega
  unfold cfprmObs cfprmShift cfprmCyl
  rw [e]
  congr 1
  funext j
  rw [Nat.add_assoc]

/-- The prime average of the observable along `T^{P(p)}x` is determined by a finite prefix. -/
theorem cfprm_primeAvg_det {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (P : Polynomial ℚ) (X : ℝ) :
    CFPrmDet (fun x => cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X)
      (∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ((intEval P p).toNat + h) : ℕ) := by
  intro x y hxy
  have hs : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      cfprmObs Φ (cfprmShift (intEval P p).toNat x) =
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        cfprmObs Φ (cfprmShift (intEval P p).toNat y) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ∈ Finset.Icc 1 ⌊X⌋₊ := (Finset.mem_filter.1 hp).1
    have hle : (intEval P p).toNat + h ≤ ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, ((intEval P p).toNat + h) :=
      Finset.single_le_sum (f := fun p => (intEval P p).toNat + h) (fun _ _ => Nat.zero_le _) hp'
    unfold cfprmObs cfprmShift
    congr 1
    funext j
    exact hxy _ (by have := j.2; omega)
  simp only [cfprmPrimeAvg, hs]

/-- The von Mangoldt sum of the observable along `T^{P(n)}x` is determined by a finite prefix. -/
theorem cfprm_sum_det {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) (P : Polynomial ℚ) (m₁ m₂ : ℕ) :
    CFPrmDet (fun x => ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
        cfprmObs Φ (cfprmShift (intEval P n).toNat x))
      (∑ n ∈ Finset.Icc m₁ m₂, ((intEval P n).toNat + h) : ℕ) := by
  intro x y hxy
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle : (intEval P n).toNat + h ≤ ∑ n ∈ Finset.Icc m₁ m₂, ((intEval P n).toNat + h) :=
    Finset.single_le_sum (f := fun n => (intEval P n).toNat + h) (fun _ _ => Nat.zero_le _) hn
  unfold cfprmObs cfprmShift
  congr 2
  funext j
  exact hxy _ (by have := j.2; omega)

theorem cfprm_primeAvg_shift (a : ℕ → ℂ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {P : Polynomial ℚ}
    (hP : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ) (X : ℝ) :
    cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat (cfprmShift b a))) X =
      cfprmPrimeAvg (fun p => cfprmCyl a Φ (intEval P p + b).toNat) X := by
  have hs : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      cfprmObs Φ (cfprmShift (intEval P p).toNat (cfprmShift b a)) =
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, cfprmCyl a Φ (intEval P p + b).toNat :=
    Finset.sum_congr rfl fun p hp =>
      cfprm_obs_shift a Φ hP b (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
  simp only [cfprmPrimeAvg, hs]

theorem cfprm_sum_shift (a : ℕ → ℂ) {h : ℕ} (Φ : (Fin h → ℂ) → ℂ) {P : Polynomial ℚ}
    (hP : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ) {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (m₂ : ℕ) :
    ∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
        cfprmObs Φ (cfprmShift (intEval P n).toNat (cfprmShift b a)) =
      cfprmSum (cfprmCyl a Φ) P b m₁ m₂ := by
  unfold cfprmSum
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cfprm_obs_shift a Φ hP b (le_trans hm₁ (Finset.mem_Icc.1 hn).1)]

/-- Paper, proof of c:finite-state-primes: all cylinder conclusions from the level estimate
(for one cylinder of a finitely-valued sequence) and the modulus-one prime number theorem. -/
theorem cfprm_cyl_of_level (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {β : ℝ} (hβ : 1 < β) {a : ℕ → ℂ} (ha : (Set.range a).Finite) {h : ℕ}
    {Φ : (Fin h → ℂ) → ℂ} (hΦ : ∀ u, ‖Φ u‖ ≤ 1)
    (hmeans : ∀ M : ℕ, 1 ≤ M → ∀ r : ZMod M, HasProgressionMean (cfprmCyl a Φ) M r)
    {P : Polynomial ℚ} (hP : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {M₀ N : ℕ} (hM₀ : 1 ≤ M₀)
    (hN : 1 ≤ N) (hL : CFPrmLevelEstimate β (cfprmCyl a Φ) P M₀ N) :
    ∃ C : ℕ → ℂ,
      TendstoUniformly (fun R b => cfprmCR (cfprmCyl a Φ) P M₀ N R b) C atTop ∧
      (N = 1 → ∀ R b : ℕ, cfprmCR (cfprmCyl a Φ) P M₀ N R b = C b) ∧
      (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖cfprmSum (cfprmCyl a Φ) P b m₁ m₂ - ((Finset.Icc m₁ m₂).card : ℂ) * C b‖ ≤
          K * X ^ (1 - η)) ∧
      (∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
        ‖cfprmPrimeAvg (fun p => cfprmCyl a Φ (intEval P p + b).toNat) X - C b‖ ≤
          K * X ^ (-η)) ∧
      (∃ Ψ : (ℕ → ℂ) → ℂ, ContinuousOn Ψ (cfprmClosure a) ∧
        (∀ b : ℕ, Ψ (cfprmShift b a) = C b) ∧
        ∃ η K : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ x ∈ cfprmClosure a,
          ‖cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) X - Ψ x‖ ≤
              K * X ^ (-η) ∧
          ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
            ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
                cfprmObs Φ (cfprmShift (intEval P n).toNat x) -
              ((Finset.Icc m₁ m₂).card : ℂ) * Ψ x‖ ≤ K * X ^ (1 - η)) := by
  have hf := cfprm_cyl_norm_le a hΦ
  obtain ⟨C, hCb, c, K, hc, hK, R₁, hC⟩ := cfprm_limit hβ hf hmeans hM₀ hN hL
  have hunif := cfprm_tendstoUniformly hβ hc hC
  obtain ⟨η, K₅, hη, hpow⟩ := cfprm_power hβ hf hL hCb hc hC
  obtain ⟨η', K', hη', hpa⟩ := cfprm_primeAvg_of hGRH η K₅ hη
  -- the prime averages at the shifts
  have hpaB : ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ,
      ‖cfprmPrimeAvg (fun p => cfprmCyl a Φ (intEval P p + b).toNat) X - C b‖ ≤
        K' * X ^ (-η') := by
    intro X hX b
    refine hpa (fun n => cfprmCyl a Φ (intEval P n + b).toNat) (C b) (fun n => hf _) (hCb b)
      (fun N' hN' => ?_) X hX
    have := hpow (N' : ℝ) (by exact_mod_cast hN') b 1 N' le_rfl le_rfl
    simpa [cfprmSum, mangoldtSum] using this
  refine ⟨C, hunif, ?_, ⟨η, K₅, hη, hpow⟩, ⟨η', K', hη', hpaB⟩, ?_⟩
  · rintro rfl
    exact cfprm_unit_eq hunif
  -- the continuous extension
  set G : ℕ → (ℕ → ℂ) → ℂ := fun n x =>
    cfprmPrimeAvg (fun p => cfprmObs Φ (cfprmShift (intEval P p).toNat x)) (max (n : ℝ) 2)
  set ε : ℕ → ℝ := fun n => K' * (max (n : ℝ) 2) ^ (-η')
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => max (n : ℝ) 2) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop hη').comp h1
    simpa [ε] using h2.const_mul K'
  have hGb : ∀ n b, ‖G n (cfprmShift b a) - C b‖ ≤ ε n := by
    intro n b
    simp only [G, ε]
    rw [cfprm_primeAvg_shift a Φ hP b]
    exact hpaB _ (le_max_right _ _) b
  obtain ⟨Ψ, hΨc, hΨs, -, hH⟩ := cfprm_extend ha G _ (fun n => cfprm_primeAvg_det Φ P _) C ε hε hGb
  refine ⟨Ψ, hΨc, hΨs, min η η', max (max K' 0) (max K₅ 0), lt_min hη hη', ?_⟩
  intro X hX x hx
  have hX1 : 1 ≤ X := by linarith
  have hK₁ : K' * X ^ (-η') ≤ max (max K' 0) (max K₅ 0) * X ^ (-min η η') := by
    refine mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hX1 (by have := min_le_right η η'; linarith))
      (by positivity) (by positivity)
  have hK₂ : K₅ * X ^ (1 - η) ≤ max (max K' 0) (max K₅ 0) * X ^ (1 - min η η') := by
    refine mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
      (Real.rpow_le_rpow_of_exponent_le hX1 (by have := min_le_left η η'; linarith))
      (by positivity) (by positivity)
  constructor
  · have := hH _ _ (cfprm_primeAvg_det Φ P X) 1 (K' * X ^ (-η')) (fun b => by
      rw [one_mul, cfprm_primeAvg_shift a Φ hP b]; exact hpaB X hX b) x hx
    rw [one_mul] at this
    exact le_trans this hK₁
  · intro m₁ m₂ hm₁ hm₂
    have := hH _ _ (cfprm_sum_det Φ P m₁ m₂) ((Finset.Icc m₁ m₂).card : ℂ) (K₅ * X ^ (1 - η))
      (fun b => by
        show ‖∑ n ∈ Finset.Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfprmObs Φ (cfprmShift (intEval P n).toNat (cfprmShift b a)) - _‖ ≤ _
        rw [cfprm_sum_shift a Φ hP b hm₁]
        exact hpow X hX b m₁ m₂ hm₁ hm₂) x hx
    exact le_trans this hK₂

end GelfondSarnak.PisotNumeration
