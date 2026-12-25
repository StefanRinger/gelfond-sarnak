import GelfondSarnak.Morphic.ProofInputs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic input of `d:mobius` from `LambertDigits`

Paper, proof of Corollary `d:mobius`: Theorem `d:block` applies to `b_N = μ` and `b_N = λ`
because their fixed-lag two-point correlations are `o(N)` (`d:two-point`). In the paper this
comes from OAI Theorem 1.2 with Proposition 18.4, Lemma 18.5 and §18.3. Here it is derived
from the `LambertDigits` fully active correlation bound (`FullyActiveCorrelationBound`, the type of
`LambertDigits.Distribution.theoremAS_fullyActive`): `μ` and `λ` are unit bounded
multiplicative and take the value `-1 = e(1/2)` at every prime, so they are fully active with
`ϑ = 1/2` at every scale, and `‖1/2‖ = 1/2 ≥ λ(X)^{-1/4}/2` once `log log X ≥ 1`. Taking
`ℓ = 1`, `b = 0`, shifts `h` and `0`, `u = X = N` gives
`|∑_{n ≤ N} f(n+h) f(n)| ≤ C N exp(-a √(log log N))`.
-/

set_option autoImplicit false

open Filter Topology ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open LambertDigits.Correlation.Interface

/-- `e(1/2) = -1`. -/
theorem ePhase_half : ePhase (1 / 2) = -1 := by
  unfold ePhase
  rw [show (((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- `‖1/2‖_{ℝ/ℤ} = 1/2`, hence at least `λ^{-1/4}/2` once `λ ≥ 1`. -/
theorem distanceAtLeast_half (X : ℝ) (hX : 1 ≤ lam X) :
    DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) (1 / 2) := by
  intro k
  have h1 : lam X ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)
  have h2 : (1 / 2 : ℝ) ≤ |1 / 2 - (k : ℝ)| := by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_pos (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_neg (by linarith)]; linarith
  nlinarith

/-- `a √(log log X) → ∞`. -/
theorem tendsto_rate (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => a * Real.sqrt (lam (N : ℝ))) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => lam (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact (Real.tendsto_sqrt_atTop.comp h1).const_mul_atTop ha

/-- The correlation sum of `LambertDigits` with `ℓ = 1`, `b = 0`, shifts `h, 0` is the
ordinary sum. -/
theorem progressionCorrelationSum_one (f : ℕ → ℂ) (h N : ℕ) :
    progressionCorrelationSum f f (h : ℤ) 0 0 1 0 N =
      ∑ n ∈ Finset.Icc 1 N, f (n + h) * f n := by
  unfold progressionCorrelationSum
  rw [Finset.filter_true_of_mem (fun n _ => by simp)]
  rw [show Finset.Ioc 0 N = Finset.Icc 1 N from rfl]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  simp only [LambertDigits.Correlation.Interface.extendByZero]
  rw [if_pos (by omega), if_pos (by omega)]
  congr 2

/-- Paper, proof of `d:mobius`, arithmetic input from `LambertDigits`: a unit bounded multiplicative
real function with value `-1` at every prime satisfies `d:two-point`, by the fully active
correlation bound of `LambertDigits` (`theoremAS_fullyActive`). -/
theorem twoPointCondition_of_fullyActive (hFA : FullyActiveCorrelationBound) {f : ℕ → ℂ}
    (hf : UnitBoundedMultiplicative f) (hp : ∀ p : ℕ, p.Prime → f p = -1)
    (hreal : ∀ n, conj (f n) = f n) : TwoPointCondition (fun _ => f) := by
  obtain ⟨a, C, ha, hC, hb⟩ := hFA
  obtain ⟨X₀, hX₀⟩ := hb 1 le_rfl
  intro h hh
  have hrate := tendsto_rate a ha
  -- eventual conditions
  have ev1 : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀
  have ev2 : ∀ᶠ N : ℕ in atTop, 1 ≤ lam (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have ev3 : ∀ᶠ N : ℕ in atTop, (h : ℝ) ≤ Real.exp (a * Real.sqrt (lam (N : ℝ))) :=
    (Real.tendsto_exp_atTop.comp hrate).eventually_ge_atTop (h : ℝ)
  have ev4 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (n + h) * conj (f n)‖ ≤
        C * Real.exp (-(a * Real.sqrt (lam (N : ℝ)))) := by
    filter_upwards [ev1, ev2, ev3, ev4] with N h1 h2 h3 h4
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast h4
    have hfa : FullyActive 1 (N : ℝ) f (1 / 2) := by
      intro p hpr _ _
      rw [hp p hpr, ePhase_half]
    have key := (hX₀ (N : ℝ) h1 f f (1 / 2) hf hf hfa (distanceAtLeast_half _ h2) 0 (h : ℤ) 0 1
      le_rfl (by simpa using Real.one_le_exp (by positivity)) (by exact_mod_cast (by omega : h ≠ 0))
      (by simpa using h3) (by simpa using (Real.exp_pos _).le) (N : ℝ)
      (by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith)
      le_rfl).1
    rw [Nat.floor_natCast, progressionCorrelationSum_one] at key
    simp only [hreal]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    simpa [one_div] using key
  have hlim : Tendsto (fun N : ℕ => C * Real.exp (-(a * Real.sqrt (lam (N : ℝ))))) atTop
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrate).const_mul C
  exact squeeze_zero_norm' hbound hlim

/-- `μ` is unit bounded multiplicative in the sense of `LambertDigits`. -/
theorem unitBoundedMultiplicative_mobius : UnitBoundedMultiplicative mobiusC := by
  refine ⟨fun n => ?_, by simp [mobiusC], fun m n hmn => ?_⟩
  · have h : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    simpa [mobiusC, Complex.norm_intCast] using h
  · simp [mobiusC, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]

/-- `λ` is unit bounded multiplicative in the sense of `LambertDigits`. -/
theorem unitBoundedMultiplicative_liouville : UnitBoundedMultiplicative liouvilleC := by
  refine ⟨fun n => ?_, by simp [liouvilleC, ArithmeticFunction.liouville_apply_one],
    fun m n _ => by simp [liouvilleC, ArithmeticFunction.liouville_apply_mul]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liouvilleC]
  · simp [liouvilleC, ArithmeticFunction.liouville_apply hn.ne']

theorem mobiusC_prime {p : ℕ} (hp : p.Prime) : mobiusC p = -1 := by
  simp [mobiusC, ArithmeticFunction.moebius_apply_prime hp]

theorem liouvilleC_prime {p : ℕ} (hp : p.Prime) : liouvilleC p = -1 := by
  have h₂ : ArithmeticFunction.liouville p = -1 := by
    rw [ArithmeticFunction.liouville_apply hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    norm_num
  simp [liouvilleC, h₂]

/-- Paper, proof of `d:mobius`: `d:two-point` for `b_N = μ`, from `LambertDigits`
(`theoremAS_fullyActive`). -/
theorem twoPointCondition_mobius_of_fullyActive (hFA : FullyActiveCorrelationBound) :
    TwoPointCondition (fun _ => mobiusC) :=
  twoPointCondition_of_fullyActive hFA unitBoundedMultiplicative_mobius
    (fun _ hp => mobiusC_prime hp) (fun n => by simp [mobiusC])

/-- Paper, proof of `d:mobius`: `d:two-point` for `b_N = λ`, from `LambertDigits`
(`theoremAS_fullyActive`). -/
theorem twoPointCondition_liouville_of_fullyActive (hFA : FullyActiveCorrelationBound) :
    TwoPointCondition (fun _ => liouvilleC) :=
  twoPointCondition_of_fullyActive hFA unitBoundedMultiplicative_liouville
    (fun _ hp => liouvilleC_prime hp) (fun _ => map_intCast (starRingEnd ℂ) _)

end
end GelfondSarnak.Morphic
