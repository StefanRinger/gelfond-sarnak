import GelfondSarnak.PisotNumeration.CFOrbConst
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The choice of the marker size `w` and elementary bounds

Paper, proof of Theorem `c:finite-state-orbit`: "smooth the table at `H ≍ X^ε` … Choose `ε`
small enough … to ensure `L ≤ ζ log_β X`, and to make every failure and smoothing error a power
saving."

* `cfOrb_w_choice`: `w = ⌊ε log_β X⌋` gives `X^{ε/2} ≤ β^w ≤ X^ε` and `w ≥ w₀` for large `X`;
* `cfOrb_upgrade`: a power bound for large `X` extends to all `X ≥ 2` when the quantity is at
  most `X`;
* `cfOrb_signed_norm_le`: `|μ(n)|, |λ(n)| ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Targets

/-- `|μ(n)| ≤ 1` and `|λ(n)| ≤ 1`. -/
theorem cfOrb_signed_norm_le {u : ArithmeticWeight} (hu : u = .moebius ∨ u = .liouville)
    (n : ℕ) : ‖(u.value n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases hu with rfl | rfl
  · simp only [ArithmeticWeight.value]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp only [ArithmeticWeight.value]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ArithmeticFunction.liouville_apply hn]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]

/-- The choice `w = ⌊ε log_β X⌋`: for large `X`, `w ≥ w₀`, `X^{ε/2} ≤ β^w ≤ X^ε` and
`w ≤ ε log_β X`. -/
theorem cfOrb_w_choice {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε : 0 < ε) (w₀ : ℕ) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
      w₀ ≤ ⌊ε * Real.logb β X⌋₊ ∧ X ^ (ε / 2) ≤ β ^ ⌊ε * Real.logb β X⌋₊ ∧
        β ^ ⌊ε * Real.logb β X⌋₊ ≤ X ^ ε ∧ (⌊ε * Real.logb β X⌋₊ : ℝ) ≤ ε * Real.logb β X := by
  have hβ0 : 0 < β := by linarith
  set X₁ : ℝ := max 2 (max (β ^ ((w₀ + 1 : ℝ) / ε)) (β ^ (2 / ε)))
  refine ⟨X₁, le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXa : β ^ ((w₀ + 1 : ℝ) / ε) ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXb : β ^ (2 / ε) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hlog0 : 0 ≤ Real.logb β X := Real.logb_nonneg hβ (by linarith)
  have hlogX : β ^ Real.logb β X = X := Real.rpow_logb hβ0 hβ.ne' hX0
  have hlogA : (w₀ + 1 : ℝ) / ε ≤ Real.logb β X := by
    rw [Real.le_logb_iff_rpow_le hβ hX0]; exact hXa
  have hlogB : 2 / ε ≤ Real.logb β X := by
    rw [Real.le_logb_iff_rpow_le hβ hX0]; exact hXb
  set t := ε * Real.logb β X with ht
  have ht0 : 0 ≤ t := mul_nonneg hε.le hlog0
  have hwle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hwgt : t - 1 < ⌊t⌋₊ := by linarith [Nat.lt_floor_add_one t]
  have htA : (w₀ + 1 : ℝ) ≤ t := by
    rw [ht]; have := mul_le_mul_of_nonneg_left hlogA hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have htB : 2 ≤ t := by
    rw [ht]; have := mul_le_mul_of_nonneg_left hlogB hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hpowt : β ^ t = X ^ ε := by
    rw [ht, mul_comm, Real.rpow_mul hβ0.le, hlogX]
  refine ⟨?_, ?_, ?_, hwle⟩
  · have : (w₀ : ℝ) < ⌊t⌋₊ := by linarith
    exact_mod_cast this.le
  · -- `X^{ε/2} = β^{t/2} ≤ β^{t-1} ≤ β^w`
    have h1 : X ^ (ε / 2) = β ^ (t / 2) := by
      rw [ht, show ε * Real.logb β X / 2 = Real.logb β X * (ε / 2) by ring,
        Real.rpow_mul hβ0.le, hlogX]
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hβ.le (by linarith)
  · rw [← hpowt, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hβ.le hwle

/-- A power bound for large `X` extends to all `X ≥ 2` for a quantity bounded by `X`. -/
theorem cfOrb_upgrade {ι : Type} (f : ι → ℝ → ℝ) (hf : ∀ i X, 2 ≤ X → f i X ≤ X)
    {η C X₁ : ℝ} (hη : 0 < η) (h : ∀ i X, X₁ ≤ X → 2 ≤ X → f i X ≤ C * X ^ (1 - η)) :
    ∃ C' : ℝ, ∀ i X, 2 ≤ X → f i X ≤ C' * X ^ (1 - η) := by
  refine ⟨max C (max X₁ 2 ^ η), fun i X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpow : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  by_cases hXX : X₁ ≤ X
  · exact (h i X hXX hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · push Not at hXX
    calc f i X ≤ X := hf i X hX
      _ = X ^ η * X ^ (1 - η) := by
          rw [← Real.rpow_add hX0, add_sub_cancel, Real.rpow_one]
      _ ≤ max X₁ 2 ^ η * X ^ (1 - η) := by
          gcongr
          exact le_max_of_le_left hXX.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow

/-- `X^{1−η'} ≤ X^{1−η}` for `X ≥ 1` and `η ≤ η'`. -/
theorem cfOrb_rpow_mono {X η η' : ℝ} (hX : 1 ≤ X) (h : η ≤ η') :
    X ^ (1 - η') ≤ X ^ (1 - η) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

end GelfondSarnak.PisotNumeration
