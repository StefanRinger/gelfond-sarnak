import GelfondSarnak.Local.AffineOriginalPool
import GelfondSarnak.Local.AffineEpsilonBudgets

/-! # The original affine pool at an explicitly supplied epsilon

The outer x interval remains the original floor(N^2), while the inner
t interval is exactly Q(epsilon)^300. The original state, datum, twist
and window function are reused without a rescaling of N or a change of
the original target.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- The two actual original intervals at the specified epsilon. -/
def affinePoolLengthAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) : Fin 2 → ℕ :=
  Fin.cases (localInnerLength fixed epsilon N) (fun _ => localOuterLength N)

/-- Paper: b:sp-formal. Both actual pool intervals are
nonempty at every original N at least one, for the supplied epsilon. -/
theorem affinePoolLengthAtEpsilon_pos {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) {N : ℝ} (hN : 1 ≤ N) (j : Fin 2) :
    0 < affinePoolLengthAtEpsilon fixed epsilon N j := by
  refine Fin.cases ?_ (fun _ => ?_) j
  · unfold affinePoolLengthAtEpsilon localInnerLength localRadix
    simp only [Fin.cases_zero]
    exact pow_pos (pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _) _
  · change 0 < localOuterLength N
    simpa only [localOuterLength, Int.floor_toNat] using
      Nat.floor_pos.mpr (one_le_pow₀ hN (n := 2))

/-- Paper: b:sp-formal, b:sp-iteration. The actual affine pool
at the supplied epsilon is exactly the original x,t double interval mean. -/
theorem affinePool_complex_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) {N : ℝ} (hN : 1 ≤ N) (datum : LocalDatum shape) (f : ℤ → ℂ) :
    (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
      (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).complex
      (fun z => f ((affineOriginalState datum).eval
        (upperPoolInput (affinePoolLengthAtEpsilon fixed epsilon N) z))) =
      intervalMean 0 (localOuterLength N) (fun x =>
        intervalMean 0 (localInnerLength fixed epsilon N)
          (fun t => f (x + (datum.step : ℤ) * t))) := by
  let length := affinePoolLengthAtEpsilon fixed epsilon N
  let hpos := affinePoolLengthAtEpsilon_pos fixed epsilon hN
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0, hpos 1⟩⟩
  letI : Nonempty (Fin (localInnerLength fixed epsilon N)) := ⟨⟨0, hpos 0⟩⟩
  rw [upperUniformLaw_resample _ _ (affineOriginalState datum) 1]
  simp only [affineOriginalState_fix_eval, zero_add]
  have hlen : affinePoolLengthAtEpsilon fixed epsilon N 1 = localOuterLength N := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have hcoef : (affineOriginalState datum).coefficient 1 = 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  rw [hlen, hcoef]
  simp only [upperPoolInput, one_mul]
  change (upperUniformLaw length hpos).complex (fun z =>
    intervalMean 0 (localOuterLength N)
      (fun y => f ((datum.step : ℤ) * (z 0).val + y))) = _
  rw [upperUniformLaw_coordinate_complex length hpos 0
    (fun t => intervalMean 0 (localOuterLength N)
      (fun y => f ((datum.step : ℤ) * t.val + y)))]
  have hZ : 0 < localOuterLength N := by simpa only [hlen] using hpos 1
  have hT : 0 < localInnerLength fixed epsilon N := hpos 0
  simp_rw [intervalMean_eq_uniform 0 hZ]
  rw [finiteLaw_complex_comm]
  apply congrArg (FiniteLaw.complex _)
  funext x
  rw [intervalMean_eq_uniform 0 hT]
  apply congrArg (FiniteLaw.complex _)
  funext t
  congr 1
  simp only [zero_add]
  ring

/-- Paper: b:local-window. The original local mean at the
supplied epsilon is the exact initial affine pool mean; no interval
change or substitution estimate is inserted. -/
theorem affine_localInnerMean_eq_pool_atEpsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (epsilon : ℝ) {N : ℝ} (hN : 1 ≤ N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) :
    localInnerMean fixed epsilon N weights datum =
      (upperUniformLaw (affinePoolLengthAtEpsilon fixed epsilon N)
        (affinePoolLengthAtEpsilon_pos fixed epsilon hN)).complex
        (fun z => originalIntegerFunction fixed epsilon N weights datum
          ((affineOriginalState datum).eval
            (upperPoolInput (affinePoolLengthAtEpsilon fixed epsilon N) z))) := by
  rw [affinePool_complex_atEpsilon fixed epsilon hN datum, localInnerMean_eq_original]
  rfl

end GelfondSarnak.Local
