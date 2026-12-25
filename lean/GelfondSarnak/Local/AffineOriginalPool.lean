module

public import GelfondSarnak.Local.OriginalMeanSubstitution
public import GelfondSarnak.Local.UpperPool

@[expose] public section

/-! # The affine case uses precisely the original x and t intervals -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- Coordinate zero is the original inner interval; coordinate one is
the original outer interval, with no nonlinear tree substituted. -/
def affineOriginalPoolLength {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ) : Fin 2 → ℕ :=
  Fin.cases (localInnerLength fixed (localEpsilon fixed) N) (fun _ => localOuterLength N)

/-- The literal original affine argument x+dt. -/
def affineOriginalState {shape : LocalShape} (datum : LocalDatum shape) : UpperLinearState (Fin 2) where
  origin := 0
  coefficient := Fin.cases (datum.step : ℤ) (fun _ => 1)

/-- Paper: b:sp-formal. The affine two-coordinate state is
exactly the original integer argument, for every integer input tuple. -/
theorem affineOriginalState_eval {shape : LocalShape} (datum : LocalDatum shape) (z : Fin 2 → ℤ) :
    (affineOriginalState datum).eval z = z 1 + (datum.step : ℤ) * z 0 := by
  unfold UpperLinearState.eval affineOriginalState
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_one, one_mul, zero_add]
  rw [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 by decide]
  ring

/-- Paper: b:sp-iteration. Fixing the original x coordinate
leaves precisely the original inner variable t. -/
theorem affineOriginalState_fix_eval {shape : LocalShape} (datum : LocalDatum shape)
    (y : ℤ) (z : Fin 2 → ℤ) :
    ((affineOriginalState datum).fix 1 y).eval z = y + (datum.step : ℤ) * z 0 := by
  rw [UpperLinearState.eval_fix, affineOriginalState_eval]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Paper: b:sp-formal. Both original affine intervals are
nonempty at every original scale N at least one. -/
theorem affineOriginalPoolLength_pos {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (j : Fin 2) : 0 < affineOriginalPoolLength fixed N j := by
  refine Fin.cases ?_ (fun _ => ?_) j
  · unfold affineOriginalPoolLength localInnerLength localRadix
    simp only [Fin.cases_zero]
    exact pow_pos (pow_pos (by have := shape.base_ge_two fixed.reference.2.1; omega) _) _
  · change 0 < localOuterLength N
    simpa only [localOuterLength, Int.floor_toNat] using Nat.floor_pos.2 (one_le_pow₀ hN (n := 2))

/-- Paper: b:sp-iteration. Independent finite complex means
commute exactly before any norm is taken. -/
theorem finiteLaw_complex_comm {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (q : FiniteLaw β) (f : α → β → ℂ) :
    p.complex (fun a => q.complex (f a)) = q.complex (fun b => p.complex (fun a => f a b)) := by
  simp only [FiniteLaw.complex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Paper: b:sp-iteration. A complex coordinate test under the
original independent interval pool has exactly its uniform marginal. -/
theorem upperUniformLaw_coordinate_complex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (length : κ → ℕ) (hpos : ∀ j, 0 < length j) (j : κ) (f : Fin (length j) → ℂ) :
    (upperUniformLaw length hpos).complex (fun x => f (x j)) =
      letI : Nonempty (Fin (length j)) := ⟨⟨0,hpos j⟩⟩
      (FiniteLaw.uniform (Fin (length j))).complex f :=
  FiniteLaw.independentPi_reader_complex _ _ _

/-- Paper: b:sp-formal, b:sp-iteration. The affine pool mean is
exactly the original double interval mean in x and t. -/
theorem affineOriginalPool_complex {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (datum : LocalDatum shape) (f : ℤ → ℂ) :
    (upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).complex
      (fun z => f ((affineOriginalState datum).eval (upperPoolInput (affineOriginalPoolLength fixed N) z))) =
    intervalMean 0 (localOuterLength N) (fun x =>
      intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N) (fun t => f (x + (datum.step : ℤ) * t))) := by
  let length := affineOriginalPoolLength fixed N
  let hpos := affineOriginalPoolLength_pos fixed hN
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hpos 1⟩⟩
  letI : Nonempty (Fin (localInnerLength fixed (localEpsilon fixed) N)) := ⟨⟨0,hpos 0⟩⟩
  rw [upperUniformLaw_resample _ _ (affineOriginalState datum) 1]
  simp only [affineOriginalState_fix_eval, zero_add]
  have hlen : affineOriginalPoolLength fixed N 1 = localOuterLength N := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  have hcoef : (affineOriginalState datum).coefficient 1 = 1 := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide]
    rfl
  rw [hlen, hcoef]
  simp only [upperPoolInput, one_mul]
  change (upperUniformLaw length hpos).complex (fun z =>
    intervalMean 0 (localOuterLength N) (fun y => f ((datum.step : ℤ) * (z 0).val + y))) = _
  rw [upperUniformLaw_coordinate_complex length hpos 0
    (fun t => intervalMean 0 (localOuterLength N) (fun y => f ((datum.step : ℤ) * t.val + y)))]
  have hZ : 0 < localOuterLength N := by simpa only [hlen] using hpos 1
  have hT : 0 < localInnerLength fixed (localEpsilon fixed) N := hpos 0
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

/-- Paper: b:local-window. In degree one the original target mean
is the initial two-coordinate pool mean, without a substitution error. -/
theorem affine_localInnerMean_eq_pool {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (hN : 1 ≤ N) (weights : LocalWeights shape) (datum : LocalDatum shape) :
    localInnerMean fixed (localEpsilon fixed) N weights datum =
      (upperUniformLaw (affineOriginalPoolLength fixed N) (affineOriginalPoolLength_pos fixed hN)).complex
        (fun z => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
          ((affineOriginalState datum).eval (upperPoolInput (affineOriginalPoolLength fixed N) z))) := by
  rw [affineOriginalPool_complex fixed hN datum, localInnerMean_eq_original]
  rfl

end GelfondSarnak.Local
