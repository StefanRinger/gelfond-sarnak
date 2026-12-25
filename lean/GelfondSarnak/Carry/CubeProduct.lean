module

public import GelfondSarnak.Carry.HaarBound

@[expose] public section

/-! # The phase representation is exactly the conjugated digit-window cube product -/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Paper: `b:lem-randomoffsets`, alternating phase signs are iterated complex conjugation. -/
theorem e_signed_phase (n : ℕ) (x : ℝ) :
    e ((-1 : ℝ) ^ n * x) = ((conj : ℂ → ℂ)^[n]) (e x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    have heq : (-1 : ℝ) ^ (n + 1) * x = -((-1 : ℝ) ^ n * x) := by
      rw [pow_succ]
      ring
    rw [heq, e_neg]

/-- Paper: `b:lem-randomoffsets`, the product of shifted digit windows before differencing. -/
def shiftedWindowProduct {s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x : ℝ) : ℂ :=
  ∏ j, digitWindow q Q (w j) (x + c j)

/-- Paper: `b:lem-randomoffsets`, the conjugated cube product in the definition of `A(c)`. -/
def windowCubeProduct {a s : ℕ} (q Q : ℕ) (w : Fin s → ℕ → ℝ)
    (c : Fin s → ℝ) (x₀ : ℝ) (x : Fin a → ℝ) : ℂ :=
  ∏ ω : CubeVertex a, ((conj : ℂ → ℂ)^[ω.card])
    (shiftedWindowProduct q Q w c (x₀ + ∑ i ∈ ω, x i))

/-- Paper: `b:lem-randomoffsets`, the finite phase is exactly the original complex cube product. -/
theorem e_realCubePhase_eq_windowCubeProduct {a s : ℕ}
    (q Q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (x₀ : ℝ) (x : Fin a → ℝ) :
    e (realCubePhase q Q w c x₀ x) = windowCubeProduct q Q w c x₀ x := by
  unfold realCubePhase cubeSignedSum windowCubeProduct
  rw [Finset.sum_comm, e_sum]
  apply Finset.prod_congr rfl
  intro ω _
  rw [← Finset.mul_sum, e_signed_phase, e_sum]
  rfl

/-- Paper: `b:lem-randomoffsets`, the Haar correlation is literally the norm-averaged cube product.
-/
theorem haarWindowCorrelation_eq_cubeProduct {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {n s : ℕ} (μ : Measure G) (ι : G →+ UnitAddCircle) (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) :
    haarWindowCorrelation μ ι q Q w c n =
      ∫ z : Fin n → G, ‖∫ x, windowCubeProduct q Q w c
        (circleRepresentative (ι x)) (fun i => circleRepresentative (ι (z i))) ∂μ‖
        ∂(Measure.pi fun _ : Fin n => μ) := by
  unfold haarWindowCorrelation haarCubePhase
  simp_rw [e_realCubePhase_eq_windowCubeProduct]

end GelfondSarnak
