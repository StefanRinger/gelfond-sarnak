module

public import GelfondSarnak.Probability.Pushforward
public import GelfondSarnak.Probability.DependentIndependent

@[expose] public section

/-! # Exact coordinate laws in one common finite pool -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {α : κ → Type*} [∀ j, Fintype (α j)]

/-- Embed a single original draw into the common pool, retaining deterministic values elsewhere. -/
def coordinatePool (base : (j : κ) → α j) (j : κ) (p : FiniteLaw (α j)) :
    FiniteLaw ((j : κ) → α j) := p.map (fun x => Function.update base j x)

/-- Paper: `b:sp-iteration`, the common pool changes precisely the selected original draw. -/
theorem coordinatePool_real (base : (j : κ) → α j) (j : κ) (p : FiniteLaw (α j))
    (f : ((j : κ) → α j) → ℝ) :
    (coordinatePool base j p).real f = p.real (fun x => f (Function.update base j x)) :=
  map_real _ _ _

/-- Paper: `b:sp-iteration`, coordinate pooling preserves the exact original complex expectation. -/
theorem coordinatePool_complex (base : (j : κ) → α j) (j : κ) (p : FiniteLaw (α j))
    (f : ((j : κ) → α j) → ℂ) :
    (coordinatePool base j p).complex f = p.complex (fun x => f (Function.update base j x)) :=
  map_complex _ _ _

/-- Paper: original offset marginals in b:local-window.
Reading the selected coordinate recovers its untouched original law. -/
theorem coordinatePool_reader_real (base : (j : κ) → α j) (j : κ) (p : FiniteLaw (α j))
    (f : α j → ℝ) :
    (coordinatePool base j p).real (fun v => f (v j)) = p.real f := by
  rw [coordinatePool_real]
  simp only [Function.update_self]

/-- Paper: original offset marginals in b:local-window.
The selected coordinate retains every original Fourier test exactly. -/
theorem coordinatePool_reader_complex (base : (j : κ) → α j) (j : κ) (p : FiniteLaw (α j))
    (f : α j → ℂ) :
    (coordinatePool base j p).complex (fun v => f (v j)) = p.complex f := by
  rw [coordinatePool_complex]
  simp only [Function.update_self]

/-- Paper: `b:sp-iteration`, a common independent uniform pool has precisely the original
one-coordinate marginal. -/
theorem independentPi_reader_real (p : (j : κ) → FiniteLaw (α j)) (j : κ) (f : α j → ℝ) :
    (independentPi p).real (fun v => f (v j)) = (p j).real f := by
  rw [independentPi_resample_real p j (fun v => f (v j))]
  simp only [Function.update_self, real_const]

/-- Paper: `b:sp-iteration`, the common uniform pool preserves the original one-coordinate complex
mean. -/
theorem independentPi_reader_complex (p : (j : κ) → FiniteLaw (α j)) (j : κ) (f : α j → ℂ) :
    (independentPi p).complex (fun v => f (v j)) = (p j).complex f := by
  rw [independentPi_resample_complex p j (fun v => f (v j))]
  simp only [Function.update_self, complex_const]

end GelfondSarnak.FiniteLaw
