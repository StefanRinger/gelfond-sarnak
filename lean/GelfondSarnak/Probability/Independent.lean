module

public import GelfondSarnak.Differencing.FiniteLaw
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Actual independent finite families of drawing laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

/-- The product law of a finite family; its sample space keeps every draw. -/
def independent {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : κ → FiniteLaw ι) : FiniteLaw (κ → ι) where
  weight v := ∏ j, (p j).weight (v j)
  nonneg v := Finset.prod_nonneg (fun j _ => (p j).nonneg (v j))
  total := by
    rw [← Fintype.prod_sum]
    simp only [FiniteLaw.total, Finset.prod_const_one]

/-- Independent expectations of coordinate products factor exactly. -/
theorem independent_real_product {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : κ → FiniteLaw ι) (f : κ → ι → ℝ) :
    (independent p).real (fun v => ∏ j, f j (v j)) = ∏ j, (p j).real (f j) := by
  unfold FiniteLaw.real independent
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j i => (p j).weight i * f j i)).symm

/-- Independent complex expectations factor in the same original laws. -/
theorem independent_complex_product {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : κ → FiniteLaw ι) (f : κ → ι → ℂ) :
    (independent p).complex (fun v => ∏ j, f j (v j)) = ∏ j, (p j).complex (f j) := by
  unfold FiniteLaw.complex independent
  simp only [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j i => ((p j).weight i : ℂ) * f j i)).symm

end GelfondSarnak.FiniteLaw
