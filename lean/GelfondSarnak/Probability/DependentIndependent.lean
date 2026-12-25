module

public import GelfondSarnak.Probability.Independent

@[expose] public section

/-! # Independent finite laws with different coordinate sample spaces -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.FiniteLaw

open Classical
open scoped BigOperators

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : κ → Type*} [∀ j, Fintype (ι j)]

/-- The literal independent product law on a dependent finite sample space. -/
def independentPi (p : (j : κ) → FiniteLaw (ι j)) : FiniteLaw ((j : κ) → ι j) where
  weight v := ∏ j, (p j).weight (v j)
  nonneg v := Finset.prod_nonneg (fun j _ => (p j).nonneg (v j))
  total := by
    rw [← Fintype.prod_sum]
    simp only [FiniteLaw.total, Finset.prod_const_one]

private def dependentCoordinateSwap (j : κ) :
    (((j : κ) → ι j) × ι j) ≃ (((j : κ) → ι j) × ι j) where
  toFun z := (Function.update z.1 j z.2, z.1 j)
  invFun z := (Function.update z.1 j z.2, z.1 j)
  left_inv z := by
    apply Prod.ext
    · funext i
      by_cases hi : i = j <;> simp [hi]
    · simp
  right_inv z := by
    apply Prod.ext
    · funext i
      by_cases hi : i = j <;> simp [hi]
    · simp

private theorem independentPi_weight_update (p : (j : κ) → FiniteLaw (ι j))
    (j : κ) (v : (j : κ) → ι j) (x : ι j) :
    (independentPi p).weight (Function.update v j x) =
      (p j).weight x * ∏ i ∈ Finset.univ.erase j, (p i).weight (v i) := by
  change (∏ i, (p i).weight (Function.update v j x i)) = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private theorem independentPi_weight_swap (p : (j : κ) → FiniteLaw (ι j))
    (j : κ) (v : (j : κ) → ι j) (x : ι j) :
    (independentPi p).weight v * (p j).weight x =
      (independentPi p).weight (Function.update v j x) * (p j).weight (v j) := by
  rw [independentPi_weight_update]
  change (∏ i, (p i).weight (v i)) * (p j).weight x = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  ring

/-- Paper: b:sp-subs. Resampling one original interval coordinate preserves the actual dependent
product law exactly. -/
theorem independentPi_resample_complex (p : (j : κ) → FiniteLaw (ι j)) (j : κ)
    (f : ((j : κ) → ι j) → ℂ) :
    (independentPi p).complex f = (independentPi p).complex
      (fun v => (p j).complex (fun x => f (Function.update v j x))) := by
  have h := Fintype.sum_equiv (dependentCoordinateSwap (ι := ι) j)
    (fun z : ((j : κ) → ι j) × ι j =>
      ((independentPi p).weight z.1 : ℂ) * (p j).weight z.2 * f z.1)
    (fun z : ((j : κ) → ι j) × ι j =>
      ((independentPi p).weight z.1 : ℂ) * (p j).weight z.2 * f (Function.update z.1 j z.2)) (fun z => by
        change _ = ((independentPi p).weight (Function.update z.1 j z.2) : ℂ) *
          (p j).weight (z.1 j) * f (Function.update (Function.update z.1 j z.2) j (z.1 j))
        simp only [← Complex.ofReal_mul]
        rw [independentPi_weight_swap]
        congr 1
        apply congrArg f
        funext i
        by_cases hi : i = j <;> simp [hi])
  simp only [Fintype.sum_prod_type] at h
  calc
    (independentPi p).complex f = ∑ v, ∑ x,
        ((independentPi p).weight v : ℂ) * (p j).weight x * f v := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
        (p j).total, Complex.ofReal_one, mul_one, complex]
    _ = _ := h
    _ = _ := by simp only [complex, Finset.mul_sum, mul_assoc]

/-- Paper: b:sp-subs. Real event averages have the same exact coordinate resampling identity under
the unmodified product law. -/
theorem independentPi_resample_real (p : (j : κ) → FiniteLaw (ι j)) (j : κ)
    (f : ((j : κ) → ι j) → ℝ) :
    (independentPi p).real f = (independentPi p).real
      (fun v => (p j).real (fun x => f (Function.update v j x))) := by
  have h := congrArg Complex.re
    (independentPi_resample_complex p j (fun v => (f v : ℂ)))
  simpa only [complex_re, Complex.ofReal_re] using h

/-- Paper: b:sp-subs. A conditional bound after fixing all other intervals passes to the original
product law. -/
theorem independentPi_coordinate_bound (p : (j : κ) → FiniteLaw (ι j)) (j : κ)
    (f : ((j : κ) → ι j) → ℝ) (C : ℝ)
    (hf : ∀ v, (p j).real (fun x => f (Function.update v j x)) ≤ C) :
    (independentPi p).real f ≤ C := by
  rw [independentPi_resample_real p j f]
  exact (independentPi p).real_le_const C hf

/-- Paper: b:sp-subs. A bounded difference after resampling a single coordinate gives the same
complex error before resampling. -/
theorem independentPi_coordinate_difference (p : (j : κ) → FiniteLaw (ι j)) (j : κ)
    (f g : ((j : κ) → ι j) → ℂ) (C : ℝ)
    (hf : ∀ v, ‖(p j).complex (fun x => f (Function.update v j x)) -
      (p j).complex (fun x => g (Function.update v j x))‖ ≤ C) :
    ‖(independentPi p).complex f - (independentPi p).complex g‖ ≤ C := by
  rw [independentPi_resample_complex p j f, independentPi_resample_complex p j g,
    ← complex_sub]
  exact (independentPi p).norm_complex_le_const _ C hf

end GelfondSarnak.FiniteLaw
