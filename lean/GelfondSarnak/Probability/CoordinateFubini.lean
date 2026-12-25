module

public import GelfondSarnak.Probability.Independent
public import GelfondSarnak.Probability.UniformHistories

@[expose] public section

/-! # Exact original-law averaging over one independent sibling -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private def coordinateSwap (j : κ) : ((κ → ι) × ι) ≃ ((κ → ι) × ι) where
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

private theorem independent_weight_update (p : κ → FiniteLaw ι)
    (j : κ) (v : κ → ι) (x : ι) :
    (independent p).weight (Function.update v j x) =
      (p j).weight x * ∏ i ∈ Finset.univ.erase j, (p i).weight (v i) := by
  change (∏ i, (p i).weight (Function.update v j x i)) = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private theorem independent_weight_swap (p : κ → FiniteLaw ι)
    (j : κ) (v : κ → ι) (x : ι) :
    (independent p).weight v * (p j).weight x =
      (independent p).weight (Function.update v j x) * (p j).weight (v j) := by
  rw [independent_weight_update]
  change (∏ i, (p i).weight (v i)) * (p j).weight x = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  ring

/-- Paper: original offset marginals in b:local-window.
Resampling one coordinate in its original law preserves the entire
independent product distribution, with no division by a sample weight. -/
theorem independent_resample_real (p : κ → FiniteLaw ι) (j : κ)
    (f : (κ → ι) → ℝ) :
    (independent p).real f = (independent p).real
      (fun v => (p j).real (fun x => f (Function.update v j x))) := by
  have h := Fintype.sum_equiv (coordinateSwap (ι := ι) j)
    (fun z : (κ → ι) × ι => (independent p).weight z.1 * (p j).weight z.2 * f z.1)
    (fun z : (κ → ι) × ι => (independent p).weight z.1 * (p j).weight z.2 *
      f (Function.update z.1 j z.2)) (fun z => by
        change _ = (independent p).weight (Function.update z.1 j z.2) *
          (p j).weight (z.1 j) * f (Function.update (Function.update z.1 j z.2) j (z.1 j))
        rw [← independent_weight_swap]
        congr 1
        apply congrArg f
        funext i
        by_cases hi : i = j <;> simp [hi])
  simp only [Fintype.sum_prod_type] at h
  calc
    (independent p).real f = ∑ v, ∑ x, (independent p).weight v * (p j).weight x * f v := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, (p j).total, mul_one, real]
    _ = _ := h
    _ = _ := by simp only [real, Finset.mul_sum, mul_assoc]

/-- Paper: original offset marginals in b:local-window.
A bound after fixing all siblings passes to their original independent
product law. Zero-weight samples cause no exception or reweighting. -/
theorem independent_coordinate_bound (p : κ → FiniteLaw ι) (j : κ)
    (f : (κ → ι) → ℝ) (C : ℝ)
    (hf : ∀ v, (p j).real (fun x => f (Function.update v j x)) ≤ C) :
    (independent p).real f ≤ C := by
  rw [independent_resample_real p j f]
  exact (independent p).real_le_const C hf

/-- Independent finite expectations may be interchanged in their original laws. -/
theorem real_commute {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (q : FiniteLaw β) (f : α → β → ℝ) :
    p.real (fun x => q.real (f x)) = q.real (fun y => p.real (fun x => f x y)) := by
  simp only [real, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Paper: original offset marginals in b:local-window.
Within an independent family of difference pairs, fix the partner and all
other siblings before applying the untouched law of the chosen first draw. -/
theorem independent_pair_first_bound (p : κ → FiniteLaw ι) (j : κ)
    (f : (κ → ι × ι) → ℝ) (C : ℝ)
    (hf : ∀ v y, (p j).real (fun x => f (Function.update v j (x, y))) ≤ C) :
    (independent (fun i => (p i).prod (p i))).real f ≤ C := by
  apply independent_coordinate_bound _ j f C
  intro v
  rw [prod_real, real_commute]
  exact (p j).real_le_const C (hf v)

end GelfondSarnak.FiniteLaw
