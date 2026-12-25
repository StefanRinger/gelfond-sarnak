module

public import GelfondSarnak.Probability.DrawProducts

@[expose] public section

/-! # Bounds on the original support of finite drawing laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak

theorem FiniteLaw.real_mono_on_support {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    {f g : ι → ℝ} (h : ∀ i, p.weight i ≠ 0 → f i ≤ g i) : p.real f ≤ p.real g := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p.weight i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_left (h i hi) (p.nonneg i)

theorem FiniteLaw.real_le_on_support {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    {f : ι → ℝ} (C : ℝ) (h : ∀ i, p.weight i ≠ 0 → f i ≤ C) : p.real f ≤ C :=
  (p.real_mono_on_support h).trans_eq (p.real_const C)

theorem FiniteLaw.independent_weight_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (p : κ → FiniteLaw ι) (v : κ → ι)
    (h : (FiniteLaw.independent p).weight v ≠ 0) : ∀ j, (p j).weight (v j) ≠ 0 := by
  intro j
  exact (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)

/-- Paper: upper and lower elimination in b:local-window.
Every coordinate of a nonzero original product draw lies in its own
unchanged law's support. -/
theorem drawProductLaw_coordinate_support {B : ℕ} (ps : List (FiniteLaw (Fin B)))
    (t : DrawSamples B ps.length) (ht : (drawProductLaw ps).weight t ≠ 0)
    (j : Fin ps.length) :
    (ps.get j).weight (drawPairVector t j).1 ≠ 0 ∧
      (ps.get j).weight (drawPairVector t j).2 ≠ 0 := by
  induction ps with
  | nil => exact Fin.elim0 j
  | cons p ps ih =>
    change (drawProductLaw ps).weight t.1 * (p.weight t.2.1 * p.weight t.2.2) ≠ 0 at ht
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2).1,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2).2⟩
    · exact ih t.1 (mul_ne_zero_iff.mp ht).1 j

end GelfondSarnak
