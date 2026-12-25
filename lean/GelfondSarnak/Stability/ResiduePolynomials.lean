module

public import GelfondSarnak.Stability.Approximation
public import GelfondSarnak.Stability.Crossings

@[expose] public section

/-! # Removing a rational slope on each residue class -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial
open scoped BigOperators

/-- Paper: `a:grid-stability`, the affine part and its polynomial perturbation. -/
def perturbedAffine (c v : ℝ) (g : ℝ[X]) : ℝ[X] := C c + C v * X + g

/-- Paper: `a:grid-stability`, the residual polynomial after subtracting the rational integer slope.
-/
def residuePolynomial (c v : ℝ) (g : ℝ[X]) (α : ℚ) (r : ℕ) : ℝ[X] :=
  (perturbedAffine c v g).comp (C (α.den : ℝ) * X + C (r : ℝ)) - C (α.num : ℝ) * X

theorem eval_perturbedAffine (c v : ℝ) (g : ℝ[X]) (x : ℝ) :
    (perturbedAffine c v g).eval x = c + v * x + g.eval x := by
  simp only [perturbedAffine, eval_add, eval_C, eval_mul, eval_X]

/-- Paper: `a:grid-stability`, the residual polynomial is centered at the rational residue value. -/
theorem eval_residuePolynomial_centered (c v : ℝ) (g : ℝ[X]) (α : ℚ) (r : ℕ) (x : ℝ) :
    (residuePolynomial c v g α r).eval x =
      c + (α : ℝ) * r + (v - α) * ((α.den : ℝ) * x + r) +
        g.eval ((α.den : ℝ) * x + r) := by
  have hd : (α.den : ℝ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  simp only [residuePolynomial, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    eval_perturbedAffine, Rat.cast_def]
  field_simp
  ring

/-- Paper: `a:grid-stability`, passing to a residue class does not increase the degree bound. -/
theorem residuePolynomial_natDegree_le {s : ℕ} (hs : 1 ≤ s)
    (c v : ℝ) (g : ℝ[X]) (hg : g.natDegree ≤ s) (α : ℚ) (r : ℕ) :
    (residuePolynomial c v g α r).natDegree ≤ s := by
  have hlin (a : ℝ) : (C a * X : ℝ[X]).natDegree ≤ 1 := by
    simpa only [natDegree_X] using natDegree_C_mul_le a (X : ℝ[X])
  have hV : (perturbedAffine c v g).natDegree ≤ s :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by simp) ((hlin v).trans hs))) hg)
  have hsubst : (C (α.den : ℝ) * X + C (r : ℝ) : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (hlin _) (by simp))
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_comp_le.trans (by nlinarith)
  · exact (hlin _).trans hs

/-- Paper: `a:grid-stability`, integer translations preserve every digit cell. -/
theorem windowReadout_sub_int (Q : ℕ) (x : ℝ) (z : ℤ) :
    windowReadout Q (x - z) = windowReadout Q x := by
  simp only [windowReadout, Int.fract_sub_intCast]

/-- Paper: `a:grid-stability`, the residual polynomial reads exactly the original window on integer
arguments. -/
theorem windowReadout_residuePolynomial (Q : ℕ) (c v : ℝ) (g : ℝ[X])
    (α : ℚ) (r : ℕ) (j : ℤ) :
    windowReadout Q ((residuePolynomial c v g α r).eval (j : ℝ)) =
      windowReadout Q ((perturbedAffine c v g).eval ((α.den : ℝ) * j + r)) := by
  have heq : (residuePolynomial c v g α r).eval (j : ℝ) =
      (perturbedAffine c v g).eval ((α.den : ℝ) * j + r) - ((α.num * j : ℤ) : ℝ) := by
    simp only [residuePolynomial, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X,
      Int.cast_mul]
  rw [heq, windowReadout_sub_int]

/-- Paper: `a:grid-stability`, the residual oscillation is bounded on the extended real interval. -/
theorem residuePolynomial_abs_sub_center_le {L B R : ℕ} (hR : 0 < R)
    (c v : ℝ) (g : ℝ[X]) (α : ℚ) (r : ℕ) (ε : ℝ)
    (happrox : |v - α| ≤ 1 / ((α.den : ℝ) * R))
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ ε)
    (x : ℝ) (hx : (α.den : ℝ) * x + r ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B)) :
    |(residuePolynomial c v g α r).eval x - (c + (α : ℝ) * r)| ≤
      ε + ((L : ℝ) + B) / ((α.den : ℝ) * R) := by
  have hden : (0 : ℝ) < α.den := by exact_mod_cast α.den_pos
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hy : |(α.den : ℝ) * x + r| ≤ (L : ℝ) + B := by
    apply abs_le.2
    constructor <;> linarith [hx.1, hx.2, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  rw [eval_residuePolynomial_centered]
  have hid : c + (α : ℝ) * r + (v - α) * ((α.den : ℝ) * x + r) +
      g.eval ((α.den : ℝ) * x + r) - (c + (α : ℝ) * r) =
      (v - α) * ((α.den : ℝ) * x + r) + g.eval ((α.den : ℝ) * x + r) := by ring
  rw [hid]
  calc
    _ ≤ |(v - (α : ℝ)) * ((α.den : ℝ) * x + r)| + |g.eval ((α.den : ℝ) * x + r)| := abs_add_le _ _
    _ ≤ (1 / ((α.den : ℝ) * R)) * ((L : ℝ) + B) + ε := by
      apply add_le_add _ (hg _ hx)
      rw [abs_mul]
      exact mul_le_mul happrox hy (abs_nonneg _) (by positivity)
    _ = _ := by ring

end GelfondSarnak.Stability
