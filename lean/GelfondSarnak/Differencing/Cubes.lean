module

public import GelfondSarnak.Differencing.Iteration
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Explicit cube products and retained interval cutoffs

The recursive differencing operation is identified with the product
over every cube vertex and its prescribed number of conjugations.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators ComplexConjugate

/-- Paper: a:vd. Conjugation applied once per selected cube coordinate. -/
def conjugatePow : ℕ → ℂ → ℂ
  | 0, z => z
  | n + 1, z => conj (conjugatePow n z)

/-- Paper: a:vd. The full multiplicative cube with all vertex factors. -/
def complexCube {a : ℕ} (V : ℤ → ℂ) (b : Fin a → ℤ) (y : ℤ) : ℂ :=
  ∏ ω : Finset (Fin a), conjugatePow ω.card (V (y + ∑ i ∈ ω, b i))

/-- Paper: a:vd. A finite cube splits into the vertices with and without its first coordinate. -/
theorem prod_cube_succ {a : ℕ} (f : Finset (Fin (a + 1)) → ℂ) :
    ∏ ω, f ω =
      (∏ ω : Finset (Fin a), f (ω.image Fin.succ)) *
      ∏ ω : Finset (Fin a), f (insert 0 (ω.image Fin.succ)) := by
  classical
  have hzero : (0 : Fin (a + 1)) ∉ (Finset.univ : Finset (Fin a)).image Fin.succ := by simp
  have huniv : (Finset.univ : Finset (Fin (a + 1))) =
      insert 0 ((Finset.univ : Finset (Fin a)).image Fin.succ) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [← Finset.powerset_univ (α := Fin (a + 1)), huniv,
    Finset.prod_powerset_insert hzero]
  simp only [Finset.powerset_image, Finset.powerset_univ]
  rw [Finset.prod_image, Finset.prod_image]
  · exact (Finset.image_injective (Fin.succ_injective a)).injOn
  · exact (Finset.image_injective (Fin.succ_injective a)).injOn

/-- Paper: a:vd. Adding one cube coordinate is one multiplicative difference. -/
theorem complexCube_cons {a : ℕ} (V : ℤ → ℂ) (b : ℤ) (bs : Fin a → ℤ) (y : ℤ) :
    complexCube V (Fin.cons b bs) y =
      complexCube V bs y * conj (complexCube V bs (y + b)) := by
  classical
  unfold complexCube
  rw [prod_cube_succ, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro ω hω
    rw [Finset.card_image_of_injective _ (Fin.succ_injective a), Finset.sum_image]
    · simp
    · exact (Fin.succ_injective a).injOn
  · apply Finset.prod_congr rfl
    intro ω hω
    rw [Finset.card_insert_of_notMem (by simp), conjugatePow,
      Finset.card_image_of_injective _ (Fin.succ_injective a),
      Finset.sum_insert (by simp), Finset.sum_image]
    · simp [add_assoc]
    · exact (Fin.succ_injective a).injOn

/-- Paper: a:vd. The sampled increments in their original independent order. -/
def drawVector {B : ℕ} : {a : ℕ} → DrawSamples B a → Fin a → ℤ
  | 0, _ => Fin.elim0
  | a + 1, t => Fin.cons (drawDifference t.2) (drawVector t.1)

/-- Paper: a:vd. The recursive cube is exactly the product over all vertices. -/
theorem drawCube_eq_complexCube {B a : ℕ} (t : DrawSamples B a) (V : ℤ → ℂ) (y : ℤ) :
    drawCube t V y = complexCube V (drawVector t) y := by
  induction a generalizing y with
  | zero =>
    have hdefault : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    simp [drawCube, drawVector, complexCube, hdefault, conjugatePow]
  | succ a ih =>
    rw [drawVector, complexCube_cons]
    change drawCube t.1 V y * conj (drawCube t.1 V (y + drawDifference t.2)) = _
    rw [ih t.1 y, ih t.1 (y + drawDifference t.2)]

/-- Paper: a:vd. The original interval cutoff is retained as a function on all integers. -/
def intervalCutoff (A : ℤ) (L : ℕ) (V : ℤ → ℂ) (y : ℤ) : ℂ :=
  if A ≤ y ∧ y < A + (L : ℤ) then V y else 0

/-- Paper: a:vd. The cutoff agrees on the original integer interval. -/
theorem intervalMean_cutoff (A : ℤ) (L : ℕ) (V : ℤ → ℂ) :
    intervalMean A L (intervalCutoff A L V) = intervalMean A L V := by
  unfold intervalMean intervalSum
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < L := Finset.mem_range.1 hn
  simp [intervalCutoff, show A ≤ A + (n : ℤ) ∧ A + n < A + L by omega]

/-- Paper: a:vd. A local unit bound becomes a global unit bound after applying the cutoff. -/
theorem norm_intervalCutoff_le (A : ℤ) (L : ℕ) (V : ℤ → ℂ)
    (hV : ∀ y, A ≤ y → y < A + (L : ℤ) → ‖V y‖ ≤ 1) (y : ℤ) :
    ‖intervalCutoff A L V y‖ ≤ 1 := by
  unfold intervalCutoff
  split_ifs with h
  · exact hV y h.1 h.2
  · simp

/-- Paper: a:vd. The full interval bound with every shifted cutoff left in its cube factor. -/
theorem interval_vanDerCorput_cutoff {B : ℕ} (p : FiniteLaw (Fin B))
    (ps : List (FiniteLaw (Fin B))) (A : ℤ) {L : ℕ} (hL : 0 < L)
    (V : ℤ → ℂ) (hV : ∀ y, A ≤ y → y < A + (L : ℤ) → ‖V y‖ ≤ 1) :
    ‖intervalMean A L V‖ ^ (2 ^ (p :: ps).length) ≤
      ((drawProductLaw (p :: ps)).complex (fun t =>
        intervalMean A L (complexCube (intervalCutoff A L V) (drawVector t)))).re +
      vdError (p :: ps).length B L := by
  have h := interval_vanDerCorput p ps A hL (intervalCutoff A L V) (norm_intervalCutoff_le A L V hV)
  rw [intervalMean_cutoff] at h
  unfold drawnCubeMean at h
  have hc (t : DrawSamples B (p :: ps).length) :
      drawCube t (intervalCutoff A L V) = complexCube (intervalCutoff A L V) (drawVector t) :=
    funext (drawCube_eq_complexCube t (intervalCutoff A L V))
  simp_rw [hc] at h
  exact h

end GelfondSarnak
