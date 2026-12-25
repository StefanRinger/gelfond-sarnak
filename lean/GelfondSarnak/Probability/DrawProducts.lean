module

public import GelfondSarnak.Probability.Independent
public import GelfondSarnak.Differencing.Cubes

@[expose] public section

/-! # Exact identification of recursive draws and finite product draws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak

private def consEquiv (ι : Type*) (a : ℕ) : (ι × (Fin a → ι)) ≃ (Fin (a + 1) → ι) where
  toFun x := Fin.cons x.1 x.2
  invFun v := (v 0, fun j => v j.succ)
  left_inv x := rfl
  right_inv v := by funext j; exact Fin.cases rfl (fun _ => rfl) j

/-- Paper: a:vd. Independent coordinate expectations split exactly. -/
theorem FiniteLaw.independent_cons_real {ι : Type*} [Fintype ι] {a : ℕ}
    (p : Fin (a + 1) → FiniteLaw ι) (f : (Fin (a + 1) → ι) → ℝ) :
    (FiniteLaw.independent p).real f = (p 0).real (fun x =>
      (FiniteLaw.independent (fun j : Fin a => p j.succ)).real (fun v => f (Fin.cons x v))) := by
  unfold FiniteLaw.real FiniteLaw.independent
  rw [← Fintype.sum_equiv (consEquiv ι a)
    (fun z => (∏ j, (p j).weight ((consEquiv ι a) z j)) * f ((consEquiv ι a) z))
    (fun v => (∏ j, (p j).weight (v j)) * f v) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y : Fin a → ι, (∏ j, (p j).weight ((Fin.cons x y : Fin (a + 1) → ι) j)) * f (Fin.cons x y)) = _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]

/-- The complete pairs of original draws in their cube-coordinate order. -/
def drawPairVector {B : ℕ} : {a : ℕ} → DrawSamples B a → Fin a → (Fin B × Fin B)
  | 0, _ => Fin.elim0
  | a + 1, t => Fin.cons t.2 (drawPairVector t.1)

/-- Paper: a:vd. The recursive cube directions are the actual pair differences. -/
theorem drawVector_eq_pairVector {B a : ℕ} (t : DrawSamples B a) :
    drawVector t = fun j => drawDifference (drawPairVector t j) := by
  induction a with
  | zero => funext j; exact Fin.elim0 j
  | succ a ih =>
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    simpa only [drawVector, drawPairVector, Fin.cons_succ] using congrFun (ih t.1) j

/-- Paper: lower elimination in b:local-window.
The recursive van der Corput law is precisely the independent product of
the original laws and their independent copies, without reweighting. -/
theorem drawProductLaw_eq_independent_real {B : ℕ} (ps : List (FiniteLaw (Fin B)))
    (f : (Fin ps.length → Fin B × Fin B) → ℝ) :
    (drawProductLaw ps).real (fun t => f (drawPairVector t)) =
      (FiniteLaw.independent (fun j : Fin ps.length => (ps.get j).prod (ps.get j))).real f := by
  induction ps with
  | nil =>
    have hf : ∀ v : Fin 0 → Fin B × Fin B, v = Fin.elim0 := fun _ => Subsingleton.elim _ _
    have hfun : f = fun _ => f Fin.elim0 := by funext v; rw [hf v]
    rw [hfun]
    simp only [FiniteLaw.real_const]
  | cons p ps ih =>
    rw [FiniteLaw.independent_cons_real]
    change ((drawProductLaw ps).prod (p.prod p)).real
      (fun t => f (Fin.cons t.2 (drawPairVector t.1))) = _
    rw [FiniteLaw.prod_real]
    unfold FiniteLaw.real
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have h := ih (fun v => f (Fin.cons x v))
    unfold FiniteLaw.real at h
    calc
      _ = (p.prod p).weight x * ∑ t, (drawProductLaw ps).weight t * f (Fin.cons x (drawPairVector t)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [h]; simp [Finset.mul_sum]

end GelfondSarnak
