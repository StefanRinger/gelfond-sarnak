module

public import GelfondSarnak.Probability.DrawProducts

@[expose] public section

/-! # Exact coordinate reindexing of original independent drawing laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.FiniteLaw

/-- Paper: b:sp-iteration. A finite relabeling preserves the complete original independent product
law. -/
theorem independent_reindex_real {κ η α : Type*} [Fintype κ] [Fintype η] [Fintype α]
    [DecidableEq κ] [DecidableEq η] (E : κ ≃ η) (p : η → FiniteLaw α) (f : (η → α) → ℝ) :
    (independent (fun j => p (E j))).real (fun x => f (fun j => x (E.symm j))) =
      (independent p).real f := by
  unfold real independent
  refine Fintype.sum_equiv (Equiv.arrowCongr E (Equiv.refl α)) _ _ ?_
  intro x
  dsimp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
  congr 1
  exact Fintype.prod_equiv E _ _ (by intro j; simp)

end GelfondSarnak.FiniteLaw

namespace GelfondSarnak

/-- Paper: b:sp-iteration. The original list law of a fixed indexed stage is exactly the independent
indexed family, with all original pairs retained. -/
theorem drawProductLaw_ofFn_real {a B : ℕ} (p : Fin a → FiniteLaw (Fin B))
    (f : (Fin a → Fin B × Fin B) → ℝ) :
    (drawProductLaw (List.ofFn p)).real (fun draw =>
      f (fun i => drawPairVector draw (Fin.cast (List.length_ofFn).symm i))) =
        (FiniteLaw.independent (fun i => (p i).prod (p i))).real f := by
  have hdraw := drawProductLaw_eq_independent_real (List.ofFn p)
    (fun pairs => f (fun i => pairs (Fin.cast (List.length_ofFn).symm i)))
  rw [hdraw]
  let E : Fin (List.ofFn p).length ≃ Fin a := finCongr List.length_ofFn
  have hh := FiniteLaw.independent_reindex_real E (fun i => (p i).prod (p i)) f
  simpa only [E, finCongr_apply, finCongr_symm, List.get_ofFn] using hh

end GelfondSarnak
