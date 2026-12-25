module

public import GelfondSarnak.Probability.Support

@[expose] public section

/-! # Interval van der Corput in the actual coordinate-product law -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak

private theorem independent_cube_cast {a a' B L : ℕ} (h : a = a')
    (p : Fin a' → FiniteLaw (Fin B)) (A : ℤ) (V : ℤ → ℂ) :
    (FiniteLaw.independent (fun j : Fin a => (p (Fin.cast h j)).prod (p (Fin.cast h j)))).real
      (fun v => ‖intervalMean A L (complexCube V (fun j => drawDifference (v j)))‖) =
      (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => ‖intervalMean A L (complexCube V (fun j => drawDifference (v j)))‖) := by
  subst a'
  rfl

/-- Paper: a:vd, lower elimination in b:local-window.
The full interval cube estimate is expressed in the exact independent
family of original draws and copies. -/
theorem interval_vanDerCorput_independent {a B L : ℕ} (ha : 0 < a) (hL : 0 < L)
    (p : Fin a → FiniteLaw (Fin B)) (A : ℤ) (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ ≤ 1) :
    ‖intervalMean A L V‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => ‖intervalMean A L (complexCube V (fun j => drawDifference (v j)))‖) +
          vdError a B L := by
  let ps := List.ofFn p
  have hps : ps ≠ [] := by
    intro he
    have hlen := congrArg List.length he
    simp only [ps, List.length_ofFn, List.length_nil] at hlen
    omega
  obtain ⟨p₀, tail, heq⟩ := List.exists_cons_of_ne_nil hps
  have hstep := interval_vanDerCorput p₀ tail A hL V hV
  rw [← heq] at hstep
  have hcomp : (drawnCubeMean A L ps V).re ≤
      (drawProductLaw ps).real (fun t => ‖intervalMean A L (drawCube t V)‖) := by
    exact (Complex.re_le_norm _).trans ((drawProductLaw ps).norm_complex_le _)
  have hvec (t : DrawSamples B ps.length) :
      ‖intervalMean A L (drawCube t V)‖ =
        (fun v => ‖intervalMean A L (complexCube V (fun j => drawDifference (v j)))‖) (drawPairVector t) := by
    have hc : drawCube t V = complexCube V (drawVector t) := funext (drawCube_eq_complexCube t V)
    rw [hc, drawVector_eq_pairVector]
  simp_rw [hvec] at hcomp
  rw [drawProductLaw_eq_independent_real ps
    (fun v => ‖intervalMean A L (complexCube V (fun j => drawDifference (v j)))‖)] at hcomp
  have h := hstep.trans (add_le_add hcomp le_rfl)
  dsimp only [ps] at h
  simp only [List.get_ofFn] at h
  rw [independent_cube_cast (List.length_ofFn (f := p)) p A V] at h
  simpa only [List.length_ofFn] using h

end GelfondSarnak
