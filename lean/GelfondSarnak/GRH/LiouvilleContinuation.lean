import GelfondSarnak.GRH.DirichletContinuations
import GelfondSarnak.GRH.LiouvilleSeries

/-! The exact series identification is kept separate from the analytic core. -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression. The holomorphic Liouville continuation
is the actual twisted Dirichlet series on absolute convergence. No GRH
is required for this initial identification. -/
theorem liouvilleContinuation_eq_LSeries {modulus : ℕ} [NeZero modulus]
    (character : DirichletCharacter ℂ modulus) {s : ℂ} (hs : 1 < s.re) :
    liouvilleContinuation character s =
      LSeries (fun n : ℕ => character (n : ZMod modulus) * (ArithmeticFunction.liouville n : ℂ)) s := by
  rw [liouvilleContinuation_eq_ratio character hs]
  exact (character_liouville_LSeries_eq_ratio character hs).symm

end GelfondSarnak.GRH
