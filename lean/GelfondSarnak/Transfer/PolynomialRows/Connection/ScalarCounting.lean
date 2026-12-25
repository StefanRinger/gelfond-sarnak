module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.OriginalTypeII
public import GelfondSarnak.Transfer.TypeIIDiagonalLaw

@[expose] public section

section ScalarCountingScope

/-! # The single scalar event under the unchanged Type-II multiplier law

All scalar geometry is supplied by the actual rounded local grid. The
event is counted before any surviving row, center, clearing factor or
Fourier test is selected. The first multiplier law remains arbitrary.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Paper: b:sp-II, b:sp-scalar. The original diagonal is adjoined to
the actual scalar event under the same product law, before any conditional
distribution or center-dependent row choice can be introduced. -/
theorem typeII_diagonal_scalar_union (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree) (positions : GlobalPosition data)
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N lambda separation rho leading : ℝ} (grid : LocalGrid fixed epsilon N)
    (H R : ℕ) {M : ℕ} (hM : 0 < M) (outer : FiniteLaw (Fin M))
    (hN : 1 ≤ N) (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hlength : N ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ))
    (hbad : letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      (outer.prod (FiniteLaw.uniform (Fin M))).real
        (fun pair => if typeIIScalarBad data degree hdegree positions grid H R
          (testOmega degree lambda separation) rho leading
          ((M + pair.1.val : ℕ) : ℝ) ((M + pair.2.val : ℕ) : ℝ) then 1 else 0) ≤
        252 * (Fintype.card (TypeIILabel data degree hdegree) : ℝ) * H *
          N ^ (-(30 * testOmega degree lambda separation))) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (outer.prod (FiniteLaw.uniform (Fin M))).real
      (fun pair => if M + pair.1.val = M + pair.2.val ∨
        typeIIScalarBad data degree hdegree positions grid H R
          (testOmega degree lambda separation) rho leading
          ((M + pair.1.val : ℕ) : ℝ) ((M + pair.2.val : ℕ) : ℝ) then 1 else 0) ≤
      (252 * (Fintype.card (TypeIILabel data degree hdegree) : ℝ) * H + 1) *
        N ^ (-(30 * testOmega degree lambda separation)) := by
  exact original_diagonal_scalar_union hM outer hs data.bases.count hN hlambda hlambda1 hsep hlength
    (fun pair => typeIIScalarBad data degree hdegree positions grid H R
      (testOmega degree lambda separation) rho leading
      ((M + pair.1.val : ℕ) : ℝ) ((M + pair.2.val : ℕ) : ℝ)) hbad

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end ScalarCountingScope
