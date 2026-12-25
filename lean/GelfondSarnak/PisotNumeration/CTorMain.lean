import GelfondSarnak.PisotNumeration.CTorWindow

/-!
# Quantitative torus probability

Assembly of `CTorCodingStatements β` (see `CTorStatement.lean`) for a Pisot number `β` under weak
finiteness (`c:simultaneous-finiteness`, which enters only through `c:marker`):

* `CTorEndoStatement`: `ctor_endo_statement` (`CTorEndo.lean`);
* `CTorCodeStatement`: `ctor_code_statement` (`c:solenoid-code`, `CTorCoding.lean`);
* `CTorMarkerStatement`: `ctor_marker` (`c:marker`, `CTorMarker.lean`);
* `CTorTrials*`: `ctor_trials_*` (`c:separated-trials`, `CTorTrialsMain.lean`);
* `CTorWindowStatement`: `ctor_window` (`c:window-reading`, `CTorWindow.lean`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Theorem C, case (P): the torus endomorphism, the finite-level codings
(`c:solenoid-code`), the marker (`c:marker`), the separated trials (`c:separated-trials`) and the
window reading (`c:window-reading`). -/
theorem ctor_strandB (hW : WeakFiniteness) (hP : IsPisot β) : CTorCodingStatements β :=
  ⟨ctor_endo_statement hP, ctor_code_statement hP, ctor_marker hW hP, ctor_trials_exact hP,
    ctor_trials_approx hP, ctor_trials_positive hP, ctor_trials_bad hP, ctor_window hW hP⟩

end GelfondSarnak.PisotNumeration
