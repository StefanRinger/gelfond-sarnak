import Lake
open Lake DSL

package GelfondSarnak where
  fixedToolchain := true
  weakLeanArgs := #["-j1", "-DmaxHeartbeats=400000"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Lean formalization of "The Erdős–Borwein constant and the digits of Lambert series". -/
require LambertDigits from git
  "https://github.com/StefanRinger/erdos-borwein-lambert-digits.git" @ "c71cbfc0124c4b0a50bb669d94f092af56ac11f6" / "lean"

@[default_target] lean_lib GelfondSarnak where
  globs := #[`GelfondSarnak, `GelfondSarnak.PaperAudit]
