# Third-party sources

The repository contains two externally sourced families of modules. Only the
modules that the proofs import are included. The notice next to each family
names the pinned source and lists every change.

| Source | Modules | Pinned revision | License |
| --- | ---: | --- | --- |
| [openai/math](https://github.com/openai/math), directory `lean/OAI` | 1,081 | `0a7d702ba75db81ba09de7600adeefcd637588c1` | Apache 2.0, [license](GelfondSarnak/Vendor/OAI/LICENSE), [notice](GelfondSarnak/Vendor/OAI/NOTICE.md) |
| [Subspace-Theorems](https://github.com/rwst/subspace-theorems) by Ralf Stephan | 135 | `e345643c2531c6902c38d316c3490f5b55b182cc` | Apache 2.0, [license](GelfondSarnak/Subspace/Vendor/LICENSE), [notice](GelfondSarnak/Subspace/Vendor/NOTICE.md) |

The first family proves the generalized Riemann hypothesis for primitive
Dirichlet characters, `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`.
The paper uses it only for the power savings that are marked in the text as
depending on Dirichlet GRH. The second family proves the subspace theorem for linear forms in general
position. It enters Theorem C(ii).

## The first paper

The formalization depends on the package `LambertDigits`, the Lean
formalization of the author's paper on the Erdős–Borwein constant
([repository](https://github.com/StefanRinger/erdos-borwein-lambert-digits),
commit `c71cbfc0124c4b0a50bb669d94f092af56ac11f6`, Apache 2.0). Lake fetches it
at this commit. It supplies the two-point correlation estimate for the Möbius
and Liouville functions and several estimates for primes and multiplicative
functions. That package contains third-party modules of its own, described in
its `lean/THIRD_PARTY.md`; seven of them, a port of StrongPNT, are not covered
by the license of either repository.

The following modules here were adapted from modules of that package. Each
file names its source.

Adapted with changes, each naming its source file and revision:

- `GelfondSarnak/Fourier/FejerKernel.lean`, `GelfondSarnak/Fourier/GeometricSum.lean`;
- `GelfondSarnak/GRH/BorelCaratheodory.lean`, `LFunctionGrowth.lean`, `LFunctionRemainder.lean`,
  `Logarithm.lean`, `LogLocal.lean`, `Periodic.lean`, `PerronInversion.lean`, `PerronKernel.lean`,
  `PerronRectangle.lean`, `PerronSeries.lean`.

Generalizing modules of the formalization of linear forms in two logarithms in
`LambertDigits/Transcendence/LinearForms/` to three logarithms, or following their
structure: `GelfondSarnak/Baker/AnalyticBounds.lean`, `AnalyticBudget.lean`,
`AnalyticJets.lean`, `GapDenominator.lean`, `GapField.lean`, `GapHouse.lean`,
`MainKernel.lean`, `ParamArithmetic.lean`, `ParityJets.lean`, `SiegelMatrix.lean`.

`GelfondSarnak/Unconditional/OpenAIStatements.lean` repeats the definition
`trivialZeros` from `openai/math` (Apache 2.0) in order to state the type of the
imported theorem.

## Dependencies

Lean, Mathlib and their dependencies are fetched at their pinned versions and
keep their licenses. The original code of this repository is under
[Apache 2.0](../LICENSE), the paper under [CC BY 4.0](../paper/LICENSE).
Authorship of a dependency does not imply authorship or endorsement of the
results of this paper.
