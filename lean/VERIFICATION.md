# Verification results

Verification date: **25 December 2026**.

## Scope

The default build covers `GelfondSarnak` and `GelfondSarnak.PaperAudit`:
**4,622 modules** of this package including the audit module. Of these,
1,216 are third-party modules. The build also compiles 1,938 modules
of the package `LambertDigits`, which contains the formalization of the author's
first paper.

`GelfondSarnak.Paper` has **216 entries**, one for each statement listed in
Appendix G of the paper. They include Theorems A to E. The entries have no hypotheses beyond those of the
printed statements. In particular the two-point
estimate, the weak finiteness of Pisot bases, the subspace theorem, the lower bound
for linear forms in logarithms and the Riemann hypothesis for Dirichlet characters are
proved in the build, in the form in which the paper uses them.

## Recorded checks

| Check | Observed result |
| --- | --- |
| Lean | 4.34.1 |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612`, from the official cache |
| Build | `lake build`, exit 0; 15,485 jobs |
| Elaboration limit | 400,000 heartbeats, set in `lakefile.lean` |
| Second check without building | `lake --log-level=error build --no-build`, exit 0 |
| Statement types | all 216 entries printed |
| Axioms | all 216 entries and their combination use only `propext`, `Classical.choice`, `Quot.sound` |
| Source scan | 4,622 modules; no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`, no unknown or trust-sensitive option, no unresolved import, no import cycle |
| Sources and artifacts | hashes of the sources, the build traces and the compiled files recorded together |

The recorded build ran in a Linux container with four cores and 15 GB of memory. It
started from empty build directories of this package and of `LambertDigits`; Mathlib
came from the official cache. The run of `scripts/build-paper-release.sh`, including
the source scans and the audit, took 2.8 hours. The audit checked the build trace and
the compiled file of each of the 4,622 modules. The kernel setting `vm.max_map_count`
was 262,144; Lean maps every imported `.olean` file into memory.

## Records

The directory [verification/](verification/) contains

- [statement-types.txt](verification/statement-types.txt): the types of the entries;
- [axioms.txt](verification/axioms.txt): the axioms of each entry and of their combination;
- [core-source-manifest.json](verification/core-source-manifest.json): all modules with
  imports and hashes;
- [trust-summary.json](verification/trust-summary.json): the result of the source scan;
- [build-summary.json](verification/build-summary.json): the outcome of the build and the audit;
- [build-artifact-bindings.json](verification/build-artifact-bindings.json): the hashes of
  sources and compiled files;
- [paper-binding.json](verification/paper-binding.json): the hashes of the two PDFs;
- [paper-and-numerics.json](verification/paper-and-numerics.json): the typesetting checks of
  the two PDFs and the run of the certificate scripts.

To create these records again, follow [README.md](README.md). Lean's kernel checks the
proofs, and the axiom report lists what they depend on. Neither says whether a formal
statement expresses the printed one. For that, compare the printed types with the paper.

## Paper and exact computations

The paper has 251 pages and the overview 6. Both build without undefined
or duplicate references and without overfull boxes. The scripts in
[certificates/](../certificates/) were run again and reproduced their stored results and the
tables of the paper byte for byte. The formal proofs do not use these results.

## Third-party code

See [THIRD_PARTY.md](THIRD_PARTY.md) and [NOTICE](../NOTICE).
