# Lean formalization

The package and namespace are **`GelfondSarnak`**. The entry points are:

| Entry | Purpose |
| --- | --- |
| [`GelfondSarnak.Paper`](GelfondSarnak/Paper.lean) | 216 statements of the paper, each with its label and number |
| [`GelfondSarnak.PaperAudit`](GelfondSarnak/PaperAudit.lean) | The printed types of these statements, the axioms of each one and a combined axiom check |

`lake build` builds both. The repository contains only the modules that these
entry points import: 4,622 modules, of which 1,216 come from third
parties, and the audit module.

## Build and audit

Install Git and Elan; the audit also needs Bash and Python 3. Run in this
directory:

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

Each module uses one compiler thread, and `LEAN_NUM_THREADS` controls how many
modules are compiled at the same time. Allow about 3 GB of memory per thread. On
Linux, raise the kernel limit on memory maps first, since Lean maps every imported
`.olean` file into memory:

```sh
sudo sysctl -w vm.max_map_count=262144
```

With the default limit of 65,530 the build stops in the top modules with `out of
memory`.

The versions are fixed by `lean-toolchain` and `lake-manifest.json`: Lean
**4.34.1**, Mathlib **`d13f23b723b8a846827a245b89c10fc7d3f11612`** and the package
`LambertDigits` of the author's first paper at commit
**`c71cbfc0124c4b0a50bb669d94f092af56ac11f6`**. Do not run `lake update` to
reproduce this version. Mathlib comes from its official cache. The modules of
`LambertDigits` that are needed and all modules of this package are compiled
locally, which takes about three hours with four cores.

The complete workflow with source inventory, scan for forbidden commands, build
and axiom audit is

```sh
LEAN_NUM_THREADS=4 bash scripts/build-paper-release.sh
```

It writes its report to `.local-verification/`. The two static checks can be run
alone:

```sh
python3 scripts/core-source-manifest.py --entry GelfondSarnak --entry GelfondSarnak.PaperAudit
python3 scripts/core-trust-scan.py --entry GelfondSarnak --entry GelfondSarnak.PaperAudit
```

After the build, `lake env lean GelfondSarnak/PaperAudit.lean` prints the types and
axioms. The recorded output is in
[statement-types.txt](verification/statement-types.txt) and
[axioms.txt](verification/axioms.txt). Every entry depends only on `propext`,
`Classical.choice` and `Quot.sound`. The axioms say nothing about whether a
formal statement expresses the printed one; for that, compare the types with the
paper. [VERIFICATION.md](VERIFICATION.md) describes the checks and their limits.

## Organization

The modules under `GelfondSarnak/` are arranged by the sections of the paper.
The entries in `GelfondSarnak/Paper.lean` are the starting point for reading the
formal results; `GelfondSarnak/MainTheorems/` states Theorems A to E and the
appendix statements in the printed form.

| Part of the paper | Source directories |
| --- | --- |
| Sections 2 and 3, Appendices A and B: arithmetic transfer and digit sums in integer bases (Theorems A and B) | [Arithmetic](GelfondSarnak/Arithmetic/), [ArithmeticTools](GelfondSarnak/ArithmeticTools/), [Carry](GelfondSarnak/Carry/), [Differencing](GelfondSarnak/Differencing/), [Drawing](GelfondSarnak/Drawing/), [Foundation](GelfondSarnak/Foundation/), [Fourier](GelfondSarnak/Fourier/), [Geometry](GelfondSarnak/Geometry/), [GRH](GelfondSarnak/GRH/), [Inverse](GelfondSarnak/Inverse/), [Local](GelfondSarnak/Local/), [LocalLimit](GelfondSarnak/LocalLimit/), [Parameters](GelfondSarnak/Parameters/), [Power](GelfondSarnak/Power/), [Probability](GelfondSarnak/Probability/), [Selection](GelfondSarnak/Selection/), [Stability](GelfondSarnak/Stability/), [Targets](GelfondSarnak/Targets/), [Transfer](GelfondSarnak/Transfer/) |
| Section 3, Appendix B: automatic sequences | [Automata](GelfondSarnak/Automata/), [AutomataComparison](GelfondSarnak/AutomataComparison/), [AutomaticOrbits](GelfondSarnak/AutomaticOrbits/) |
| Section 4, Appendices C and D: Pisot numeration (Theorem C) | [PisotNumeration](GelfondSarnak/PisotNumeration/), [LocalLaws](GelfondSarnak/LocalLaws/), [Pisot](GelfondSarnak/Pisot/), [PisotOrbits](GelfondSarnak/PisotOrbits/), [PisotResidues](GelfondSarnak/PisotResidues/), [Baker](GelfondSarnak/Baker/), [Barge](GelfondSarnak/Barge/), [Subspace](GelfondSarnak/Subspace/) |
| Section 5, Appendix E: morphic sequences (Theorem D) | [Morphic](GelfondSarnak/Morphic/), [MorphicInputs](GelfondSarnak/MorphicInputs/), [MorphicSystems](GelfondSarnak/MorphicSystems/), [Recurrence](GelfondSarnak/Recurrence/) |
| Section 6, Appendix F: substitution spectra (Theorem E) | [Spectral](GelfondSarnak/Spectral/), [SpectralGap](GelfondSarnak/SpectralGap/), [SpectralWords](GelfondSarnak/SpectralWords/), [SharpMaximal](GelfondSarnak/SharpMaximal/), [Effective](GelfondSarnak/Effective/) |
| Riemann hypothesis for Dirichlet characters | [PrimeInputs](GelfondSarnak/PrimeInputs/), [Unconditional](GelfondSarnak/Unconditional/), [Vendor/OAI](GelfondSarnak/Vendor/OAI/) |
| Theorems A to E as printed, statements in the text | [MainTheorems](GelfondSarnak/MainTheorems/), [Supplements](GelfondSarnak/Supplements/), [ProofInputs.lean](GelfondSarnak/ProofInputs.lean) |

The third-party modules are under `GelfondSarnak/Vendor/OAI/` and
`GelfondSarnak/Subspace/Vendor/`; see [THIRD_PARTY.md](THIRD_PARTY.md).

## License

The original code, scripts and documentation are under
[Apache 2.0](../LICENSE), the paper under [CC BY 4.0](../paper/LICENSE). For
third-party code see [NOTICE](../NOTICE) and [THIRD_PARTY.md](THIRD_PARTY.md).
