# Origin of the files in `Vendor/OAI/`

The 1,081 files below this directory come from

* **openai/math**, https://github.com/openai/math, directory `lean/OAI/`,
* license Apache 2.0 (`LICENSE` in this directory; some files carry the header of
  their original authors, for example "The Formal Conjectures Authors"),
* source state: merge commit `0a7d702ba75db81ba09de7600adeefcd637588c1`
  (Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, as in this project).

They are exactly the import closure of
`OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean` inside `OAI.*`:
1,081 modules, about 200,000 lines, with no dependency other than Mathlib. That file
contains `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, the Riemann hypothesis for
primitive Dirichlet characters. This project derives the statement for all Dirichlet
characters from it in `GelfondSarnak/Unconditional/GRHBridge.lean`.

## Changes

* Module paths: `OAI.X` became `GelfondSarnak.Vendor.OAI.X` in the `import` lines
  (2,600 lines). Namespaces and declaration names are unchanged.
* No other change.
