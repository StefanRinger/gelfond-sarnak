# Exact finite computations

The scripts recompute the finite tables used in the paper. They use only
Python's standard library, with integers, fractions, polynomials over the
integers and the field Q(√5). There is no floating-point arithmetic.

| Script | What it checks | Used in | Output |
| --- | --- | --- | --- |
| `rudin_shapiro.py` | Minimal images, transitions and group of the Rudin–Shapiro automaton | Section 3 | [data](results/rudin_shapiro.json), [table](../paper/tables/rudin_shapiro.tex) |
| `dependent_bases.py` | Carry defects for the bases 2 and 4 | Section 3 | [data](results/dependent_bases.json), [table](../paper/tables/dependent_bases.tex) |
| `zeckendorf_chain.py` | Transition matrix, mean and variance of the Zeckendorf digit chain | Section 4 | [data](results/zeckendorf_chain.json), [table](../paper/tables/zeckendorf_chain.tex) |
| `golden_ratio_transducer.py` | The 46-state transducer for complete golden-ratio expansions, its characteristic polynomial, mean and variance | Appendix D | [data](results/golden_ratio_transducer.json) |
| `spectral_tables.py` | Matrix and Fourier identities for the substitution examples | Section 6, Appendix F | [data](results/spectral_tables.json), [table](../paper/tables/spectral_tables.tex), [table](../paper/tables/abbb_example.tex) |
| `nonunit_example.py` | Primitivity, irreducibility and roots of the three-letter nonunit example | Section 6 | [data](results/nonunit_example.json), [table](../paper/tables/nonunit_example.tex) |

Compare the recorded files with a fresh computation, from the repository root:

```sh
for s in rudin_shapiro dependent_bases zeckendorf_chain golden_ratio_transducer spectral_tables nonunit_example; do
  python3 certificates/$s.py --check
done
```

Without `--check` a script rewrites its files. All six run in less than a
second. The scripts verify finite identities. The theorems that use them are
proved in the paper and in the Lean formalization, which does not depend on
these scripts.

The scripts are licensed under [Apache 2.0](../LICENSE), the generated TeX
tables under [CC BY 4.0](../paper/LICENSE).
