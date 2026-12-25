# Gelfond's problem for polynomials and Sarnak's conjecture for morphic sequences

Paper and Lean 4 formalization by **Stefan Ringer** (December 2026).

**Read:** [Overview, 6 pages (PDF)](paper/overview.pdf) · [Complete paper, 251 pages (PDF)](paper/gelfond_sarnak_morphic.pdf) · [Preprint, Hexagon 2612.02705](https://hexagonmath.org/abs/2612.02705)

## Main results

- **Digit sums along polynomials.** Let $s_q(n)$ be the sum of the base-$q$ digits of $n$. For distinct bases $q_1,\dots,q_r$ and moduli $m_i$ coprime to $q_i-1$, the residues $s_{q_i}(\lfloor F(n+j)\rfloor) \bmod m_i$ are jointly equidistributed with a power saving, over all integers $n$ and over the primes. Here $F$ is any real polynomial of degree at least two with positive leading coefficient, or $F(x)=\lambda x^c$ with $\lambda>0$ and nonintegral $c>1$. Together with a one-position version for rational affine $F$, this answers the three questions of Gelfond from 1968 for these moduli.
- **Automatic sequences.** Every automatic sequence $a$ satisfies $\sum_{n\le x}\mu(n)a(P(n))=o(x)$ for every polynomial $P$ with nonnegative integer values, and a prime number theorem along $P$ holds if $a$ is primitive. These are two conjectures of Drmota and Rivat. The letters of $a$ have the same densities along $\lfloor n^c\rfloor$ as along the integers, for every nonintegral $c>1$, as conjectured by Adamczewski, Drmota and Müllner.
- **Zeckendorf and other Pisot numeration systems.** Residue laws, local limit theorems, Möbius orthogonality and prime number theorems hold for Zeckendorf, multinacci, Ostrowski and Pisot expansions, also along polynomials. This covers Problems 3–10 of Drmota, Müllner and Spiegelhofer; the paper states the exact range for each of them.
- **Sarnak's conjecture for morphic sequences.** Every morphic sequence is orthogonal to every bounded multiplicative function with mean value zero on all arithmetic progressions, uniformly on its orbit closure. For the Möbius and Liouville functions the strong MOMO property holds, so Sarnak's conjecture is true for the orbit closure of every morphic sequence.
- **Substitution spectra.** Every primitive substitution on two letters has purely singular spectrum. This answers a question of Solomyak. For these substitutions and for irreducible Pisot substitutions the paper gives power-saving bounds for the Fourier cocycle and for exponential sums over words.

**Method.** The results on digits vary the digits in one short window and keep the rest fixed. If two choices give different phases, the average over the window contracts, and a polynomial supplies many windows that are almost independent. For general morphic sequences the substitution provides the scales, and orbits at two prime speeds are compared.

## What is not claimed

- For moduli that share a factor with $q-1$, the digit-sum residues are not uniform in general. The paper determines the main term.
- The theorem on all morphic sequences concerns linear times. Polynomial times are treated for automatic sequences and for the Pisot systems listed in the paper.
- Some power savings, and only these, use the generalized Riemann hypothesis for Dirichlet characters, for which there is a formal proof in the `openai/math` collection. They are marked in the paper. The Lean proof includes this input.
- The statement on singular spectrum allows atoms. Pure point spectrum is not claimed.

## Formal verification

- **What is verified:** Theorems A to E exactly as printed, and the other numbered theorems, propositions, lemmas and corollaries of the paper: 211 entries, together with five statements from the running text. Two further lemmas are steps inside a formal proof without an entry of their own; Appendix G of the paper names them. The Lean package and namespace are `GelfondSarnak`, with entry points `GelfondSarnak.Paper` and `GelfondSarnak.PaperAudit`.
- **Axioms:** Every verified statement depends only on the standard axioms `propext`, `Quot.sound` and `Classical.choice`. No theorem from the literature is assumed: the two-point estimate, the short-interval estimates, the bound for linear forms in logarithms, the subspace theorem, weak finiteness of Pisot bases and the Riemann hypothesis for Dirichlet characters are all proved in Lean, here or in the pinned dependencies.
- **Details:** [VERIFICATION.md](lean/VERIFICATION.md) records the build, the axiom check and the source inventory. Appendix G of the paper gives the Lean name of every statement.

## Reproduction

- **Lean:** The versions of Lean (4.34.1), Mathlib and the package `LambertDigits` of the author's [first paper](https://github.com/StefanRinger/erdos-borwein-lambert-digits) are pinned. In `lean/`, run `lake exe cache get` and `lake build`. The build compiles about 4,600 modules of this repository and takes about three hours with four cores. On Linux the kernel limit `vm.max_map_count` must first be raised to 262,144; see the [Lean README](lean/README.md).
- **Paper:** With TeX Live and latexmk installed, run `python3 paper/build_paper.py` in the repository root.
- **Tables:** The [certificate scripts](certificates/README.md) recompute the finite tables of the paper with exact arithmetic. They need only Python's standard library.

## Third-party code

The formalization includes 1,081 modules from `openai/math` (proof of the generalized Riemann hypothesis for Dirichlet characters) and 135 modules from Ralf Stephan's [Subspace-Theorems](https://github.com/rwst/subspace-theorems), both under Apache 2.0 with their licenses retained. See [NOTICE](NOTICE) and [THIRD_PARTY.md](lean/THIRD_PARTY.md).

## Authorship and AI assistance

This paper and its formalization were prepared with substantial assistance from AI systems, which are named on the first page of the paper. They drafted most of the text, the proofs and the Lean code under the author's direction. The author takes full responsibility for the content.

## License and citation

- **Paper, TeX, PDFs, figures and tables:** [CC BY 4.0](paper/LICENSE).
- **Original Lean code, scripts and documentation:** [Apache 2.0](LICENSE).

To cite the paper, use [CITATION.cff](CITATION.cff).
