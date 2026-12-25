#!/usr/bin/env python3
"""Exact finite checks for the substitution examples in the spectral appendix.

Only integer and rational arithmetic is used.
"""
from __future__ import annotations

import itertools
from fractions import Fraction as Q

from common import dump_json, run


def matvec(matrix, vector):
    return [sum(a*b for a, b in zip(row, vector)) for row in matrix]


def polyadd(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a): out[i] += x
    for i, x in enumerate(b): out[i] += x
    return out


def polymul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i+j] += x*y
    return out


def characteristic(matrix):
    """Coefficients in ascending powers of X of det(XI-M)."""
    n = len(matrix)
    result = [0] * (n+1)
    for permutation in itertools.permutations(range(n)):
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(n) for j in range(i+1, n))
        term = [(-1)**inversions]
        for i, j in enumerate(permutation):
            term = polymul(term, [-matrix[i][j], 1] if i == j
                           else [-matrix[i][j]])
        result = polyadd(result, term)
    return result


def incidence(images):
    return [[word.count(j) for j in range(len(images))] for word in images]


def half_point_fourier(images, twice_z):
    """B(z) at a point with coordinates 0 or 1/2, by prefix counts."""
    d = len(images)
    out = [[0] * d for _ in images]
    for i, word in enumerate(images):
        counts = [0] * d
        for letter in word:
            parity = sum(x*y for x, y in zip(counts, twice_z)) % 2
            out[i][letter] += (-1)**parity
            counts[letter] += 1
    return out


def prefix_fourier(images):
    """Fourier entries as exact dictionaries: prefix-count tuple -> coefficient."""
    d = len(images)
    out = [[{} for _ in images] for _ in images]
    for i, word in enumerate(images):
        counts = [0] * d
        for letter in word:
            key = tuple(counts)
            out[i][letter][key] = out[i][letter].get(key, 0) + 1
            counts[letter] += 1
    return out


def sparse_product(a, b):
    result = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x+y for x, y in zip(ka, kb))
            result[k] = result.get(k, 0) + va*vb
    return result


def finite_checks():
    fibonacci = [[0, 1], [0]]
    tribonacci = [[0, 1], [0, 2], [0]]
    fib_m = incidence(fibonacci)
    tri_m = incidence(tribonacci)
    assert characteristic(fib_m) == [-1, -1, 1]
    assert characteristic(tri_m) == [-1, -1, -1, 1]
    z2 = [1, 0, 1]
    assert [x % 2 for x in matvec(tri_m, z2)] == z2
    tri_b = half_point_fourier(tribonacci, z2)
    assert tri_b == [[1, -1, 0], [1, 0, -1], [1, 0, 0]]
    assert characteristic(tri_b) == [-1, 1, -1, 1]
    cases = [([[2, 1], [2, 3]], 4, 1),
             ([[0, 1], [2, 1]], 2, -1),
             ([[1, 1], [2, 2]], 3, 0)]
    v, w, u = [1, 2], [1, -1], [1, 1]
    records = []
    for matrix, lam, beta in cases:
        assert matvec(matrix, v) == [lam*x for x in v]
        assert matvec(matrix, w) == [beta*x for x in w]
        assert characteristic(matrix) == [lam*beta, -lam-beta, 1]
        records.append(dict(matrix=matrix, eigenvalues=[lam, beta]))
    assert [3*x for x in u] == [2*x+y for x, y in zip(v, w)]
    assert matvec(cases[2][0], u) == [2*x for x in v]
    non_pisot = incidence([[0, 1, 1, 1], [0]])
    assert non_pisot == [[1, 3], [1, 0]]
    assert characteristic(non_pisot) == [-3, -1, 1]
    non_pisot_square = [[sum(x*y for x, y in zip(row, col))
                        for col in zip(*non_pisot)] for row in non_pisot]
    assert non_pisot_square == [[4, 3], [1, 3]]
    assert all(x > 0 for row in non_pisot_square for x in row)
    non_pisot_b = prefix_fourier([[0, 1, 1, 1], [0]])
    assert non_pisot_b == [
        [{(0, 0): 1}, {(1, 0): 1, (1, 1): 1, (1, 2): 1}],
        [{(0, 0): 1}, {}],
    ]
    determinant = sparse_product(non_pisot_b[0][0], non_pisot_b[1][1])
    for k, coefficient in sparse_product(non_pisot_b[0][1], non_pisot_b[1][0]).items():
        determinant[k] = determinant.get(k, 0) - coefficient
    determinant = {k: v for k, v in determinant.items() if v}
    assert determinant == {(1, 0): -1, (1, 1): -1, (1, 2): -1}
    assert polymul([1, 1, 1], [-1, 1]) == [-1, 0, 0, 1]
    return dict(fibonacci_matrix=fib_m, tribonacci_matrix=tri_m,
                tribonacci_twice_fixed_point=z2, tribonacci_fourier=tri_b,
                tribonacci_fourier_characteristic=[-1, 1, -1, 1],
                reducible_cases=records, v=v, w=w, u=u,
                non_pisot_matrix=non_pisot,
                non_pisot_square=non_pisot_square,
                non_pisot_characteristic=[-3, -1, 1],
                non_pisot_fourier_matrix=[
                    [[dict(prefix_count=list(k), coefficient=v)
                      for k, v in sorted(entry.items())] for entry in row]
                    for row in non_pisot_b],
                non_pisot_fourier_determinant=[
                    dict(prefix_count=list(k), coefficient=v)
                    for k, v in sorted(determinant.items())],
                non_pisot_cyclotomic_identity="(Y-1)(1+Y+Y^2)=Y^3-1")


TABLE = r"""% Generated by certificates/spectral_tables.py
\begin{table}[htbp]
\centering
\caption{Exact finite diagnostics. In the last three rows
$v=(1,2)^{\mathsf t}$, $w=(1,-1)^{\mathsf t}$,
$u=(1,1)^{\mathsf t}$ and $3u=2v+w$.}
\label{e:finite-check-table}
\begin{tabular}{@{}p{.18\textwidth}p{.34\textwidth}p{.41\textwidth}@{}}
\toprule
Case & Data & Exact identity\\
\midrule
Fibonacci & $a\mapsto ab,\ b\mapsto a$ & $\det(XI-M)=X^2-X-1$\\
Tribonacci & $a\mapsto ab,\ b\mapsto ac,\ c\mapsto a$ &
$z_*=(1,0,1)^{\mathsf t}/2$ is fixed;
$\det(XI-B(z_*))=(X-1)(X^2+1)$\\
Neutral $+1$ & $M=\left(\begin{smallmatrix}2&1\\2&3\end{smallmatrix}\right)$ &
$Mv=4v$, $Mw=w$\\
Neutral $-1$ & $M=\left(\begin{smallmatrix}0&1\\2&1\end{smallmatrix}\right)$ &
$Mv=2v$, $Mw=-w$\\
Rank one & $M=\left(\begin{smallmatrix}1&1\\2&2\end{smallmatrix}\right)$ &
$Mv=3v$, $Mw=0$, $Mu=2v$\\
\bottomrule
\end{tabular}
\end{table}
"""


ABBB_TABLE = r"""% Generated by certificates/spectral_tables.py
\begin{table}[htbp]
\centering
\caption{Exact data for $a\mapsto abbb$, $b\mapsto a$.
Here $X=\mathrm e(z_a)$ and $Y=\mathrm e(z_b)$.}
\label{ex:abbb-data}
\begin{tabular}{@{}ll@{}}
\toprule
Quantity & Value\\
\midrule
Row incidence matrix & $M=\left(\begin{smallmatrix}1&3\\1&0\end{smallmatrix}\right)$\\
Positive square & $M^2=\left(\begin{smallmatrix}4&3\\1&3\end{smallmatrix}\right)$\\
Characteristic polynomial & $T^2-T-3$\\
Perron root and conjugate & $\theta=(1+\sqrt{13})/2$, $\beta=(1-\sqrt{13})/2$\\
Fourier matrix & $B(z)=\left(\begin{smallmatrix}1&X(1+Y+Y^2)\\1&0\end{smallmatrix}\right)$\\
Fourier determinant & $\det B(z)=-X(1+Y+Y^2)$\\
Cyclotomic identity & $(Y-1)(1+Y+Y^2)=Y^3-1$\\
\bottomrule
\end{tabular}
\end{table}
"""


def outputs():
    return {"results/spectral_tables.json": dump_json(finite_checks()),
            "../paper/tables/spectral_tables.tex": TABLE,
            "../paper/tables/abbb_example.tex": ABBB_TABLE}


if __name__ == "__main__":
    run(outputs, "matrix and Fourier identities of the five examples and of a -> aaab, b -> abbb.")
