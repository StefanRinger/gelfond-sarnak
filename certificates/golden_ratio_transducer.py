#!/usr/bin/env python3
"""Exact certificate for the finite golden-ratio transducer in Appendix D.

All computations use integers, polynomials over the integers and Q(sqrt(5));
there is no floating-point arithmetic and no input file.
"""

from __future__ import annotations

from collections import defaultdict, deque
from fractions import Fraction
from itertools import product

from common import dump_json, run


State = tuple[int, int, int, int, int, int, int, int]
Triple = tuple[int, int, int]

CHARACTERISTIC_POLYNOMIAL = (
    "x**8*(-t**2 + x**2)**4*(-t**4 + x**3 - x**2*(t + 1)**2 + x*("
    "2*t**3 + 2*t))"
)


# Polynomials in t with integer coefficients: tuples (c_0, c_1, ...).

def p_add(p, q, sign=1):
    n = max(len(p), len(q))
    out = [(p[i] if i < len(p) else 0) + sign * (q[i] if i < len(q) else 0) for i in range(n)]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def p_mul(p, q):
    if not p or not q:
        return ()
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return p_add(tuple(out), ())


def p_str(p):
    """Descending powers of t, for example ``t**3 + 2*t``."""
    terms = []
    for degree in range(len(p) - 1, -1, -1):
        coefficient = p[degree]
        if not coefficient:
            continue
        assert coefficient > 0
        power = "" if degree == 0 else "t" if degree == 1 else f"t**{degree}"
        if not power:
            terms.append(str(coefficient))
        else:
            terms.append(power if coefficient == 1 else f"{coefficient}*{power}")
    return " + ".join(terms) or "0"


def characteristic_polynomial(matrix):
    """Faddeev-LeVerrier: coefficients in x, constant term first, entries in Z[t]."""
    n = len(matrix)
    support = [[(j, entry) for j, entry in enumerate(row) if entry] for row in matrix]
    coefficients = [()] * n + [(1,)]
    power = [[(1,) if i == j else () for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        product_matrix = []
        for i in range(n):
            row = []
            for j in range(n):
                value = ()
                for middle, entry in support[i]:
                    value = p_add(value, p_mul(entry, power[middle][j]))
                row.append(value)
            product_matrix.append(row)
        trace = ()
        for i in range(n):
            trace = p_add(trace, product_matrix[i][i])
        assert all(c % k == 0 for c in trace)
        coefficients[n - k] = tuple(-c // k for c in trace)
        for i in range(n):
            product_matrix[i][i] = p_add(product_matrix[i][i], coefficients[n - k])
        power = product_matrix
    assert all(not entry for row in power for entry in row)
    return coefficients


def x_mul(p, q):
    """Product of polynomials in x whose coefficients are polynomials in t."""
    out = [()] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = p_add(out[i + j], p_mul(a, b))
    return out


class Quadratic:
    """Numbers a + b*sqrt(5) with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, Quadratic) else Quadratic(other)
        return Quadratic(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-(other if isinstance(other, Quadratic) else Quadratic(other)))

    def __mul__(self, other):
        other = other if isinstance(other, Quadratic) else Quadratic(other)
        return Quadratic(self.a * other.a + 5 * self.b * other.b,
                         self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = other if isinstance(other, Quadratic) else Quadratic(other)
        norm = other.a ** 2 - 5 * other.b ** 2
        return self * Quadratic(other.a / norm, -other.b / norm)

    def __eq__(self, other):
        return (self.a, self.b) == (other.a, other.b)


def carry_bound(a: int, b: int) -> bool:
    """The four exact integer inequalities in the manuscript."""
    return (
        abs(a) <= 22
        and abs(b) <= 10
        and abs(20 * a + 32 * b) <= 240
        and abs(20 * a - 12 * b) <= 200
    )


def successors(state: State):
    parity, old_z, old_p, old_r, a, b, c, d = state
    for z, p, r in product(range(2), repeat=3):
        if old_z * z or old_p * p or old_r * r:
            continue
        signed_r = (-1) ** parity * r
        aa, bb = b - p - z, a + b + 2 * p
        cc, dd = d - signed_r - z, c + d + 2 * signed_r
        if carry_bound(aa, bb) and carry_bound(cc, dd):
            yield (1 - parity, z, p, r, aa, bb, cc, dd), (z, p, r)


def terminal_digits(state: State) -> list[int]:
    parity, old_z, old_p, old_r, a, b, c, d = state
    if parity or old_z:
        return []
    return [
        central
        for central in range(2)
        if not central * old_p
        and not central * old_r
        and b - c - 2 * d - central == 0
        and a + b + c + d + 2 * central == 0
    ]


def sheet(state: State) -> int:
    return (state[4] + 3 * state[5]) % 5


def certificate() -> dict:
    zero: State = (0,) * 8
    reachable = {zero}
    queue = deque([zero])
    outgoing: dict[State, list[tuple[State, Triple]]] = {}
    predecessors: dict[State, set[State]] = defaultdict(set)
    while queue:
        state = queue.popleft()
        outgoing[state] = list(successors(state))
        for target, _ in outgoing[state]:
            predecessors[target].add(state)
            if target not in reachable:
                reachable.add(target)
                queue.append(target)

    trimmed = {state for state in reachable if terminal_digits(state)}
    queue = deque(trimmed)
    while queue:
        target = queue.popleft()
        for source in predecessors[target]:
            if source not in trimmed:
                trimmed.add(source)
                queue.append(source)

    states = sorted(trimmed)
    index = {state: i for i, state in enumerate(states)}
    edges = [
        (index[source], index[target], triple)
        for source in states
        for target, triple in outgoing[source]
        if target in trimmed
    ]
    assert (len(reachable), len(states), len(edges)) == (4053, 46, 69)
    even = [i for i, state in enumerate(states) if state[0] == 0]
    assert even == list(range(20))

    marker_images = [{"word": "", "states": even}]
    current = set(even)
    prefix = ""
    for z in (0, 1, 0, 0):
        prefix += str(z)
        current = {
            target
            for source, target, triple in edges
            if source in current and triple[0] == z
        }
        marker_images.append({"word": prefix, "states": sorted(current)})
    current = {
        source
        for source in current
        if any(a == source and triple[0] == 0 for a, _, triple in edges)
    }
    marked = {sheet(states[i]): i for i in sorted(current)}
    assert [marked[s] for s in range(5)] == [1, 9, 0, 3, 5]
    expected_images = [
        list(range(20)),
        list(range(20, 35)),
        list(range(12, 20)),
        [22, 24, 25, 26, 28, 30, 31, 33, 34],
        [0, 1, 3, 5, 6, 9],
    ]
    assert [row["states"] for row in marker_images] == expected_images

    expected_words = {
        "0000": ([1, 0, 4, 3, 2], [2, 4, 7, 6, 5]),
        "0101": ([1, 0, 4, 3, 2], [5, 4, 7, 7, 5]),
        "0010": ([2, 1, 0, 4, 3], [4, 4, 6, 7, 7]),
        "1001": ([2, 1, 0, 4, 3], [5, 5, 6, 7, 5]),
    }
    short_words = {}
    for word, expected in expected_words.items():
        paths = {(state, 0, s) for s, state in marked.items()}
        for z in map(int, "0" + word + "00100"):
            paths = {
                (target, cost + triple[1] + triple[2], initial_sheet)
                for source, cost, initial_sheet in paths
                for edge_source, target, triple in edges
                if edge_source == source and triple[0] == z
            }
        paths = {
            (target, cost, initial_sheet)
            for target, cost, initial_sheet in paths
            if target in marked.values()
        }
        records = sorted(
            (initial_sheet, sheet(states[target]), cost)
            for target, cost, initial_sheet in paths
        )
        assert [row[0] for row in records] == list(range(5))
        final_sheets = [row[1] for row in records]
        costs = [row[2] for row in records]
        assert (final_sheets, costs) == expected
        short_words[word] = {"final_sheets": final_sheets, "costs": costs}

    vertices = [i for i in even if i != 2]
    vertex_index = {state: i for i, state in enumerate(vertices)}
    size = len(vertices)
    matrix = [[()] * size for _ in range(size)]
    pair_edges = []
    for source in vertices:
        for a, intermediate, first in edges:
            if a != source:
                continue
            for b, target, second in edges:
                if b != intermediate or target not in vertex_index:
                    continue
                cost = sum(first[1:]) + sum(second[1:])
                row, column = vertex_index[source], vertex_index[target]
                matrix[row][column] = p_add(matrix[row][column], (0,) * cost + (1,))
                pair_edges.append(
                    {
                        "source": source,
                        "intermediate": intermediate,
                        "target": target,
                        "triples": [first, second],
                        "cost": cost,
                    }
                )
    assert len(pair_edges) == 46
    excluded_pair_paths = [
        (target, sum(first[1:]) + sum(second[1:]))
        for source, middle, first in edges if source == 2
        for second_source, target, second in edges if second_source == middle
    ]
    assert excluded_pair_paths == [(2, 2)]
    counts = [[sum(entry) for entry in row] for row in matrix]
    fifth = counts
    for _ in range(4):
        fifth = [[sum(row[k] * counts[k][j] for k in range(size)) for j in range(size)]
                 for row in fifth]
    minimum = min(min(row) for row in fifth)
    assert minimum > 0

    # cubic = x^3 - (1+t)^2 x^2 + 2(t^3+t) x - t^4
    cubic = [(0, 0, 0, 0, -1), (0, 2, 0, 2), (-1, -2, -1), (1,)]
    expected = [()] * 8 + [(1,)]
    for _ in range(4):
        expected = x_mul(expected, [(0, 0, -1), (), (1,)])
    expected = x_mul(expected, cubic)
    assert characteristic_polynomial(matrix) == expected

    def cubic_derivative(x_order, t_order, x_value):
        total = Quadratic(0)
        for i, coefficient in enumerate(cubic):
            for j, c in enumerate(coefficient):
                factor = c
                for step in range(x_order):
                    factor *= i - step
                for step in range(t_order):
                    factor *= j - step
                if factor:
                    value = Quadratic(factor)
                    for _ in range(i - x_order):
                        value = value * x_value
                    total = total + value
        return total

    lam = Quadratic(Fraction(3, 2), Fraction(1, 2))
    assert cubic_derivative(0, 0, lam) == Quadratic(0)
    fx, ft = cubic_derivative(1, 0, lam), cubic_derivative(0, 1, lam)
    first = -ft / fx
    second = -(cubic_derivative(0, 2, lam) + ft + 2 * first * cubic_derivative(1, 1, lam)
               + first * first * cubic_derivative(2, 0, lam)) / fx
    mean = first / (2 * lam)
    variance = (second / lam - first * first / (lam * lam)) / 2
    assert mean == Quadratic(1, Fraction(-1, 5))
    assert variance == Quadratic(Fraction(1, 2), Fraction(-7, 50))

    return {
        "arithmetic": "Exact integers, Z[t,x], and Q(sqrt(5)); no floating point",
        "reachable_state_count": len(reachable),
        "trimmed_state_count": len(states),
        "trimmed_edge_count": len(edges),
        "state_coordinate_order": ["parity", "old_z", "old_p", "old_r", "a", "b", "c", "d"],
        "states_lexicographic": states,
        "edges": [{"source": a, "target": b, "triple": lab} for a, b, lab in edges],
        "terminal_digits": {str(i): terminal_digits(state) for i, state in enumerate(states) if terminal_digits(state)},
        "marker_images": marker_images,
        "marked_states_by_sheet": [marked[s] for s in range(5)],
        "short_word_tables": short_words,
        "pair_vertices": vertices,
        "pair_edges": pair_edges,
        "pair_adjacency": [
            {
                "source": source,
                "targets": {
                    str(target): p_str(matrix[vertex_index[source]][vertex_index[target]])
                    for target in vertices
                    if matrix[vertex_index[source]][vertex_index[target]]
                },
            }
            for source in vertices
        ],
        "excluded_even_state_pair_paths": excluded_pair_paths,
        "pair_fifth_power_positive": True,
        "pair_fifth_power_minimum_entry": minimum,
        "characteristic_polynomial_identity": CHARACTERISTIC_POLYNOMIAL,
        "characteristic_polynomial_verified": True,
        "mean_per_input_digit": "1 - sqrt(5)/5",
        "variance_per_input_digit": "1/2 - 7*sqrt(5)/50",
        "all_assertions_passed": True,
    }


def outputs():
    return {"results/golden_ratio_transducer.json": dump_json(certificate(), ensure_ascii=False)}


if __name__ == "__main__":
    run(outputs, "4053 reachable states, 46 trimmed states, 69 edges, 19 pair states, "
                 "46 pair edges, positive fifth power, characteristic polynomial, mean and variance.")
