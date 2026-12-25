#!/usr/bin/env python3
"""Exhaustive check of the framed transitions of the Rudin-Shapiro automaton.

The table is used in the proof of the Rudin-Shapiro corollary in Section 3.
"""
from __future__ import annotations

from common import dump_json, run

STATES = tuple((parity, previous) for parity in range(2) for previous in range(2))


def step(state: tuple[int, int], digit: int) -> tuple[int, int]:
    parity, previous = state
    return (parity ^ (previous & digit), digit)


def compose(after: tuple[int, ...], before: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(after[before[index]] for index in range(len(STATES)))


def outputs():
    transitions = tuple(tuple(STATES.index(step(state, digit)) for state in STATES)
                        for digit in range(2))
    identity = tuple(range(len(STATES)))
    monoid = {identity}
    pending = [identity]
    while pending:
        transform = pending.pop()
        for transition in transitions:
            target = compose(transition, transform)
            if target not in monoid:
                monoid.add(target)
                pending.append(target)

    reachable = {0}
    while True:
        next_reachable = reachable | {transition[state]
                                      for transition in transitions for state in reachable}
        if next_reachable == reachable:
            break
        reachable = next_reachable
    assert reachable == set(identity)
    rank = min(len(set(transform)) for transform in monoid)
    images = sorted({tuple(sorted(set(transform))) for transform in monoid
                     if len(set(transform)) == rank})
    assert rank == 2 and images == [(0, 2), (1, 3)]
    base = images[0]
    reset = transitions[0]
    assert tuple(reset[v] for v in base) == base
    frames = {image: tuple(next(state for state in image if reset[state] == v)
                           for v in base) for image in images}
    rows = []
    framed = {}
    for image_index, image in enumerate(images):
        for digit, transition in enumerate(transitions):
            target = tuple(sorted(transition[state] for state in image))
            permutation = tuple(frames[target].index(transition[state])
                                for state in frames[image])
            assert permutation in [(0, 1), (1, 0)]
            framed[(image_index, digit)] = permutation
            rows.append({'image': image_index, 'digit': digit,
                         'exit_image': images.index(target),
                         'frame_permutation': list(permutation)})
    assert framed == {(0, 0): (0, 1), (0, 1): (0, 1),
                      (1, 0): (0, 1), (1, 1): (1, 0)}
    # This nonidentity element belongs to K_1, so K_1=K=G=S_2.
    assert framed[(1, 1)] != framed[(0, 1)]
    output_counts = [sum(STATES[state][0] == letter for state in image)
                     for image in images for letter in range(2)]
    assert output_counts == [1, 1, 1, 1]

    certificate = {'states': STATES, 'transitions': transitions,
                   'transition_monoid_size': len(monoid), 'minimal_rank': rank,
                   'minimal_images': images, 'rows': rows,
                   'group_order': 2, 'K1_order': 2, 'K_order': 2,
                   'D': 1, 'D0': 1, 'output_counts': output_counts}
    body = [r'\begin{center}',
            r'\begin{tabular}{@{}cccc@{}}', r'\toprule',
            r'$U$ & $d$ & $U d$ & $g(U,d)$\\\midrule']
    for row in rows:
        permutation = '1' if row['frame_permutation'] == [0, 1] else r'\tau'
        body.append(f"$U_{row['image']}$ & ${row['digit']}$ & $U_{row['exit_image']}$ & ${permutation}$\\\\")
    body.extend([r'\bottomrule', r'\end{tabular}', r'\end{center}'])
    return {'results/rudin_shapiro.json': dump_json(certificate),
            '../paper/tables/rudin_shapiro.tex': '\n'.join(body) + '\n'}


if __name__ == '__main__':
    run(outputs, 'two minimal images, four framed transitions, group of order two.')
