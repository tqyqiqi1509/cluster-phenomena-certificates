#!/usr/bin/env python3
"""Independent D4/D5/D6 full-row restriction and literal-object audit.

This check does not reprove the D8 exchange bijections. It treats the D8
exchange catalogue as the finite input audited by the separate finite proof,
then independently reconstructs the rectangle, restricts directions, closes
each resulting full-row mutation pattern, and checks the exact P/Q/C lists.
No cached receipt, compatibility list, or seed traversal module is imported.
"""
import argparse
import hashlib
import json
import sys
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label,) + details)


def rectangle(N, mutable):
    labels = ([('R', t) for t in range(3, N + 1)]
              + [('S', t) for t in range(4, N + 1)]
              + [('T', t) for t in range(4, N + 1)])
    triples = {('R', t): (1, 2, t) for t in range(3, N + 1)}
    triples.update({('S', t): (1, t - 1, t) for t in range(4, N + 1)})
    triples.update({('T', t): (t - 2, t - 1, t) for t in range(4, N + 1)})
    cols = {}
    for k, t in mutable:
        if k == 'R':
            plus = [('R', t + 1), ('S', t)]
            minus = [('R', t - 1), ('S', t + 1)]
        elif t == 4:
            plus = [('S', 5), ('T', 4)]
            minus = [('R', 4), ('T', 5)]
        else:
            plus = [('S', t + 1), ('T', t), ('R', t - 1)]
            minus = [('S', t - 1), ('R', t), ('T', t + 1)]
        cols[k, t] = Counter(plus)
        cols[k, t].subtract(minus)
    return triples, {triples[row]: tuple(cols[col][row] for col in mutable)
                     for row in labels}


def canonical_object(v, cube_target=None):
    require(v.get('sign', 1) == 1, 'positive_literal_object', v)
    if v['kind'] == 'plucker':
        return ('P', tuple(x + 1 for x in v['indices']))
    if v['kind'] == 'hexapod':
        a, b, c, d, e, f = [x + 1 for x in v['indices']]
        return ('Q', tuple(sorted((a, b, c, d, e, f))),
                tuple(sorted(tuple(sorted(p)) for p in ((a, f), (b, c), (d, e)))))
    require(v['kind'] == 'double_meet', 'known_D_kind', v)
    content = tuple(sorted(x + 1 for x in [v['center']] + v['left'] + v['right']))
    require(cube_target == 41, 'C_terminal_41', v, cube_target)
    require(v['repeated'] + 1 == 1 and Counter(content)[1] == 2,
            'C_adjacent_sorted_double_claw_at_1', v)
    return ('C', content, cube_target)


def q_object(indices):
    return canonical_object({'kind': 'hexapod', 'sign': 1,
                             'indices': [x - 1 for x in indices]})


def expected_objects(n):
    N = n + 2
    excluded = {(1, 2, 3), (1, 2, N)} | {(1, j, j + 1) for j in range(5, N)}
    out = {('P', (1, i, j)) for i, j in combinations(range(2, N + 1), 2)
           if (1, i, j) not in excluded}
    out |= {('P', I) for I in combinations(range(2, 7), 3)
            if I not in {(2, 3, 4), (3, 4, 5), (4, 5, 6)}}
    out |= {q_object((1, 2, 3, 4, 5, 6)), q_object((2, 3, 4, 5, 6, 1))}
    out |= {q_object((*four, t, 1)) for t in range(7, N + 1)
            for four in combinations(range(2, 7), 4)}
    out |= {('C', (1, 1, 2, 3, 4, 5, 6, i, j), 41)
            for i, j in combinations(range(7, N + 1), 2)}
    require(len(out) == n * n, 'expected_object_count', n, len(out))
    return out


def mutate(B, k):
    return tuple(tuple(-B[i][j] if i == k or j == k else
                       B[i][j] + max(B[i][k], 0) * max(B[k][j], 0)
                       - max(-B[i][k], 0) * max(-B[k][j], 0)
                       for j in range(len(B[0]))) for i in range(len(B)))


def canonical(ids, B):
    r = len(ids)
    p = sorted(range(r), key=lambda k: ids[k])
    return (tuple(ids[k] for k in p),
            tuple(tuple(B[i][j] for j in p) for i in p + list(range(r, len(B)))))


def audit_link(n, data, signatures, rules):
    old_rows = tuple(range(8)) + tuple(range(-1, -15, -1))
    mutable = tuple(range(n - 2)) + (6, 7)
    frozen = tuple(i for i in old_rows if i not in mutable)
    rows = mutable + frozen
    oldpos = {i: k for k, i in enumerate(old_rows)}
    B = tuple(tuple(-data['initial_matrix'][oldpos[i]][oldpos[j]]
                    for j in mutable) for i in rows)
    initial_labels = {i: tuple(data['initial_labels'][oldpos[i]]) for i in rows}
    active = [('R', t) for t in range(4, n + 2)] + [('S', 4), ('S', 5)]
    _, small = rectangle(n + 2, active)
    nonzero = {initial_labels[i]: row for i, row in zip(rows, B) if any(row)}
    require(nonzero == {label: row for label, row in small.items() if any(row)},
            'exact_full_nonzero_small_seed', n)
    zero_indices = tuple(k for k, row in enumerate(B) if not any(row))
    require(all(k >= n for k in zero_indices), 'only_frozen_zero_rows', n)
    key, B = canonical(mutable, B)
    seen, pending = {key: B}, deque([key])
    objects, used = set(), set()
    revisit_count = 0
    first_words = {key: ()}
    witnesses = {}
    while pending:
        ids = pending.popleft()
        B = seen[ids]
        row_ids = ids + frozen
        objects.update(ids)
        for i in ids:
            witnesses.setdefault(i, first_words[ids])
        require(all(not any(B[k]) for k in zero_indices), 'extra_zero_rows_stay_zero', n, ids)
        for k in range(n):
            rhs = tuple(sorted(tuple(sorted((row_ids[i], abs(B[i][k]))
                                            for i in range(len(rows)) if sign * B[i][k] > 0))
                               for sign in (1, -1)))
            require((ids[k], rhs) in rules, 'restricted_full_column_has_proved_D8_exchange', n, ids, k, rhs)
            new, exid = rules[ids[k], rhs]
            require(new not in frozen and new not in set(ids) - {ids[k]},
                    'new_mutable_not_frozen_or_repeated', n, ids, new)
            used.add(exid)
            nxt = list(ids)
            nxt[k] = new
            newkey, newB = canonical(tuple(nxt), mutate(B, k))
            if newkey in seen:
                require(seen[newkey] == newB, 'literal_full_B_revisit', n, newkey)
                revisit_count += 1
            else:
                seen[newkey] = newB
                first_words[newkey] = first_words[ids] + (ids[k],)
                pending.append(newkey)
    actual = {signatures[i] for i in objects}
    expected = expected_objects(n)
    require(len(actual) == len(objects), 'distinct_literal_state_objects', n)
    require(actual == expected, 'advertised_Dn_list_exactly_equals_restricted_closure',
            n, sorted(actual - expected), sorted(expected - actual))
    expected_clusters = {4: 50, 5: 182, 6: 672}[n]
    require(len(seen) == expected_clusters, 'D_link_cluster_count', n, len(seen))
    kinds = Counter(sig[0] for sig in actual)
    return {
        'status': 'PASS', 'rank': n, 'physical_labels': list(range(1, n + 3)),
        'retained_original_rows': len(rows), 'extra_zero_rows': [list(initial_labels[rows[k]]) for k in zero_indices],
        'frozen_former_mutable_ids': [i for i in frozen if i >= 0],
        'seeds': len(seen), 'directed_mutations': n * len(seen),
        'distinct_exchanges': len(used), 'full_matrix_revisits': revisit_count,
        'mutable_objects': len(objects), 'kind_counts': dict(sorted(kinds.items())),
        'variable_ids': sorted(objects), 'literal_P_Q_C_signature_check': True,
        'all_C_targets': sorted({signatures[i][2] for i in objects if signatures[i][0] == 'C'}),
        'mutation_witnesses_as_replaced_object_ids': {str(i): witnesses[i] for i in sorted(objects)},
    }


def run(source, output=None, verbose=True):
    raw = source.read_bytes()
    data = json.loads(raw)
    signatures = {int(i): canonical_object(v, data['cube'].get(i)) for i, v in data['vars'].items()}
    active = [('R', t) for t in range(4, 10)] + [('S', 4), ('S', 5)]
    _, reconstructed = rectangle(10, active)
    require(all(tuple(-x for x in row) == reconstructed[tuple(label)]
                for row, label in zip(data['initial_matrix'], data['initial_labels'])),
            'independent_D8_full_rectangle_formula')
    rules = {}
    for exid, (pair, plus, minus) in enumerate(data['exchanges']):
        rhs = tuple(sorted(tuple(sorted(Counter(word).items())) for word in (plus, minus)))
        for old, new in (pair, pair[::-1]):
            require((old, rhs) not in rules, 'unique_exchange_dictionary', exid)
            rules[old, rhs] = (new, exid)
    report = {
        'status': 'PASS', 'source': str(source.resolve()),
        'source_sha256': hashlib.sha256(raw).hexdigest(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'python_executable': sys.executable,
        'checked_scope': 'Literal full-row D4/D5/D6 restricted mutation closure and exact manuscript P/Q/C lists, using the separately proved D8 exchange records. No prior receipt is loaded.',
        'links': {f'D{n}': audit_link(n, data, signatures, rules) for n in (4, 5, 6)},
    }
    if output is not None:
        output.write_text(json.dumps(report, indent=2) + '\n')
    if verbose:
        print(json.dumps({k: {a: b for a, b in v.items() if a in
                         ('status', 'seeds', 'directed_mutations', 'distinct_exchanges', 'mutable_objects', 'kind_counts')}
                      for k, v in report['links'].items()}, indent=2))
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=Path(__file__).resolve().parents[1] / 'data/d8/model.json')
    parser.add_argument('--output', type=Path, default=Path(__file__).with_suffix('.receipt.json'))
    args = parser.parse_args()
    run(args.source, args.output)
