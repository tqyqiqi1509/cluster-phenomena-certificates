#!/usr/bin/env python3
"""Complete E8/D8 extended-seed closure, using audited exact objects.

Run with ``sage -python code/seed_closure.sage`` from the package directory.
Only Python's standard library is used.  No search/discovery code is loaded.
The shared terminal API returns (models, report); its lambda entries are
doubled physical q-exponents, so this module checks evenness before halving.
"""
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import sys
import time
from collections import Counter, defaultdict, deque
from itertools import combinations, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_SOURCES = HERE.parent / "data"


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label,) + details)


def rectangles(ambient, active):
    """Reconstruct the entire rectangular ice seed; retain every frozen row."""
    width = ambient - 3
    active = tuple(active)
    keys = active + ((0, 0),) + tuple(
        (i, j) for i in range(1, 4) for j in range(1, width + 1)
        if (i, j) not in active)
    rank = len(active)
    position = {key: i for i, key in enumerate(keys)}
    matrix = [[0] * rank for _ in keys]

    def arrow(a, b):
        i, j = position[a], position[b]
        if j < rank:
            matrix[i][j] += 1
        if i < rank:
            matrix[j][i] -= 1

    arrow((0, 0), (1, 1))
    for i in range(1, 4):
        for j in range(1, width + 1):
            if j < width:
                arrow((i, j), (i, j + 1))
            if i < 3:
                arrow((i, j), (i + 1, j))
            if i < 3 and j < width:
                arrow((i + 1, j + 1), (i, j))
    labels = tuple((1, 2, 3) if i == 0 else
                   tuple(range(1, 4 - i)) + tuple(range(4 - i + j, 4 + j))
                   for i, j in keys)
    return labels, tuple(map(tuple, matrix))


def initial_seed(name, model, sources):
    if name == "E8":
        active = [(i, j) for i in (1, 2) for j in range(1, 5)]
        raw = json.loads((sources / "e8/catalog.json").read_text())
    else:
        active = [(1, j) for j in range(1, 7)] + [(2, 1), (2, 2)]
        raw = json.loads((sources / "d8/model.json").read_text())
    labels, matrix = rectangles(model.n, active)
    require(labels == tuple(map(tuple, raw["initial_labels"])),
            "literal_initial_rectangular_labels", name)
    if name == "D8":
        require(matrix == tuple(map(tuple, raw["initial_matrix"])),
                "reconstructed_complete_D8_matrix", name)
    rank = len(active)
    frozen = tuple(-i - 1 for i in range(len(labels) - rank))
    ids = tuple(range(rank))
    for identifier, label in zip(ids + frozen, labels):
        v = model.vars[identifier]
        require(v["kind"] == "plucker" and v.get("sign", 1) == 1 and
                tuple(v["indices"]) == tuple(x - 1 for x in label),
                "initial_literal_Plucker_object", name, identifier)
    require(set(frozen) == {i for i in model.vars if i < 0},
            "all_frozen_rows_retained", name)
    return ids, frozen, matrix, labels


def coordinate_polynomial(polynomial):
    """Expand determinant products in independent 3-by-N matrix entries.

    This is exact symbolic expansion over Z, with no evaluation fingerprints.
    It verifies distinct catalog objects, including frozen Plucker variables.
    """
    result = defaultdict(int)
    signs = [(p, (-1) ** sum(p[i] > p[j] for i in range(3)
                             for j in range(i + 1, 3)))
             for p in permutations(range(3))]
    for minors, coefficient in polynomial.items():
        terms = {(): coefficient}
        for column in minors:
            expanded = defaultdict(int)
            for old, factor in terms.items():
                for permutation, sign in signs:
                    monomial = tuple(sorted(old + tuple(3 * column[j] + permutation[j]
                                                       for j in range(3))))
                    expanded[monomial] += factor * sign
            terms = {monomial: value for monomial, value in expanded.items() if value}
        for monomial, value in terms.items():
            result[monomial] += value
    return tuple(sorted((monomial, value) for monomial, value in result.items() if value))


def monomial(word):
    return tuple(sorted(Counter(word).items()))


def exchange_rules(model):
    rules = defaultdict(list)
    for index, (pair, plus, minus) in enumerate(model.exchanges):
        require(len(pair) == 2 and pair[0] != pair[1], "exchange_source_pair", index)
        rhs = tuple(sorted((monomial(plus), monomial(minus))))
        for old, new in (pair, pair[::-1]):
            rules[old, rhs].append((new, index))
    require(all(len(choices) == 1 for choices in rules.values()),
            "unique_full_column_exchange_dictionary", model.name)
    require(len(rules) == 2 * len(model.exchanges), "both_exchange_directions", model.name)
    return {key: choices[0] for key, choices in rules.items()}


def mutate_matrix(matrix, k):
    rank = len(matrix[0])
    return tuple(tuple(
        -matrix[i][j] if i == k or j == k else
        matrix[i][j] + max(matrix[i][k], 0) * max(matrix[k][j], 0)
        - max(-matrix[i][k], 0) * max(-matrix[k][j], 0)
        for j in range(rank)) for i in range(len(matrix)))


def mutate_lambda(lam, matrix, k):
    """Compute the complete E^T Lambda E matrix, including frozen rows.

    E equals the identity except for its k-th column: E_kk = -1 and
    E_ik = [b_ik]_+ for i != k.  Both multiplications are performed; the
    diagonal is computed rather than assigned to zero, and unchanged
    mutable/frozen and frozen/frozen entries remain in the full comparison.
    """
    column = [(k, -1)] + [(i, row[k]) for i, row in enumerate(matrix)
                          if i != k and row[k] > 0]
    out = [list(row) for row in lam]
    out[k] = [sum(value * lam[i][j] for i, value in column)
              for j in range(len(lam))]
    for i in range(len(lam)):
        out[i][k] = sum(out[i][j] * value for j, value in column)
    return tuple(map(tuple, out))


def canonical(ids, matrix, lam):
    rank, rows = len(ids), len(matrix)
    mutable_order = sorted(range(rank), key=lambda i: ids[i])
    order = mutable_order + list(range(rank, rows))
    return (tuple(ids[i] for i in mutable_order),
            tuple(tuple(matrix[i][j] for j in mutable_order) for i in order),
            tuple(tuple(lam[i][j] for j in order) for i in order))


def close_model(name, model, sources, progress=True):
    started = time.monotonic()
    ids, frozen, matrix, labels = initial_seed(name, model, sources)
    rank, rows = len(ids), len(matrix)
    coordinates = {i: coordinate_polynomial(p) for i, p in model.polys.items()}
    require(all(coordinates.values()), "nonzero_coordinate_polynomials", name)
    require(len(set(coordinates.values())) == len(coordinates),
            "all_catalog_coordinate_polynomials_distinct", name)
    require(all(type(s) is int and s % 2 == 0 for s in model.lam.values()),
            "integral_physical_commutation_exponents", name)
    independent_lam = {pair: shift // 2 for pair, shift in model.lam.items()}
    require(all(independent_lam[b, a] == -value for (a, b), value in independent_lam.items()),
            "independent_lambda_skew_symmetry", name)
    rules = exchange_rules(model)

    def table(row_ids):
        return tuple(tuple(independent_lam[a, b] for b in row_ids) for a in row_ids)

    key, matrix, lam = canonical(ids, matrix, table(ids + frozen))
    seen = {key: (matrix, lam)}
    pending = deque([key])
    used, variables, pairs = Counter(), set(), set()
    link_counts = Counter()
    link_variables = defaultdict(set)
    directed = revisits = processed = max_arrow = 0
    digest = hashlib.sha256()
    while pending:
        ids = pending.popleft()
        matrix, lam = seen[ids]
        row_ids = ids + frozen
        processed += 1
        require(len(set(ids)) == rank, "distinct_seed_variables", name, ids)
        require(lam == table(row_ids), "seed_lambda_matches_independent_table", name, ids)
        require(all(matrix[i][j] == -matrix[j][i] for i in range(rank) for j in range(rank)),
                "skew_principal_matrix", name, ids)
        columns = [[(i, matrix[i][k]) for i in range(rows) if matrix[i][k]]
                   for k in range(rank)]
        for k, column in enumerate(columns):
            for j in range(rows):
                require(sum(value * lam[i][j] for i, value in column) == (-2 if k == j else 0),
                        "full_B_transpose_Lambda", name, ids, k, j)
        variables.update(ids)
        pairs.update(combinations(ids, 2))
        max_arrow = max(max_arrow, max(abs(value) for row in matrix for value in row))
        digest.update((json.dumps([ids, matrix, lam], separators=(",", ":")) + "\n").encode())
        if name == "E8":
            for typ, fixed in (("E7", {7}), ("E6", {7, 3})):
                if fixed.issubset(ids):
                    link_counts[typ] += 1
                    link_variables[typ].update(set(ids) - fixed)
        for k, column in enumerate(columns):
            rhs = tuple(sorted(tuple(sorted((row_ids[i], abs(value))
                                            for i, value in column if value * sign > 0))
                               for sign in (1, -1)))
            lookup = (ids[k], rhs)
            require(lookup in rules, "actual_full_column_exchange_missing", name, ids, k, rhs)
            new, index = rules[lookup]
            used[index] += 1
            directed += 1
            next_ids = list(ids)
            next_ids[k] = new
            next_ids = tuple(next_ids)
            require(len(set(next_ids)) == rank, "replacement_duplicates_seed_variable", name, ids, k)
            next_lam = mutate_lambda(lam, matrix, k)
            require(next_lam == table(next_ids + frozen),
                    "complete_lambda_mutation_vs_independent_table", name, ids, k, new)
            next_matrix = mutate_matrix(matrix, k)
            next_key, normal_matrix, normal_lam = canonical(next_ids, next_matrix, next_lam)
            if next_key in seen:
                revisits += 1
                old_matrix, old_lam = seen[next_key]
                require(normal_matrix == old_matrix, "complete_extended_matrix_revisit", name, next_key, k)
                require(normal_lam == old_lam, "complete_lambda_matrix_revisit", name, next_key, k)
            else:
                seen[next_key] = (normal_matrix, normal_lam)
                pending.append(next_key)
        if progress and processed % 5000 == 0:
            print("PROGRESS", name, processed, "seeds checked;", len(seen), "discovered", flush=True)
    expected = {"E8": (25080, 200640, 3120), "D8": (9438, 75504, 840)}[name]
    require((len(seen), directed, len(used)) == expected, "complete_closure_counts", name)
    require(set(used) == set(range(len(model.exchanges))), "every_actual_exchange_used", name)
    require(variables == {i for i in model.vars if i >= 0}, "all_mutable_variables_seen", name)
    require(pairs == model.pairs, "compatibility_domain_rebuilt_from_full_seed_closure", name)
    require(processed == len(seen) and directed == rank * len(seen), "exhaustive_seed_directions", name)
    degree_profile = Counter(tuple(sorted((model.rank[a], model.rank[b]))) for a, b in pairs)
    return {
        "status": "PASS", "clusters": len(seen), "directed_mutations": directed,
        "catalogue_exchanges_used": len(used), "mutable_variables": len(variables),
        "frozen_rows_retained": len(frozen), "total_rows": rows, "rank": rank,
        "initial_labels": labels, "initial_full_extended_matrix": initial_seed(name, model, sources)[2],
        "initial_objects_literal": True, "all_coordinate_polynomials_distinct": len(coordinates),
        "compatible_mutable_pairs": len(pairs),
        "degree_pair_counts": {str(k): v for k, v in sorted(degree_profile.items())},
        "compatibility_input_exactly_reproduced": True,
        "full_extended_matrix_revisits": revisits, "full_lambda_matrix_revisits": revisits,
        "all_seed_quantum_compatibility": True,
        "B_transpose_lambda_entries_checked": len(seen) * rank * rows,
        "all_mutation_lambda_checks": directed * (rows - 1),
        "complete_lambda_mutation_matrices_checked": directed,
        "complete_lambda_matrix_entries_checked": directed * rows * rows,
        "maximum_arrow_multiplicity": max_arrow,
        "canonical_full_seed_stream_sha256": digest.hexdigest(),
        "exchange_use_counts": {str(i): used[i] for i in sorted(used)},
        "frozen_link_seed_counts": {typ: {"clusters": link_counts[typ],
                                          "mutable_variables": len(link_variables[typ]),
                                          "variable_ids": sorted(link_variables[typ])}
                                    for typ in sorted(link_counts)},
        "method": "Exact complete-column matching; all frozen rows; canonical full-B/full-Lambda revisits; full E^T Lambda E versus independently rebuilt commutors on every edge.",
        "elapsed_seconds": time.monotonic() - started,
    }


def run(models, sources=DEFAULT_SOURCES, progress=True):
    sources = Path(sources).resolve()
    reports = {}
    for name in ("E8", "D8"):
        reports[name] = close_model(name, models[name], sources, progress)
        row = reports[name]
        print("PASS", name, row["clusters"], "seeds;", row["directed_mutations"],
              "directed mutations;", row["all_mutation_lambda_checks"],
              "changed-row lambda entries", flush=True)
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=DEFAULT_SOURCES)
    parser.add_argument("--output", type=Path, default=HERE.parent / "seed_closure_receipt.json")
    args = parser.parse_args()
    loader = importlib.machinery.SourceFileLoader("terminal_oracle_for_closure", str(HERE / "terminal_oracle.sage"))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    sys.modules[loader.name] = module
    loader.exec_module(module)
    models, foundation_report = module.build_audited_models(args.sources)
    report = {"status": "PASS", "actual_executor": sys.executable,
              "foundation": foundation_report, "seed_closure": run(models, args.sources)}
    args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
