#!/usr/bin/env python3
"""Verify the E7 and E6 frozen links of the certified E8 graph."""

import argparse
from collections import defaultdict, deque
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys


PACKAGE = Path(__file__).resolve().parents[1]
INITIAL_LABELS = (
    (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7),
    (1, 3, 4), (1, 4, 5), (1, 5, 6), (1, 6, 7),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cliques(adjacency, candidates, remaining, prefix=()):
    if remaining == 0:
        yield prefix
        return
    for index in range(len(candidates) - remaining + 1):
        vertex = candidates[index]
        successors = tuple(v for v in candidates[index + 1:] if v in adjacency[vertex])
        yield from cliques(adjacency, successors, remaining - 1, prefix + (vertex,))


def verify_link(adjacency, frozen, expected_vertices, expected_clusters):
    candidates = tuple(sorted(set.intersection(*(adjacency[v] for v in frozen))))
    initial = tuple(v for v in range(len(INITIAL_LABELS)) if v not in frozen)
    rank = len(initial)
    clusters = list(cliques(adjacency, candidates, rank))
    require(len(candidates) == expected_vertices, f"Unexpected link size for frozen IDs {frozen}")
    require(len(clusters) == expected_clusters, f"Unexpected number of rank cliques for {frozen}")
    require(next(cliques(adjacency, candidates, rank + 1), None) is None,
            f"Link contains an oversized clique for {frozen}")
    require(set().union(*map(set, clusters)) == set(candidates), f"Unused link vertices for {frozen}")
    require(initial in clusters, f"The retained initial cluster is absent for {frozen}")

    extensions = defaultdict(list)
    for cluster in clusters:
        for face in combinations(cluster, rank - 1):
            extensions[face].append(cluster)
    require(set(cliques(adjacency, candidates, rank - 1)) == extensions.keys(),
            f"A rank-minus-one clique has no extension for {frozen}")

    neighbours = defaultdict(set)
    for face, incident in extensions.items():
        require(len(incident) == 2, f"Face {face} has {len(incident)} extensions for {frozen}")
        first, second = incident
        neighbours[first].add(second)
        neighbours[second].add(first)

    reached = {initial}
    pending = deque([initial])
    while pending:
        for successor in neighbours[pending.popleft()] - reached:
            reached.add(successor)
            pending.append(successor)
    require(len(reached) == len(clusters), f"Link is disconnected for {frozen}")

    return {
        "frozen_ids": frozen,
        "frozen_pluckers": [INITIAL_LABELS[v] for v in frozen],
        "retained_initial_cluster_ids": initial,
        "rank": rank,
        "mutable_variables": len(candidates),
        "rank_cliques": len(clusters),
        "codimension_one_faces": len(extensions),
        "extensions_per_codimension_one_face": 2,
        "rank_cliques_reached_from_initial": len(reached),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PACKAGE / "frozen_link_connectivity_receipt.json")
    args = parser.parse_args()
    files = ("e8/catalog.json", "e8/compatibility.json")
    raw = {name: (PACKAGE / "data" / name).read_bytes() for name in files}
    catalog, compatibility = (json.loads(raw[name]) for name in files)
    initial_labels = tuple(tuple(label) for label in catalog["initial_labels"][:len(INITIAL_LABELS)])
    require(initial_labels == INITIAL_LABELS, "The E8 initial Plucker labels differ")
    require(
        all(tuple(catalog["records"][v]["initial_plucker"]) == label
            for v, label in enumerate(INITIAL_LABELS)),
        "The E8 catalog IDs do not match the initial Plucker labels",
    )

    adjacency = {v: set() for v in range(128)}
    pairs = compatibility["pairs"]
    require(len(pairs) == 2408, "Unexpected number of E8 mutable compatibility pairs")
    for a, b in pairs:
        require(a in adjacency and b in adjacency and a < b and b not in adjacency[a],
                f"Invalid or repeated compatibility pair: {(a, b)}")
        adjacency[a].add(b)
        adjacency[b].add(a)
    require(
        all(b in adjacency[a] for a, b in combinations(range(len(INITIAL_LABELS)), 2)),
        "The initial E8 labels do not form a clique",
    )

    report = {
        "status": "PASS",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "executor": sys.executable,
        "python_version": sys.version.split()[0],
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "input_sha256": {name: sha256(raw[name]).hexdigest() for name in files},
        "scope": "Uses the exact E8 compatibility graph reproduced by the full certificate.",
        "E7": verify_link(adjacency, (7,), 70, 4160),
        "E6": verify_link(adjacency, (7, 3), 42, 833),
    }
    rendered = json.dumps(report, indent=2) + "\n"
    args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")


if __name__ == "__main__":
    main()
