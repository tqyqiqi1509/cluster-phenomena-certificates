#!/usr/bin/env python3
"""E7/E6 link counts, cross-checked against the freshly enumerated E8 seeds.

Run: sage -python code/frozen_links.sage
This is an exact finite graph calculation using only the standard library.
"""
import argparse
import importlib.machinery
import importlib.util
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_SOURCES = HERE.parent / "data"


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label,) + details)


def run(model, closure_report):
    require(closure_report["status"] == "PASS" and closure_report["compatibility_input_exactly_reproduced"],
            "fresh_complete_E8_closure_required")
    adjacency = {i: set() for i in model.vars if i >= 0}
    for a, b in model.pairs:
        adjacency[a].add(b)
        adjacency[b].add(a)

    def count_cliques(vertices, rank):
        count = 0

        def visit(size, candidates):
            nonlocal count
            if size == rank:
                count += 1
                return
            if size + len(candidates) < rank:
                return
            for j, x in enumerate(candidates):
                visit(size + 1, [y for y in candidates[j + 1:] if y in adjacency[x]])

        visit(0, sorted(vertices))
        return count

    out = {"status": "PASS"}
    for name, frozen, rank, expected_vars, expected_clusters in (
            ("E7", (7,), 7, 70, 4160), ("E6", (7, 3), 6, 42, 833)):
        vertices = set.intersection(*(adjacency[x] for x in frozen)) - set(frozen)
        number = count_cliques(vertices, rank)
        require(len(vertices) == expected_vars and number == expected_clusters,
                "frozen_link_clique_counts", name, len(vertices), number)
        direct = closure_report["frozen_link_seed_counts"][name]
        require(direct["clusters"] == number and direct["variable_ids"] == sorted(vertices),
                "clique_link_equals_direct_full_seed_link", name)
        out[name] = {
            "frozen_variable_ids": frozen,
            "frozen_pluckers": [[x + 1 for x in model.vars[i]["indices"]] for i in frozen],
            "mutable_variables": len(vertices), "rank": rank,
            "rank_cliques": number, "direct_seed_count": direct["clusters"],
        }
    out["input_boundary"] = "The compatibility graph is reproduced by the complete E8 closure in this run. Rank-clique counts and variable sets are compared to direct counts of E8 seeds containing the fixed variables. The finite-type names refer to the stated frozen initial seeds."
    print("PASS frozen links: E7 4160 seeds / 70 variables; E6 833 seeds / 42 variables", flush=True)
    return out


def load(name):
    loader = importlib.machinery.SourceFileLoader("frozen_link_" + name, str(HERE / (name + ".sage")))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    sys.modules[loader.name] = module
    loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=DEFAULT_SOURCES)
    parser.add_argument("--output", type=Path, default=HERE.parent / "frozen_links_receipt.json")
    args = parser.parse_args()
    oracle, closure = load("terminal_oracle"), load("seed_closure")
    models, foundation_report = oracle.build_audited_models(args.sources)
    closure_report = closure.close_model("E8", models["E8"], args.sources.resolve())
    report = run(models["E8"], closure_report)
    report["actual_executor"] = sys.executable
    args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
