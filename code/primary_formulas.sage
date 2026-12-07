#!/usr/bin/env python3
"""Exact comparison with the supplied Grabowski--Launois transcription.

Run: sage -python code/primary_formulas.sage
The primary source is arXiv:0912.4397v1, Section 3.2.2 and Table 2.
The supplied transcription is a recorded input; replay makes no network call
and does not claim to re-read the published PDF.  q_GL = q^(-1), and all
terminal-vector exponents below are doubled exponents of the physical q.
"""
import argparse
import hashlib
import importlib.machinery
import importlib.util
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_SOURCES = HERE.parent / "data"


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label,) + details)


def run(models, sources=DEFAULT_SOURCES):
    sources = Path(sources).resolve()
    primary_path = sources / "primary/gl_primary_transcription.json"
    terminal_path = sources / "primary/cubic_terminal_evaluations.json"
    primary = json.loads(primary_path.read_text())
    historical = json.loads(terminal_path.read_text())
    reencoded = {}
    terms_checked = 0
    for name, terms in primary["formulas"].items():
        reencoded[name] = []
        for term in terms:
            require(set(term) == {"sign", "q_GL_exponent", "minors"},
                    "primary_transcription_fields", name)
            require(type(term["sign"]) is int and term["sign"] in (-1, 1) and
                    type(term["q_GL_exponent"]) is int,
                    "primary_transcription_coefficients", name)
            require(len(term["minors"]) == 3 and all(len(c) == 3 for c in term["minors"]),
                    "ordered_three_minor_transcription", name)
            minors = []
            for column in term["minors"]:
                require(all(type(x) is int and 1 <= x <= 8 for x in column),
                        "primary_boundary_labels", name)
                minors.append(int("".join(map(str, column))))
            reencoded[name].append([term["sign"], term["q_GL_exponent"], *minors])
            terms_checked += 1
    require(reencoded == historical["formulas"],
            "ordered_primary_cubic_transcription_equals_evaluated_input")
    require(len(reencoded) == 24 and terms_checked == 72,
            "complete_primary_cubic_transcription_count")

    model = models["E8"]
    pids = {tuple(v["indices"]): i for i, v in model.vars.items() if v["kind"] == "plucker"}
    rows = []
    for indices in itertools.combinations(range(8), 6):
        a, b, c, d, e, f = indices
        formulas = {
            "X": [(1, -3, (c, e, f), (a, b, d)), (-1, -5, (d, e, f), (a, b, c))],
            "Y": [(1, -1, (b, c, f), (a, d, e)), (-1, -5, (d, e, f), (a, b, c))],
        }
        for name, terms in formulas.items():
            out = [Counter() for _ in range(5)]
            for sign, shift2, left, right in terms:
                vector = model.vector((pids[left], pids[right]))
                for j, polynomial in enumerate(vector):
                    for degree2, coefficient in polynomial.items():
                        out[j][degree2 + shift2] += sign * coefficient
            out = tuple(Counter({k: v for k, v in polynomial.items() if v}) for polynomial in out)
            content = tuple(int(i in indices) for i in range(8))
            choices = [i for i in model.qdata if model.content[i] == content and model.vector((i,)) == out]
            require(len(choices) == 1, "unique_primary_quadratic_projector", name, indices, choices)
            rows.append({"family": name, "indices": [i + 1 for i in indices],
                         "catalog_variable": choices[0], "physical_degree2": 0})
    require(len(rows) == 56 and len({r["catalog_variable"] for r in rows}) == 56,
            "complete_primary_quadratic_coverage")
    print("PASS primary formulas: 24 cubic transcriptions / 72 ordered terms; 56 quadratic projectors", flush=True)
    return {
        "status": "PASS", "source": primary["source_url"],
        "source_location": "Section 3.2.2: X_q, Y_q; Table 2: 24 cubic formulas",
        "q_GL": "q^(-1)", "checked_cubic_formulas": len(reencoded),
        "checked_ordered_cubic_terms": terms_checked,
        "transcription_matches_terminal_evaluation_input": True,
        "checked_quadratic_formulas": len(rows), "quadratic_rows": rows,
        "input_sha256": {
            str(primary_path.relative_to(sources)): hashlib.sha256(primary_path.read_bytes()).hexdigest(),
            str(terminal_path.relative_to(sources)): hashlib.sha256(terminal_path.read_bytes()).hexdigest(),
        },
        "source_boundary": "Compares the supplied primary-source transcription byte-for-structure with the cubic input evaluated by terminal_oracle.sage. Publication transcription/retrieval remains an externally recorded provenance step, not a network operation of this replay.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=DEFAULT_SOURCES)
    parser.add_argument("--output", type=Path, default=HERE.parent / "primary_formulas_receipt.json")
    args = parser.parse_args()
    loader = importlib.machinery.SourceFileLoader("terminal_oracle_for_primary", str(HERE / "terminal_oracle.sage"))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    sys.modules[loader.name] = module
    loader.exec_module(module)
    models, foundation_report = module.build_audited_models(args.sources)
    report = run(models, args.sources)
    report["actual_executor"] = sys.executable
    report["foundation_cubic_evaluation"] = foundation_report["quantum_cubic_formula_inputs"]
    args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
