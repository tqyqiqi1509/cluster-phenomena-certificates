#!/usr/bin/env python3
"""Replay the complete portable finite-certificate package.

Recommended command from the package directory:
    sage -python code/verify.sage
Equivalent standard-library execution:
    python3 code/verify.sage

The current working directory is irrelevant: all default paths are resolved
relative to this file.  No Sage-specific package, historical code module,
network connection, numeric evaluation, or search program is needed.
"""
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import platform
import shutil
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DEFAULT_SOURCES = HERE.parent / "data"


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label,) + details)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    loader = importlib.machinery.SourceFileLoader("finite_certificate_" + name, str(HERE / (name + ".sage")))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    sys.modules[loader.name] = module
    loader.exec_module(module)
    return module


def verify_manifest(sources):
    manifest_path = sources / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    require(manifest["format"] == 1, "supported_manifest_format")
    expected = set(manifest["files"])
    actual = {str(path.relative_to(sources)) for path in sources.rglob("*.json")}
    require(actual == expected | {"manifest.json"}, "exact_packaged_JSON_file_set")
    verified = {}
    for relative, record in sorted(manifest["files"].items()):
        path = sources / relative
        require(path.stat().st_size == record["bytes"], "source_byte_count", relative)
        digest = sha256(path)
        require(digest == record["sha256"], "source_sha256", relative)
        verified[relative] = digest
    return {"status": "PASS", "manifest_sha256": sha256(manifest_path),
            "verified_data_files": len(verified),
            "data_bytes": sum(record["bytes"] for record in manifest["files"].values()),
            "input_sha256": verified,
            "provenance_note": "Original source hashes and paths are in data/manifest.json; only the renamed packaged files are read at runtime."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=DEFAULT_SOURCES)
    parser.add_argument("--output", type=Path, default=HERE.parent / "verification_receipt.json")
    args = parser.parse_args()
    sources = args.sources.resolve()
    started = time.monotonic()
    receipt = {
        "status": "RUNNING", "started_utc": datetime.now(timezone.utc).isoformat(),
        "runtime": {"actual_executor": sys.executable, "implementation": platform.python_implementation(),
                    "python_version": platform.python_version(), "platform": platform.platform(),
                    "isolated_python_mode": bool(sys.flags.isolated),
                    "optimization_level": sys.flags.optimize,
                    "argv": list(sys.argv), "working_directory": str(Path.cwd()),
                    "package_directory": str(HERE.parent), "sage_binary_available": shutil.which("sage"),
                    "sage_execution_claimed": False,
                    "execution_note": "The actual executable is recorded. A .sage suffix or suggested sage -python command is not a claim that this replay ran inside Sage."},
        "recommended_command": "sage -python code/verify.sage",
        "dependency_boundary": "Python 3.10+ standard library and the seven bundled .sage files only.",
    }
    try:
        receipt["package_integrity"] = verify_manifest(sources)
        print("PASS package integrity:", receipt["package_integrity"]["verified_data_files"], "data files", flush=True)
        oracle = load("terminal_oracle")
        models, foundational_report = oracle.build_audited_models(sources)
        receipt["terminal_oracle"] = foundational_report
        print("PASS terminal oracle: 42 graphs, 12816 colorings; all objects and compatible commutors rebuilt", flush=True)
        ordered = load("ordered_exchanges")
        receipt["ordered_exchanges"] = ordered.run(
            sources, models=models, foundation_report=foundational_report,
            foundation_hashes=dict(oracle.INPUT_HASHES))
        receipt["primary_formulas"] = load("primary_formulas").run(models, sources)
        receipt["seed_closure"] = load("seed_closure").run(models, sources)
        receipt["frozen_links"] = load("frozen_links").run(models["E8"], receipt["seed_closure"]["E8"])
        receipt["Dn_links"] = load("dn_links").run(sources / "d8/model.json", verbose=False)
        print("PASS full-row D4/D5/D6 links and exact P/Q/C variable lists", flush=True)
        receipt["audit_boundaries"] = [
            "The state-level stages use the terminal API's freshly reconstructed model objects. The D4/D5/D6 restriction stage independently reconstructs its matrices and object signatures from the same audited D8 input. No old success summary is used to establish a check.",
            "The full E8 and D8 seed closures are executed, all frozen rows are retained, every exchange dictionary entry is used, and compatibility pairs are reproduced exactly.",
            "On every directed mutation, the entire E^T Lambda E matrix is compared with the independent commutor table. Every canonical seed revisit compares the full extended B and full Lambda matrices.",
            "Terminal completeness uses the stated Tymoczko theorem. Finite checks do not prove its mathematical statement.",
            "Primary-source transcription and the parameter convention are recorded inputs; this replay checks their exact finite consequences without contacting the publication server.",
            "This bundle verifies finite terminal and exchange certificates. Arbitrary-network reduction-history lifting, finite-complement elimination, universal boundary-insertion lifting, and all-rank D_n ear compression remain separate mathematical obligations.",
            "Hash equality establishes file identity with the supplied manifest; it is not a digital signature or a proof of the source's mathematical correctness.",
        ]
        receipt["status"] = "PASS"
    except Exception as exception:
        receipt["status"] = "FAIL"
        receipt["exception"] = repr(exception)
        raise
    finally:
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["completed_utc"] = datetime.now(timezone.utc).isoformat()
        receipt["script_sha256"] = {path.name: sha256(path) for path in sorted(HERE.glob("*.sage"))}
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
    print("PASS complete finite-certificate replay; receipt:", str(args.output.resolve()), flush=True)


if __name__ == "__main__":
    main()
