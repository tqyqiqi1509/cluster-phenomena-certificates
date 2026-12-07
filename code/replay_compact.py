"""Replay the archival certificate with lossless compressed seed storage."""
from collections.abc import Mapping
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import marshal
from pathlib import Path
import sys
import zlib

ORIGINAL = b"    seen = {key: (matrix, lam)}"
REPLACEMENT = b"    seen = CompactSeedStore({key: (matrix, lam)})"


class CompactSeedStore:
    def __init__(self, initial: Mapping):
        self.data = {}
        for key, matrices in initial.items():
            self[key] = matrices

    def __len__(self):
        return len(self.data)

    def __contains__(self, key):
        return key in self.data

    def __getitem__(self, key):
        return marshal.loads(zlib.decompress(self.data[key]))

    def __setitem__(self, key, matrices):
        encoded = zlib.compress(marshal.dumps(matrices), level=1)
        if marshal.loads(zlib.decompress(encoded)) != matrices:
            raise AssertionError("Full seed matrices failed the round-trip check")
        self.data[key] = encoded


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    output = args.output.resolve()
    entry = package / "code" / "verify.sage"
    loader = importlib.machinery.SourceFileLoader("archival_certificate", str(entry))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    verify = importlib.util.module_from_spec(spec)
    loader.exec_module(verify)
    original_load = verify.load
    seed_source = package / "code" / "seed_closure.sage"
    original = seed_source.read_bytes()
    if original.count(ORIGINAL) != 1:
        raise AssertionError("Expected exactly one seed-storage initialization")
    executed = original.replace(ORIGINAL, REPLACEMENT, 1)

    def load(name):
        if name == "seed_closure":
            loader = importlib.machinery.SourceFileLoader("finite_certificate_" + name, str(seed_source))
            spec = importlib.util.spec_from_loader(loader.name, loader)
            module = importlib.util.module_from_spec(spec)
            sys.modules[loader.name] = module
            module.CompactSeedStore = CompactSeedStore
            exec(compile(executed, str(seed_source), "exec"), module.__dict__)
        else:
            module = original_load(name)
        if name in {"ordered_exchanges", "primary_formulas", "seed_closure"}:
            run = module.run

            def run_and_clear(*a, **kw):
                models = kw["models"] if "models" in kw else a[0]
                try:
                    return run(*a, **kw)
                finally:
                    for model in models.values():
                        model.vector_cache.clear()

            module.run = run_and_clear
        return module

    verify.load = load
    print("Compact storage adapter: single in-memory replacement", flush=True)
    previous_argv = sys.argv
    try:
        sys.argv = [str(entry), "--sources", str(package / "data"), "--output", str(output)]
        verify.main()
    finally:
        sys.argv = previous_argv
    receipt = {
        "status": "PASS",
        "adapter_sha256": sha256(Path(__file__).read_bytes()),
        "source": "code/seed_closure.sage",
        "original_source_sha256": sha256(original),
        "executed_source_sha256": sha256(executed),
        "original_line": ORIGINAL.decode(),
        "executed_line": REPLACEMENT.decode(),
        "memoization": "Terminal vector caches are cleared after the ordered, primary-formula, and seed-closure phases.",
        "verification_receipt_sha256": sha256(output.read_bytes()),
    }
    (output.parent / "adapter_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
