#!/usr/bin/env python3
"""Independent ordered I/J certificate audit, over the terminal-oracle API.

Run: python ordered_exchanges.sage
  or sage -python ordered_exchanges.sage

No historical verifier, search, transport, or oracle module is imported.
The sole non-standard-library import is the newly written terminal audit,
which redoes its entire raw-graph audit on every execution of this program.
All arithmetic is integral in doubled q-degree.  The actual interpreter is
recorded; a .sage suffix is not a claim that Sage was available or executed.
"""

import argparse
import copy
import hashlib
import importlib.machinery
import importlib.util
import json
import platform
import shutil
import sys
import time
from collections import Counter, defaultdict, deque
from itertools import permutations
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEFAULT_SOURCES = HERE.parent / "data"
E8_FILES = (
    "ordered/e8_initial.json",
    "ordered/e8_recursive.json",
    "ordered/e8_final.json",
)
E8_LOW = "ordered/e8_low.json"
D8_FILE = "ordered/d8_assemblies.json"
RECURSIVE_FILE = "ordered/recursive_targets.json"
# These are identifiers embedded in the unchanged imported proof records.
# Translate them to packaged names; they are never opened as filesystem paths.
HISTORICAL_ORIGINS = {
    "quantum_E/agents/quantum_web_commutors/quantum_ordered_search_certificate.json": E8_FILES[0],
    "quantum_E/root/quantum_recursive_graft_certificate.json": E8_FILES[1],
    "quantum_E/root/quantum_last_eight_certificate.json": E8_FILES[2],
}


class AuditFailure(Exception):
    def __init__(self, code, *details):
        self.code = code
        self.details = details
        super().__init__(code, *details)


def need(condition, code, *details):
    if not condition:
        raise AuditFailure(code, *details)


def integer(value):
    return type(value) is int


def bag(word):
    return tuple(sorted(Counter(word).items()))


def unsigned_relation(words):
    return tuple(sorted(bag(w) for w in words))


def signed_relation(words):
    """The positive source stays distinguished from the two negative terms."""
    return bag(words[0]), tuple(sorted((bag(words[1]), bag(words[2]))))


def tag_sign(tag):
    return (1 if tag[0] == 0 else -1) * (1 if tag[1] == "P" else -1)


def no_duplicate_keys(items):
    out = {}
    for key, value in items:
        need(key not in out, "duplicate_json_key", key)
        out[key] = value
    return out


class Inputs:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.hashes = {}

    def read(self, relative):
        raw = (self.root / relative).read_bytes()
        self.hashes[relative] = hashlib.sha256(raw).hexdigest()
        return json.loads(raw, object_pairs_hook=no_duplicate_keys)


def load_cold_api(path):
    loader = importlib.machinery.SourceFileLoader("paper_terminal_oracle_for_ordered", str(path))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    sys.modules[loader.name] = module
    loader.exec_module(module)
    return module


class OrderedAudit:
    def __init__(self, model, recursive_targets=None):
        self.model = model
        self.recursive_targets = recursive_targets or {}
        self.registry = defaultdict(list)
        self.proofs = []
        self.stats = Counter()
        self.node_ranks = Counter()
        self.rank_drops = Counter()
        self.dependencies = []

    def word(self, value, context, empty=False):
        need(isinstance(value, (list, tuple)), "word_not_sequence", context)
        need(empty or len(value) > 0, "empty_factor_word", context)
        need(all(integer(x) and x in self.model.vars for x in value), "unknown_or_noninteger_factor", context, value)
        return tuple(value)

    def endpoints(self, value, context):
        need(isinstance(value, (list, tuple)) and len(value) == 3, "three_actual_endpoints", context)
        words = tuple(self.word(w, (context, i)) for i, w in enumerate(value))
        self.homogeneous(words, context)
        return words

    def homogeneous(self, words, context):
        ranks = {self.model.word_rank(w) for w in words}
        contents = {self.model.word_content(w) for w in words}
        need(len(ranks) == 1 and len(contents) == 1, "inhomogeneous_actual_words", context)
        return next(iter(ranks))

    def weights(self, raw, live, context):
        need(isinstance(raw, dict), "weight_map_required", context)
        need(set(raw) == {str(i) for i in live}, "weight_domain_exact", context, sorted(raw), live)
        need(all(integer(x) for x in raw.values()), "noninteger_doubled_weight", context)
        return {i: raw[str(i)] for i in live}

    def target(self, record, words, context):
        claim = record["exchange_index"]
        if integer(claim):
            need(0 <= claim < len(self.model.exchanges), "exchange_index_range", context, claim)
            target = self.model.exchanges[claim]
        else:
            need(isinstance(claim, str) and claim in self.recursive_targets,
                 "unresolved_recursive_target", context, claim)
            target = self.recursive_targets[claim]
        target = self.endpoints(target, (context, "claimed target"))
        need(all(bag(a) == bag(b) for a, b in zip(words, target)),
             "actual_endpoint_target_mismatch", context, claim)
        if "old_gate_index" in record:
            need(claim == "recursive_" + str(record["old_gate_index"]), "old_gate_reference", context)
        if "old_endpoints" in record:
            old = self.endpoints(record["old_endpoints"], (context, "old endpoints"))
            need(all(bag(a) == bag(b) for a, b in zip(old, target)), "old_endpoint_reference", context)

    def transport(self, source, target):
        """Trace transport via stable occurrence inversions, not old bubble code.

        Label each repeated factor by occurrence.  The source/target position
        permutation fixes exactly which occurrence pairs must cross.  Every
        crossing must be compatible; its doubled degree is the corresponding
        freshly rebuilt lambda.  This also proves impossibility when a required
        crossing is incompatible.
        """
        if Counter(source) != Counter(target):
            return None
        positions = defaultdict(deque)
        for i, x in enumerate(target):
            positions[x].append(i)
        destination = [positions[x].popleft() for x in source]
        shift, crossings = 0, 0
        for i, x in enumerate(source):
            for j in range(i + 1, len(source)):
                if destination[i] > destination[j]:
                    y = source[j]
                    if not self.model.compatible(x, y):
                        return None
                    need((x, y) in self.model.lam, "missing_rebuilt_lambda", x, y)
                    shift += self.model.lam[x, y]
                    crossings += 1
        return shift, crossings

    def gate(self, raw_words, signs, raw_weights, outer_rank, context):
        need(isinstance(raw_words, (list, tuple)) and 2 <= len(raw_words) <= 3,
             "gate_arity", context)
        need(len(signs) == len(raw_words) and all(s in (-1, 1) for s in signs), "gate_signs", context)
        words = tuple(None if w is None else self.word(w, (context, i)) for i, w in enumerate(raw_words))
        live = tuple(i for i, w in enumerate(words) if w is not None)
        need(len(live) >= 2 and {signs[i] for i in live} == {-1, 1}, "two_nonempty_signed_sides", context)
        rank = self.homogeneous([words[i] for i in live], context)
        need(rank >= 2, "unsupported_active_rank", context, rank)
        if outer_rank is not None:
            need(rank < outer_rank, "active_rank_not_strictly_lower", context, rank, outer_rank)
        weights = self.weights(raw_weights, live, context)
        if rank <= 3:
            vectors = {i: self.model.vector(words[i]) for i in live}
            number = 5 if rank == 2 else 42
            need(all(len(v) == number for v in vectors.values()), "oracle_terminal_dimension", context)
            nonempty = 0
            for terminal in range(number):
                sides = {1: Counter(), -1: Counter()}
                counts = Counter()
                for i in live:
                    for degree, multiplicity in vectors[i][terminal].items():
                        need(integer(degree) and integer(multiplicity) and multiplicity > 0,
                             "oracle_laurent_coefficient", context)
                        sides[signs[i]][degree + weights[i]] += multiplicity
                        counts[signs[i]] += multiplicity
                need(sides[1] == sides[-1], "low_gate_laurent_equality", context, terminal)
                need(counts[1] <= 1 and counts[-1] <= 1, "low_gate_not_singleton", context, terminal)
                nonempty += bool(sides[1])
            need(nonempty > 0, "vacuous_gate", context)
            self.stats["low_singleton_gates"] += 1
            self.stats["low_terminal_fibers_checked"] += number
            self.stats["low_nonempty_terminal_fibers"] += nonempty
            return rank
        if len(live) == 2:
            a, b = live
            move = self.transport(words[a], words[b])
            need(signs[a] == -signs[b] and move is not None, "high_identity_not_compatible_transport", context)
            need(weights[b] - weights[a] == move[0], "high_identity_shift", context)
            self.stats["higher_identity_commutors"] += 1
            self.stats["dependency_transport_crossings"] += move[1]
            return rank
        need(len(live) == 3, "high_gate_missing_term", context)
        selected = None
        for proof in self.registry.get(unsigned_relation(words), []):
            if proof["rank"] != rank or outer_rank is None or proof["rank"] >= outer_rank:
                continue
            for matching in permutations(range(3)):
                if any(bag(words[i]) != bag(proof["words"][matching[i]]) for i in range(3)):
                    continue
                orientations = {signs[i] * (1 if matching[i] == 0 else -1) for i in range(3)}
                if len(orientations) != 1:
                    continue
                moves = [self.transport(proof["words"][matching[i]], words[i]) for i in range(3)]
                if any(move is None for move in moves):
                    continue
                offsets = {weights[i] - proof["weights"][matching[i]] - moves[i][0] for i in range(3)}
                if len(offsets) == 1:
                    selected = (proof, matching, moves)
                    break
            if selected is not None:
                break
        need(selected is not None, "no_verified_lower_rank_signed_dependency", context, rank)
        proof, matching, moves = selected
        self.dependencies.append({"node": list(context), "proof": proof["uid"], "outer_rank": outer_rank,
                                  "active_rank": rank, "matching": list(matching),
                                  "transport_shift2": [m[0] for m in moves]})
        self.stats["higher_signed_dependencies"] += 1
        self.stats["dependency_transport_crossings"] += sum(m[1] for m in moves)
        return rank

    def register(self, words, weights, uid, origin, claim, kind):
        need(len(weights) == 3 and all(integer(x) for x in weights) and weights[0] == 0,
             "normalized_endpoint_weights", uid)
        proof = {"uid": uid, "origin": origin, "claim": claim, "kind": kind,
                 "words": tuple(tuple(w) for w in words), "weights": tuple(weights),
                 "rank": self.model.word_rank(words[0])}
        self.proofs.append(proof)
        self.registry[unsigned_relation(words)].append(proof)
        return proof

    def low_record(self, record, uid, origin, old_e8=False):
        words = self.endpoints(record["endpoint_words"], uid)
        self.target(record, words, uid)
        need(self.model.word_rank(words[0]) <= 3, "direct_gate_not_low_rank", uid)
        if old_e8:
            need(record.get("error", "missing") is None, "low_record_reports_error", uid)
            raw_weights = record["weights2"]
        else:
            need(record.get("solved") is True, "unsolved_low_record", uid)
            ww = record["endpoint_weights2"]
            need(isinstance(ww, list) and len(ww) == 3, "low_endpoint_weight_arity", uid)
            raw_weights = {str(i): w for i, w in enumerate(ww)}
        weights = self.weights(raw_weights, (0, 1, 2), uid)
        self.gate(words, (1, -1, -1), raw_weights, None, (uid, "direct"))
        self.stats["direct_low_records"] += 1
        return self.register(words, [weights[i] - weights[0] for i in range(3)],
                             uid, origin, record["exchange_index"], "direct_low")

    def tag(self, raw, context):
        need(isinstance(raw, (list, tuple)) and len(raw) == 2 and integer(raw[0])
             and raw[0] in (0, 1, 2) and raw[1] in ("P", "N"), "invalid_tag", context, raw)
        return tuple(raw)

    def record(self, record, uid, origin, register=True):
        need(record.get("solved") is True, "unsolved_IJ_record", uid)
        words = self.endpoints(record["endpoint_words"], uid)
        self.target(record, words, uid)
        outer_rank = self.model.word_rank(words[0])
        need(outer_rank > 3, "IJ_outer_rank", uid)
        nodes = record["nodes"]
        need(isinstance(nodes, list) and len(nodes) >= 4, "node_list", uid)
        expected_names = ["I0", "I1", "I2"] + ["J" + str(i) for i in range(len(nodes) - 3)]
        need([node["name"] for node in nodes] == expected_names, "node_names_and_roles", uid)
        potentials = self.weights(record["potentials2"], tuple(range(len(nodes))), (uid, "potential"))
        raw_weights = record["endpoint_weights2"]
        need(isinstance(raw_weights, list) and len(raw_weights) == 3 and all(integer(w) for w in raw_weights),
             "endpoint_weight_arity_or_type", uid)
        tagdata, i_owner, j_owner = {}, {}, {}
        i_tags, j_tags = Counter(), Counter()
        node_gate_specs = []
        for k, node in enumerate(nodes):
            context = (uid, node["name"])
            pre = self.word(node["prefix"], (context, "prefix"), empty=True)
            suf = self.word(node["suffix"], (context, "suffix"), empty=True)
            spectator = self.word(node["spectators"], (context, "spectators"), empty=True)
            need(Counter(spectator) == Counter(pre + suf), "spectator_factors_exact", context)
            need(len(spectator) > 0, "empty_spectator", context)
            active = node["active_endpoints"]
            need(isinstance(active, list), "active_endpoint_list", context)
            tags = [self.tag(t, context) for t in node["tags"]]
            need(len(tags) == len(set(tags)), "duplicate_node_tag", context)
            details = node["tag_data"]
            need(isinstance(details, list), "tag_data_list", context)
            data_tags = [self.tag(d["tag"], context) for d in details]
            need(len(data_tags) == len(set(data_tags)), "duplicate_tag_data", context)
            need(Counter(data_tags) == Counter(tags), "node_tag_data_exact", context)
            local = {tuple(d["tag"]): d for d in details}
            if k < 3:
                need(len(active) == 3 and active[0] is not None and active[2] is not None,
                     "I_active_slots", context)
                expected = [(k, "P")] + ([(k, "N")] if active[1] is not None else [])
                need(Counter(tags) == Counter(expected), "I_labels_from_actual_branches", context)
                need(pre + self.word(active[2], context) + suf == words[k], "I_actual_endpoint_contiguous", context)
                need(self.word(node["endpoint_word"], context) == words[k], "I_endpoint_metadata", context)
                signs = (1, -1, -1)
                live = [i for i, e in enumerate(active) if e is not None]
                weights = self.weights(node["gate_weights2"], live, context)
                for t in tags:
                    branch = 0 if t[1] == "P" else 1
                    d = local[t]
                    need(self.word(d["word"], context) == pre + self.word(active[branch], context) + suf,
                         "I_active_block_and_spectator", context, t)
                    need(integer(d["weight2"]) and d["weight2"] == weights[branch] - weights[2],
                         "I_branch_relative_weight", context, t)
                    i_tags[t] += 1
                    i_owner[t] = k
                self.stats["I_absent_negative_branches"] += active[1] is None
            else:
                need(2 <= len(tags) <= 3 and len(active) == len(tags) and all(w is not None for w in active),
                     "J_active_label_bijection", context)
                signs = tuple(tag_sign(t) for t in tags)
                weights = self.weights(node["gate_weights2"], list(range(len(active))), context)
                for j, t in enumerate(tags):
                    d = local[t]
                    need(self.word(d["word"], context) == pre + self.word(active[j], context) + suf,
                         "J_active_block_and_spectator", context, t)
                    need(integer(d["weight2"]) and d["weight2"] == weights[j], "J_branch_weight", context, t)
                    j_tags[t] += 1
                    j_owner[t] = k
            for t, d in local.items():
                full_word = self.word(d["word"], context)
                need(self.model.word_content(full_word) == self.model.word_content(words[0])
                     and self.model.word_rank(full_word) == outer_rank, "full_branch_boundary_content", context, t)
                tagdata[k, t] = (full_word, d["weight2"])
            node_gate_specs.append((active, signs, node["gate_weights2"], context, k))

        need(all(n == 1 for n in i_tags.values()), "I_labels_unique", uid)
        need(j_tags == i_tags and all(n == 1 for n in j_tags.values()), "J_exact_partition_of_I_labels", uid)
        bridges = record["bridges"]
        need(isinstance(bridges, list), "bridge_list", uid)
        bridge_tags = [self.tag(b["tag"], uid) for b in bridges]
        need(Counter(bridge_tags) == i_tags and len(bridge_tags) == len(set(bridge_tags)),
             "bridge_labels_exact_once", uid, dict(i_tags), dict(Counter(bridge_tags)))

        # Check every local map only after exact label/bridge incidence has
        # passed.  Merely deleting all bridges can never skip the proof.
        for active, signs, weights, context, k in node_gate_specs:
            active_rank = self.gate(active, signs, weights, outer_rank, context)
            self.node_ranks[nodes[k]["name"][0] + str(active_rank)] += 1
            self.rank_drops[outer_rank - active_rank] += 1
            self.stats["continuous_active_blocks"] += 1

        graph = defaultdict(list)
        for b, t in zip(bridges, bridge_tags):
            a, j = b["I"], b["J"]
            need(integer(a) and integer(j) and a == i_owner[t] and j == j_owner[t],
                 "bridge_actual_incidence", uid, t, a, j)
            left, wl = tagdata[a, t]
            right, wr = tagdata[j, t]
            current = list(left)
            shift = 0
            need(isinstance(b["swaps"], list), "swap_list", uid, t)
            for step, swap in enumerate(b["swaps"]):
                need(isinstance(swap, list) and len(swap) == 3 and all(integer(x) for x in swap),
                     "adjacent_swap_syntax", uid, t, step)
                position, x, y = swap
                need(0 <= position < len(current) - 1, "adjacent_swap_position", uid, t, step)
                need(current[position:position + 2] == [x, y], "adjacent_swap_actual_factors", uid, t, step)
                need(self.model.compatible(x, y), "incompatible_adjacent_swap", uid, t, step, x, y)
                need((x, y) in self.model.lam, "missing_rebuilt_lambda", uid, x, y)
                shift += self.model.lam[x, y]
                current[position], current[position + 1] = y, x
                self.stats["explicit_compatible_swaps"] += 1
            need(tuple(current) == right, "bridge_actual_terminal_word", uid, t)
            need(integer(b["degree_shift2"]) and b["degree_shift2"] == shift, "bridge_recomputed_shift", uid, t)
            delta = wl + shift - wr
            need(integer(b["potential_delta2"]) and b["potential_delta2"] == delta,
                 "bridge_recomputed_potential_delta", uid, t)
            need(potentials[j] - potentials[a] == delta, "bridge_potential_difference", uid, t)
            graph[a].append((j, delta))
            graph[j].append((a, -delta))
            self.stats["bridges_verified"] += 1

        # Independently reconstruct, rather than trusting the reported
        # potential values and comparing endpoint weights to the same claims.
        derived = {0: 0}
        queue = deque([0])
        while queue:
            a = queue.popleft()
            for b, delta in graph[a]:
                value = derived[a] + delta
                if b not in derived:
                    derived[b] = value
                    queue.append(b)
                need(derived[b] == value, "nonzero_potential_cycle", uid, a, b)
        need(set(derived) == set(range(len(nodes))), "bridge_graph_not_connected", uid)
        need(all(derived[i] == potentials[i] - potentials[0] for i in derived), "reported_potential_not_reconstructed", uid)
        need(raw_weights == [derived[i] for i in range(3)], "endpoint_weights_not_reconstructed", uid)
        self.stats["IJ_records"] += 1
        self.stats["records_with_" + str(len(bridge_tags)) + "_live_labels"] += 1
        self.stats["connected_potential_graphs"] += 1
        if register:
            return self.register(words, raw_weights, uid, origin, record["exchange_index"], "IJ")
        return None

    def summary(self):
        return {"checks": dict(sorted(self.stats.items())), "active_rank_histogram": dict(sorted(self.node_ranks.items())),
                "strict_rank_drop_histogram": dict(sorted(self.rank_drops.items())),
                "minimum_active_rank_drop": min(self.rank_drops) if self.rank_drops else None,
                "verified_records": len(self.proofs), "higher_dependency_edges": self.dependencies}


def coverage(model, proofs):
    """Rebuild signed coverage from real endpoints; read no saved summaries."""
    available = defaultdict(list)
    for proof in proofs:
        available[signed_relation(proof["words"])].append(proof)
    rows = []
    categories = Counter()
    expected_keys = set()
    for index, exchange in enumerate(model.exchanges):
        need(len(exchange) == 3 and len(exchange[0]) == 2 and exchange[0][0] != exchange[0][1],
             "catalogue_two_distinct_source_factors", model.name, index)
        key = signed_relation(exchange)
        need(key not in expected_keys, "duplicate_catalogue_signed_exchange", model.name, index)
        expected_keys.add(key)
        directions = [tuple(exchange[0]), tuple(reversed(exchange[0]))]
        witnesses = []
        for source in directions:
            matching = [p for p in available.get(key, []) if p["words"][0] == source]
            need(matching, "missing_actual_source_order", model.name, index, source)
            witnesses.append({"source_word": list(source), "proofs": [p["uid"] for p in matching]})
        rank = model.word_rank(exchange[0])
        categories["rank_" + str(rank)] += 1
        rows.append({"exchange_index": index, "rank": rank, "source_orders": witnesses})
    unused = [p["uid"] for p in proofs if signed_relation(p["words"]) not in expected_keys]
    return {"catalogue_exchanges": len(rows), "actual_ordered_source_requirements": 2 * len(rows),
            "all_actual_source_orders_verified": True, "by_rank": dict(sorted(categories.items())),
            "auxiliary_records_not_counted_as_catalogue_coverage": unused, "rows": rows}


def canon_pairs(pairs):
    return tuple(sorted(tuple(sorted(pair)) for pair in pairs))


class AdapterAudit:
    def __init__(self, d8, e8, e8_proofs):
        self.d8, self.e8 = d8, e8
        self.sources = defaultdict(list)
        for proof in e8_proofs:
            self.sources[proof["origin"], proof["claim"]].append(proof)
        self.stats = Counter()
        self.rows = []

    def verify(self, record, uid, register=True):
        need(record.get("solved") is True, "unsolved_adapter", uid)
        words = self.d8.endpoints(record["endpoint_words"], uid)
        support = record["support"]
        need(isinstance(support, list) and all(integer(x) and 0 <= x < self.d8.model.n for x in support),
             "adapter_support_labels", uid)
        need(support == sorted(set(support)), "adapter_not_order_preserving", uid)
        actual_support = [i for i, n in enumerate(self.d8.model.word_content(words[0])) if n]
        need(support == actual_support and len(support) <= self.e8.model.n, "adapter_support_exact", uid)
        rho = {label: i for i, label in enumerate(support)}
        pairs = record["variable_map"]
        need(isinstance(pairs, list) and all(isinstance(p, list) and len(p) == 2 and all(integer(x) for x in p) for p in pairs),
             "adapter_variable_map_syntax", uid)
        need(len({p[0] for p in pairs}) == len(pairs) and len({p[1] for p in pairs}) == len(pairs),
             "adapter_variable_map_injective", uid)
        mapping = dict(pairs)
        need(set(mapping) == {x for w in words for x in w}, "adapter_variable_domain_exact", uid)
        for d, e in pairs:
            need(d in self.d8.model.vars and e in self.e8.model.vars, "adapter_unknown_variable", uid, d, e)
            dv, ev = self.d8.model.vars[d], self.e8.model.vars[e]
            need(dv["kind"] == ev["kind"] and self.d8.model.rank[d] == self.e8.model.rank[e],
                 "adapter_object_kind", uid, d, e)
            dcontent = self.d8.model.content[d]
            need(all(not n or i in rho for i, n in enumerate(dcontent)), "adapter_object_outside_support", uid, d)
            compressed = [0] * self.e8.model.n
            for label, multiplicity in enumerate(dcontent):
                if multiplicity:
                    compressed[rho[label]] += multiplicity
            need(tuple(compressed) == self.e8.model.content[e], "adapter_physical_multidegree", uid, d, e)
            kind = dv["kind"]
            if kind == "hexapod":
                actual = canon_pairs((rho[a], rho[b]) for a, b in self.d8.model.qdata[d]["pairs"])
                need(actual == self.e8.model.qdata[e]["pairs"], "adapter_Q_actual_pairing", uid, d, e)
            elif kind == "double_meet":
                need(self.d8.model.cubes[d] == self.e8.model.cubes[e], "adapter_C_recomputed_terminal_target", uid, d, e)
            self.stats[kind + "_object_identifications"] += 1
        transformed = tuple(tuple(mapping[x] for x in w) for w in words)
        e_index = record["E8_exchange_index"]
        need(integer(e_index) and 0 <= e_index < len(self.e8.model.exchanges), "adapter_E8_exchange_index", uid)
        target = self.e8.model.exchanges[e_index]
        need(all(bag(a) == bag(b) for a, b in zip(transformed, target)), "adapter_actual_E8_exchange", uid)
        need(record["exchange_index"] == "import_E8_" + str(e_index), "adapter_reference_name", uid)
        legacy = record["source_proof_file"]
        need(isinstance(legacy, str) and legacy.startswith("E_research/"), "adapter_source_path", uid)
        origin = "quantum_E/" + legacy[len("E_research/"):]
        origin = HISTORICAL_ORIGINS.get(origin, origin)
        need(origin in E8_FILES, "adapter_source_not_verified_file", uid, origin)
        weights = record["endpoint_weights2"]
        need(isinstance(weights, list) and len(weights) == 3 and all(integer(w) for w in weights) and weights[0] == 0,
             "adapter_weights", uid)
        candidates = [p for p in self.sources.get((origin, record["source_proof_id"]), [])
                      if p["words"] == transformed and p["weights"] == tuple(weights)]
        need(len(candidates) == 1, "adapter_no_unique_verified_exact_ordered_source", uid)
        source = candidates[0]
        source_support = [i for i, n in enumerate(self.e8.model.word_content(source["words"][0])) if n]
        need(source_support == list(range(len(support))), "adapter_source_support_order", uid)
        self.stats["verified_import_records"] += 1
        self.rows.append({"uid": uid, "source_proof": source["uid"], "support": support,
                          "variable_identifications": len(mapping), "rank": source["rank"]})
        if register:
            return self.d8.register(words, weights, uid, D8_FILE, record["exchange_index"], "E8_insertion")
        return None


def indexed_records(data, origin):
    rows = []
    claims = set()
    for section in ("cases", "alternates"):
        need(isinstance(data[section], list), "certificate_record_array", origin, section)
        for i, record in enumerate(data[section]):
            uid = origin + ":" + section + ":" + str(i)
            claim = (record["exchange_index"], tuple(record["endpoint_words"][0]))
            need(claim not in claims, "duplicate_actual_ordered_claim", uid, claim)
            claims.add(claim)
            rows.append((record, uid, origin))
    return rows


def adversarial_checks(e8, d8, adapters, e8_rows, d8_data, e8_proofs, d8_proofs):
    outcomes = []

    def rejection(name, operation, expected):
        try:
            operation()
        except AuditFailure as exc:
            need(exc.code == expected, "mutation_rejected_for_unexpected_reason", name, exc.code, expected)
            outcomes.append({"mutation": name, "rejected": True, "failure_code": exc.code})
        else:
            raise AuditFailure("forged_certificate_accepted", name)

    original = next(r for r, _, _ in e8_rows if r["exchange_index"] == 200)

    def check_record(record):
        fresh = OrderedAudit(e8.model, e8.recursive_targets)
        fresh.record(record, "MUTATED_E8_200", E8_FILES[0], register=False)

    forged = copy.deepcopy(original)
    forged["bridges"] = []
    forged["potentials2"]["1"] = 999
    forged["potentials2"]["2"] = 888
    forged["endpoint_weights2"] = [0, 999, 888]
    rejection("exchange_200_empty_bridges_arbitrary_potentials_999_888", lambda: check_record(forged), "bridge_labels_exact_once")

    forged = copy.deepcopy(original)
    forged["bridges"][0]["degree_shift2"] += 2
    rejection("incorrect_doubled_bridge_shift", lambda: check_record(forged), "bridge_recomputed_shift")

    forged = copy.deepcopy(original)
    selected = None
    for bridge in forged["bridges"]:
        node = forged["nodes"][bridge["I"]]
        word = next(d["word"] for d in node["tag_data"] if d["tag"] == bridge["tag"])
        for pos, (x, y) in enumerate(zip(word, word[1:])):
            if not e8.model.compatible(x, y):
                selected = bridge, pos, x, y
                break
        if selected:
            break
    need(selected is not None, "mutation_no_incompatible_factor_pair")
    bridge, pos, x, y = selected
    bridge["swaps"] = [[pos, x, y], [pos, y, x]] + bridge["swaps"]
    rejection("incompatible_swap_then_inverse_with_unchanged_endpoints", lambda: check_record(forged), "incompatible_adjacent_swap")

    forged = copy.deepcopy(original)
    forged["bridges"].append(copy.deepcopy(forged["bridges"][0]))
    rejection("duplicated_bridge", lambda: check_record(forged), "bridge_labels_exact_once")

    forged = copy.deepcopy(original)
    forged["nodes"][3]["tag_data"].append(copy.deepcopy(forged["nodes"][3]["tag_data"][0]))
    rejection("duplicated_J_tag_data", lambda: check_record(forged), "duplicate_tag_data")

    forged = copy.deepcopy(original)
    forged["nodes"][0]["spectators"].append(forged["nodes"][0]["spectators"][0])
    rejection("incorrect_spectator_multiset", lambda: check_record(forged), "spectator_factors_exact")

    forged = copy.deepcopy(original)
    forged["potentials2"]["1"] += 2
    forged["endpoint_weights2"][1] += 2
    rejection("self_consistent_endpoint_claim_but_wrong_bridge_potential", lambda: check_record(forged), "bridge_potential_difference")

    forged = copy.deepcopy(original)
    forged["bridges"][0]["swaps"][0][0] = -1
    rejection("negative_swap_index", lambda: check_record(forged), "adjacent_swap_position")

    for audit, proofs in ((e8, e8_proofs), (d8, d8_proofs)):
        key = signed_relation(audit.model.exchanges[0])
        remaining = [p for p in proofs if signed_relation(p["words"]) != key]
        need(len(remaining) < len(proofs), "missing_exchange_mutation_did_not_remove_anything")
        rejection(audit.model.name + "_missing_exchange_0_with_saved_summary_untouched",
                  lambda a=audit, pp=remaining: coverage(a.model, pp), "missing_actual_source_order")

    key = signed_relation(e8.model.exchanges[0])
    order = tuple(e8.model.exchanges[0][0])
    remaining = [p for p in e8_proofs if not (signed_relation(p["words"]) == key and p["words"][0] == order)]
    rejection("E8_missing_one_actual_source_order", lambda: coverage(e8.model, remaining), "missing_actual_source_order")

    def check_adapter(record):
        clean = AdapterAudit(OrderedAudit(d8.model), OrderedAudit(e8.model), e8_proofs)
        clean.verify(record, "MUTATED_ADAPTER", register=False)

    forged = copy.deepcopy(d8_data["imports"][0])
    forged["support"][0], forged["support"][1] = forged["support"][1], forged["support"][0]
    rejection("nonmonotone_physical_label_adapter", lambda: check_adapter(forged), "adapter_not_order_preserving")

    for kind, failure in (("hexapod", "adapter_Q_actual_pairing"), ("double_meet", "adapter_C_recomputed_terminal_target")):
        forged = None
        for record in d8_data["imports"]:
            used = {e for _, e in record["variable_map"]}
            for index, (d, e) in enumerate(record["variable_map"]):
                if d8.model.vars[d]["kind"] != kind:
                    continue
                for other, var in e8.model.vars.items():
                    if other in used or var["kind"] != kind or e8.model.content[other] != e8.model.content[e]:
                        continue
                    differs = (e8.model.qdata[other]["pairs"] != e8.model.qdata[e]["pairs"] if kind == "hexapod"
                               else e8.model.cubes[other] != e8.model.cubes[e])
                    if differs:
                        forged = copy.deepcopy(record)
                        forged["variable_map"][index][1] = other
                        break
                if forged is not None:
                    break
            if forged is not None:
                break
        need(forged is not None, "mutation_no_same_content_wrong_projector", kind)
        rejection("same_boundary_content_but_wrong_" + kind + "_projector", lambda f=forged: check_adapter(f), failure)
    return outcomes


def run(sources, *, models=None, foundation_report=None, foundation_hashes=None):
    inputs = Inputs(sources)
    api_path = HERE / "terminal_oracle.sage"
    api = load_cold_api(api_path)
    if models is None:
        models, foundational_report = api.build_audited_models(inputs.root)
        input_hashes = dict(api.INPUT_HASHES)
    else:
        need(foundation_report is not None and foundation_hashes is not None,
             "fresh_foundation_metadata_required")
        foundational_report = foundation_report
        input_hashes = dict(foundation_hashes)
    print("PASS raw foundation: freshly reconstructed terminals, objects and lambda tables", flush=True)
    old_recursive = inputs.read(RECURSIVE_FILE)
    targets = {"recursive_" + str(i): row[0] for i, row in enumerate(old_recursive["gate_proofs"])}
    e8, d8 = OrderedAudit(models["E8"], targets), OrderedAudit(models["D8"])
    e8_rows = []
    file_counts = {}
    for origin in E8_FILES:
        rows = indexed_records(inputs.read(origin), origin)
        file_counts[origin] = len(rows)
        e8_rows.extend(rows)
    e8_low = inputs.read(E8_LOW)
    for i, record in enumerate(e8_low["cases"]):
        e8.low_record(record, E8_LOW + ":cases:" + str(i), E8_LOW, old_e8=True)
    for record, uid, origin in sorted(e8_rows, key=lambda row: models["E8"].word_rank(row[0]["endpoint_words"][0])):
        e8.record(record, uid, origin)
    e8_coverage = coverage(models["E8"], e8.proofs)
    print("PASS E8:", e8.stats["IJ_records"], "I/J records;", e8_coverage["catalogue_exchanges"], "actual exchanges in both orders", flush=True)

    d8_data = inputs.read(D8_FILE)
    adapter = AdapterAudit(d8, e8, e8.proofs)
    for i, record in enumerate(d8_data["imports"]):
        adapter.verify(record, D8_FILE + ":imports:" + str(i))
    for i, record in enumerate(d8_data["low_gates"]):
        d8.low_record(record, D8_FILE + ":low_gates:" + str(i), D8_FILE)
    d8_rows = indexed_records(d8_data, D8_FILE)
    for record, uid, origin in sorted(d8_rows, key=lambda row: models["D8"].word_rank(row[0]["endpoint_words"][0])):
        d8.record(record, uid, origin)
    d8_coverage = coverage(models["D8"], d8.proofs)
    print("PASS D8:", d8.stats["IJ_records"], "I/J records;", adapter.stats["verified_import_records"], "verified insertions;",
          d8_coverage["catalogue_exchanges"], "actual exchanges in both orders", flush=True)
    mutations = adversarial_checks(e8, d8, adapter, e8_rows, d8_data, e8.proofs, d8.proofs)
    print("PASS mutation rejection:", len(mutations), "forged inputs rejected for the intended reasons", flush=True)
    return {
        "foundation": foundational_report,
        "foundation_script_sha256": hashlib.sha256(api_path.read_bytes()).hexdigest(),
        "foundation_input_sha256": dict(sorted(input_hashes.items())),
        "high_record_counts_from_arrays": file_counts,
        "E8": e8.summary(), "D8": d8.summary(),
        "D8_object_adapters": {"checks": dict(sorted(adapter.stats.items())), "records": adapter.rows},
        "E8_coverage": e8_coverage, "D8_coverage": d8_coverage,
        "adversarial_mutations": mutations,
        "input_sha256": dict(sorted(inputs.hashes.items())),
        "audit_boundaries": [
            "No historical search, verifier, trace, or low-rank-oracle module is imported; only the terminal API is imported and executed afresh.",
            "The active tag universe is reconstructed from the actual non-null I branches. Five-label records are valid only after their null negative branch passes its independent low-rank gate check.",
            "Saved coverage arrays, count fields, success summaries and opposite-order labels are not used to establish coverage.",
            "All high gate dependencies are previously verified signed relations with active rank strictly below the outer rank; all word transports require compatible occurrence inversions.",
            "The catalogue exchange set and mutable compatibility domain are input data; this program does not rerun full seed closure.",
            "This finite audit does not prove arbitrary-network reduction-history lifting, finite-complement elimination, or general-rank D_n ear compression.",
            "Boundary insertion is checked as an exact ordered physical-label map of independently identified uncolored Q/C objects; its universal topological lifting principle is a mathematical premise, not derived from polynomial equality here.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=DEFAULT_SOURCES)
    parser.add_argument("--output", type=Path, default=HERE / "ordered_receipt.json")
    args = parser.parse_args()
    started = time.time()
    receipt = {"status": "RUNNING", "actual_executor": sys.executable, "python_version": platform.python_version(),
               "sage_binary_available": shutil.which("sage"), "sage_execution_claimed": False,
               "implementation": "Independent standard-library higher-order audit, with fresh raw-graph reconstruction; Sage-compatible via sage -python."}
    try:
        receipt.update(run(args.sources))
        receipt["status"] = "PASS"
    except Exception as exc:
        receipt["status"] = "FAIL"
        receipt["exception"] = repr(exc)
        raise
    finally:
        receipt["elapsed_seconds"] = time.time() - started
        receipt["script_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        args.output.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
