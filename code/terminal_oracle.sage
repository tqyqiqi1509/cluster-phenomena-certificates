#!/usr/bin/env python3
"""Exact terminal, object and commutor reconstruction for the finite certificate.

Run with Python 3 or with Sage's Python:  sage -python terminal_oracle.sage
No author search/verifier module is imported.  Only Python's standard library
is required.  All geometric predicates and linear algebra use Fraction.

The external completeness theorem is Tymoczko, arXiv:1005.4724, Thm. 4.9.
The program checks the finite realization of that theorem, not its proof.
General arbitrary-network lifting is a separate mathematical obligation.
"""
import argparse
import hashlib
import json
import math
import platform
import shutil
import sys
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations, permutations, product
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEFAULT_ROOT = HERE.parent / "data"
INPUT_HASHES = {}


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label,) + details)


def read(path):
    raw = path.read_bytes()
    INPUT_HASHES[str(path.relative_to(SOURCE_ROOT))] = hashlib.sha256(raw).hexdigest()
    return json.loads(raw)


def canon_pairs(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


def clean(counter):
    return Counter({d: n for d, n in counter.items() if n})


def shifted(counter, degree):
    return Counter({d + degree: n for d, n in counter.items()})


def sign(x):
    return (x > 0) - (x < 0)


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def angle_cmp(a, b):
    ha = 0 if (a[1] > 0 or (a[1] == 0 and a[0] > 0)) else 1
    hb = 0 if (b[1] > 0 or (b[1] == 0 and b[0] > 0)) else 1
    return sign(ha - hb) if ha != hb else -sign(det(a, b))


def cyclic_order(neighbors, vector):
    order = sorted(neighbors, key=cmp_to_key(lambda a, b: angle_cmp(vector(a), vector(b))))
    at = order.index(min(order))
    return tuple(order[at:] + order[:at])


def tableau_words():
    """Independent brute-force prefix test, rather than the author's recursion."""
    ans = []
    for word in product(range(3), repeat=9):
        if tuple(word.count(i) for i in range(3)) != (3, 3, 3):
            continue
        counts = [0, 0, 0]
        for letter in word:
            counts[letter] += 1
            if not counts[0] >= counts[1] >= counts[2]:
                break
        else:
            ans.append(word)
    hook_product = math.prod(5 - i - j for i in range(3) for j in range(3))
    require(len(ans) == math.factorial(9) // hook_product == 42, "hook/tableau count")
    return ans


def reconstruct_m_diagram(word):
    """Tymoczko's construction, also producing its exact rotation system.

    Semicircle crossings use rational x; ray order does not require sqrt(y^2).
    At each crossing both outgoing rays sum to a vertical vector, fixing the
    resolution edge and the cyclic order at both new trivalent vertices.
    """
    rows = [[j + 1 for j, r in enumerate(word) if r == i] for i in range(3)]
    arcs = []
    for family in (1, 2):
        stack = []
        matching = {}
        for label, row in enumerate(word, 1):
            if row == family - 1:
                stack.append(label)
            elif row == family:
                require(stack, "unmatched tableau arc", word, family, label)
                matching[label] = stack.pop()
        arcs.extend((matching[b], b, family) for b in rows[family])
    forks = {b: j for j, b in enumerate(rows[1])}
    crossing = []
    cuts = defaultdict(list)
    for i, j in combinations(range(6), 2):
        a, b, fi = arcs[i]
        c, d, fj = arcs[j]
        if a < c < b < d or c < a < d < b:
            require(fi != fj, "crossing within one arc family")
            x = F(a * b - c * d, a + b - c - d)
            sink, source = 3 + 2 * len(crossing), 4 + 2 * len(crossing)
            crossing.append((i, j, x, sink, source))
            cuts[i].append((x, sink, source))
            cuts[j].append((x, sink, source))
    edges = []
    rays = {}

    def add(u, v, ru=None, rv=None):
        edges.append((u, v))
        if ru is not None:
            rays[u, v] = ru
        if rv is not None:
            rays[v, u] = rv

    for b, vertex in forks.items():
        add(-b, vertex, None, (0, -1))
    for i, j, x, sink, source in crossing:
        if arcs[i][2] == 2:
            i, j = j, i
        vertical = sign(sum(arcs[i][:2]) - sum(arcs[j][:2]))
        require(vertical != 0, "degenerate resolved crossing")
        add(sink, source, (0, vertical), (0, -vertical))
    for i, (a, b, family) in enumerate(arcs):
        direction = 1 if family == 1 else -1
        source_boundary, fork_boundary = (a, b) if family == 1 else (b, a)
        previous, previous_ray = -source_boundary, None
        for x, sink, source in sorted(cuts[i], reverse=family == 2):
            tangent = (direction, direction * (a + b - 2 * x))
            add(previous, sink, previous_ray, (-tangent[0], -tangent[1]))
            previous, previous_ray = source, tangent
        add(previous, forks[fork_boundary], previous_ray, (-1, 1) if family == 1 else (1, 1))
    return edges, rays


def solve_exact(matrix, rhs):
    n = len(matrix)
    work = [[F(v) for v in matrix[i] + rhs[i]] for i in range(n)]
    for c in range(n):
        pivot = next((r for r in range(c, n) if work[r][c]), None)
        require(pivot is not None, "singular Dirichlet Laplacian")
        work[c], work[pivot] = work[pivot], work[c]
        scale = work[c][c]
        work[c] = [v / scale for v in work[c]]
        for r in range(n):
            if r != c and work[r][c]:
                scale = work[r][c]
                work[r] = [x - scale * y for x, y in zip(work[r], work[c])]
    return [row[n:] for row in work]


def on_segment(p, a, b):
    return det(sub(p, a), sub(b, a)) == 0 and all(min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in (0, 1))


def segments_intersect(a, b, c, d):
    turns = (det(sub(b, a), sub(c, a)), det(sub(b, a), sub(d, a)),
             det(sub(d, c), sub(a, c)), det(sub(d, c), sub(b, c)))
    return (turns[0] * turns[1] < 0 and turns[2] * turns[3] < 0) or any(
        (on_segment(p, u, v) for p, u, v in ((a, c, d), (b, c, d), (c, a, b), (d, a, b))))


def geometry(edges, expected_rays):
    adj = defaultdict(set)
    for u, v in edges:
        require(u != v and v not in adj[u], "loop/parallel edge")
        adj[u].add(v)
        adj[v].add(u)
    require({v for v in adj if v < 0} == set(range(-9, 0)), "nine boundary labels")
    require(all(len(ns) == (1 if v < 0 else 3) for v, ns in adj.items()), "degrees")
    require(all(len(adj[u] & adj[v]) < 2 for u, v in combinations(adj, 2)), "4-cycle")
    internal = sorted(v for v in adj if v >= 0)
    ix = {v: i for i, v in enumerate(internal)}
    matrix = [[0] * len(internal) for _ in internal]
    rhs = [[0, 0] for _ in internal]
    for v in internal:
        matrix[ix[v]][ix[v]] = 3
        for u in adj[v]:
            if u >= 0:
                matrix[ix[v]][ix[u]] -= 1
            else:
                rhs[ix[v]][0] += -u
                rhs[ix[v]][1] += u * u
    solution = solve_exact(matrix, rhs)
    pos = {v: (F(-v), F(v * v)) for v in adj if v < 0}
    pos.update({v: tuple(solution[ix[v]]) for v in internal})
    require(len(set(pos.values())) == len(pos), "coincident embedded vertices")
    edge_pairs = 0
    for (u, v), (a, b) in combinations(edges, 2):
        shared = set((u, v)) & set((a, b))
        if not shared:
            edge_pairs += 1
            require(not segments_intersect(pos[u], pos[v], pos[a], pos[b]), "nonincident edge crossing", (u, v), (a, b))
        else:
            h = next(iter(shared))
            p = v if h == u else u
            q = b if h == a else a
            x, y = sub(pos[p], pos[h]), sub(pos[q], pos[h])
            require(det(x, y) != 0 or x[0] * y[0] + x[1] * y[1] < 0, "incident overlap")
    for v in internal:
        expected = cyclic_order(adj[v], lambda u: expected_rays[v, u])
        actual = cyclic_order(adj[v], lambda u: sub(pos[u], pos[v]))
        require(expected == actual, "Tutte/m-diagram rotation mismatch", v, expected, actual)
    bipart = {v: 0 for v in adj if v < 0}
    queue = deque(bipart)
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in bipart:
                bipart[v] = 1 - bipart[u]
                queue.append(v)
            require(bipart[u] != bipart[v], "bipartition conflict")
    require(set(bipart) == set(adj), "closed isolated component")
    require(sum(bipart[v] for v in internal) - sum(1 - bipart[v] for v in internal) == 3, "source imbalance")
    return adj, pos, bipart, edge_pairs


def all_colorings(edges, adj):
    incident = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        incident[u].append(i)
        incident[v].append(i)
    colors = [-1] * len(edges)
    masks = {v: 0 for v in adj}
    solutions = []

    def visit(left):
        if left == 0:
            solutions.append(tuple(colors))
            return
        choices = []
        for i, (u, v) in enumerate(edges):
            if colors[i] < 0:
                allowed = 7 & ~(masks[u] | masks[v])
                if not allowed:
                    return
                choices.append((allowed.bit_count(), i, allowed))
        _, edge, allowed = min(choices)
        u, v = edges[edge]
        for color in range(3):
            bit = 1 << color
            if allowed & bit:
                colors[edge] = color
                masks[u] |= bit
                masks[v] |= bit
                visit(left - 1)
                masks[u] ^= bit
                masks[v] ^= bit
                colors[edge] = -1
    visit(len(edges))
    return solutions


def coloring_data(edges, colors, pos, bipart):
    boundary = {}
    for (u, v), color in zip(edges, colors):
        for x in (u, v):
            if x < 0:
                boundary[-x - 1] = color
    word = tuple(boundary[i] for i in range(9))
    require(Counter(word) == {0: 3, 1: 3, 2: 3}, "color boundary balance")
    pairings = {}
    total2, closed = 0, 0
    for a, b in combinations(range(3), 2):
        undirected = defaultdict(set)
        directed = {}
        for (u, v), color in zip(edges, colors):
            if color not in (a, b):
                continue
            undirected[u].add(v)
            undirected[v].add(u)
            if (bipart[u] == 0 and color == a) or (bipart[u] == 1 and color == b):
                directed[u] = v
            else:
                directed[v] = u
        remaining, pairs = set(undirected), []
        while remaining:
            seed = min(remaining)
            comp, queue = {seed}, [seed]
            for u in queue:
                for v in undirected[u]:
                    if v not in comp:
                        comp.add(v)
                        queue.append(v)
            remaining -= comp
            ends = sorted(-v - 1 for v in comp if v < 0)
            if ends:
                require(len(ends) == 2, "bicolor component endpoints")
                lo, hi = ends
                require(word[lo] != word[hi], "equal-colored path ends")
                total2 += -1 if word[lo] == a else 1
                pairs.append((-(lo + 1), -(hi + 1)))
            else:
                cycle = [seed]
                while directed[cycle[-1]] != seed:
                    require(directed[cycle[-1]] not in cycle, "non-simple bicolor cycle")
                    cycle.append(directed[cycle[-1]])
                require(set(cycle) == comp, "directed cycle component")
                area = sum(det(pos[cycle[j]], pos[cycle[(j + 1) % len(cycle)]]) for j in range(len(cycle)))
                require(area != 0, "zero exact cycle area")
                total2 += 2 * sign(area)
                closed += 1
        pairings[str(a) + str(b)] = canon_pairs(pairs)
    return {"word": word, "pairs": pairings, "degree2": total2, "closed": closed}


def verify_terminals():
    old = read(SOURCE_ROOT / "terminals/raw_webs.json")
    grade = read(SOURCE_ROOT / "terminals/rotation_degrees.json")
    words = tableau_words()
    require(len(old["webs"]) == len(grade["webs"]) == 42, "web table lengths")
    webs, histogram, closed_hist = [], Counter(), Counter()
    pair_tests, rotations, max_vertices, total_states = 0, 0, 0, 0
    for wid, word in enumerate(words):
        w, g = old["webs"][wid], grade["webs"][wid]
        require(w["id"] == g["id"] == wid and tuple(w["row_word"]) == word, "tableau indexing", wid)
        edges, rays = reconstruct_m_diagram(word)
        require(Counter(map(frozenset, edges)) == Counter(map(frozenset, w["edges"])), "m-diagram graph", wid)
        # Retain the serialized edge index solely for matching color vectors.
        edges = list(map(tuple, w["edges"]))
        adj, pos, bipart, tests = geometry(edges, rays)
        pair_tests += tests
        rotations += sum(v >= 0 for v in adj)
        max_vertices = max(max_vertices, sum(v >= 0 for v in adj))
        require(g["black"] == sorted(v for v, c in bipart.items() if c == 0), "black vertex table", wid)
        require({int(v): tuple(F(x) for x in xy) for v, xy in g["coordinates"].items()} == pos, "exact coordinate table", wid)
        generated = all_colorings(edges, adj)
        old_map = {tuple(s["colors"]): (j, s) for j, s in enumerate(w["states"])}
        require(len(old_map) == len(w["states"]) and set(generated) == set(old_map), "exhaustive proper coloring set", wid)
        require(len(g["degree_times_2"]) == len(generated), "degree array length", wid)
        by_word, counts = defaultdict(list), Counter()
        for colors in generated:
            data = coloring_data(edges, colors, pos, bipart)
            j, saved = old_map[colors]
            require(tuple(saved["boundary"]) == data["word"], "boundary word", wid, j)
            require({p: canon_pairs(x) for p, x in saved["pair_matchings"].items()} == data["pairs"], "pair connectivity", wid, j)
            require(g["degree_times_2"][j] == data["degree2"], "exact rotation degree", wid, j)
            data["old_index"] = j
            by_word[data["word"]].append(data)
            counts[data["word"]] += 1
            histogram[data["degree2"]] += 1
            closed_hist[data["closed"]] += 1
        neighbors = {p: next(iter(adj[-p - 1])) for p in range(9)}
        webs.append({"edges": edges, "by_word": by_word, "counts": counts, "neighbors": neighbors})
        total_states += len(generated)
    require(total_states == 12816, "terminal state total")
    return webs, {"tableaux": 42, "proper_colorings": total_states, "exact_nonincident_edge_pair_tests": pair_tests,
                  "m_diagram_vs_tutte_rotation_checks": rotations, "maximum_internal_vertices": max_vertices,
                  "doubled_degree_histogram": dict(sorted(histogram.items())), "closed_cycle_histogram": dict(sorted(closed_hist.items())),
                  "all_graphs_embedded_without_crossings": True, "all_saved_fields_recomputed": True,
                  "completeness_input": "Tymoczko arXiv:1005.4724, Sections 2.1, 3.1 and Theorem 4.9"}


def noncrossing_pairings(labels):
    # Enumerate all perfect pairings, then filter crossing pairs: independent
    # from the original Catalan splitting recursion.
    def all_pairs(left):
        if not left:
            yield ()
            return
        a = left[0]
        for i in range(1, len(left)):
            for rest in all_pairs(left[1:i] + left[i + 1:]):
                yield canon_pairs(((a, left[i]),) + rest)
    out = []
    for pairs in all_pairs(tuple(labels)):
        if not any(a < c < b < d or c < a < d < b for (a, b), (c, d) in combinations(pairs, 2)):
            out.append(pairs)
    return sorted(set(out))


SIX = noncrossing_pairings(range(6))


def normalize_determinants(terms):
    result = Counter()
    for coefficient, columns in terms:
        normalized = []
        for column in columns:
            if len(set(column)) != 3:
                coefficient = 0
                break
            coefficient *= (-1) ** sum(column[i] > column[j] for i in range(3) for j in range(i + 1, 3))
            normalized.append(tuple(sorted(column)))
        if coefficient:
            result[tuple(sorted(normalized))] += coefficient
    return clean(result)


def object_polynomial(var):
    sg = var.get("sign", 1)
    if var["kind"] == "plucker":
        return normalize_determinants([(sg, [var["indices"]])])
    if var["kind"] == "hexapod":
        a, b, c, d, e, f = var["indices"]
        return normalize_determinants([(sg, [(a, b, d), (c, e, f)]), (-sg, [(a, b, c), (d, e, f)])])
    c = var["center"]
    # (a x b) x (d x e) = det(a,d,e) b - det(b,d,e) a.
    terms = [(sg, [], [c])]
    for a, b, d, e in (var["left"], var["right"]):
        terms = [(coef * s, minors + [(x, d, e)], outer + [y])
                 for coef, minors, outer in terms for s, x, y in ((1, a, b), (-1, b, a))]
    return normalize_determinants([(coef, minors + [outer]) for coef, minors, outer in terms])


def object_content(var, n):
    indices = var["indices"] if "indices" in var else [var["center"]] + var["left"] + var["right"]
    return tuple(indices.count(i) for i in range(n))


def column_data(columns, n):
    ports = [(i, color) for i in range(n) for color, col in enumerate(columns) if i in col]
    require(len(ports) == 3 * len(columns), "repeated label within minor")
    position = {ic: j for j, ic in enumerate(ports)}
    groups = tuple(tuple(j for j, (i, c) in enumerate(ports) if i == k) for k in range(n))
    return tuple(c for i, c in ports), groups, position


def claw_ok(web, groups):
    return all(len({web["neighbors"][p] for p in group}) <= 1 for group in groups)


class Model:
    def __init__(self, name, webs):
        self.name, self.webs = name, webs
        self.folder = SOURCE_ROOT / name.lower()
        if name == "E8":
            catalog = read(SOURCE_ROOT / "e8/catalog.json")
            self.n = 8
            self.vars = {i: row["matches"][0] for i, row in enumerate(catalog["records"])}
            self.vars.update({-i - 1: {"kind": "plucker", "indices": [x - 1 for x in inds], "sign": 1}
                              for i, inds in enumerate(catalog["initial_labels"][8:])})
            ex = read(SOURCE_ROOT / "e8/exchanges.json")
            self.exchanges = [[r["pair"]] + [[i for i, power in r[s] for _ in range(power)] for s in ("plus", "minus")] for r in ex]
            self.cube_table = {int(i): wid for i, wid in read(SOURCE_ROOT / "e8/cubic_projectors.json")["cube_targets"].items()}
        else:
            data = read(self.folder / "model.json")
            self.n = data["N"]
            self.vars = {int(i): v for i, v in data["vars"].items()}
            self.exchanges = data["exchanges"]
            self.cube_table = {int(i): w for i, w in data["cube"].items()}
        self.rank = {i: {"plucker": 1, "hexapod": 2, "double_meet": 3}[v["kind"]] for i, v in self.vars.items()}
        self.content = {i: object_content(v, self.n) for i, v in self.vars.items()}
        self.polys = {i: object_polynomial(v) for i, v in self.vars.items()}
        self.compatibility_input = read(self.folder / "compatibility.json")
        self.pairs = {tuple(p) for p in self.compatibility_input["pairs"]}
        require(all(tuple(sorted(p)) == p and p[0] != p[1] and p[0] >= 0 for p in self.pairs), "mutable compatible pair syntax", name)
        self.allpairs = self.pairs | {tuple(sorted((a, b))) for a in self.vars for b in self.vars if a < 0 or b < 0}
        self.qdata, self.cubes = {}, {}
        self.vector_cache = {}
        self.lam = {(a, a): 0 for a in self.vars}

    def compatible(self, a, b):
        return a == b or a < 0 or b < 0 or tuple(sorted((a, b))) in self.pairs

    def word_rank(self, word):
        return sum(self.rank[x] for x in word)

    def word_content(self, word):
        return tuple(sum(self.content[x][i] for x in word) for i in range(self.n))

    def plain_monomial(self, columns):
        word, groups, _ = column_data(columns, self.n)
        if len(columns) == 2:
            return tuple(int(all(word[a] != word[b] for a, b in pairing) and all(len(g) != 2 or g in pairing for g in groups)) for pairing in SIX)
        return tuple(w["counts"][word] if claw_ok(w, groups) else 0 for w in self.webs)

    def check_objects(self):
        summaries = {"quadratic_projectors": 0, "cubic_projectors": 0, "cubic_claw_multiplicity_profiles": Counter()}
        for i, var in self.vars.items():
            if self.rank[i] == 1:
                require(var.get("sign", 1) == 1, "negative Plucker object")
                continue
            value = [0] * (5 if self.rank[i] == 2 else 42)
            for columns, coefficient in self.polys[i].items():
                got = self.plain_monomial(columns)
                value = [x + coefficient * y for x, y in zip(value, got)]
            require(set(value) <= {0, 1} and sum(value) == 1, "object not unique positive terminal projector", self.name, i, value)
            target = value.index(1)
            if self.rank[i] == 2:
                require(var.get("sign", 1) == 1 and len(set(var["indices"])) == 6, "Q signed/repeated indices")
                a, b, c, d, e, f = var["indices"]
                columns = ((a, b, d), (c, e, f))
                pairs = canon_pairs(((a, f), (b, c), (d, e)))
                labels = sorted(var["indices"])
                rank_pairs = canon_pairs((labels.index(u), labels.index(v)) for u, v in pairs)
                require(SIX[target] == rank_pairs, "Q projector/pairing identification", self.name, i)
                color = {label: j for j, col in enumerate(columns) for label in col}
                tau2 = sum(-1 if color[u] == 0 else 1 for u, v in pairs)
                self.qdata[i] = {"cols": columns, "pairs": pairs, "tau2": tau2}
                summaries["quadratic_projectors"] += 1
            else:
                require(self.cube_table[i] == target, "C polynomial/projector identification", self.name, i, target)
                self.cubes[i] = target
                summaries["cubic_projectors"] += 1
                summaries["cubic_claw_multiplicity_profiles"][str(sorted(x for x in self.content[i] if x))] += 1
        require(set(self.cubes) == set(self.cube_table), "C target domain")
        summaries["cubic_claw_multiplicity_profiles"] = dict(summaries["cubic_claw_multiplicity_profiles"])
        return summaries

    def vector(self, factors):
        factors = tuple(factors)
        if factors in self.vector_cache:
            return self.vector_cache[factors]
        rank = self.word_rank(factors)
        require(rank in (2, 3), "oracle rank", factors)
        if len(factors) == 1:
            i = factors[0]
            if rank == 3:
                out = tuple(Counter({0: 1}) if w == self.cubes[i] else Counter() for w in range(42))
            else:
                labels = sorted(self.vars[i]["indices"])
                target = canon_pairs((labels.index(a), labels.index(b)) for a, b in self.qdata[i]["pairs"])
                out = tuple(Counter({0: 1}) if pairing == target else Counter() for pairing in SIX)
            self.vector_cache[factors] = out
            return out
        columns, filters, adjustment = [], [], 0
        for i in factors:
            if self.rank[i] == 1:
                columns.append(tuple(self.vars[i]["indices"]))
            else:
                require(self.rank[i] == 2, "C nonsingleton in low oracle")
                shift = len(columns)
                q = self.qdata[i]
                filters.append((shift, q))
                columns.extend(q["cols"])
                adjustment -= q["tau2"]
        word, groups, positions = column_data(columns, self.n)
        adjustment += sum(len(g) * (len(g) - 1) // 2 for g in groups)
        if rank == 2:
            out = []
            for pairing in SIX:
                live = all(word[a] != word[b] for a, b in pairing) and all(len(g) != 2 or g in pairing for g in groups)
                out.append(Counter({sum(2 * word[a] - 1 for a, b in pairing) + adjustment: 1}) if live else Counter())
            out = tuple(out)
        else:
            pair_filters = []
            for shift, q in filters:
                color = {i: shift + j for j, col in enumerate(q["cols"]) for i in col}
                target = canon_pairs((-(positions[u, color[u]] + 1), -(positions[v, color[v]] + 1)) for u, v in q["pairs"])
                pair_filters.append((str(shift) + str(shift + 1), target))
            out = tuple(Counter(s["degree2"] + adjustment for s in w["by_word"][word]
                                if all(s["pairs"][pair] == target for pair, target in pair_filters))
                        if claw_ok(w, groups) else Counter() for w in self.webs)
        self.vector_cache[factors] = out
        return out

    def compare_shift(self, left, right):
        shifts = set()
        for a, b in zip(left, right):
            require(bool(a) == bool(b), "commutor terminal support", self.name)
            if a:
                s = min(a) - min(b)
                require(a == shifted(b, s), "commutor degree polynomial", self.name)
                shifts.add(s)
        require(len(shifts) == 1, "commutor nonconstant/vacuous shift", self.name, shifts)
        return next(iter(shifts))

    def presentation_shift(self, positive, negative, target):
        aa, bb, cc = self.vector(positive), self.vector(negative), self.vector((target,))
        shifts = [set(), set()]
        for a, b, c in zip(aa, bb, cc):
            require(sum(a.values()) == sum(b.values()) + sum(c.values()) <= 1, "presentation singleton", self.name, target)
            for j, right in enumerate((b, c)):
                if right:
                    shifts[j].add(next(iter(a)) - next(iter(right)))
        require(all(len(s) == 1 for s in shifts), "inhomogeneous presentation", self.name, target)
        s, t = (next(iter(x)) for x in shifts)
        for a, b, c in zip(aa, bb, cc):
            require(a == shifted(b, s) + shifted(c, t), "presentation graded equality")
        return s, t

    def check_commutors(self):
        low_saved = read(self.folder / "low_commutors.json")
        friendly = read(self.folder / "presentations.json")
        recursive = read(self.folder / "recursive_commutors.json")
        saved_low = {tuple(c["pair"]): c for c in low_saved["cases"]}
        expected_low = {p for p in self.allpairs if self.word_rank(p) <= 3}
        require(set(saved_low) == expected_low and len(saved_low) == len(low_saved["cases"]), "low coverage exact", self.name)
        require(set(map(int, low_saved["quadratic_normalizations"])) == set(self.qdata), "Q normalization domain")
        for i, q in self.qdata.items():
            old = low_saved["quadratic_normalizations"][str(i)]
            require(tuple(map(tuple, old["cols"])) == q["cols"] and canon_pairs(old["pairs"]) == q["pairs"] and old["tau2"] == q["tau2"], "Q normalization value", self.name, i)
        for a, b in sorted(expected_low):
            left, right = self.vector((a, b)), self.vector((b, a))
            s = self.compare_shift(left, right)
            max_fiber = max(sum(v.values()) for v in left)
            require(max_fiber == 1 and max(sum(v.values()) for v in right) == 1, "both-side singleton commutor")
            expected = {"pair": [a, b], "shift2": s, "max_terminal_fiber": max_fiber, "nonzero_terminals": sum(bool(v) for v in left)}
            require(saved_low[a, b] == expected, "low commutor saved row", self.name, a, b)
            self.lam[a, b], self.lam[b, a] = s, -s
        # Generate all presentations directly from actual catalog exchanges.
        presentations = defaultdict(list)
        for index, exchange in enumerate(self.exchanges):
            ranks = {self.word_rank(e) for e in exchange}
            contents = {self.word_content(e) for e in exchange}
            require(len(ranks) == len(contents) == 1, "inhomogeneous catalog exchange", self.name, index)
            if next(iter(ranks)) > 3:
                continue
            for j in (1, 2):
                endpoint = exchange[j]
                if len(endpoint) == 1 and self.rank[endpoint[0]] > 1:
                    target = endpoint[0]
                    presentations[target].append({"positive": exchange[0], "negative": sorted(exchange[3 - j]), "exchange": index})
        require({int(i): pp for i, pp in friendly["presentations"].items() if pp} == dict(presentations), "friendly presentation completeness", self.name)
        graded_pres = {}
        for target, rows in presentations.items():
            for row in rows:
                s, t = self.presentation_shift(row["positive"], row["negative"], target)
                graded_pres[target, row["exchange"]] = {"target": target, **row, "negative_shift2": s, "target_shift2": t}
        require({(r["target"], r["exchange"]): r for r in recursive["presentations"]} == graded_pres, "graded presentation table", self.name)
        expected_high = {p for p in self.allpairs if self.word_rank(p) > 3}
        saved_friendly = {tuple(c["pair"]): c for c in friendly["cases"]}
        high_saved = {tuple(c["pair"]): c for c in recursive["high_proofs"]}
        require(set(saved_friendly) == set(high_saved) == expected_high, "friendly/high coverage", self.name)
        dependencies, rank_drops, option_count = 0, [], 0
        for a, b in sorted(expected_high, key=lambda p: (self.word_rank(p), p)):
            options = []
            for target, other in ((a, b), (b, a)):
                for p in presentations[target]:
                    if all(self.compatible(other, x) for x in p["positive"] + p["negative"]):
                        options.append({"expand": target, "other": other, **p})
            require(saved_friendly[a, b]["options"] == options and options, "friendly options rebuilt", self.name, a, b)
            values = []
            for option in options:
                target, other = option["expand"], option["other"]
                p = graded_pres[target, option["exchange"]]
                need = [(other, x) for x in p["positive"] + p["negative"]]
                for pair in need:
                    require(pair in self.lam and self.word_rank(pair) < self.word_rank((a, b)), "non-descending/unavailable dependency", self.name, (a, b), pair)
                    rank_drops.append(self.word_rank((a, b)) - self.word_rank(pair))
                positive = sum(self.lam[other, x] for x in p["positive"])
                negative = sum(self.lam[other, x] for x in p["negative"])
                require(positive == negative, "friendly commutation homogeneity", self.name, (a, b))
                values.append(positive if other == a else -positive)
                dependencies += len(need)
            require(len(set(values)) == 1, "friendly choice dependence", self.name, a, b)
            s = values[0]
            chosen = high_saved[a, b]
            p = graded_pres[chosen["expand"], chosen["presentation"]["exchange"]]
            require(chosen["presentation"] == p and chosen["shift2"] == s and chosen["valid_options"] == len(options), "recursive proof fields", self.name, a, b)
            require(chosen["dependencies"] == [[chosen["other"], x] for x in p["positive"] + p["negative"]], "recursive dependency fields")
            require(any(o["expand"] == chosen["expand"] and o["other"] == chosen["other"] and o["exchange"] == p["exchange"] for o in options), "recursive chosen option membership")
            self.lam[a, b], self.lam[b, a] = s, -s
            option_count += len(options)
        computed_table = [[a, b, s] for (a, b), s in sorted(self.lam.items()) if a <= b]
        require(computed_table == recursive["all_pair_shift2"], "entire commutation table recomputed", self.name)
        odd = [r for r in computed_table if r[2] % 2]
        require(not odd, "odd doubled commutation exponent", self.name, odd[:5])
        return {"low_pairs": len(expected_low), "homogeneous_presentations": len(graded_pres), "high_pairs": len(expected_high),
                "all_friendly_options": option_count, "all_option_dependencies": dependencies, "minimum_rank_drop": min(rank_drops),
                "commutation_table_rows_including_diagonal": len(computed_table), "all_doubled_commutation_exponents_even": True,
                "lambda_histogram": dict(sorted(Counter(s // 2 for a, b, s in computed_table).items())),
                "compatibility_domain_source": "Exact seed-closure compatibility JSON; seed enumeration is not rerun by this program."}


def verify_quantum_cubic_inputs(model):
    """Evaluate the supplied transcription, without claiming to re-transcribe
    Grabowski--Launois Table 2 from the published PDF.
    """
    data = read(SOURCE_ROOT / "primary/cubic_terminal_evaluations.json")
    mappings = {}
    for convention in (1, -1):
        results, singleton_count = {}, 0
        for name, terms in data["formulas"].items():
            values = [Counter() for _ in model.webs]
            contents = set()
            for coefficient, exponent, *encoded_columns in terms:
                columns = [tuple(int(digit) - 1 for digit in str(encoded)) for encoded in encoded_columns]
                word, groups, _ = column_data(columns, model.n)
                contents.add(tuple(len(g) for g in groups))
                for wid, web in enumerate(model.webs):
                    if claw_ok(web, groups):
                        for state in web["by_word"][word]:
                            values[wid][state["degree2"] + 2 * convention * exponent] += coefficient
            require(len(contents) == 1, "quantum cubic formula multidegree", name)
            values = list(map(clean, values))
            got = {str(wid): {str(d): n for d, n in sorted(value.items())} for wid, value in enumerate(values) if value}
            results[name] = got
            require(got == data["tests"][str(convention)]["results"][name], "quantum cubic saved functional", convention, name)
            if len(got) == 1 and len(next(iter(got.values()))) == 1:
                singleton_count += 1
            if convention == -1:
                require(len(got) == 1 and next(iter(got.values())) == {"-1": 1}, "quantum C normalization", name)
                wid = int(next(iter(got)))
                content = next(iter(contents))
                candidates = [i for i in model.cubes if model.content[i] == content and model.cubes[i] == wid]
                require(len(candidates) == 1, "quantum C/catalog identity", name, candidates)
                claw2 = sum(n * (n - 1) // 2 for n in content)
                require(claw2 == 1 and -1 + claw2 == 0, "physical claw degree cancellation", name)
                mappings[name] = {"catalog_variable": candidates[0], "terminal": wid, "terminal_degree2": -1, "claw_correction2": claw2, "physical_degree2": 0}
        require(singleton_count == data["tests"][str(convention)]["single_terminal_monomials"], "quantum cubic convention summary")
    return {"supplied_formulas_checked": len(mappings), "formulas": mappings,
            "source_boundary": "The input JSON attributes formulas to arXiv:0912.4397 Table 2. This audit recomputes every finite functional but does not certify the transcription against the PDF."}


def build_audited_models(source_root=DEFAULT_ROOT):
    """Public API for a separate high-order verifier.

    Returns (models, report). models['E8'/'D8'].vector(tuple(word)) returns a
    tuple of Laurent Counters in doubled q-degree, indexed by the 42 web IDs
    (rank 3) or the five lexicographically sorted noncrossing matchings SIX
    (rank 2). .lam[(a,b)] is the independently rebuilt doubled commutation
    exponent. .compatible(a,b), .word_rank(word), .word_content(word),
    .exchanges and .vars expose the explicitly loaded model data.
    All verification below runs afresh on each API invocation.
    """
    global SOURCE_ROOT
    SOURCE_ROOT = Path(source_root).resolve()
    INPUT_HASHES.clear()
    webs, terminal_report = verify_terminals()
    models, report = {}, {"terminals": terminal_report}
    for name in ("E8", "D8"):
        model = Model(name, webs)
        models[name] = model
        report[name] = {"objects": model.check_objects(), "commutors": model.check_commutors()}
    report["quantum_cubic_formula_inputs"] = verify_quantum_cubic_inputs(models["E8"])
    return models, report


def export_oracle(models, path):
    """Serialize only independently reconstructed data for a separate reader."""
    terminals = []
    for wid, web in enumerate(models["E8"].webs):
        states = sorted((s for ss in web["by_word"].values() for s in ss), key=lambda s: s["old_index"])
        terminals.append({"id": wid, "edges": web["edges"], "states": [
            {"index": s["old_index"], "boundary": s["word"], "pair_matchings": s["pairs"], "degree2": s["degree2"]} for s in states]})
    payload = {"description": "Independently regenerated 42-web terminal oracle; use terminal_oracle.sage to revalidate from raw inputs.",
               "rank2_terminal_matchings": SIX, "webs": terminals, "models": {}}
    for name, model in models.items():
        payload["models"][name] = {"N": model.n, "vars": model.vars, "degree": model.rank, "cube": model.cubes,
                                    "qdata": model.qdata, "compatible_mutable_pairs": sorted(model.pairs),
                                    "all_pair_shift2": [[a, b, s] for (a, b), s in sorted(model.lam.items()) if a <= b]}
    path.write_text(json.dumps(payload, separators=(",", ":"), ensure_ascii=False) + "\n")
    return {"path": str(path.resolve()), "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "bytes": path.stat().st_size}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=DEFAULT_ROOT)
    parser.add_argument("--output", type=Path, default=HERE / "terminal_receipt.json")
    parser.add_argument("--oracle-output", type=Path, default=HERE / "terminal_oracle.json")
    args = parser.parse_args()
    started = time.time()
    receipt = {"status": "RUNNING", "actual_executor": sys.executable, "python_version": platform.python_version(),
               "sage_binary_available": shutil.which("sage"), "sage_execution_claimed": False,
               "implementation": "Standalone standard-library Python; Sage-compatible via sage -python; no author-module imports."}
    try:
        models, report = build_audited_models(args.sources)
        receipt.update(report)
        print("PASS: 42 graphs, exact embeddings/rotations and 12816 colorings", flush=True)
        for name in ("E8", "D8"):
            print("PASS:", name, receipt[name], flush=True)
        receipt["oracle_artifact"] = export_oracle(models, args.oracle_output)
        print("PASS: 24 supplied quantum cubic formulas, unique projectors and physical claw cancellation", flush=True)
        receipt["status"] = "PASS"
    except Exception as exc:
        receipt["status"] = "FAIL"
        receipt["exception"] = repr(exc)
        raise
    finally:
        receipt["elapsed_seconds"] = time.time() - started
        receipt["input_sha256"] = dict(sorted(INPUT_HASHES.items()))
        receipt["script_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        args.output.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
