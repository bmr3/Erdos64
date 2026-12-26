"""Linear-time dyadic cycle search for a pentagon packing plus matching.

Read a JSON array from stdin. Port i of block b is vertex 5*b+i.
Entry v is its mate or -1. The cycle omits the repeated starting vertex.
"""
import json
import sys
from itertools import combinations


def validate(mate):
    if not isinstance(mate, list) or not mate or len(mate) % 5:
        raise ValueError("expected a nonempty list of length divisible by five")
    if not all(type(w) is int and -1 <= w < len(mate) for w in mate):
        raise ValueError("invalid port number")
    for v, w in enumerate(mate):
        if w >= 0 and (mate[w] != v or w // 5 == v // 5):
            raise ValueError("matching must join different blocks in pairs")
    if any(mate[b:b+5].count(-1) > 1 for b in range(0, len(mate), 5)):
        raise ValueError("each pentagon needs at least four matched vertices")


def check(mate, cycle):
    """Check the witness directly in the original graph, independently of turns."""
    validate(mate)
    if not isinstance(cycle, (tuple, list)):
        return False
    n = len(cycle)
    if n < 4 or n & (n - 1):
        return False
    if any(type(v) is not int or not 0 <= v < len(mate) for v in cycle):
        return False
    used = bytearray(len(mate))
    for i, v in enumerate(cycle):
        if used[v]:
            return False
        used[v] = 1
        w = cycle[i-1]
        if mate[v] != w and not (v // 5 == w // 5 and abs(v-w) in (1, 4)):
            return False
    return True


def lift(edges):
    """Oriented matching edges, one per block, in cyclic order."""
    q = len(edges)
    arcs = []
    t = 0
    for i, (end, _) in enumerate(edges):
        start = edges[i-1][1]
        diff = (end - start) % 5
        if start // 5 != end // 5 or diff == 0:
            raise RuntimeError("invalid route")
        step = 1 if diff <= 2 else -1
        dist = min(diff, 5-diff)
        t += dist == 2
        arcs.append((start, step, dist))
    power = 1 << (2*q+t-1).bit_length()
    while power <= 5*q-t:
        delta = power - (2*q+t)
        count = [0, min(q-t, delta//3), 0]
        count[2] = delta-3*count[1]
        if count[2] <= t:
            result = []
            for start, step, dist in arcs:
                length = dist
                if count[dist]:
                    count[dist] -= 1
                    step, length = -step, 5-dist
                result.extend(5*(start//5) + (start+j*step) % 5
                              for j in range(length+1))
            return result
        power *= 2
    return None


def local_cycle(left, right):
    """Use only the matching edges of two returns and their pentagons."""
    blocks = {v//5 for v, _ in left}
    other = {v//5 for v, _ in right}
    if blocks.isdisjoint(other):
        return None
    blocks.update(other)
    adj = {b*5+i: [b*5+(i+1) % 5, b*5+(i-1) % 5] for b in blocks for i in range(5)}
    for edges in (left, right):
        for v, w in edges:
            if w not in adj[v]:
                adj[v].append(w)
                adj[w].append(v)

    def visit(start, path, used):
        for v in adj[path[-1]]:
            if v == start and len(path) in (4, 8, 16, 32):
                return path.copy()
            if v > start and v not in used and len(path) < 32:
                path.append(v)
                used.add(v)
                result = visit(start, path, used)
                if result:
                    return result
                used.remove(v)
                path.pop()
        return None

    for v in sorted(adj):
        result = visit(v, [v], {v})
        if result:
            return result
    return None


def _find(mate, stats):
    size = len(mate)//5
    edge = [{} for _ in range(size)]
    for v, w in enumerate(mate):
        if w < 0:
            continue
        b, a = v//5, w//5
        if a in edge[b]:
            stats["parallel"] = 1
            x, y = edge[b][a]
            return lift([(x, y), (w, v)])
        edge[b][a] = (v, w)
    path = [0, next(iter(edge[0]))]
    pos = [-1]*size
    pos[path[0]], pos[path[1]] = 0, 1

    while True:
        short = []
        witness = None

        def trial(word, j):
            nonlocal witness
            if j == len(word):
                return True
            b, a = path[-1], path[-2]
            incoming = edge[b][a][0] % 5
            for step in (word[j], -word[j]):
                v = 5*b + (incoming+step) % 5
                w = mate[v]
                if w < 0:
                    continue
                dest = w//5
                i = pos[dest]
                if i >= 0:
                    # A second delay is allowed only at a fresh block.
                    if j == 1 and word[0] == word[1] == 1:
                        continue
                    route = [edge[path[k]][path[k+1]] for k in range(i, len(path)-1)]
                    route.append((v, w))
                    witness = lift(route)
                    if witness is not None:
                        stats["lift"] = len(route)
                        return True
                    if len(route) not in (3, 5):
                        raise RuntimeError("unexpected return")
                    short.append(route)
                    continue
                pos[dest] = len(path)
                path.append(dest)
                if trial(word, j+1):
                    return True
                path.pop()
                pos[dest] = -1
            return False

        for delays in (0, 1, 2):
            if trial((1,)*delays + (2, 1, 1), 0):
                if witness is not None:
                    return witness
                key = "extend" + str(3+delays)
                stats[key] = stats.get(key, 0) + 1
                break
        else:
            for left, right in combinations(short, 2):
                witness = local_cycle(left, right)
                if witness is not None:
                    stats["local"] = 1
                    return witness
            raise RuntimeError("no extension or local cycle")


def find_cycle(mate, stats=None):
    validate(mate)
    cycle = _find(mate, stats if stats is not None else {})
    if cycle is None or not check(mate, cycle):
        raise RuntimeError("invalid witness")
    return cycle


if __name__ == "__main__":
    ports = json.load(sys.stdin)
    witness = find_cycle(ports)
    print(json.dumps({"length": len(witness), "cycle": witness}))
