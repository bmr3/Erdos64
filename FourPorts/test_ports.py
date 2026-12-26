"""Deterministic checks. No external packages. Run with Python 3.10+."""
from itertools import permutations, product
import random
from pathlib import Path
import json
from collections import Counter
import four_ports as fp


def check_instance(mate, stats):
    trace = {}
    cycle = fp.find_cycle(mate, trace)
    # Independently build the undirected edge set.
    edges = {tuple(sorted((v,w))) for v,w in enumerate(mate) if w != -1}
    edges.update((b+i,b+i+1) for b in range(0,len(mate),5) for i in range(4))
    edges.update((b,b+4) for b in range(0,len(mate),5))
    assert len(cycle) in {2**k for k in range(2,len(mate).bit_length()+1)}
    assert len(set(cycle)) == len(cycle)
    assert all(tuple(sorted(pair)) in edges for pair in zip(cycle,cycle[1:]+cycle[:1]))
    stats.update(trace.keys())
    return cycle, trace


def sample(n, rng, extra):
    # Start with the union of a cycle and its distance-two edges.
    graph = [(v, (v+d) % n) for v in range(n) for d in (1,2)]
    if extra:
        graph += [(i, i+n//2) for i in range(n//2) if rng.randrange(3)]
    def pair(a,b):
        return min(a,b), max(a,b)
    seen = {pair(a,b) for a,b in graph}
    for _ in range(2*n):
        i,j = rng.sample(range(len(graph)),2)
        a,b = graph[i]
        c,d = graph[j]
        if len({a,b,c,d}) != 4 or pair(a,d) in seen or pair(c,b) in seen:
            continue
        seen.remove(pair(a,b))
        seen.remove(pair(c,d))
        seen.update([pair(a,d),pair(c,b)])
        graph[i], graph[j] = (a,d), (c,b)
    available = [rng.sample(range(5*v,5*v+5),5) for v in range(n)]
    mate = [-1]*(5*n)
    for a,b in graph:
        i,j = available[a].pop(), available[b].pop()
        mate[i],mate[j] = j,i
    return mate


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    control = [5,6,7,8,9,0,1,2,3,4]
    assert fp.check(control, [0,1,6,5])
    for bad in (None, [], [0,1,6], [0,1,6,1], [0,1,6,-1], [0,1,6,10],
                [0,1,6,None], [False,1,6,5], [0,1,2,3]):
        assert not fp.check(control, bad)
    for invalid in ([], [-1]*5, [0,1,2,3,4], [5,6,7,8,9,0,1,2,3,-1]):
        try:
            fp.find_cycle(invalid)
        except ValueError:
            continue
        raise AssertionError("invalid matching accepted")
    print("PASS witness and matching controls")
    stats = Counter()
    # All partial bijections of size four or five on two blocks.
    for pairs in permutations(range(5,10)):
        for drop in range(6):
            mate = [-1]*10
            for i,j in enumerate(pairs):
                if i != drop:
                    mate[i],mate[j] = j,i
            check_instance(mate,stats)
    print("PASS 720 two-block matchings", stats)
    total = 0
    for q in range(3,14):
        for turns in product((1,2),repeat=q):
            route = [(5*i+d,5*((i+1)%q)) for i,d in enumerate(turns)]
            result = fp.lift(route)
            sums = {0}
            for d in turns:
                sums = {s+t for s in sums for t in (1+d,6-d)}
            assert bool(result) == bool(sums & {4,8,16,32,64})
            if result:
                assert len(result) == len(set(result))
                assert len(result) in sums & {4,8,16,32,64}
                edges = set(route)
                for i,v in enumerate(result):
                    w = result[i-1]
                    assert (w,v) in edges or (w//5 == v//5 and abs(w-v) in (1,4))
            total += 1
    print("PASS",total,"turn words")
    # Two all-near triangles with only their common pentagon in common.
    left = [(0,5),(6,10),(11,1)]
    right = [(2,15),(16,20),(21,3)]
    bow = fp.local_cycle(left,right)
    assert len(bow) == len(set(bow)) == 16
    print("PASS double traversal of the central pentagon")
    for file,key in [("delay5.json", "extend5"), ("local.json", "local")]:
        mate = json.loads(Path(__file__).with_name(file).read_text())
        cycle, trace = check_instance(mate, Counter())
        assert trace[key] > 0
        print("PASS", file, trace, cycle)
    rng = random.Random(6404)
    stats.clear()
    for i in range(20000):
        n = rng.choice((6,8,10,14,22,32,48))
        check_instance(sample(n,rng,i%2),stats)
    print("PASS 20000 scrambled packings", stats)
    for n in [1000,10000,100000]:
        cycle, trace = check_instance(sample(n,rng,False),Counter())
        print("PASS", n,"blocks, length",len(cycle),trace)


def test_suite():
    main()


if __name__ == "__main__":
    main()
