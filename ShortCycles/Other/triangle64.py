"""Exact local verification for triangle expansions and a bounded cycle factor.
Uses Python 3 with no dependencies. Run as python3 triangle64.py.
"""
from itertools import combinations, combinations_with_replacement, product

def D(q):
    return q >= 5 and q & (q-1) != 0 and 3*q < (4 << (q.bit_length()-1))

Q = [q for q in range(3,65) if D(q)]
strong = {(2,8),(3,9),(4,10),(5,11),(6,12),(12, 23), (13, 23), (13, 24), (14, 24), (14, 25), (15, 25),
          (15, 26), (16, 25), (16, 26), (16, 27), (17, 27)}
weak = {(2,5),(4,7),(7,12),(7,13),(8,13),(8,14),(9,14)}
# Weak pairs require two distinct exits.
def require(test, *args):
    if not test:
        raise ValueError(args)

require(all(not D(x) or not D(y) for x,y in strong))
for x,y in strong|weak:
    require(3*y-4*x >= 5)
    # n and n+y-x cannot lie in different bands of D when n>2(y-x).
    for n in range(x,2*(y-x)+1):
        require(not D(n) or not D(n+y-x) or n.bit_length() == (n+y-x).bit_length())

exceptions = {t:[] for t in weak}
nexc=0
for t in range(1,5):
    for z in combinations_with_replacement(sorted(strong|weak),t):
        m=sum(3*y-4*x for x,y in z)
        if m>=22:continue
        sums=set(map(sum,product(*z)))
        for r in Q:
            if m>=1+r//2:continue
            E=[e for e in range(1,r) if all(D(a+e+1) and D(a+r-e+1) for a in sums)]
            if E:
                require(r>=33 and set(z)<=weak,z,r,E)
                nexc+=1
                for p in set(z):exceptions[p].append((r,E))

print('Possible closing patterns',nexc)
def allowed_pair(q,a,b,p):
    for r,E in exceptions[p]:
        for i,j in combinations(E,2):
            if all(D(k+z+2) for k in (b-a,q-b+a) for z in (j-i,r-j+i)):
                return False
    return True

def paths(q,H,a,b):
    # Number of vertices, including both endpoints.
    def walk(v,used):
        if v==b:
            yield len(used)
            return
        for w in H[v]:
            if w not in used:yield from walk(w,used|{w})
    return set(walk(a,{a}))

def inspect(q):
    H=[{(i+1)%q,(i-1)%q} for i in range(q)]
    count=[0]
    def rec():
        count[0]+=1
        ports=[i for i in range(1,q) if len(H[i])==2]
        candidates=[]
        def choose():
            for a in ports:
                # Try just the ring first.
                if tuple(sorted((a+1,q-a+1))) in strong:return [a]
            for a in ports:
                A=paths(q,H,0,a)
                if any({x,y}<=A for x,y in strong): return [a]
                if q<33:
                    for b,B in candidates:
                        if any({x,y}<=A&B and allowed_pair(q,b,a,(x,y)) for x,y in weak):return [b,a]
                    candidates.append((a,A))
        R=choose()
        require(R,q,H)
        for a in R:
            # Branch on the chord blocking an otherwise suitable exit.
            for b in ports:
                if b==a or b in H[a]:continue
                if not D(abs(a-b)+1) or not D(q-abs(a-b)+1):continue
                if not all(map(D,paths(q,H,a,b))):continue
                H[a].add(b); H[b].add(a)
                rec()
                H[a].remove(b); H[b].remove(a)
    rec()
    return count[0]
print('Chord states per ring order')
total=0
for q in Q:
    c=inspect(q)
    total+=c
    print(q,c)
print('PASS',total,'states')
