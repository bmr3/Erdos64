"""Test the cubic forest identities by enumerating all even subgraphs and all vertex sets and matchings independently."""
from collections import defaultdict
from itertools import combinations
from random import Random
from functools import reduce
from operator import xor
rng=Random(64279)

def regular(n):
    while True:
        leaves=list(range(n))*3
        rng.shuffle(leaves)
        edges={tuple(sorted(leaves[i:i+2])) for i in range(0,len(leaves),2)}
        if len(edges)==3*n//2 and all(a!=b for a,b in edges):
            return tuple(sorted(edges))

def components(V,E):
    p={v:v for v in V}
    deg={v:0 for v in V}
    def find(i):
        while p[i]!=i:
            p[i]=p[p[i]]
            i=p[i]
        return i
    forest=True
    for a,b in E:
        deg[a]+=1;deg[b]+=1
        u,v=find(a),find(b)
        if u==v:forest=False
        else:p[u]=v
    groups=defaultdict(list)
    for v in V:groups[find(v)].append(v)
    return forest,tuple(tuple(v) for v in groups.values()),deg

def even_sets(n,E):
    pivots={};basis=[]
    for j,(a,b) in enumerate(E):
        mask,e=(1<<a)|(1<<b),1<<j
        while mask:
            k=mask.bit_length()
            if k not in pivots:
                pivots[k]=(mask,e)
                break
            p,q=pivots[k];mask^=p;e^=q
        if not mask:basis.append(e)
    for s in range(1<<len(basis)):
        mask=reduce(xor,(v for j,v in enumerate(basis) if (s>>j)&1),0)
        yield tuple(v for j,v in enumerate(E) if mask>>j&1)

def power(x):return x>0 and not x&(x-1)
def parity(n,E):
    return sum(all(power(len(g)) for g in components(range(n),X)[1]) for X in even_sets(n,E))%2

def matchings(E):
    if not E:
        yield ()
        return
    yield from matchings(E[1:])
    a,b=E[0]
    for rest in matchings([e for e in E[1:] if a not in e and b not in e]):
        yield ((a,b),)+rest

def invertible(rows):
    for i in range(len(rows)):
        j=next((j for j in range(i,len(rows)) if (rows[j]>>i)&1),None)
        if j is None:return False
        rows[i],rows[j]=rows[j],rows[i]
        for j in range(i+1,len(rows)):
            if (rows[j]>>i)&1:rows[j]^=rows[i]
    return True

def refined(n,E):
    V=set(range(n))
    for s in range(1<<n):
        L={v for v in V if (s>>v)&1}
        U=V-L
        T=[e for e in E if set(e)<=U]
        C=[e for e in E if len(set(e)&U)==1]
        I=[e for e in E if set(e)<=L]
        ok,t,_=components(U,T)
        if not ok:continue
        ok,c,_=components(V,C)
        if not ok:continue
        for M in matchings(I):
            A=[e for e in I if e not in M]
            ok,a,d=components(L,A)
            if not ok or any(x>2 for x in d.values()) or any(not power(len(g)+3) for g in a):continue
            mark={x for e in M for x in e}
            if any(len(mark&set(g))>=2 for g in c):continue
            fresh=[g for g in c if not mark&set(g)]
            row=[1<<i for i in range(len(t))]+[0]*len(fresh)
            for u in U:
                i=next(i for i,g in enumerate(t) if u in g)
                j=next((j for j,g in enumerate(fresh) if u in g),None)
                row[i]^=1<<i
                if j is not None:
                    k=len(t)+j
                    row[k]^=(1<<k)|(1<<i)
                    row[i]^=1<<k
            if invertible(row):yield tuple(sorted(L)),tuple(M)

def allforests(n,E):
    V=set(range(n));N=len(E)
    first=0;second=defaultdict(int)
    for k in range(n//2,n):
        for F in combinations(E,k):
            ok,f,d=components(V,F)
            if not ok or any(len(g)%2 for g in f):continue
            R=[e for e in E if e not in F]
            ok,r,b=components(V,R)
            if not ok:continue
            if all(power(len(g)) for g in r):first^=1
            if all(power(len(g)+1) for g in r):
                L=tuple(sorted(v for v in V if d[v]==1))
                M=tuple(e for e in F if set(e)<=set(L))
                second[L,M]^=1
    return first,{j for j,v in second.items() if v}

if __name__=='__main__':
    for n,rounds in [(4,1),(6,15),(8,25),(10,20),(12,30),(14,10),(16,2)]:
        passed=0;odd=0
        for _ in range(rounds):
            E=regular(n)
            p=parity(n,E)
            y=set(refined(n,E))
            if len(y)%2!=p: raise ValueError((n,E,p,y))
            if n<=10:
                first,z=allforests(n,E)
                if p!=first or y!=z:raise ValueError((n,E,first,p,y,z))
            passed+=1;odd+=p
        print('n',n,'checked',passed,'odd',odd,flush=True)
