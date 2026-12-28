"""Encode the exact checker's final values as one simultaneous system."""
from confirm import verify, D, N, up, a,c
from pathlib import Path
from math import isqrt
from collections import Counter

C,R=verify()
def column(i):
    if not i or 2*C[i]**2>=C[i-1]**2+D*R[2*i]:
        return 0
    q=2*i-17
    if 0<=q<=N:
        for l in range(1,min(8,i-1)+1):
            x=2*C[i]**2*(1<<l)-C[i-l-1]**2
            if x>=0 and (x**2<<16)>=(l+1)*(D*C[q]*(1<<l))**2:
                return l
    raise ValueError(i)

def charge(k):return sum(q*R[q]*R[k-q] for q in range(17,k-16))
def route(k):
    r=R[k]
    if k<=32:
        if k<=16 or k%2==0:
            if r==0:return 0
        elif r>=D>> (21 if k<=27 else 16):return 0
    if k>=17 and r>=D>>16:return 1
    for p in range(max(0,k-1-N),(k-1)//2+1):
        if C[p]*C[k-1-p]<=r*D:
            return 4096+p
    if 64<=k<=2048 and k&(k-1)==0 and D*R[k-2]+2*charge(k)<=2*D*r:
        return 2
    if k==62:
        i=k//2+1
        root=isqrt(up(D*D,1<<(i-1))+up(charge(k+2),2))+1
        acc=0
        for t in range(1,10):
            acc=2*acc+2*root*C[i-1-2*t]
            if acc+D*R[k-2*t]<=r*(D<<t):
                roots[i]=root
                return 3000+t
    if k%2==0:
        m=k//2
        for j in range(1,min(m-2,N-m,128)+1):
            y=m-j
            if j<=6:
                ep=up(D*(m+j-15),1<<(y-2))
                extra=up(ep,4) if j==1 else 0
                e2=up(ep,1<<(2*j))
            else:
                ep=up(D*(6*y),1<<(y-2))
                extra=0
                e2=up(ep*C[2*j]**2,D*D)
            if r>=extra and (r-extra)**2>=(R[2*y]+ep)*(R[2*(m+j)]+e2):
                return 1000+j
    raise ValueError((k,r))

roots={}
P=list(map(route,range(2*N+1)))
if [i for i,p in enumerate(P) if p==2]!=[64,128,256,512,1024,2048] or P[62]!=3009:raise ValueError("routes")
if any(r==0 for k,r in enumerate(R) if k>32 or (17<=k and k%2==1)):raise ValueError("unexpected zero")
print(Counter('split' if i>=4096 else 'extreme' if i>=3000 else 'convex' if i>=1000 else str(i) for i in P),roots.keys())
def tariff(rate):
    x,y=rate.numerator,rate.denominator
    a=b=1
    for r in R[1:]:
        yield up(r*b,a)
        a*=x
        b*=y

def table(name,vals,bits):
    if max(vals)>=1<<bits or min(vals)<0:raise ValueError(name)
    def tree(l,h):
        if l+1==h:
            return hex(sum(v<<(j*bits) for j,v in enumerate(vals[32*l:32*h])))
        m=(l+h)//2
        return f'(if i < {32*m} then\n    {tree(l,m)} else\n    {tree(m,h)})'
    return f'def {name} (i : Nat) : Nat :=\n  let w : Nat := {tree(0,(len(vals)+31)//32)}\n  (w >>> ((i%32)*{bits})) &&& {(1<<bits)-1}\n'

src='import Checks\nnamespace Check64\n'
for key,v,bits in [('col',C,196),('rad',R,196),('kind',P,13),('cut',list(map(column,range(N+1))),4),('rt',[roots.get(i,0) for i in range(N+1)],196),('early',list(tariff(a)),196),('late',list(tariff(c)),196)]:
    src+=table(key,v,bits)
src+=Path(__file__).with_name('end.txt').read_text()
Path('Data.lean').write_text(src)

# Alternative rates for the logarithmic length bound, on the same return table.
from fractions import Fraction
src = 'import Data\nnamespace Check64\n'
src += table('winA',list(tariff(Fraction(99232,100000))),196)
src += table('winC',list(tariff(Fraction(99880,100000))),196)
src += (Path(__file__).resolve().parents[1]/'Window'/'end.txt').read_text()
Path('WindowData.lean').write_text(src)
