"""Exact arithmetic for the short-cycle obstruction. Python 3, no packages."""
from fractions import Fraction as Q
from pathlib import Path
from math import ceil, isqrt

D = 1 << 192
U = 19
def delta(l): return 13 if l==1 else 20 if l==2 else 32
N = 2048
a, b, c = Q(99240,100000), Q(99881,100000), Q(99895,100000)
L, M = 65536, 2**36

def check(p, *msg):
    if not p:
        raise ValueError(msg)

def up(n,d):
    return (n+d-1)//d

def debts(R,rate):
    # Upward rounding to a common denominator D.
    x,y=rate.numerator,rate.denominator
    u=v=1
    short=loss=0
    for k,r in enumerate(R[1:],1):
        w=up(r*v,u)
        short+=80*k*w
        loss+=2*w
        u*=x
        v*=y
    return Q(short,D),Q(loss,D)

def verify():
    C=[D]+list(map(int,Path(__file__).with_name('columns.dat').read_text().split()))
    check(len(C)==N+1 and min(C)>0)
    R=[0]*(2*N+1)
    for k in range(33,2*N+1):
        R[k]=up(min(C[j]*C[k-1-j] for j in range(max(0,k-1-N),(k-1)//2+1)),D)
    for k in range(17,32): R[k]=D>>U
    R[32]=D>>(U+1)
    steps=[]
    for m in range(N-1,16,-1):
        j=1
        while j<=min(m-2,N-m,128):
            y=m-j
            if j<=6:
                ep=up(D*(m+j-15),1<<(y-2))
                extra=(up(ep,4) if j==1 else 0)+up(D,1<<(U+y+2*j-15))
                e2=up(ep,1<<(2*j))+up(3*ep,1<<U)
            else:
                ep=up(D*(6*y),1<<(y-2))
                extra=0
                e2=up(ep*C[2*j]**2,D*D)
            steps.append((2*m,2*y,2*(m+j),ep,e2,extra))
            j+=max(1,j//4)
    for it in range(2501):
        if it%4==0:
            for k in [64,128,256,512,1024,2048]:
                i=k//2
                charge=sum(q*R[q]*R[k-q] for q in range(17,k-16))
                root=isqrt(up(D*D,1<<(i-1))+up(charge,2))+1
                acc=0
                for t in range(1,10 if k==64 else 1):
                    acc=2*acc+2*root*C[i-1-2*t]
                    R[k-2]=min(R[k-2],up(acc+D*R[k-2-2*t],D<<t))
                R[k]=min(R[k],up(charge,D)+up(R[k-2],2))
        for k,p,q,ep,e2,extra in steps:
            t=R[k]-extra
            if t>0 and (t-1)**2>(v:=(R[p]+ep)*(R[q]+e2)):
                R[k]=extra+isqrt(v)+1
        if it%25:continue
        ordinary=orthogonal=0
        failures=[]
        for i in range(1,N+1):
            if 2*C[i]**2>=C[i-1]**2+D*R[2*i]:
                ordinary+=1
                continue
            q=2*i-17
            if 0<=q<=N:
                for l in range(1,min(8,i-1)+1):
                    left=2*C[i]**2*(1<<l)-C[i-l-1]**2
                    if left>=0 and (left**2<<(U+2))>=((l+1)*(1<<(U-14))+delta(l))*(D*C[q]*(1<<l))**2:
                        orthogonal+=1
                        break
                else:
                    failures.append(i)
            else:
                failures.append(i)
        if not failures:break
        if it%250==0: print('pass',it,'remaining',len(failures),failures[:5],flush=True)
    check(not failures,'columns',failures[:12])
    print('verified',it+1,'sweeps',ordinary,'ordinary and',orthogonal,'overlap steps')
    return C,R

def costs(R):
    s,_=debts(R,a)
    t,w=debts(R,c)
    print('upper bounds in millionths',*[ceil(10**6*v) for v in (s,t,w)])
    check(s<1 and t<Q(7,10) and w<Q(418,1000000),'opening cost')

def tail():
    check(60000>4*N and 60000<L and L==2**16 and 16*L*L==M)
    check(4*M*a**(2*N)<=b**(2*N))
    u=b/c
    total=Q(7,10)+Q(80,M)/(1-u)**2+Q(40,2**8)*(1+Q(1,16*L))*Q(4,3)
    loss=Q(418,1000000)+Q(2,M)/(1-u)+Q(2*16*L,2**48)*Q(64,63)
    limit=c+(35*Q(16,15)+7*Q(16,225))/60000
    check(total<1 and limit+loss<1 and limit<Q(99959,100000))
    check(sum(Q(7,10)**i / [1,1,2,6][i] for i in range(4))>2)
    print('tail ceilings in millionths',*[ceil(10**6*v) for v in (total,loss,limit,limit+loss)])

if __name__=='__main__':
    _,R=verify()
    costs(R)
    tail()
    print('PASS finite inequalities and tail constants')
