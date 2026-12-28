"""Additional rational checks for the degree deficit theorem. Run with Python 3."""
from pathlib import Path
from fractions import Fraction as Q
from math import ceil
from runpy import run_path

root = Path(__file__).resolve().parents[1]
def check(ok):
    if not ok:
        raise ValueError('failed comparison')

c, b = Q(99891,100000), Q(99881,100000)
rho=Q(99949,100000)
for method in ('Walk','Congestion'):
    f=run_path(str(root/method/'confirm.py'))
    _,R=f['verify']()
    f['costs'](R)
    f['tail']()
    opening,loss=f['debts'](R,c)
    check(opening<Q(64,100) and loss<Q(418,10**6))
    print(method,'new opening ceilings in millionths',ceil(10**6*opening),ceil(10**6*loss))

K,M=65536,2**36
u=b/c
limit=c+(35*Q(16,15)+7*Q(16,225))/K
total=Q(64,100)+Q(80,M)/(1-u)**2+Q(40,2**8)*(1+Q(1,16*K))*Q(4,3)
loss=Q(418,10**6)+Q(2,M)/(1-u)+Q(2*16*K,2**48)*Q(64,63)
eps=Q(21,100000)
check(total<1 and loss<2*eps and limit<rho)
print('new tail ceilings in millionths',*[ceil(10**6*v) for v in (total,loss,limit)])

t=1/(2*rho)
A=Q(1335,1000)
check(1/(1-t*t)<A and 1+t<Q(1501,1000) and 3*t*A*eps<1)
sigma=Q(130,10**6)
for d in range(4):
    p=max(0,d-1)
    row=1+2*rho-d+(1+t)*A*eps*p
    check((1+t)*row<=Q(3,2)*max(0,3-d)-Q(268,10**6))
    print('degree',d,'upper bound, millionths',ceil(10**6*(1+t)*row))
check(1+1/(3*rho)<Q(1334,1000))
check(Q(1334,1000)*A*eps<Q(375,10**6))
check(-510+375<=-135 and 3*135>268+130)
check(Q(3,2)<12000*sigma and Q(3,2)<5600*Q(268,10**6))
print('PASS deficit constants and arbitrary-degree estimate')

check(Q(1501,1000)**2*A<Q(301,100)<Q(89,10**6)*34000)
check(89*3<=268 and 89<=130 and 89<=100)
check(Q(15001,10000)<Q(89,10**6)*16856)
print("PASS spectral comparison constants")
