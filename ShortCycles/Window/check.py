"""Exact finite inequalities for the logarithmic result. Python 3.10+, stdlib."""
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
from runpy import run_path

def check(flag, name):
    if not flag:
        raise ValueError(name)

root = Path(__file__).resolve().parents[1]
f = run_path(str(root / 'Walk' / 'confirm.py'))
_, R = f['verify']()
a,b,c,rho = map(Q, ('0.99232','0.99873','0.99880','0.999424'))
K,M = 65536,2**36
A,eps = Q('1.335'), Q('0.000204')
ba,_ = f['debts'](R,a)
bc,lc = f['debts'](R,c)
check(ba<=1 and bc<=Q('.64') and lc<=Q('.000407'), 'opening')
check(16*K*K==M and 4*M*a**4096<=b**4096, 'first jump')
print('Opening ceilings per million',*[ceil(10**6*x) for x in (ba,bc,lc)])

# Later jumps. The terminal block uses twice the maximal length and twice m.
u=b/c
lim=c+(Q('35.7')*Q(16,15)+7*Q(16,225))/K
check(lim<Q('.999389') and Q('42.7')/16>Q('.7'), 'limit and terminal increase')
check(1+Q('.7')+Q('.7')**2/2+Q('.7')**3/6>2, 'log 2')
check(16*(16*K)**2<=2**49 and 16*(32*K)**2<=2**50, 'jump size')
mass=Q('.64')+Q(80,M)/(1-u)**2+Q(40,2**9)*(1+Q(1,16*K))*Q(4,3)
loss=Q('.000407')+Q(2,M)/(1-u)+Q(2*16*K,2**49)*Q(64,63)
check(mass<1 and loss<2*eps,'inductive bounds')
check(1+3*(2**5-1)>63 and 20480*7>2*K,'first possible scale')
check((rho-Q('.999389'))*10240 > Q('.35'), 'terminal column decay')
check(Q('1.5')/rho/2**25<Q('.01'), 'boundary')
print('Inductive ceilings per million',*[ceil(10**6*x) for x in (mass,loss,lim)])

t=1/(2*rho)
check(t<1 and 1/(1-t*t)<A and A*(3*t*eps+Q('.01'))<1,'positive vector')
for d in range(4):
    row=1+2*rho-d+(1+t)*A*eps*max(0,d-1)
    g=(1+t)*row
    check(g<=Q('1.5')*max(0,3-d)-Q('.0005'), 'degree '+str(d))
    print('Degree',d,'ceiling per million',ceil(10**6*g))
check(1/(3*rho)+1<Q('1.334') and 1-rho-A*eps*Q('1.334')>Q('.00021'),
      'large degrees')
check(3*Q('.00021')>Q('.0005') and 3000*Q('.0005')==Q('1.5'), 'deficit')
lengths=[k for k in range(3,31) if k!=29 and k & (k-1)]
check(sum(lengths)==405 and 6000*sum(lengths)==2430000, 'short packing')
check(12000*40960==491520000, 'power packing')
print('PASS logarithmic window and packing constants')
