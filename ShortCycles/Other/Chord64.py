"""Integer and rational checks for the escaping edges theorem.
Run python3 Chord64.py. Python 3.8 or above, no external dependencies.
"""
from fractions import Fraction as F
from math import isqrt

def check(test, *data):
    if not test:
        raise ArithmeticError(data)

def D(n):
    return n >= 5 and n & (n-1) != 0 and 3*n < (4 << (n.bit_length()-1))

B = [1]
for L in range(1,8193):
    bound = B[-1]
    if D(L+2):
        h = 1 << ((L+2).bit_length()-1)
        s = L-h+1
        z = 2*((2*h-1)//3-2)-L
        m = (B[z] if z >= 0 else 0) + max(B[i]+B[s-i] for i in range(s+1))
        bound = max(bound,m)
    B.append(bound)
    check(bound<=2 or 9*(bound-2)**2<=4*(L+1),L,bound)
print('PASS difference-set bounds through 8192')

scores=[]
for q in range(5,8192):
    if not D(q): continue
    h=1<<(q.bit_length()-1)
    s=q-h-1
    lo=q+1-(2*h-1)//3
    w=q-2*lo
    long_bound = 0 if w<0 else q*B[q-2]*B[w]//(2*lo)
    free=q-2*(5*s//3+long_bound)
    check(25*free>q,q,free)
    scores.append((F(free,q),q,free))
print('PASS small orders',len(scores),'minimum certified fraction and order',min(scores))

def upper(x):
    return F(isqrt(x.numerator*10**12//x.denominator)+1,10**6)

gaps=[]
for i in range(1000):
    v=F(i,3000)
    u=F(i+1,3000)
    lhs=(F(2,3)*upper(1+u)+F(1,45))*(F(2,3)*upper(F(1,3)-v)+F(1,45))
    rhs=(F(24,25)*(1+u)-F(10,3)*u)*(F(1,3)+v)/(1+u)
    check(lhs<rhs,i)
    gaps.append(rhs-lhs)
print('PASS large orders, rational margin',min(gaps))

# Additional checks for the asymptotic estimate in PathLinks64.md.
for i,m in enumerate(B[:128]):
    check((20*m)**15 <= (i+1)**7*21**15)
check((F(1,3)+F(1,128))**7*2**8<1)
check(2**8*1000**8<4**7*595**8 and 1000**8<3**7*383**8)
check(978**8*130**7<1000**8*128**7)
print('PASS path matching constants')
