"""Exact first/second normalized moments, numerical 50% step time; Python 3."""
from fractions import Fraction as F
from math import exp

def step50(a,b,p):
    l,u=0.,float(b)
    for _ in range(80):
        t=(l+u)/2
        if p*exp(-t/a)+(1-p)*exp(-t/b)>0.5:
            l=t
        else:
            u=t
    return (l+u)/2

def verify(a):
    b=(3-a)/(1-a)
    p=(b-1)/(b-a)
    z=p*b+(1-p)*a
    c1,c2=a*b/z,(z-a)*(b-z)/z
    r=z/c2
    assert min(r,c1,c2)>0 and c1+c2==1
    assert p*a+(1-p)*b==1
    assert p*a*a+(1-p)*b*b==3
    return step50(a,b,p),float(r),float(c1),float(c2)

slow=verify(F(1,2))
fast=verify(F(1,100))
for label,out in [('slow',slow),('fast',fast)]:
    t,r,c1,c2=out
    print(f'{label}: t50={t:.9f}, R2={r:.8f}, C1={c1:.8f}, C2={c2:.8f}')
print(f'delay ratio={slow[0]/fast[0]:.2f}')
