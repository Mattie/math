"""Reproducible exact checks for alternative integral kernels and a variable weight.
All product tests stated below use rational bounds.
"""
from fractions import Fraction as F
from math import comb, gcd
from pathlib import Path
import hashlib
import sys
from functools import cache


def v2(x):
    assert x
    x = abs(int(x))
    return (x & -x).bit_length()-1

def qv(x):
    return v2(x.numerator) - v2(x.denominator)

def beta(a,b):
    return F(1,(a+b+1)*comb(a+b,a))

@cache
def moments(n):
    # ∫ sin^n on [0,π/2], coefficient of 1 or of π/2.
    if n < 2:
        return F(1)
    r=n//2
    return F(4**r,(2*r+1)*comb(2*r,r)) if n%2 else F(comb(2*r,r),4**r)

def lucas(a,b):
    n = a+b
    O, E = F(), F()
    for k in range(b+1):
        x = comb(b,k)*moments(a+k)
        if (a+k)%2: O+=x
        else: E+=x
    u,v=a//2,n//2
    k=(1-a%2)
    j=n%2
    assert qv(O)==k*v2(b)+2*u-u.bit_count()
    assert qv(E)==j*v2(b)-2*v+v.bit_count()
    r=2*O/E
    assert qv(r)==1+(k-j)*v2(b)+2*u+2*v-u.bit_count()-v.bit_count()
    assert E>=F(2**(b-1),n+1) and E<=2**b
    assert 0<r<=2*(n+1) and gcd(r.numerator,r.denominator)==1
    assert r.denominator*4*(n+1)**4 >= 2**(n+a)
    lo=2*beta(a,b)*r.denominator**2/E
    assert lo >= F(16,9)**n / (8*(n+1)**9)
    return r,lo

def backhouse(a,b):
    # Return W and c directly by descending polynomial division.
    assert (2*a-b)%4==0
    co=[0]*a+[(-1)**k*comb(b,k) for k in range(b+1)]
    s=[0]*(a+b-1)
    for j in range(a+b,1,-1):
        s[j-2]=co[j]
        co[j-2]-=co[j]
    assert co[1]==0 and abs(co[0])==2**(b//2)
    return sum((F(x,k+1) for k,x in enumerate(s)),F()),co[0]

def main():
    assert __debug__
    print("Python",sys.version.split()[0])
    print("Source SHA-256",hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    for k in range(2,2050):
        assert moments(k) == F(k-1,k)*moments(k-2)
    pairs={(a,b) for a in range(1,66) for b in range(1,66)}
    for n in (127,128,255,256,511,512,1024):
        pairs.update([(1,n),(n,1),(n,n),(n-1,3),(3,n-1),(n//2,n-1)])
    below=[]
    for a,b in sorted(pairs):
        r,lo=lucas(a,b)
        if lo<=1: below.append((a,b,str(r)))
    assert lucas(1,2)[0]==F(10,3)
    assert lucas(2,4)[0]==F(768,245)
    print("Lucas unweighted square-root kernel:",len(pairs),"pairs, all valuations and bounds passed.")
    print("Rows with beta lower bound <=1:",below)
    assert 16**100 > 8*101**9*9**100 and 16*101**9 > 9*102**9
    early=[(a,n-a) for n in range(2,100) for a in range(1,n)]
    exceptional=[(a,b) for a,b in early if lucas(a,b)[1]<=1]
    assert exceptional==[(1,1)] and lucas(1,1)[0]==4
    print("All",len(early),"positive pairs of degree below 100 checked. Exceptions:",exceptional)
    w,c=backhouse(8,8)
    t=F(-816,791)
    assert (25+816)==841 and 25-816==-791
    assert -4*(w+t*beta(8,8))/c == F(355,113)
    print("Lucas (12) with the extra quadratic weight reproduces 355/113.")
    print("All square-root checks use the exact Wallis recurrence. No approximation of π was used.")

if __name__=="__main__":
    main()
