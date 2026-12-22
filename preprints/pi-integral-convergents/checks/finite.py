"""Exact finite check for the constant-remainder family.

All comparisons use integers or exact fractions.
"""
from array import array
from fractions import Fraction as F
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path
import hashlib
import sys

STOP = 4_000_000             # first degree covered by the analytic tail
K = 64
SCALE = 64


def primes(n):
    s=bytearray([1])*(n+1)
    for k in range(2,isqrt(n)+1):
        if s[k]:
            s[k*k::k]=bytes((n-k*k)//k+1)
    for k in range(2,n+1):
        if s[k]:
            yield k


def compressed(a,b):
    # t+i*s = i^(-a) (1-i)^(-b), x=i gives 1.
    z,w=1,0
    for _ in range(a):
        z,w=w,-z
    for _ in range(b):
        z,w=z-w,z+w
    H=[0]*(a+b+2)
    for j in range(b+1):
        e=(-1)**j*comb(b,j)
        H[a+j]+=e*z
        H[a+j+1]+=e*w
    H[0]-=1<<b
    for k in range(a+b+1,1,-1):
        H[k-2]-=H[k]
    assert H[0]==H[1]==0
    J=sum((F(u,j+1) for j,u in enumerate(H[2:])),F())/(1<<b)
    assert -2<J<0
    return -J.numerator


def bulk():
    # Q(L) counts only p > sqrt(L), p > L/65, odd, for which ALL
    # k+1 possible compressions at k=floor(L/p) are units in the numerator.
    bad=[prod(compressed(a,k-a) for a in range(k+1)) for k in range(1,K+1)]
    # Even charging both endpoints of every possible interval at one
    # index is safe in a signed 64-bit slot.
    assert 2*(K+1)*STOP*SCALE*STOP.bit_length() < 2**63
    diff=array('q',[0])*(STOP+1)
    np=nb=0
    for p in primes(STOP-1):
        if p==2:
            continue
        np+=1
        w=(p**SCALE).bit_length()-1
        end=min(p*p,(K+1)*p,STOP)
        diff[p]+=w
        diff[end]-=w
        for k in range(1,min(K,p-1,(STOP-1)//p)+1):
            if p<=bad[k-1] and bad[k-1]%p==0:
                nb+=1
                diff[k*p]-=w
                diff[min((k+1)*p,STOP)]+=w
    # 3 log2(1+2^{-1/6}) < 3 log2(1.891) < 69/25.
    assert 2*891**6 > 1000**6 and 1891**75 < 2**69 * 1000**75
    small=[]
    score=0
    saved={}
    for L in range(1,STOP):
        score+=diff[L]
        assert score>=0
        # score/SCALE <= log_2 Q(L).
        d=25*(2*score-SCALE*(8*L**2*(L+1)).bit_length())-69*L*SCALE
        if d<=0:
            small.append(L)
        if L in (4,8,16,50,100,240,500,800,1000,1500,2000,3000,5000,10000):
            direct=prod(p for p in primes(L) if p>2 and p*p>L and L//p<=K
                        and bad[L//p-1]%p)
            assert (direct**SCALE).bit_length()-1>=score
            assert sum((p**SCALE).bit_length()-1 for p in primes(L) if p>2
                       and p*p>L and L//p<=K and bad[L//p-1]%p)==score
            saved[L]=d
    assert score+diff[STOP]==0
    print("Degrees",STOP-1,"odd primes",np,"bad intervals",nb)
    print("Sampled margins (units of 1/(25*SCALE) bits)",saved)
    print("Unresolved degrees",len(small),"maximum",max(small),"tail",small[-15:])
    return set(small)


def individual(small):
    # No-carry B=c*p+v means v<=L%p. Its compression then has
    # (a,b)=(floor(L/p)-c,c), fixed over the interval cp <= B <= cp+L%p.
    P=[(p,(p**SCALE).bit_length()-1) for p in primes(max(small)) if p>2]
    num=[[compressed(k-c,c) for c in range(k+1)] for k in range(1,K+1)]
    todo=set()
    tests=0
    for L in sorted(small):
        diff=[0]*(L+2)
        for p,w in P:
            if p>L:
                break
            if p*p<=L or p*(K+1)<=L:
                continue
            k,r=divmod(L,p)
            for c,j in enumerate(num[k-1]):
                if j%p:
                    diff[c*p]+=w
                    diff[c*p+r+1]-=w
        C=1
        score=0
        for B in range(L+1):
            score+=diff[B]
            if B:
                C=C*(L-B+1)//B
            if (2*L-3*B)%4:
                continue
            tests+=1
            b=B//2
            h=max(0,b-2-(b.bit_length()-1)) if b else 0
            if 2*score + SCALE*(1+2*h) <= SCALE*(b+((L+1)*C).bit_length()):
                todo.add(L)
        assert C==1 and score+diff[L+1]==0
    print("Individual no-carry tests",tests,"degrees left",len(todo),
          "max",max(todo),"tail",sorted(todo)[-12:])
    return todo


def rational_tail(den):
    return sum((F((-1)**j,den**(2*j+1)*(2*j+1)) for j in range(16)),F())


def first_degrees(small):
    # D times rational parts of x^A (1-x)^B/(1+x²), with ONE common D.
    end=max(small)
    D=lcm(*range(1,end+1))
    t=[0,0]
    for k in range(2,end+1):
        t.append(D//(k-1)-t[k-2])
    # Explicit Machin bracket, den fixed at 5 and 239. Increase terms if needed.
    lo5,lo239=(rational_tail(d) for d in (5,239))
    lo=16*lo5-4*(lo239+F(1,33*239**33))
    hi=16*(lo5+F(1,33*5**33))-4*lo239
    assert 3<lo<hi<F(22,7)
    total=fragile=0
    rows=[]
    brackets={}
    for B in range(end+1):
        if B:
            t=[u-v for u,v in zip(t,t[1:])]
        if B%2:
            continue
        b=B//2
        scaled=D<<b
        # cos((2A-B)π/4) alternates on admissible A.
        for a in range(b%2,end-B+1,2):
            L=a+B
            if L not in small:
                continue
            total+=1
            q=scaled//gcd(4*t[a],scaled)
            if 2*q*q > ((L+1)*comb(L,B)<<b):
                continue
            fragile+=1
            sign=(-1)**(((2*a-B)//4)%2)
            r=F(-4*sign*t[a],scaled)
            assert r.denominator==q
            a0,a1=(lo-r)*sign,(hi-r)*sign
            lower=min(a0,a1)*q*q
            upper=max(a0,a1)*q*q
            assert 0<lower<upper
            m=int(lower*10**8)
            assert m < lower*10**8 < upper*10**8 < m+1
            brackets[a,B]=(str(r),m)
            print("Machin test",a,B,str(r),m,m+1)
            if lower<=1:
                assert upper<1
                rows.append((a,B,str(r),m,m+1))
    assert brackets == {
        (2,0): ("4",85840734), (1,2): ("3",14159265),
        (0,4): ("10/3",172566611), (3,2): ("19/6",90266447),
        (4,4): ("22/7",6195997), (5,6): ("377/120",106578830),
    }
    assert (total,fragile)==(146388,6)
    print("Exact beta tests",total,"requiring pi bounds",fragile)
    print("All rows at or below one, product bracket in units 10^(-8)",rows)
    print("Counts for admissible exponents",sum(sum(1 for b in range(0,L//2+1)
          if (L-2*b-b)%2==0) for L in small))
    assert total==sum(sum(1 for b in range(0,L//2+1) if (L-3*b)%2==0) for L in small)
    return rows


if __name__=="__main__":
    assert __debug__
    print(sys.version.split()[0],flush=True)
    print("SHA256",hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
    todo=bulk()
    assert (len(todo),max(todo))==(4599,6262)
    residual=individual(todo)
    assert (len(residual),max(residual))==(1037,1478)
    rows=first_degrees(residual)
    assert sorted(r[:3] for r in rows)==[(1,2,"3"),(2,0,"4"),(3,2,"19/6"),(4,4,"22/7")]
    print("Classification check passed")
