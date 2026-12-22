"""Independent interval proof and exact row checks. Requires gmpy2 and sympy."""
from bisect import bisect_right
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt, prod
from pathlib import Path
import sys

from gmpy2 import bit_scan1, gcd, lcm, mpz
from sympy import sieve

LAST = 3_999_999


def pi_bounds():
    # arctan(1/2) + arctan(1/3) = pi/4 by the tangent addition law.
    low = high = F()
    for d in (2, 3):
        s = sum(F(4 * (-1)**j, (2*j+1)*d**(2*j+1)) for j in range(40))
        low += s
        high += s + F(4, 81*d**81)
    assert 3 < low < high < F(22, 7)
    return low, high


def square_root():
    # Coefficients of (pi/2, 1) from Wallis, then integrate successive
    # differences. No central binomial or explicit parity sums are needed.
    row = [(F(1), F(0)), (F(0), F(1))]
    for n in range(2, 100):
        row.append(tuple(x * (n-1) / n for x in row[n-2]))
    exceptions = []
    count = 0
    for b in range(1, 99):
        row = [(a-c, d-e) for (a, d), (c, e) in zip(row, row[1:])]
        for a, (u, v) in enumerate(row[1:], start=1):
            assert u*v < 0
            n = a+b
            r = -2*v/u
            if 2*r.denominator**2 <= abs(u)*(n+1)*comb(n, a):
                exceptions.append((a, b, str(r)))
            count += 1
    assert count == 4851 and exceptions == [(1, 1, "4")]
    assert 16**100 > 8*101**9*9**100 and 16*101**9 > 9*102**9
    print("Square root", count, "positive rows, beta exceptions", exceptions)


def compression_products():
    # Coefficients of (1, pi/4, log(2)/2) in the moment of x^a (1-x)^c.
    # For fixed c, combine moments a and a+1 to isolate pi/4.
    row = [(F(0), 1, 0), (F(0), 0, 1)]
    for n in range(2, 66):
        w, u, v = row[n-2]
        row.append((F(1, n-1)-w, -u, -v))
    products = [mpz(1)]*65
    count = 0
    for c in range(65):
        for a in range(65-c):
            if not a+c:
                continue
            w, u, v = row[a]
            z, r, s = row[a+1]
            assert (r, s) == (-v, u) and u*u+v*v == 2**c
            J = (u*w-v*z)/(u*u+v*v)
            assert -2 < J < 0
            products[a+c] *= abs(J.numerator)
            count += 1
        row = [tuple(x-y for x, y in zip(U, V)) for U, V in zip(row, row[1:])]
    assert count == 2144
    print("Compressed integrals", count)
    return products


def interval_cover():
    products = compression_products()
    primes = list(sieve.primerange(3, LAST+1))
    # Enclose the odd primorial prefix between m*2^e and M*2^e, rounding
    # the two mantissas outward. Keep integer log bounds on both ends.
    down, up = [0], [0]
    m = M = 1
    e = 0
    bad = [[] for _ in range(65)]
    for p in primes:
        m *= p
        M *= p
        d = max(0, m.bit_length()-96)
        m >>= d
        M = (M + (1 << d)-1) >> d
        e += d
        down.append(e + m.bit_length()-1)
        up.append(e + (M-1).bit_length())
        for k in range(1, 1 + min(64, p-1, LAST//p)):
            if not products[k] % p:
                bad[k].append(p)
    print("Odd primes", len(primes), "exceptional (k,p)", sum(map(len, bad)))

    # In [lo, hi] retain primes cut < p <= lo, discarding p if any
    # k=floor(L/p) possible in this block has a numerator divisible by p.
    # Repeated deletions of a prime only lower the estimate.
    remaining = {}
    blocks = covered = 0
    stack = [(1, LAST)]
    while stack:
        lo, hi = stack.pop()
        cut = max(2, isqrt(hi), hi//65)
        bits = down[bisect_right(primes, lo)] - up[bisect_right(primes, cut)]
        loss = 1
        for k in range(1, 65):
            b = bad[k]
            i = bisect_right(b, max(cut, lo//(k+1)))
            j = bisect_right(b, min(lo, hi//k))
            if j > i:
                loss *= prod(b[i:j])
        bits = max(0, bits - (loss-1).bit_length())
        # 2^bits <= Q. The polynomial factor and exponential use hi.
        if 25*(2*bits - (8*hi*hi*(hi+1)).bit_length()) >= 69*hi:
            blocks += 1
            covered += hi-lo+1
        elif lo == hi:
            remaining[lo] = bits
        else:
            mid = (lo+hi)//2
            stack.extend([(lo, mid), (mid+1, hi)])
    assert covered + len(remaining) == LAST
    print("Covered", covered, "degrees by", blocks, "blocks, remaining",
          len(remaining), "through", max(remaining))
    return remaining


def exact_div(num, den):
    value, rem = divmod(num, den)
    assert rem == 0
    return value


def exact_rows(remaining):
    # At fixed L, D=lcm(1,...,L+1), T=D*integral(S), Y=D*beta(A+1,B+1).
    # T and Y are integers by integrating integer polynomials.
    pi_lo, pi_hi = pi_bounds()
    D, even = mpz(1), mpz(0)
    tested = reduced = exceptions = axes = 0
    found = []
    for L in range(1, max(remaining)+1):
        new = lcm(D, L+1)
        even *= exact_div(new, D)
        D = new
        if L % 2 == 0:
            even = exact_div(D, L-1)-even
        if L not in remaining or L < 2:
            continue
        # B=0 at even L. At odd L start with (1-x)^2=(1+x^2)-2x.
        B = 2*(L % 2)
        A = L-B
        T = even if B == 0 else exact_div(D, L-1)-2*even
        Y = exact_div(D, (L+1)*comb(L,B))
        bits = remaining[L]
        while True:
            tested += 1
            b = B//2
            assert A >= 0 and A+B == L and (A-b)%2 == 0 and Y > 0
            # Use q_odd >= Q/binom(L,B), replacing binom by D/((L+1)Y).
            # A sufficient condition is 2^(1+2h-b+2bits) (L+1)^2 Y^3 >= D^3.
            h = max(0, b-1-b.bit_length())
            power = 1 + 2*h - b + 2*bits
            lower = power + 2*((L+1).bit_length()-1) + 3*(Y.bit_length()-1)
            if not A or not B:
                axes += 1
            if not A or not B or lower < 3*D.bit_length():
                reduced += 1
                den = D << b
                g = gcd(4*T, den)
                assert bit_scan1(den) - bit_scan1(g) >= h
                if 2*den*Y <= g*g:
                    exceptions += 1
                    sign = (-1)**((A-b)//2 % 2)
                    r = F(int(-4*T*sign), int(den))
                    q = r.denominator
                    assert q*g == den
                    left, right = sorted([sign*(x-r)*q*q for x in (pi_lo, pi_hi)])
                    assert 0 < left < right and (right < 1 or left > 1)
                    assert int(10**8*left) == int(10**8*right)
                    print("Pi test", A, B, str(r), "bracket / 10^8",
                          int(10**8*left), int(10**8*right)+1)
                    if right < 1:
                        found.append((A, B, str(r)))
            if A < 4:
                break
            # (1-x)^4+4x^4=(1+x^2)(1-4x+5x^2).
            # Multiply by x^(A-4)(1-x)^B and integrate. The three beta
            # integrals below are expressed as multiples of Y.
            div = A*(A-1)*(A-2)*(A-3)
            f = (L-1)*(L-2) - 4*(L-1)*(A-3) + 5*(A-2)*(A-3)
            T = exact_div(Y*(L+1)*L*f, div) - 4*T
            Y = exact_div(Y*(B+1)*(B+2)*(B+3)*(B+4), div)
            A -= 4
            B += 4
        assert Y*(L+1)*comb(L,A) == D
    assert tested == sum(1+(L-2*(L%2))//4 for L in remaining)
    assert exceptions == 6 and len(remaining) == 4462
    assert sorted(found) == [(1,2,"3"), (2,0,"4"), (3,2,"19/6"), (4,4,"22/7")]
    print("Rows", tested, "exact gcd", reduced, "on axes", axes, "pi tests", exceptions)
    print("Constant remainder", sorted(found))


if __name__ == "__main__":
    assert __debug__
    print("Python", sys.version.split()[0])
    print("Check SHA256", sha256(Path(__file__).read_bytes()).hexdigest())
    assert 2*891**6 > 1000**6 and 1891**75 < 1000**75*2**69
    square_root()
    exact_rows(interval_cover())
    print("Independent checks passed")
