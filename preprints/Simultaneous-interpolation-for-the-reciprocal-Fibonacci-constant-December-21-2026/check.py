"""Exact checks for The irrationality exponent of the reciprocal Fibonacci constant.
Run with Python 3.10 or later, without -O. No input files or third-party imports.
All tests use integers and fractions. Decimals are for reporting only.
"""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import prod

if not __debug__:
    raise RuntimeError("Assertions are part of the computation. Run without -O.")


def dec(q):
    with localcontext() as ctx:
        ctx.prec = 30
        return Decimal(q.numerator) / Decimal(q.denominator)


class K(tuple):
    """a+b*phi in the integral basis (1,phi), allowing rational coordinates."""
    def __new__(cls, a=0, b=0):
        return tuple.__new__(cls, (a, b))

    def __bool__(self):
        return self != (0, 0)

    def __neg__(self):
        return K(-self[0], -self[1])

    def __add__(self, v):
        if not isinstance(v, K):
            v = K(v)
        return K(self[0] + v[0], self[1] + v[1])

    __radd__ = __add__

    def __sub__(self, v):
        return self + (-v)

    def __mul__(self, v):
        if not isinstance(v, K):
            return K(self[0]*v, self[1]*v)
        a, b = self
        c, d = v
        return K(a*c + b*d, a*d + b*c + b*d)

    __rmul__ = __mul__

    def bar(self):
        return K(self[0] + self[1], -self[1])

    def inverse(self):
        n, z = self * self.bar()
        assert not z and n
        return self.bar() * Q(1, n)

    def __pow__(self, k):
        if k < 0:
            return self.inverse()**(-k)
        if not k:
            return K(1)
        h = self**(k//2)
        return h*h*self if k % 2 else h*h


class P(dict):
    """Laurent polynomial over K. Zero coefficients are omitted."""
    def __init__(self, source=0):
        if isinstance(source, dict):
            super().__init__((i, c) for i, c in source.items() if c)
        else:
            super().__init__({0: source if isinstance(source, K) else K(source)}
                             if source else {})

    def __missing__(self, i):
        return K()

    def __add__(self, v):
        ans = P(self)
        for i, c in P(v).items():
            ans[i] = ans[i] + c
        return P(ans)

    __radd__ = __add__

    def __neg__(self):
        return P({i: -c for i, c in self.items()})

    def __sub__(self, v):
        return self + (-v)

    def __mul__(self, v):
        if not isinstance(v, P):
            return P({i: c*v for i, c in self.items()})
        ans = P()
        for i, a in self.items():
            for j, b in v.items():
                ans[i+j] = ans[i+j] + a*b
        return P(ans)

    __rmul__ = __mul__

    def at(self, y):
        return sum((c*y**i for i, c in self.items()), K())

    def exact(self, divisor):
        assert divisor and min(divisor) >= 0 and min(self) >= 0
        u, v = P(self), P()
        n = max(divisor)
        inv = divisor[n].inverse()
        while u and max(u) >= n:
            m = max(u)
            b = u[m]*inv
            v[m-n] = b
            for i, a in divisor.items():
                u[i+m-n] = u[i+m-n] - a*b
            assert not u[m]
            del u[m]
            while u and not u[max(u)]:
                del u[max(u)]
        assert not P(u)
        return P(v)


def X(i):
    return P({i: K(1)})


phi = K(0, 1)
x = K(-1, 1)
q = -x*x
root5inv = K(-1, 2)*Q(1, 5)


def fib(i, j):
    return (X(i)*phi**j - X(-i)*(-1)**j*x**j)*root5inv


def lucas(i, j):
    return X(i)*phi**j + X(-i)*(-1)**j*x**j


def linear(a, row, b, other):
    return tuple(a*u + b*v for u, v in zip(row, other))


def polynomial_step():
    u, v = (P(1), P()), (P(), P(1))
    for t in range(1, 13):
        sign = (-1)**(t-1)
        a, b, c = fib(8, t+1), fib(14, 2*t+1), lucas(7, t)
        u, v = (linear(-sign*a, u, c*a, v),
                linear(-sign*b, u, c*b + sign*fib(6, t), v))
    rows = [u, v]
    for t in range(2, 6):
        left = fib(14, t+24) + fib(1, t-1)
        right = -fib(7, t+11)
        if t > 2:
            right *= fib(8, t+11)
        rows.append(linear(left, rows[-1], right, rows[-2]))
    for i in range(2, 6):
        v = prod(fib(8, j+12) for j in range(i+1, 6))
        rows[i] = tuple(p*v for p in rows[i])
    t = lucas(7, 13)
    B = [rows[i][j] + t*rows[i-1][j] - rows[i-2][j]
         for i in (4, 5) for j in (0, 1)]
    gamma = X(-6)*(X(4)-q)*(X(4)-q**3)*(X(2)+q)*(X(2)+q*q)
    den = X(20)*fib(7, 13)*fib(7, 14)*gamma
    D = [(X(309)*b*5**7).exact(den) for b in B]
    assert [(min(v), max(v)) for v in D] == [(13,565),(6,572),(7,571),(0,578)]
    assert all(k.denominator == 1 for v in D for c in v.values() for k in c)
    for v in D:
        assert P({578-i: c.bar() for i, c in v.items()}) == v*q**7
    a, b, c, d = [P({i: K(int(z[0]), int(z[1])) for i, z in v.items()}) for v in D]
    det = a*d-b*c
    assert (min(det), max(det)) == (389, 767)
    f = prod(fib(6, j) for j in range(1, 13)) * prod(fib(8, j) for j in range(2, 18))
    assert gamma*gamma*det == X(578)*5**14*lucas(1, 1)*f
    assert q == K(-2, 1) and phi*x == K(1)
    base = -x
    matrix = [v.at(base)*base**(-289) for v in (a, b, c, d)]
    assert matrix == [w*54000000 for w in (K(28662,-17714), K(-1598,986),
                                            K(514462,-317955), K(-28670,17719))]
    for top, bottom in zip(matrix[:2], matrix[2:]):
        assert bottom*(K(1)-q**9) == top*x**8*(K(1)+q**8)
    # The diagonal pair after reduction at phi=9 over F_71.
    def reduce(poly):
        return [(poly[i][0]+9*poly[i][1]) % 71 for i in range(max(poly)+1)]
    u, v = reduce(a), reduce(d)
    assert (9*9-9-1) % 71 == 0 and u[-1] and v[-1]
    while v:
        inv = pow(v[-1], -1, 71)
        while len(u) >= len(v):
            mul = u[-1]*inv % 71
            for j, z in enumerate(reversed(v)):
                u[-1-j] = (u[-1-j]-mul*z) % 71
            while u and u[-1] == 0:
                u.pop()
        u, v = v, u
    assert len(u) == 1 and u[0]
    return det


def check_lists(det):
    groups = defaultdict(lambda: P(1))
    # Each tuple is (slope, allowed remainders, binomial parameters).
    odd = lambda t: (1, 1) if t % 2 else (2, -1)
    even = lambda t: (2, 1) if t % 4 else (4, -1)
    lists = [(8, lambda t: True, odd), (6, lambda t: True, odd),
             (8, lambda t: not t % 2, even), (6, lambda t: not t % 4, lambda t: (4,1)),
             (1, lambda t: True, lambda t: (1,1)), (2, lambda t: t % 4 == 2, lambda t: (2,-1)),
             (6, lambda t: not t % 2, even)]
    counts = []
    num = 0
    for k, ok, rule in lists:
        d, start = 0, 2 if k == 8 else 1
        for t in range(start, start+2*k):
            if not ok(t):
                continue
            b, eps = rule(t)
            assert t % b == 0 and (2*k) % b == 0
            G = X(2*k//b) - q**(t//b)*eps
            if k == 6 and t % 3 == 0:
                G = G.exact(X(2*k//(3*b)) - q**(t//(3*b))*eps)
            groups[24*t//k] *= G
            num += 1
            d += max(G)
        counts.append(Q(d, 2))
    assert counts == [96, 48, 24, 4, 2, 1, 12] and num == 48
    assert min(groups) == 4 and max(groups) == 51
    for i, group in groups.items():
        (X(48)-q**i).exact(group)
    assert det == X(389)*phi**231*(X(2)-q)*(X(2)-q*q)*prod(groups.values())
    print("Transfer, determinant, reciprocity, diagonal gcd, quadratic direction and 48 factors pass.")


# Parameters of the numerical comparison, in the table order of the paper.
j, l, r, a, b, c, e, U, V, z, I = [
    Q(u, 10**9) for u in (182147687, 622779, 353368, 819497, 1075950,
                            1949154, 2245454, 1017271, 2546773, 2932688, 830866)]
H = Q("62.0319751873456019")
E = Q("97.25") - H
rho0 = 3 / Q("9.86960440109")
nu, bound = Q("2.759638997"), Q("2.759639")
grid = 1536
theta = 1 - Q(1, 10**10)
f, g = 1-l, 1+r
M, S = (g-f)/2, (g**2-f**2)/4
lists = [
    (8, +1, a, 96, lambda u: u == 1 or u % 8 in (5, 7)),
    (6, +1, b, 48, lambda u: u % 6 == 1),
    (8, -1, c, 24, lambda u: u % 8 == 2),
    (6, -1, e, 4, lambda u: u % 12 == 4),
    (1, +1, U, 2, lambda u: True),
    (1, -1, V, 2, lambda u: True),
    (2, +1, z, 1, lambda u: u % 2 == 1),
    (6, +1, I, 12, lambda u: u % 12 == 2)]


def psi_interval(u):
    def beta(t, n):
        return prod(Q(i)/(t+i-1) for i in range(1, n+1))/n
    finite = sum(1/(u+i)**2 for i in range(64))
    t = u+64
    series = sum(beta(t, i+1)/(i+1) for i in range(64))
    return finite+series, finite+series+beta(t-1, 65)/65


def multiplier():
    lo, hi = psi_interval(Q(1))
    assert 6*hi < 3/rho0
    mass = 0
    for d in range(1, 7):
        u, v = Q(d, 7), min(Q(d, 6), Q(d+1, 8))
        mass += psi_interval(u)[0] - psi_interval(v)[1]
    Kmax = (64-mass)/(2*lo)
    assert 0 < Kmax < H-Q(193, 4)
    print("Upper bound for log multiplier per m^2:", dec(Kmax))


def sample_credit():
    # Distances to the strictly next grid point in the given direction.
    orders = sorted((Q(t, k), s, i)
                    for i, (k, s, _, _, use) in enumerate(lists)
                    for t in range(1, k*grid) if use(t))
    total = 0
    scale = 10**30
    previous = None
    previous_interval = None
    counts = [0]*len(lists)
    for eta, sign, i in orders:
        k, _, cap, _, _ = lists[i]
        grids = (6, 8) if k == 2 else (6, 7, 8)
        gap = min((1 - (sign*eta*K) % 1)/K for K in grids)
        if k == 2:
            assert gap == Q(1, 8)
        y0 = min(cap, theta*f*gap/(eta+max(sign, 0)*gap))
        y = y0
        if previous and sign == -1:
            h, sig, width = previous
            if sig == 1 and h < eta:
                y = min(y, max(0, (theta*f*(eta-h)-eta*width)/h))
        previous = (eta, sign, y0)
        if y == 0:
            continue
        Y = min(cap, y*g/f)
        assert 0 < y <= Y <= cap < f and f*Y <= g*y
        assert y*eta < gap*min(f, f-sign*y)
        lo, hi = sorted([f/eta, (f-sign*y)/eta])
        if previous_interval:
            last, last_at, last_k, last_sign = previous_interval
            assert hi < last or (hi == last and last_at == eta and last_k == k == 1
                                 and last_sign == -1 and sign == 1)
        previous_interval = lo, eta, k, sign
        factor = rho0/eta**2/(6 if k == 2 else 1)
        area = lambda t, w: w*(2*t-sign*w)
        # Integrate the quadratic directly. Round the two summands as in the paper.
        direct = (area(f,y) + 4*area((f+g)/2, (y+Y)/2) + area(g,Y))/6
        first = y*(f+g-sign*y)
        second = (Y-y)*(f+2*g-sign*(2*y+Y))/3
        assert direct == first+second and second >= 0
        total += (first*scale*factor)//1 + (second*scale*factor)//1
        counts[i] += 1
    print("Numbers of intervals:", counts, "total", sum(counts))
    print("Total in units of 10^-30:", total)
    assert sum(counts) == 8704 and total == 92430433679483580157489143807
    lower = Q("0.0924304336794835")
    assert 0 < lower <= Q(total, scale) < lower+Q(1, 10**16)
    return lower


def extra_credit():
    # The moving lower edge majorizes the three forbidden rays.
    total = 0
    used = []
    by_parity = [0, 0]
    for layer in range(512):
        odd = layer % 2
        if odd:
            d8, d6, w = layer+Q(5, 8), layer+Q(2, 3), layer+Q(5, 7)
        else:
            d8, d6, w = layer+Q(3, 8), layer+Q(1, 3), layer+Q(3, 7)
        u, v = sorted((d6, d8))
        assert u < v < w < layer+1
        assert 6*d6 % 12 in (2, 10) and 8*d8 % 8 in (3, 5)
        assert (u-layer > Q(1, 2) if odd else w-layer < Q(1, 2))
        deltas = []
        for triplet in ([int(-(-k*u//1))-1 for k in (6, 7, 8)],
                        [int(k*v//1) for k in (6, 7, 8)]):
            A, B, C = triplet
            deltas.append(2*B-A-C)
        assert deltas == [1, -1]
        def lower(t):
            return max((t-I)/d6, (t-a)/d8, t/w)
        y, Y = lower(f), lower(g)
        if y >= f/v or Y >= g/v:
            continue
        assert 0 < y and 0 < Y
        assert all(not (v <= Q(k, slope) <= w) or not use(k)
                   for slope, sign, cap, _, use in lists
                   for k in range(slope*layer, slope*(layer+1)))
        def area(t, low):
            return (t/v)**2-low**2
        # Simpson integration is exact for the chord's quadratic contribution.
        mid = (y+Y)/2
        assert mid >= lower((f+g)/2)
        value = (area(f, y)+4*area((f+g)/2, mid)+area(g, Y))/6
        assert value > 0
        gain = (rho0*value*10**30)//1
        total += gain
        by_parity[odd] += gain
        used.append(layer)
    print("Layers used, first and last:", len(used), used[0], used[-1])
    print("Additional credit in units of 10^-30:", total)
    print("Even and odd layers in the same units:", by_parity)
    assert used == list(range(50, 512))
    assert by_parity == [1385067853669480464277960, 1279200784946893661298750]
    assert total == 2664268638616374125576710
    return Q(total, 10**30)


def powers():
    # (width, reciprocal slope, density) with negative density for removed windows.
    def block(width, L, density=1):
        assert width > 0
        return Q(density)*L**2*width**3/3
    ordinary = (block(b+c, 12, 6) + block(a+e, 24, Q(1,2))
                + block(a+V, 8, 2) + block(b-a, 24, 4)
                + block(a+c, 8, Q(3,2)) - block(a, 24, Q(3,2)))
    repeated = (block(c+U, 4, 2) - block(U, 8, 2) + block(c, Q(8,3), 4)
                + block(c, Q(12,11), 4) + block(e, Q(24,7), Q(1,2))
                + block(c, Q(8,3)) + block(V, 3, Q(3,2)) + block(V, Q(3,2)))
    quadratics = (block(z-b, 6)+block(z-b, 3)
                  + (block(z-I, 6)-block(z-b, 6))/3
                  + (block(z-a, 8)-block(z-I, 6))/12)
    origin = block(e+U, 3, Q(1,2)) - block(U, 8, Q(1,2))
    deep = (block(c, Q(8,3), Q(1,2)) + block(c, Q(8,5), 2)
            + block(e, Q(24,13), Q(1,2)) + block(V, Q(3,2), Q(1,2))
            + block(V, Q(8,7), 2))
    total = ordinary+repeated+quadratics+origin+deep
    assert total == (288*(b+c)**3 + 96*(a+e)**3 + Q(128,3)*(a+V)**3
        + 768*(b-a)**3 + 32*(a+c)**3 - 288*a**3
        + Q(32,3)*(c+U)**3 - Q(128,3)*U**3 + Q(256,27)*c**3
        + Q(192,121)*c**3 + Q(96,49)*e**3 + Q(64,27)*c**3
        + Q(21,4)*V**3 + Q(3,2)*(e+U)**3-Q(32,3)*U**3 + 15*(z-b)**3 + 4*((z-I)**3-(z-b)**3)
        + Q(16,9)*(z-a)**3 - (z-I)**3
        + (Q(32,27)+Q(128,75))*c**3 + Q(96,169)*e**3
        + (Q(3,8)+Q(128,147))*V**3)
    return rho0*total


def comparison(B):
    def moment(m, s):
        return sum(w*h**m for k, sign, h, w, _ in lists if sign == s)
    Dp, Dn = moment(1, 1), moment(1, -1)
    Wp, Wn = moment(2, 1)/2, moment(2, -1)/2
    R = 2*j+Dp+Dn+M
    h = (j-Dp-M)/2
    assert 0 < M and h > 0 and R < 1 and S > Wp+Wn
    assert (j+Dn)/(Q(389,2)+30) < min(c, e, V)
    assert 0 < a <= I <= b < z <= 4*a and 0 < U <= min(b,c)
    assert 2*a <= c <= 9*I and e <= 7*I and V <= 8*a and 3*e >= 5*U
    assert V <= 7*U and 3*e <= 13*U and c <= 5*U
    b0 = (j+Dn)/2
    assert j > b0 and 0 < h < b0 < R/2
    assert h < 389*b0/(Q(389,2)+30)
    C = 2*f*(H+E)+j
    W = Wp-z*z/2
    p = (f*M-W+C*r)/(2*(C+f))
    assert 0 < p < M < C and C+f-3*M > 0
    T0 = f*(p**2+(M-p)**2)/2 + p*W + C*(p-r/2)**2
    T1 = (M*p**2-Q(2,3)*p**3+(M-p)**3/3
          - ((M-p)*(3*p-M))**2/(4*(C+f-3*M)))
    mix = (z*Wp-moment(3,1)/6-z**3/6)/2
    star = 389*z**3/24 + (j+M)*z**2/4 - mix
    L = (l*l*(E*(1-l/3)+j/2) + r*r*H*(1+r/3))/(l+r)
    neg = (j+Dn)**3/(12*(Q(389,2)+30))
    # Pair each Taylor row with its selected column.
    lag = Q(578)
    both = lag+Q(389,2)+30
    x, y = Q('48.32'), Q('41.04')
    assert 1/x**2 < Q(1,2334)
    assert 1/y**2 < 7/(12*lag)-1/(3*both)
    assert 1/(3*both)+1/(x+y)**2 > Q(1,1850) > Q(1,1851)
    energy = (R*(S+Wp+Wn)/4 + Q(289,12)*(moment(3,1)+moment(3,-1))
              - Dp*Wp/2 - (j+Dn/2)*Wn + neg - powers() - star - T0 - T1
              - h**3/1851 + M*((H+E+j)/nu - E - j + L - B))
    print("Positive and negative counts, total count:", dec(Dp), dec(Dn), dec(R))
    print("Comparison with the stated lower bound on sample mass:", dec(energy))
    scaled = 10**13*energy
    print("Floor and ceiling of 10^13 times the comparison:",
          scaled//1, -((-scaled)//1))
    assert 2 < nu < bound
    assert -26*energy.denominator < 10**13*energy.numerator < -25*energy.denominator
    print("All finite checks passed.")


if __name__ == "__main__":
    check_lists(polynomial_step())
    multiplier()
    comparison(sample_credit()+extra_credit())
