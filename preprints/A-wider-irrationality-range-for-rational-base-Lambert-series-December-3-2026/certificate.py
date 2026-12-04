"""Exact certificate for the rational-base Lambert-series cutoff calculations.

Run: python certificate.py
Requires Python 3.10 or later, with no third-party dependencies.

All decisions use integers or fractions. The displayed decimal intervals are
rounded outwards. Machin's identity and alternating arctangent sums enclose pi.
This verifies the paper's arithmetic and profile integration, not its analytic
determinant arguments or the completeness of a literature search.
"""

from collections import Counter, deque
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil

if not __debug__:
    raise RuntimeError("Run without -O: this certificate requires assertions.")

def affine_breaks(lines, lo, hi):
    cuts = {lo,hi}
    for (a,b),(c,d) in combinations(lines,2):
        if a != c:
            x = (d-b)/(a-c)
            if lo < x < hi:
                cuts.add(x)
    return sorted(cuts)


def integrate_piecewise_zero(lo,hi,k,u,c,g):
    if lo>=hi:
        return F(0)
    def shift(line, constant, divisor=1):
        return line[0]/divisor,(line[1]+constant)/divisor
    lines = [k,u,shift(u,0,2),shift(u,-c),shift(u,g,2)]
    def cost(x):
        cap,n,half,hinge,upper = [a*x+b for a,b in lines]
        d=min(cap,n,max(half,min(hinge,upper)))
        v=n-d
        return (d*d+v*v)/2+g*max(v-c,0)
    cuts=affine_breaks(lines,lo,hi)
    return sum((b-a)*(cost(a)+4*cost((a+b)/2)+cost(b))/6
               for a,b in zip(cuts,cuts[1:]))


def constants(c,g,w):
    r=1+w
    one,zero=F(1),F(0)
    u=(-one,one)
    core=integrate_piecewise_zero(zero,min(c,one),(one,zero),u,c,g)
    if c<1:
        core+=integrate_piecewise_zero(c,one,(one,g),u,c,g)
        core+=integrate_piecewise_zero(c,c+g,(one,zero),(zero,1-c),c,g)
    A=core-w*w-2*w**3/3-g*(w*w-max(c-1,0)**2)
    E=F(1,2)+2*w+2*w*w+w**3/3+g*(r-c)**2
    l=max(w,c)
    K=F(1,3)+w+w*w-w**3/3+g*(r*r-l*l)+g*g*(r-l)-g*max(w-c,0)**2
    return A,E,K


def cyclo_integral(c,g,w,eps=F(1,512)):
    r=1+w
    a,b=c+w,r-c
    end=r+g
    L=a+b
    assert eps<L/8 and eps<F(1,64)
    # At 0<t<eps the rank bound is active. Its integrand is
    # (1+L/2)t-L²/4 minus t²*(variance + odd fraction)/4.
    small=(1+L/2)*eps**2/2-L*L*eps/4
    cuts={eps,end}
    nodes=[F(0),a,a+g,L+g]
    for x,y in combinations(nodes,2):
        length=y-x
        cuts.update(length/j for j in range(1,ceil(length/eps)) if eps<length/j<end)
    cuts.update(k for k in (c,c+g) if eps<k<end)
    def rank(t):
        n=a//t+b//t
        ar,br=a%t,b%t
        s=(a+g)%t
        overlap=max(0,min(ar,s+br)-s)+min(ar,max(0,s+br-t))
        def f(j):
            return (j//2)*(j-j//2-1)
        return (t-ar-br+overlap)*f(n)+(ar+br-2*overlap)*f(n+1)+overlap*f(n+2)
    def pieces(t):
        return 2*(max(c-t,0)+min(b,max(end-t,0))),1-rank(t)
    def integrand(t):
        return t*min(pieces(t))
    total=F(0)
    # Avoid huge intermediate lcms across panels by directed rational rounding.
    unit=10**22
    count=0
    cuts=sorted(cuts)
    for x,y in zip(cuts,cuts[1:]):
        f1,f2=pieces(x)
        g1,g2=pieces(y)
        assert tuple(2*z for z in pieces((x+y)/2)) == (f1+g1, f2+g2)
        d1,d2=f1-f2,g1-g2
        points=[x,y]
        if d1*d2<0:
            points.insert(1,x+(y-x)*d1/(d1-d2))
        for i,j in zip(points,points[1:]):
            part=(j-i)*(integrand(i)+4*integrand((i+j)/2)+integrand(j))/6
            total+=F((part*unit)//1,unit)
            count+=1
    return total+small-eps**3/6,total+small+F(count,unit)


def arctan_bounds(x, terms):
    """Enclose arctan(x), 0 < x < 1, by alternating partial sums."""
    assert 0 < x < 1 and terms > 0
    partial = sum((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(terms))
    other = partial + (-1)**terms*x**(2*terms+1)/F(2*terms+1)
    return min(partial, other), max(partial, other)


def core_order(row_shift, column_shift):
    k = (F(1), F(0))
    before = integrate_piecewise_zero(
        F(0), column_shift, k, (F(0), F(1)), F(0), row_shift
    )
    after = integrate_piecewise_zero(
        column_shift, 1 + column_shift, k, (-F(1), 1 + column_shift), F(0), row_shift
    )
    return before + after


def degree_constants(v, w, x, y):
    r, s = 1 + w, 1 + v
    origin = max(core_order(x, y), core_order(y, x))
    origin -= ((1 + x) * w**2 + (1 + y) * v**2) / 2 + (w**3 + v**3) / 3
    decay = (r**3 + s**3) / 6 + (x * r**2 + y * s**2) / 2
    decay += w * v + (w + v) / 2 + F(1, 6)
    infinity = (x + w) * (y + v) + (x + w + y + v) / 2 + F(1, 3)
    infinity -= (x * w**2 + y * v**2) / 2 + (w**3 + v**3) / 6
    return origin, decay, infinity


def collision_integral(t, first, second, gap):
    # On the circle of length t, each interval contributes a floor plus
    # one on a residual arc. The first arc starts at zero.
    n = first // t + second // t
    a, b = first % t, second % t
    start = (first + gap) % t
    both = max(0, min(a, start + b) - start) + min(a, max(0, start + b - t))

    def pairs(j):
        return (j // 2) * (j - j // 2 - 1)

    return ((t - a - b + both) * pairs(n) + (a + b - 2 * both) * pairs(n + 1)
            + both * pairs(n + 2))


def check_residue_profiles(h, v, w, x, y):
    for border, positive, shift in ((v, 1+w, x), (w, 1+v, y)):
        assert all((h*n).denominator == 1 for n in (border, positive, shift))
        indices = [*range(-int(h*border), 0), *range(int(h*shift), int(h*(positive+shift)))]
        for e in range(1, int(h*max(1+w+x, 1+v+y))):
            counts = Counter(s % e for s in indices)
            pairs = sum((n//2)*(n-n//2-1) for n in counts.values())
            assert pairs == h*collision_integral(F(e,h), border, positive, shift)


def pole_integral(v, w, x, y, eps=F(1, 256)):
    r, s = 1 + w, 1 + v
    length = 1 + v + w
    end = max(x + r, y + s)
    assert 0 < eps < min(F(1, 64), length / 8)
    cuts = {eps, end}
    for points in ((0, v, v + x, v + x + r), (0, w, w + y, w + y + s)):
        for low, high in combinations(points, 2):
            span = high - low
            cuts.update(span / j for j in range(1, ceil(span / eps)) if eps < span / j < end)
    cuts.update(k for k in (x, y, x + r, y + s) if eps < k < end)

    def branches(t):
        high = min(r, max(0, x + r - t)) + min(s, max(0, y + s - t))
        return high, 1 - collision_integral(t, v, r, x), 1 - collision_integral(t, w, s, y)

    def integrand(t):
        return t * min(branches(t))

    # Each branch is affine between consecutive cuts. Split at all
    # pairwise crossings before integrating t times their minimum.
    rounded = F(0)
    panels = 0
    unit = 10**22
    ordered = sorted(cuts)
    for a, b in zip(ordered, ordered[1:]):
        left, right = branches(a), branches(b)
        assert all(2*m == l+r for m,l,r in zip(branches((a+b)/2), left, right))
        inner = {a, b}
        for i, j in combinations(range(3), 2):
            da, db = left[i] - left[j], right[i] - right[j]
            if da * db < 0:
                inner.add(a + (b - a) * da / (da - db))
        inner = sorted(inner)
        for lo, hi in zip(inner, inner[1:]):
            area = (hi-lo) * (integrand(lo) + 4*integrand((lo+hi)/2) + integrand(hi)) / 6
            rounded += F((area * unit) // 1, unit)
            panels += 1
    small = (1 + length / 2) * eps**2 / 2 - length**2 * eps / 4
    return rounded + small - eps**3 / 6, rounded + small + F(panels, unit)

# October parameters in integral units: h=160, (a,b,d,s)=(8,13,9,12).
H = 160
V, W, X, Y = 9, 8, 3, 5
INITIAL = (W, Y + W, V, X + V)


def presentations():
    # Each transpose subtracts its signed transport order from the exponent.
    # Prefix swap has zero transport order, including at intermediate states
    # where the local cyclotomic bound itself has a failing hypothesis A <= b.
    queue = deque([(INITIAL, ())])
    reached = {}
    while queue:
        state, transposes = queue.popleft()
        if state in reached:
            continue
        reached[state] = transposes
        a, b, d, s = state
        queue.append(((d, s, a, b), transposes+((a, d),)))
        if a <= b+d:
            queue.append(((b, a, b+d-a, s), transposes))
    return reached


STATES = presentations()
ACTIVE = [(state, steps) for state, steps in STATES.items() if state[0] <= state[1]]


def october_branches(t):
    @cache
    def vand(length, step=1):
        m = int(length//(step*t))
        return m*length - (m*(m+1)//2)*step*t

    def residue_prefix(length, d):
        if t <= d or length <= t:
            return 0
        m = int(length//t)
        return (m-1)*(t-d) + max(0, length-m*t-d)

    source_vand = vand(H+V) + vand(W)
    result = []
    for (a,b,d,s), steps in ACTIVE:
        transport = sum(vand(H+aa)+vand(dd)-vand(H+dd)-vand(aa) for aa,dd in steps)
        baseline = H + vand(H+d) + vand(a) - transport - source_vand
        residual = residue_prefix(s+H+a, d) - residue_prefix(s, d)
        tail = max(0, b+H+d-max(b,t))
        result.extend([baseline-vand(H+d+a,2), baseline-H+residual+tail])
    return tuple(result)


def high(t):
    return min(H+W,max(0,X+H+W-t)) + min(H+V,max(0,Y+H+V-t))


def current_profile(t):
    return min(high(t), H-collision_integral(t,V,H+W,X), H-collision_integral(t,W,H+V,Y))


def split_points(eps, end):
    points = {eps,end}
    def grid(length, step=1):
        if length <= 0:
            return
        for j in range(1,int(length//(eps*step))+1):
            point = F(length,step*j)
            if eps < point < end:
                points.add(point)
    for (a,b,d,s), steps in ACTIVE:
        for length in (H+d,a,H+V,W):
            grid(length)
        grid(H+d+a,2)
        for aa,dd in steps:
            for length in (H+aa,dd,H+dd,aa):
                grid(length)
        for length in (s,s+H+a):
            grid(length)
            grid(length-d)
        points.update(F(i) for i in (d,b,b+H+d) if eps < i < end)
    for l in (X,Y,H+W+X,H+V+Y):
        if eps < l < end:
            points.add(F(l))
    return sorted(points)


def october_integral(eps=F(1,2)):
    # For larger t every October exponent is zero (filtration zero,
    # no active high rows or poles, no Vandermonde collisions).
    end = max(max(s+H+a,b+H+d,H+a+d) for a,b,d,s in STATES)
    points = split_points(eps,F(end))
    areas = [0,0]
    panels = 0
    precision = 10**14
    previous = october_branches(eps)
    for left,right in zip(points,points[1:]):
        following = october_branches(right)
        f, g = (*previous,high(left)), (*following,high(right))
        mid = (left+right)/2
        middle_values = (*october_branches(mid),high(mid))
        assert all(2*m == a+b for m,a,b in zip(middle_values,f,g))
        # All branches are affine here. An intersection can be the minimum
        # only if neither line is above another line at both endpoints.
        for mode, count in enumerate((len(previous),len(f))):
            usable = [i for i in range(count) if not any(
                j != i and f[j] <= f[i] and g[j] <= g[i] and (f[j],g[j]) != (f[i],g[i])
                for j in range(count))]
            boundaries = {left,right}
            for i,j in combinations(usable,2):
                dl,dr = f[i]-f[j],g[i]-g[j]
                if dl*dr < 0:
                    boundaries.add(left+(right-left)*dl/(dl-dr))
            ordered = sorted(boundaries)
            for x,y in zip(ordered,ordered[1:]):
                mid = (x+y)/2
                i = min(usable,key=lambda i:f[i]*(right-mid)+g[i]*(mid-left))
                slope = (g[i]-f[i])/(right-left)
                area = (f[i]-left*slope)*(y*y-x*x)/2+slope*(y**3-x**3)/3
                areas[mode] += (area*precision)//1
                panels += 1
        previous = following
    # For t <= eps the filtration wins against any corank <= H.
    # V(L,t) = L^2/(2t)-L/2 + error between 0 and t/8.
    # The linear combination uses at most 4*steps+4 such errors
    # and one filtration error of at most t/4. The leading terms
    # are checked in verify_tail below for every transported presentation.
    total = H+V+W
    small = (H+F(total,2))*eps**2/2 - total**2*eps/4
    tail_error = verify_tail(eps)*eps**3/3
    return [(F(area,precision)+small-tail_error,
             F(area+panels,precision)+small+tail_error) for area in areas]


def verify_tail(eps):
    assert 0 < eps <= F(1,2)
    worst = F(0)
    for (a,b,d,s), steps in ACTIVE:
        size = H+d+a
        assert size-2*eps >= H or (size-2*eps)+(size-4*eps) >= H
        weights = [(1,H+d),(1,a),(-1,H+V),(-1,W)]
        for aa,dd in steps:
            weights += [(-1,H+aa),(-1,dd),(1,H+dd),(1,aa)]
        assert sum(sign*L*L for sign,L in weights)*2-size**2 == -(H+V+W)**2
        assert size - sum(sign*L for sign,L in weights) == H+V+W
        worst = max(worst,F(len(weights),8)+F(1,4))
    # The older bound on this interval is negative, so adding the nonnegative
    # elementary high-index bound does not change the tail.
    assert H+F(H+V+W,2)-(H+V+W)**2/(4*eps)+worst*eps < 0
    return worst


def check_october_finite():
    # Count the residual rows literally as in RectangularResidues.lean.
    # Verify both transport edges, including all cycles and repeated states.
    assert len(STATES) == 12 and len(ACTIVE) == 6
    for n in (1,2,3):
        h = n*H
        for e in range(1,185*n):
            @cache
            def v(length,step=1):
                return sum(range(length-step*e,0,-step*e))

            def tr(a,d):
                return v(h+n*a)+v(n*d)-v(h+n*d)-v(n*a)

            offsets = {state:sum(tr(a,d) for a,d in steps) for state,steps in STATES.items()}
            for (a,b,d,s),offset in offsets.items():
                assert offsets[d,s,a,b] == offset+tr(a,d)
                assert offsets[b,a,b+d-a,s] == offset

            finite = []
            for state,_ in ACTIVE:
                a,b,d,s = (n*i for i in state)
                residual = sum(i >= e and i%e >= d for i in range(s,s+h+a))
                tail = max(0,b+h+d-max(b,e))
                baseline = h+v(h+d)+v(a)-offsets[state]-v(h+n*V)-v(n*W)
                finite.extend((baseline-v(h+d+a,2),baseline-h+residual+tail))
            assert tuple(finite) == tuple(n*f for f in october_branches(F(e,n)))
    for t in (87,88,89,90):
        assert min(min(october_branches(F(t))),high(t)) == 2*t-20
        assert current_profile(F(t)) == 2*t-22

def pi_bounds():
    lo5, hi5 = arctan_bounds(F(1, 5), 24)
    lo239, hi239 = arctan_bounds(F(1, 239), 10)
    # pi = 16 arctan(1/5) - 4 arctan(1/239).
    lower = F(314159265358979323846, 10**20)
    upper = F(314159265358979323847, 10**20)
    assert lower < 16 * lo5 - 4 * hi239
    assert 16 * hi5 - 4 * lo239 < upper
    return lower, upper


def cutoff_bounds(values, integral, pi):
    A, E, K = values
    lo, hi = integral
    pi_lo, pi_hi = pi
    assert 0 < lo <= hi and K + E > 0 and 0 < pi_lo < pi_hi
    return ((A + E - 6 * hi / pi_lo**2) / (K + E),
            (A + E - 6 * lo / pi_hi**2) / (K + E))


def decimal_enclosure(bounds, digits=12):
    """Outward decimal rounding, performed entirely with integers."""
    unit = 10**digits
    low = bounds[0] * unit // 1
    high = -((-bounds[1] * unit) // 1)
    def fixed(n):
        sign = '-' if n < 0 else ''
        whole, rest = divmod(abs(n), unit)
        return f'{sign}{whole}.{rest:0{digits}d}'
    return f'[{fixed(low)}, {fixed(high)}]'


def symmetric_certificate(pi):
    values = constants(F(1, 1000), F(16, 1000), F(7, 100))
    assert values == (F(21866881, 187500000), F(250574441, 375000000),
                      F(53317353, 125000000))
    integral = cyclo_integral(F(1, 1000), F(16, 1000), F(7, 100))
    assert integral == (F(495057388946011984145783, 1920000000000000000000000),
                        F(2578423913178113414079, 10**22))
    cutoff = cutoff_bounds(values, integral, pi)
    assert cutoff[0] > F(5737198119, 10**10) > F(179, 312)
    assert 28**312 < 333**179
    # Uniform comparison with the consecutive symmetric-width estimate.
    target = F(573622, 10**6)
    pi_hi = F(355, 113)
    assert pi[1] < pi_hi
    c0 = target * F(5, 6) - F(47, 72) + F(7, 4) / pi_hi**2
    c1 = 3 * target - F(9, 4) + F(9, 2) / pi_hi**2
    c2 = 3 * target - F(3, 2) + 3 / pi_hi**2
    assert c2 > 0 and c1*c1 - 4*c2*c0 == F(-13462848211001, 6352920250000000000)
    assert target < F(74, 129) and 333**74 < 28**129
    print('Symmetric worked example (c,g,w)=(1,16,70)/1000')
    print('  A,E,K:', *values)
    print('  integral:', *integral)
    print('  cutoff:', decimal_enclosure(cutoff))
    print('  cutoff > 0.5737198119 > 179/312; 28^312 < 333^179')
    print('  consecutive symmetric-width cutoff < 0.573622 for every width >= 0')


def main():
    pi = pi_bounds()
    print('Certified pi interval:', *pi)
    shape = tuple(F(k, H) for k in (V, W, X, Y))
    values = degree_constants(*shape)
    assert values == (F(614107, 4915200), F(1965199, 3072000), F(427367, 1024000))
    assert core_order(shape[2], shape[3]) == core_order(shape[3], shape[2]) == F(131017, 1024000)
    for h in (160, 320, 480):
        check_residue_profiles(h, *shape)
    integral = pole_integral(*shape)
    assert integral == (F(62379674009888679549707, 240000000000000000000000),
                        F(1039661273234574510093, 4000000000000000000000))
    cutoff = cutoff_bounds(values, integral, pi)
    assert cutoff[0] > F(5738953862, 10**10) > F(233, 406)
    assert 9**406 < 46**233 and 28**406 < 333**233
    print('Unequal borders (v,w,x,y)=(9,8,3,5)/160')
    print('  A,E,K:', *values)
    print('  integral:', *integral)
    print('  cutoff:', decimal_enclosure(cutoff))
    print('  cutoff > 233/406; 9^406 < 46^233 and 28^406 < 333^233')
    check_october_finite()
    print(f'October comparison: {len(STATES)} presentations; {len(ACTIVE)} admissible')
    for label, unscaled in zip(('October estimates', 'October estimates plus high-index bound'), october_integral()):
        enclosure = tuple(value / H**3 for value in unscaled)
        old_cutoff = cutoff_bounds(values, enclosure, pi)
        assert old_cutoff[1] < F(57374824, 10**8)
        print(' ', label)
        print('    integral:', *enclosure)
        print('    cutoff:', decimal_enclosure(old_cutoff))
    # A short exact power comparison places 46/9 above the older cutoff.
    assert F(57374824, 10**8) < F(5738, 10000)
    assert 46**5738 < 9**10000
    assert min(min(october_branches(F(88))), high(F(88))) == 156
    assert current_profile(F(88)) == 154
    print('  at e=88n, transported October plus high-index exponent 156n; residue exponent 154n')
    print('  same-parameter October cutoff < 0.57374824 < 0.5738 < log(9)/log(46)')
    symmetric_certificate(pi)
    print('All exact arithmetic and finite profile checks passed.')


if __name__ == '__main__':
    main()
