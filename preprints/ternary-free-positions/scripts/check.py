"""Integer checks for the seven-row theorem and the four-position example.
Run with Python 3.10 or later. No external packages or input files.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are enabled.")

A = [(3**j - 1)//2 for j in range(7)]
B = [u*(2*u - 1) for u in A]


def clean(v, n):
    for _ in range(n):
        v, digit = divmod(v, 3)
        if digit == 2:
            return False
    return True


def excluded(p, q, a):
    """Test prefixes of the common middle block. Return depth and work."""
    x = 1 + 3**p + 3**q
    H = 3**(a-1)
    square = [u*x*x for u in A]
    # At reduced width retain the zero carries proved at the original width.
    # The difference of two clean middle blocks has magnitude < H/2.
    carry = [0]*7 if a == 2*q+7 else [(s+H//2)//H for s in square]
    const = [v*x**3+c for v,c in zip(B,carry)]
    slope = [6*u*x for u in A]
    if {1,2} <= {v%3 for v in const}:
        return 0, 0
    prefixes = [0]
    power = 1
    cost = 0
    for k in range(a-1):
        next_power = 3*power
        new = []
        cost += len(prefixes)
        for w in prefixes:
            for y in (w,w+power):
                if any((y+s)//power%3 == 2 for s in square):
                    continue
                signs = {(b+t*y+next_power//2)//next_power%3
                         for b,t in zip(const,slope)}
                if not {1,2} <= signs:
                    new.append(y)
        if not new:
            return k+1, cost
        prefixes, power = new, next_power
    raise AssertionError((p,q,a,len(prefixes),prefixes[0]))


def negative_cases():
    for label,cases in [
            ("no carry", [(p,q,2*q+7) for q in range(2,24) for p in range(1,q)]),
            ("top column", [(p,q,2*q+1) for q in range(3,27) for p in range(1,q)])]:
        result = [excluded(*case) for case in cases]
        print(label, "cases", len(cases), "max depth", max(t for t,_ in result),
              "prefixes", sum(c for _,c in result), flush=True)


def exponent(a, marks, y, z):
    """Lift a proposed normalized word, then check the actual powers."""
    x = 1 + sum(3**p for p in marks)
    assert x < 3**((a+1)//2)
    assert 0 <= y < 3**(a-1)
    mod = 3**(4*a-1)
    target = (1 + 3**a*(x + 3**a*y + 3**(2*a-1)*z)) % mod
    e, value, step, factor = 0, 1, 1, 4
    for _ in range(4*a-2):
        for digit in range(3):
            if (value-target) % (9*step) == 0:
                break
            value = value*factor % mod
            e += step
        else:
            raise AssertionError("lifting failed")
        step *= 3
        factor = pow(factor,3,mod)
    assert value == target
    check_rows(a,x,e)
    return e


def check_rows(a,x,e):
    assert e > 0 and e % 3**(a-1) == 0 and e % 3**a != 0
    for j in range(7):
        b = 3**(a+j)
        residue = pow(4,e*3**j,b*3**(3*a-1))
        u, rem = divmod(residue-1,b)
        assert rem == 0 and u % 3**a == x and clean(u,3*a-1)


def high(a, marks):
    off = sum(3**(p+q) for p,q in combinations(marks,2))
    return exponent(a,marks,sum(3**p for p in marks)+off,3*off)


def examples():
    check_rows(5,13,82558359)
    for a in range(55,68):
        if a <= 56:
            pair = (16,24)
            y, z = 26600972642466572262564, 65568064841704341953786268
        else:
            pair = (17,25)
            y, z = 239408755632959644642743, 18842668920646248513056993874
        e = exponent(a,pair,y,z)
        if a == 55:
            print("One exponent at 55:", e)
        high(a,())
        for p in pair:
            if 3*p >= a:
                high(a,(p,))
            else:
                exponent(a,(p,),3**p+3**(3*p-1),3**(4*p))
    for a in range(68,74):
        d = (a+2)//3
        for size in range(3):
            for subset in combinations((d,d+7),size):
                high(a,subset)
    for size in range(4):
        for subset in combinations((49,56,63,70),size):
            high(147,subset)
    print("All 92 positive examples passed on seven rows each.")


if __name__ == "__main__":
    negative_cases()
    examples()
