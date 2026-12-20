"""Reproduce the finite calculations in the paper with Python 3.10+."""

from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked.")


def seven():
    # f[k] stores the bit at position -k after translating the column.
    for f in product((0, 1), repeat=7):
        for t in (0, 1):
            last = 0
            for j in range(6):
                i = -((t - j) // 2)
                a, b, c, d = f[i:i+4]
                if (t - j) % 2:
                    g = (a ^ c) | (a & b & c & d)
                else:
                    g = (a & c) | (b & d)
                r = f[j] - g
                if r:
                    assert r != last
                    last = r
    print("Seven rows: all 256 columns pass")


def factors(J):
    def flip(s):
        return s.translate(str.maketrans("01", "10"))

    words = ["0011100", "00111100", "00011000"] if J == 7 else ["00011", "00111"]
    words += [flip(s) for s in words]
    loops = ["000110011", flip("000110011")] if J == 7 else []
    prefixes = {s[:i] for s in words + loops for i in range(len(s))}

    def advance(q, b):
        if q is None:
            return None
        extended = {s + str(b) for s in q}
        if extended.intersection(words):
            return None
        reset = {s[:5] for s in loops if s in extended}
        return frozenset({""} | (extended & prefixes) | reset)

    def pad(q):
        for _ in range(3):
            q = advance(q, 0)
        return q

    return advance, pad


def check(J, f, n, w, y, counts):
    A = [(3**j - 1) // 2 for j in range(J + 1)]
    C = [a * (a - 1) // 4 for a in A]
    P = sum(9**i * int(b) for i, b in enumerate(f))
    advance, pad = factors(J)
    start = pad({""})
    q = start
    for b in f:
        q = advance(q, int(b))
    assert n + 1 == 2 * len(f) + 2 * J - 4 and pad(q) is None
    for a, c in zip(A, C):
        z = w + a*y + 8*c*P
        for _ in range(n):
            z, r = divmod(z, 3)
            assert r != 2
    print(f"{J+1} rows: {f} works at width {n} and fails the padded test")

    @cache
    def trit(t, b):
        result = set()
        for u, v in product((0, 1), repeat=2):
            row = [x + u + a*(v-u) + c*2*b for x, a, c in zip(t, A[2:], C[2:])]
            if all(z % 3 != 2 for z in row):
                result.add(tuple(z // 3 for z in row))
        return result

    @cache
    def letter(S, b):
        for _ in range(2):
            S = frozenset(y for x in S for y in trit(x, b))
        return S

    queue = [(frozenset({(0,) * (J-1)}), start)]
    seen = set(queue)
    carries = set()
    for S, q in queue:
        carries.update(S)
        T = S
        for _ in range(J - 2):
            T = letter(T, 0)
        assert bool(T) == (pad(q) is not None)
        assert (pad(q) is not None) == (pad(advance(q, 0)) is not None)
        for b in (0, 1):
            pair = letter(S, b), advance(q, b)
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    assert (len(carries), len(seen)) == counts
    print(f"{J+1} rows: {len(carries)} carries, {len(seen)} pairs, both checks pass")


if __name__ == "__main__":
    seven()
    check(7, "11", 13, 9558, -779, (1930, 236))
    check(8, "1011", 19, 7164639, -196529, (4602, 258))
