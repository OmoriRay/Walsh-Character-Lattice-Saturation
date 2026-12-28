"""Exact finite checks. No third-party modules and no precomputed spectra."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def digits(n, p):
    s = 0
    while n:
        n, r = divmod(n, p)
        s += r
    return s


@cache
def profile(k, p):
    return tuple(sorted(digits(i, p) for i in range(k)))


def bound(k, p):
    return sum(profile(k, p))


def binary_smith(rows, m):
    # Work modulo 2^(m+1). A right inverse times 2^m bounds every pivot.
    a = [list(r) for r in rows]
    mask = (2 << m) - 1
    out = []
    while a:
        v, i, j = min(((x & -x), i, j) for i, r in enumerate(a)
                      for j, x in enumerate(r) if x)
        r = a.pop(i)
        inv = pow(r.pop(j) // v, -1, mask + 1)
        out.append(v.bit_length() - 1)
        for b in a:
            c = (b.pop(j) // v * inv) & mask
            if c:
                b[:] = [(x - c*y) & mask for x, y in zip(b, r)]
    return tuple(out)


class Cyclotomic:
    """Z[X]/Phi_q(1+X) in ascending coefficient order, X = zeta-1."""
    def __init__(self, q, p):
        self.p = p
        self.e = e = q - q//p
        self.f = tuple(sum(comb(i*q//p, j) for i in range(p)) for j in range(e))
        self.zero = (0,)*e
        self.roots = [tuple(comb(i, j) for j in range(e)) for i in range(e)]
        zeta = (-1,) if q == 2 else self.roots[1]
        for i in range(e, q):
            self.roots.append(self.mul(self.roots[-1], zeta))
        require(len(set(self.roots)) == q and self.mul(self.roots[-1], zeta) == self.roots[0],
                "root order")

    def sub(self, x, y):
        return tuple(u-v for u, v in zip(x, y))

    def mul(self, x, y):
        a = [0]*(2*self.e-1)
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    a[i+j] += u*v
        while len(a) > self.e:
            c = a.pop()
            if c:
                for j, t in enumerate(self.f):
                    a[len(a)-self.e+j] -= c*t
        return tuple(a)

    def divide(self, x):
        c, rem = divmod(-x[0], self.p)
        require(rem == 0, "nonintegral division")
        return tuple(a+c*b for a, b in zip(x[1:], self.f[1:])) + (c,)

    def diagonalize(self, rows, width):
        # Pivot in the first width columns. Track the original basis columns.
        # Any extra columns are right sides for a lattice membership test.
        a = [list(r) for r in rows]
        ids = list(range(width))
        basis = []
        out = []
        v = 0
        while a:
            pivot = next(((i, j) for i, r in enumerate(a)
                          for j, x in enumerate(r[:len(ids)]) if x[0] % self.p), None)
            if pivot is None:
                require(any(x != self.zero for r in a for x in r[:len(ids)]), "rank")
                if any(x[0] % self.p for r in a for x in r[len(ids):]):
                    return None  # A right side fails the next divisibility test.
                a = [[self.divide(x) for x in r] for r in a]
                v += 1
                continue
            i, j = pivot
            basis.append(ids.pop(j))
            r = a.pop(i)
            unit = r.pop(j)
            out.append(v)
            for b in a:
                c = b.pop(j)
                if c != self.zero:
                    b[:] = [self.sub(self.mul(unit, x), self.mul(c, y))
                            for x, y in zip(b, r)]
        return tuple(out), basis

    def smith(self, rows):
        return self.diagonalize(rows, len(rows[0]))[0] if rows else ()


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


@cache
def hull(mask):
    anchor = (mask & -mask).bit_length()-1
    h = 1 << anchor
    for x in points(mask):
        if not h >> x & 1:
            h |= sum(1 << (y ^ x ^ anchor) for y in points(h))
    return h


@cache
def binary_class(mask):
    if not mask:
        return True
    h = hull(mask)
    return h.bit_count() < 2*mask.bit_count() and binary_class(h ^ mask)


def binary_basis(xs, m):
    pivots = {}
    out = []
    for t in sorted(range(1 << m), key=int.bit_count):
        v = sum(1 << i for i, x in enumerate(xs) if x & t == t)
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                out.append(t)
                break
            v ^= pivots[j]
        if len(out) == len(xs):
            break
    return tuple(out)


def rm_binary(xs, m):
    return tuple(t.bit_count() for t in binary_basis(xs, m))


def lift_failures(xs, m):
    # Solve Y a = y^alpha for all columns at once. Precision 2^m
    # covers every positive difference of degrees in the m-cube.
    basis = binary_basis(xs, m)
    modulus = 1 << m
    rows = [[int(x & t == t) for t in range(modulus)] for x in xs]
    for i, t in enumerate(basis):
        j = next(j for j in range(i, len(xs)) if rows[j][t] % 2)
        rows[i], rows[j] = rows[j], rows[i]
        inv = pow(rows[i][t], -1, modulus)
        rows[i] = [a*inv % modulus for a in rows[i]]
        for j, r in enumerate(rows):
            if j != i and r[t]:
                rows[j] = [(x-r[t]*y) % modulus for x, y in zip(r, rows[i])]
    return [(alpha, beta) for beta, r in zip(basis, rows)
            for alpha, c in enumerate(r) if (c << alpha.bit_count()) % (1 << beta.bit_count())]


def check_profile(actual, rm, k, p):
    require(len(actual) == len(rm) == k, "profile length")
    require(tuple(sorted(actual)) == actual, "Smith order")
    require(tuple(sorted(rm)) == rm, "RM order")
    require(not k or (actual[0] == 0 and actual.count(0) == 1), "constant layer")
    require(all(a <= b <= c for a, b, c in zip(actual, rm, profile(k, p))),
            "individual bound")
    require(actual.count(1) == rm.count(1), "degree-one layer")


def check_class(actual, k, p, predicted, u=1):
    require((sum(actual) == u*bound(k, p)) == predicted, "classification")


def check_tables(table, n, p, u, order_log):
    full = (1 << n)-1
    require(len(table) == full+1 and table[0] == (), "table coverage")
    vals = [sum(s) for s in table]
    best = [0]*(n+1)
    minima = [(0,)]
    for mask, a in enumerate(table):
        k = len(a)
        require(k == mask.bit_count(), "row count")
        best[k] = max(best[k], vals[mask])
        require(2*(vals[mask]-vals[full ^ mask]) == (2*k-n)*order_log*(p-1)*u,
                "complement")
        if k:
            # Every proper subset omits at least one point. Take the minimum
            # over all deletions for every j, using only the measured indices.
            children = [minima[mask ^ (1 << i)] for i in points(mask)]
            prefix = tuple(map(min, zip(*children))) + (vals[mask],)
            require(tuple(y-x for x, y in zip(prefix, prefix[1:])) == a, "minor minima")
            minima.append(prefix)
    require(best == [u*bound(k, p) for k in range(n+1)], "maxima")


second_values = {(0, 0): float("inf")}


def binary(m):
    n = 1 << m
    w = [[(-1)**((x & y).bit_count()) for y in range(n)] for x in range(n)]
    table = [()]
    count = 0
    observed = [float("inf")]*(n+1)
    downsets = observed.copy()
    cuts = {}
    for mask in range(1, 1 << n):
        xs = list(points(mask))
        k = len(xs)
        a = binary_smith([w[x] for x in xs], m)
        table.append(a)
        rm = rm_binary(xs, m)
        check_profile(a, rm, k, 2)
        check_class(a, k, 2, binary_class(mask))
        count += binary_class(mask)
        rank = hull(mask).bit_count().bit_length()-1
        require(a.count(1) == rank, "affine rank")
        gap = bound(k, 2)-sum(a)
        if gap:
            observed[k] = min(observed[k], gap)
        if k & (k-1) == 0:
            check_class(a, k, 2, hull(mask) == mask)
            if not binary_class(mask):
                require(gap >= k.bit_length()-2, "power gap")
        edges = sum((mask >> (x ^ (1 << j))) & 1 for x in xs for j in points(x))
        require(edges <= sum(a), "edge bound")
        if edges == sum(x.bit_count() for x in xs):
            require(a == tuple(sorted(x.bit_count() for x in xs)), "down-set")
            if rank > (k-1).bit_length():
                downsets[k] = min(downsets[k], bound(k, 2)-edges)
        left = (mask & ((1 << (n//2))-1)).bit_count()
        cut = tuple(sorted((left, k-left)))
        cuts[cut] = max(cuts.get(cut, 0), sum(a))
        for j in range(m):
            left_mask = sum(1 << x for x in xs if x >> j & 1)
            t = left_mask.bit_count()
            require(sum(a) <= bound(t, 2)+bound(k-t, 2)+min(t, k-t), "cut")
            crossing = (mask & (left_mask >> (1 << j))).bit_count()
            loss = sum(a)-sum(table[left_mask])-sum(table[mask ^ left_mask])
            require(crossing <= loss <= min(t, k-t), "slice indices")
    for (t, large), best in cuts.items():
        require(best == bound(t, 2)+bound(large, 2)+t, "sharp cut")
    second_values[m, 0] = observed[0]
    for k in range(1, n+1):
        dim = (k-1).bit_length()
        expected = min(second_values[dim, (1 << dim)-k], downsets[k])
        require(observed[k] == expected, "second value")
        second_values[m, k] = observed[k]
    check_tables(table, n, 2, 1, m)
    return len(table)-1, count


def rm_prime(xs, exps, p):
    rows = {}
    degrees = []
    for b in sorted(exps, key=sum):
        v = [prod(pow(t, j, p) for t, j in zip(x, b)) % p for x in xs]
        for i in range(len(v)):
            c = v[i]
            if not c:
                continue
            if i not in rows:
                rows[i] = [x*pow(c, -1, p) % p for x in v]
                degrees.append(sum(b))
                break
            v = [(x-c*y) % p for x, y in zip(v, rows[i])]
    return tuple(degrees)


def ternary_class(xs, all_points):
    if len(xs) == 6:
        xs = sorted(set(all_points)-set(xs))
    if len(xs) != 3:
        return True
    return all(sum(t) % 3 == 0 for t in zip(*xs))


def vp_weight(d, p):
    w = 1
    while d % p == 0:
        d //= p
        w *= p
    return w


def cyclic(xs, q, p, reverse=False):
    rest = [x[0] for x in xs]
    chosen, result = [], []
    while rest:
        v, x = min(((sum(vp_weight(abs(x-y), p) for y in chosen), x) for x in rest),
                   key=lambda pair: (pair[0], -pair[1] if reverse else pair[1]))
        rest.remove(x)
        chosen.append(x)
        result.append(v)
    pair_sum = sum(vp_weight(abs(x-y), p) for x, y in combinations(chosen, 2))
    require(pair_sum == sum(result), "pair sum")
    packed, loss = True, 0
    mod = p
    while mod < q:
        sizes = [sum(x % mod == r for x in chosen) for r in range(mod)]
        cap = q//mod
        packed &= sum(0 < t < cap for t in sizes) <= 1
        blocks, rem = divmod(len(xs), cap)
        missing = blocks*comb(cap, 2)+comb(rem, 2)-sum(comb(t, 2) for t in sizes)
        require(missing >= 0, "level maximum")
        loss += (mod-mod//p)*missing
        mod *= p
    require(pair_sum+loss == q//p*bound(len(xs), p), "cyclic loss")
    return tuple(result), packed


def is_coset(xs, dims):
    translated = {tuple((x-a) % d for x, a, d in zip(row, xs[0], dims))
                  for row in xs}
    return all(tuple((x-y) % d for x, y, d in zip(u, v, dims)) in translated
               for u in translated for v in translated)


def recursive_test(w, ring, levels, u):
    """Use actual character columns for the coset labels on each subgroup."""
    @cache
    def accept(indices, level=0):
        if len(indices) <= 1:
            return True
        col = levels[level]
        slices = {}
        for x in indices:
            slices.setdefault(w[x][col], []).append(x)
        parts = sorted(slices.items(), key=lambda item: -len(item[1]))
        sizes = [len(xs) for _, xs in parts]
        if sum(bound(k, ring.p)+i*k for i, k in enumerate(sizes)) != bound(len(indices), ring.p):
            return False
        if not all(accept(tuple(xs), level+1) for _, xs in parts):
            return False
        # Evaluate the triangular basis on every row, then solve Bc = W
        # integrally by augmented elimination, independently of d(S).
        rows = [[] for _ in indices]
        factors = [ring.roots[0]]*len(indices)
        for z, xs in parts:
            _, basis = ring.diagonalize([w[x] for x in xs], len(w))
            for j, x in enumerate(indices):
                rows[j].extend(ring.mul(factors[j], w[x][b]) for b in basis)
                factors[j] = ring.mul(factors[j], ring.sub(w[x][col], z))
        augmented = [r+w[x] for r, x in zip(rows, indices)]
        result = ring.diagonalize(augmented, len(indices))
        if result is None:
            return False
        require(sum(result[0]) == u*bound(len(indices), ring.p), "triangular index")
        return True
    return accept


def fourier(dims, p):
    q, n = max(dims), prod(dims)
    u = q//p
    ring = Cyclotomic(q, p)
    grid = list(product(*(range(d) for d in dims)))
    w = [[ring.roots[sum(a*b*(q//d) for a, b, d in zip(x, y, dims)) % q]
          for y in grid] for x in grid]
    # Reveal digits from least to most significant. On a previous fiber,
    # the next character takes p values differing by p-th root factors.
    chains = []
    for order in {tuple(range(len(dims))), tuple(reversed(range(len(dims))))}:
        levels = []
        for j in order:
            b = dims[j]
            while b > 1:
                b //= p
                levels.append(grid.index(tuple(b if i == j else 0 for i in range(len(dims)))))
        chains.append(recursive_test(w, ring, levels, u))
    table = [()]
    count = 0
    for mask in range(1, 1 << n):
        indices = tuple(points(mask))
        xs = [grid[x] for x in indices]
        k = len(xs)
        a = ring.smith([w[x] for x in indices])
        table.append(a)
        for test in chains:
            check_class(a, k, p, test(indices), u)
        count += sum(a) == u*bound(k, p)
        if digits(k, p) == 1:
            check_class(a, k, p, is_coset(xs, dims), u)
        if q == p:
            check_profile(a, rm_prime(xs, grid, p), k, p)
            if p == 3:
                check_class(a, k, p, ternary_class(xs, grid))
        if len(dims) == 1:
            expected, packed = cyclic(xs, q, p)
            require(a == expected, "cyclic Smith")
            require(cyclic(xs, q, p, reverse=True)[0] == a, "cyclic ties")
            check_class(a, k, p, packed, u)
        if dims == (4, 2) and k == 4 and is_coset(xs, dims):
            even = len({x % 2 for x, _ in xs}) == 1
            require(a == ((0, 2, 2, 4) if even else (0, 1, 3, 4)), "subgroup scale")
    log = 0
    while p**log < n:
        log += 1
    check_tables(table, n, p, u, log)
    return len(table)-1, count


def compression():
    rectangles = 0
    for w in range(1, 8):
        for h in range(1, w+1):
            for lengths in combinations_with_replacement(range(w+1), h):
                weights = sorted(i+j for i, n in enumerate(reversed(lengths)) for j in range(n))
                initial = sorted(t//w+t%w for t in range(len(weights)))
                require(all(x <= y for x, y in zip(weights, initial)), "rectangle")
                rectangles += 1
    # A down-set in [3]^3 is a nested triple of Ferrers diagrams.
    diagrams = list(combinations_with_replacement(range(4), 3))
    cubes = 0
    for layers in product(diagrams, repeat=3):
        if not all(a >= b >= c for a, b, c in zip(*layers)):
            continue
        degrees = sorted(i+j+k for i, layer in enumerate(layers)
                         for j, n in enumerate(reversed(layer)) for k in range(n))
        require(all(x <= y for x, y in zip(degrees, profile(len(degrees), 3))), "cube")
        cubes += 1
    require(cubes == 980, "ternary down-set coverage")
    print(f"compression: {rectangles} rectangle down-sets, {cubes} ternary cube down-sets")


def check_quadratic(xs, smith, rm):
    require(len(xs) == 36 and len(set(xs)) == 36, "section size")
    require(rm == (0,)+(1,)*6+(2,)*14+(3,)*14+(4,), "quadratic RM")
    require(smith == (0,)+(1,)*6+(2,)*14+(3,)*15, "quadratic Smith")
    require((sum(smith), sum(rm)) == (79, 80), "quadratic sums")


def quadratic():
    counts = [sum((x >> j & 3) == 3 for j in (0, 2, 4)) for x in range(64)]
    xs = [x for x, count in enumerate(counts) if count % 2 == 0]
    a = binary_smith([[(-1)**((x & y).bit_count()) for y in range(64)] for x in xs], 6)
    rm = rm_binary(xs, 6)
    check_profile(a, rm, len(xs), 2)
    check_quadratic(xs, a, rm)
    # c = a+b-2ab. Only the coefficient at ab fails divisibility by four.
    require(lift_failures(xs, 6) == [(0b110000, 0b001111)], "quadratic lift")
    require(not lift_failures(list(range(36)), 6), "initial segment lift")
    require(Counter(counts[x] for x in xs) == {0: 27, 2: 9}, "odd carry")
    for t in range(64):
        if t.bit_count() <= 3:
            require(sum(x & t == t for x in xs) % 2 == 0, "cubic parity")
    print(f"quadratic example: k={len(xs)}, Smith sum {sum(a)}, RM sum {sum(rm)}")
    return xs, a, rm


def odd_hulls():
    for p, m in [(3, 3), (5, 2), (7, 2)]:
        grid = list(product(range(p), repeat=m))
        if p == 3:
            xs = [x for x in grid if sum(x) <= 2]
            expected = 15
        else:
            xs = list(product(range(p-2), range(2)))
            expected = (p-2)**2
        other = sorted(set(grid)-set(xs))
        for side in (xs, other):
            require(p**(m-1) < len(side) <= p**m, "minimal hull size")
            linear = [t for t in grid if sum(t) <= 1]
            require(rm_prime(side, linear, p) == (0,)+(1,)*m, "full affine span")
        ring = Cyclotomic(p, p)
        mat = [[ring.roots[sum(t*s for t, s in zip(x, y)) % p] for y in grid] for x in xs]
        a = ring.smith(mat)
        rm = rm_prime(xs, grid, p)
        require(a == rm == tuple(sorted(map(sum, xs))), "odd down-set")
        require(sum(a) == expected and bound(len(xs), p)-sum(a) == (4 if p == 3 else 2),
                "odd hull defect")
        print(f"F{p}^{m} hull example: k={len(xs)}, Smith sum {sum(a)}, bound {bound(len(xs), p)}")


def distances():
    cases = 0
    for d in range(2, 8):
        n = 1 << d
        for t in range(1, n//2):
            gap = (d-1)*t-2*bound(t, 2)
            require(gap >= d-1, "cut gap")
        if d > 5:
            continue
        for t in range(n//4+1):
            xs = list(range(n-t))+list(range(n, n+t))
            # In dimension d+1 every d-flat is a fiber of a nonzero form.
            sizes = [sum((x & y).bit_count() % 2 for x in xs) for y in range(1, 2*n)]
            require(min(min(sizes), n-max(sizes)) == t, "nearest flat")
            w = [[(-1)**((x & y).bit_count()) for y in range(2*n)] for x in xs]
            gap = bound(n, 2)-sum(binary_smith(w, d+1))
            require(gap == (d-1)*t-2*bound(t, 2), "sharp distance")
            cases += 1
    print(f"sharp nearest-flat examples: {cases}")


def extra_checks():
    compression()
    xs, a, rm = quadratic()
    odd_hulls()
    distances()
    ring = Cyclotomic(3, 3)
    require(Cyclotomic(2, 2).roots == [(1,), (-1,)], "binary root")
    require(fourier((2, 2, 2), 2) == (255, 199), "binary cyclotomic cross-check")
    require(binary_class(0) and not binary_class(0b10111), "empty and independent")
    require(not binary_class(0xffff ^ 0b10111) and second_values[4, 12] == 1,
            "second hull obstruction")
    require(cyclic([], 8, 2) == ((), True) and ring.smith([]) == (), "empty spectrum")
    check_profile((), (), 0, 2)
    check_tables([(), (0,)], 1, 2, 1, 0)
    tests = [
        ("classification", lambda: check_class((0, 1, 1, 1), 4, 2, True)),
        ("classification", lambda: check_class((0, 1, 1), 3, 3, True)),
        ("Smith order", lambda: check_profile((0, 2, 1), (0, 1, 1), 3, 2)),
        ("individual bound", lambda: check_profile((0, 1, 2), (0, 1, 1), 3, 2)),
        ("complement", lambda: check_tables([(), (0,), (0,), (0, 2)], 2, 2, 1, 1)),
        ("classification", lambda: check_class((0, 1), 2, 2, True, 2)),
        ("nonintegral division", lambda: ring.divide((1, 0))),
        ("profile length", lambda: check_profile((0, 1), (0,), 2, 2)),
        ("RM order", lambda: check_profile((0, 1, 1), (0, 2, 1), 3, 3)),
        ("constant layer", lambda: check_profile((0, 0), (0, 1), 2, 2)),
        ("degree-one layer", lambda: check_profile((0, 1, 1), (0, 1, 2), 3, 3)),
        ("minor minima", lambda: check_tables([(), (0,), (0,), (1, 0)], 2, 2, 1, 1)),
        ("section size", lambda: check_quadratic(xs[:-1], a, rm)),
        ("quadratic Smith", lambda: check_quadratic(xs, rm, rm)),
        ("quadratic RM", lambda: check_quadratic(xs, a, a)),
        ("rank", lambda: ring.smith([[ring.zero]])),
        ("classification", lambda: check_class((0,), 1, 5, False)),
        ("individual bound", lambda: check_profile((0, 1, 3, 4), (0, 1, 3, 4), 4, 2)),
    ]
    for i, (label, test) in enumerate(tests):
        try:
            test()
        except AssertionError as exc:
            require(exc.args == (label,), f"mutation {i} failed for the wrong reason")
            continue
        raise AssertionError(f"mutation {i} escaped")
    print(f"negative tests: {len(tests)}/{len(tests)} rejected")


if __name__ == "__main__":
    results = []
    for m in range(1, 5):
        results.append((f"F2^{m}", *binary(m)))
    for shape, prime in [((3,), 3), ((3, 3), 3), ((4,), 2), ((8,), 2), ((9,), 3), ((4, 2), 2)]:
        results.append((str(shape), *fourier(shape, prime)))
    for name, total, count in results:
        print(f"{name}: {total} subsets, {count} extremal")
    totals = tuple(map(sum, zip(*(row[1:] for row in results))))
    require(totals == (67362, 8042), "enumeration totals")
    print(f"total: {totals[0]} subsets, {totals[1]} extremal")
    extra_checks()
    print("PASS")
