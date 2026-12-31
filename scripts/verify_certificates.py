"""Exact finite checks. No third-party modules and no precomputed spectra."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, inf, prod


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

    def diagonalize(self, rows, width, through=None):
        # Pivot in the first width columns. Track the original basis columns.
        # Any extra columns are right sides for a lattice membership test.
        a = [list(r) for r in rows]
        # Each common division costs one pi-adic digit. Keep at least
        # through+1 digits initially, reducing unit operations modulo p^b.
        if through is not None:
            modulus = self.p**(through//self.e+1)
        ids = list(range(width))
        basis = []
        out = []
        v = 0
        while a:
            pivot = next(((i, j) for i, r in enumerate(a)
                          for j, x in enumerate(r[:len(ids)]) if x[0] % self.p), None)
            if pivot is None:
                if v == through:
                    break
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
                    if through is not None:
                        b[:] = [tuple(t % modulus for t in x) for x in b]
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


@cache
def fixed_profile(p, h, k):
    weights = [0]+[1]*h
    for i in range(p**h):
        if len(weights) == k:
            break
        d = digits(i, p)
        if d >= 2:
            weights.append(d)
    return tuple(sorted(weights))


def check_fixed(a, rm, p, h):
    cap = fixed_profile(p, h, len(a))
    require(rm.count(1) == h, "affine rank")
    require(all(x <= y for x, y in zip(rm, cap)), "fixed dimension")
    require(tuple(t for t in a if t <= p) == tuple(t for t in rm if t <= p),
            "early layers")


def check_maxima(observed, p, m):
    targets = {(h, k): sum(fixed_profile(p, h, k))
               for h in range(m+1) for k in range(h+1, p**h+1)}
    require(observed == targets, "fixed maxima")
    return len(targets)


def larger_gap(m, k):
    l = (k-1).bit_length()
    if m < l+1 or k < l+2:
        return inf
    if k == (1 << (l-1))+1:
        return l-2
    return (k-1).bit_count()-1


def second_value(m, k):
    if k == 0:
        return inf
    l = (k-1).bit_length()
    return min(second_value(l, (1 << l)-k), larger_gap(m, k))


def check_second(m, k, actual):
    require(actual == second_value(m, k), "second value")


def binary(m):
    n = 1 << m
    w = [[(-1)**((x & y).bit_count()) for y in range(n)] for x in range(n)]
    table = [()]
    count = 0
    observed = [inf]*(n+1)
    larger = observed.copy()
    maxima = {}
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
        check_fixed(a, rm, 2, rank)
        maxima[rank, k] = max(maxima.get((rank, k), 0), sum(a))
        if rank > (k-1).bit_length():
            larger[k] = min(larger[k], bound(k, 2)-sum(a))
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
    groups = check_maxima(maxima, 2, m)
    for k in range(n+1):
        check_second(m, k, observed[k])
        if k:
            require(larger[k] == larger_gap(m, k), "larger hull")
    print(f"F2^{m}: {groups} fixed maxima, {n+1} second values")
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
    maxima = {}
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
            rm = rm_prime(xs, grid, p)
            check_profile(a, rm, k, p)
            # Generate the translated span by adjoining each difference.
            origin = xs[0]
            span = {(0,)*len(dims)}
            h = 0
            for x in xs:
                delta = tuple((b-c) % p for b, c in zip(x, origin))
                if delta not in span:
                    h += 1
                    span = {tuple((b+i*c) % p for b, c in zip(y, delta))
                            for y in span for i in range(p)}
            check_fixed(a, rm, p, h)
            maxima[h, k] = max(maxima.get((h, k), 0), sum(a))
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
    if q == p:
        groups = check_maxima(maxima, p, len(dims))
        print(f"F{p}^{len(dims)} (cyclotomic): {groups} fixed maxima")
    log = 0
    while p**log < n:
        log += 1
    check_tables(table, n, p, u, log)
    return len(table)-1, count


def rank_shadows():
    families = 0
    for p, h in [(2, 5), (3, 3), (4, 3), (5, 2)]:
        grid = list(product(range(p), repeat=h))
        lower = [grid[0]]
        for d in range(1, h*(p-1)+1):
            rank = [x for x in grid if sum(x) == d]
            masks = [sum(1 << i for i, y in enumerate(lower)
                         if all(a <= b for a, b in zip(y, x))) for x in rank]
            initial = 0
            for size in range(len(rank)+1):
                if size:
                    initial |= masks[size-1]
                require(initial == (1 << initial.bit_count())-1, "initial shadow")
                for chosen in combinations(masks, size):
                    shadow = 0
                    for mask in chosen:
                        shadow |= mask
                    require(shadow.bit_count() >= initial.bit_count(), "shadow minimum")
                    families += 1
            lower = rank
    print(f"rank shadows: {families} families")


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
        if degrees:
            cap = fixed_profile(3, degrees.count(1), len(degrees))
            require(all(x <= y for x, y in zip(degrees, cap)), "fixed cube")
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
    check_fixed(a, rm, 2, 6)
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
        check_fixed(a, rm, p, m)
        require(a == rm == tuple(sorted(map(sum, xs))), "odd down-set")
        require(sum(a) == expected and bound(len(xs), p)-sum(a) == (4 if p == 3 else 2),
                "odd hull defect")
        print(f"F{p}^{m} hull example: k={len(xs)}, Smith sum {sum(a)}, bound {bound(len(xs), p)}")


def check_odd_second(value, p, d, swap, parallel):
    second = bound(p**d, p)-d*(p-1)+1
    require(value <= second, "odd gap")
    require((value == second) == (swap or parallel), "odd equality")


def odd_second(p, d, expected):
    # In dimension d+1 every nonflat contains an ordered affine basis.
    m, k = d+1, p**d
    grid = list(product(range(p), repeat=m))
    ids = {x: i for i, x in enumerate(grid)}
    n = len(grid)
    dot = [[sum(a*b for a, b in zip(x, y)) % p for y in grid] for x in grid]
    diff = [[ids[tuple((a-b) % p for a, b in zip(x, y))] for y in grid] for x in grid]
    units = tuple(p**j for j in range(m))
    frame = frozenset((0, *units))
    # Index each invertible map by the ordered preimages of the units.
    linear = {}
    for rows in permutations(dot[1:], m):
        image = tuple(ids[y] for y in zip(*rows))
        if len(set(image)) == n:
            linear[tuple(image.index(i) for i in units)] = image
    require(len(linear) == prod(n-p**i for i in range(m)), "linear group")
    planes = {frozenset(i for i, x in enumerate(row) if x == c)
              for row in dot[1:] for c in range(p)}
    require(len(planes) == p*(n-1)//(p-1), "hyperplanes")
    ring = Cyclotomic(p, p)
    table = [[ring.roots[x] for x in row] for row in dot]

    def measure(s):
        order = sorted(s)
        smith = ring.smith([table[i] for i in order])
        rm = rm_prime([grid[i] for i in order], grid, p)
        check_profile(smith, rm, k, p)
        return sum(smith)

    top = measure(next(iter(planes)))
    require(top == bound(k, p), "flat value")
    counts = Counter({top: len(planes)})
    seen = set()
    swaps = exceptional = 0
    for tail in combinations(sorted(set(range(n))-frame), k-m-1):
        s = frame.union(tail)
        if s in seen:
            continue
        # Each ordered basis gives exactly one normalization. Those
        # returning s count its stabilizer in the full affine group.
        orbit = set()
        stabilizer = 0
        for origin in s:
            shifted = [diff[i][origin] for i in s if i != origin]
            for basis in permutations(shifted, m):
                transform = linear.get(basis)
                if transform is None:
                    continue
                normalized = frozenset((0, *(transform[i] for i in shifted)))
                orbit.add(normalized)
                stabilizer += normalized == s
        require(seen.isdisjoint(orbit) and s in orbit, "normalized orbit")
        seen.update(orbit)
        weight, rem = divmod(n*len(linear), stabilizer)
        require(rem == 0, "orbit size")
        value = measure(s)
        swap = any(len(s & plane) == k-1 for plane in planes)
        # In F3^3 a nonzero translation period partitions nine points
        # into three parallel lines. The frame excludes coplanarity.
        parallel = (p, d) == (3, 2) and any(
            all(diff[i][v] in s for i in s) for v in range(1, n))
        check_odd_second(value, p, d, swap, parallel)
        counts[value] += weight
        swaps += weight*swap
        exceptional += weight*parallel
    require(len(seen) == comb(n-m-1, k-m-1) and sum(counts.values()) == comb(n, k),
            "odd coverage")
    second = sorted(counts)[-2]
    require(second == top-d*(p-1)+1 and counts[second] == swaps+exceptional,
            "odd second count")
    require((swaps, exceptional) == expected, "odd split")
    print(f"odd F{p}^{m} k={k}: value {second}, {counts[second]} sets "
          f"({swaps} swaps, {exceptional} exceptional)")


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


def check_ternary(size, smith, rm):
    require(size == 261, "ternary size")
    require(rm == (1, 7, 27, 71, 140), "ternary RM")
    require(smith == (1, 7, 27, 71, 141), "ternary Smith")


def ternary_section():
    grid = list(product(range(3), repeat=6))
    xs = [x for x in grid if sum(x[j]*x[j+1] for j in (0, 2, 4)) % 3 == 0]
    ring = Cyclotomic(3, 3)
    rows = [[ring.roots[sum(a*b for a, b in zip(x, y)) % 3] for y in grid] for x in xs]
    smith, _ = ring.diagonalize(rows, len(grid), through=4)
    rm = rm_prime(xs, [b for b in grid if sum(b) <= 4], 3)
    def cumulative(seq):
        return tuple(sum(d <= t for d in seq) for t in range(5))
    a, b = cumulative(smith), cumulative(rm)
    check_ternary(len(xs), a, b)
    print(f"ternary quadric: {len(xs)} points, Smith {a}, RM {b}")
    return a, b


def pairing(p):
    # Compress the six independent coordinates by their integer products.
    # Tabulate the multiplicity and first moment of c in each residue.
    freq = Counter(x*y for x in range(p) for y in range(p))
    counts, sums = [0]*p, [0]*p
    for c, n in freq.items():
        counts[c % p] += n
        sums[c % p] += c*n
    total = 0
    for a, na in freq.items():
        for b, nb in freq.items():
            r = (-a-b) % p
            carry_sum = ((a+b)*counts[r]+sums[r])//p
            total += na*nb*pow(a, p-2, p)*carry_sum
    return total % p


def check_pairing(value):
    require(value == 1, "carry pairing")


def integer_index(rows):
    # Euclidean row operations on generators of a full-rank Z-lattice.
    index = 1
    for j in range(len(rows[0])):
        i = next(i for i, r in enumerate(rows) if r[j])
        pivot = rows.pop(i)
        for i, row in enumerate(rows):
            while row[j]:
                q = pivot[j]//row[j]
                pivot, row = row, [a-q*b for a, b in zip(pivot, row)]
            rows[i] = row
        index *= abs(pivot[j])
    return index


def check_hadamard(k, index, coset):
    require(index <= k**k, "Hadamard bound")
    require((index == k**k) == coset, "Hadamard equality")


def exponent_six(dims):
    # In the basis (1,z), z^2=z-1. Include both chi and z*chi.
    roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    grid = list(product(*(range(d) for d in dims)))
    generators = [[roots[(shift+sum(a*b*(6//d) for a, b, d in zip(x, y, dims))) % 6]
                   for x in grid] for y in grid for shift in (0, 1)]
    equal = 0
    total = (1 << len(grid))-1
    for mask in range(1, total+1):
        ids = list(points(mask))
        index = integer_index([[v for i in ids for v in g[i]] for g in generators])
        coset = is_coset([grid[i] for i in ids], dims)
        check_hadamard(len(ids), index, coset)
        equal += coset
    print(f"Hadamard {dims}: {total} nonempty sets, {equal} cosets")
    return total, equal


def recurrence_checks():
    # Compare the larger-hull branch with all feasible fixed dimensions,
    # including the exceptional k and the first infeasible sizes.
    count = 0
    for m in range(1, 11):
        for k in range(1, (1 << m)+1):
            l = (k-1).bit_length()
            loss = min((bound(k, 2)-sum(fixed_profile(2, h, k))
                        for h in range(l+1, min(m, k-1)+1)), default=inf)
            require(loss == larger_gap(m, k), "closed branch")
            if k >= 4 and k & (k-1) == 0 and l < m:
                check_second(m, k, l-1)
            count += 1
    print(f"closed branch: {count} sizes through dimension 10")
    # The first feasible exceptional size lies outside the exhaustive tables.
    # Build the witness directly from its points, without the profile routine.
    for l in range(4, 7):
        n = 1 << (l-1)
        xs = list(range(n-1))+[n, 2*n]
        w = [[(-1)**((x & y).bit_count()) for y in range(4*n)] for x in xs]
        smith = binary_smith(w, l+1)
        rm = rm_binary(xs, l+1)
        require(smith == rm == fixed_profile(2, l+1, n+1), "exceptional spectrum")
        require(bound(n+1, 2)-sum(smith) == larger_gap(l+1, n+1) == l-2,
                "exceptional gap")
    print("exceptional larger-hull witnesses: 9, 17, 33 points")


def extra_checks():
    compression()
    rank_shadows()
    xs, a, rm = quadratic()
    sa, rb = ternary_section()
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    for p in primes:
        check_pairing(pairing(p))
    print(f"carry pairing: {len(primes)} primes through 31, all 1")
    require(exponent_six((6,)) == (63, 12), "cyclic six")
    exponent_six((2, 6))
    recurrence_checks()
    odd_hulls()
    odd_second(3, 1, (72, 0))
    odd_second(5, 1, (3000, 0))
    odd_second(3, 2, (6318, 936))
    distances()
    ring = Cyclotomic(3, 3)
    require(Cyclotomic(2, 2).roots == [(1,), (-1,)], "binary root")
    require(fourier((2, 2, 2), 2) == (255, 199), "binary cyclotomic cross-check")
    require(binary_class(0) and not binary_class(0b10111), "empty and independent")
    require(not binary_class(0xffff ^ 0b10111) and second_value(4, 12) == 1,
            "second hull obstruction")
    require(cyclic([], 8, 2) == ((), True) and ring.smith([]) == (), "empty spectrum")
    check_profile((), (), 0, 2)
    check_tables([(), (0,)], 1, 2, 1, 0)
    # Pass the unrestricted digit bound but violate the fixed one.
    bad_fixed = (0, 1, 1, 1, 1, 1, 2, 3)
    check_profile(bad_fixed, bad_fixed, 8, 2)
    tests = [
        ("odd gap", lambda: check_odd_second(16, 3, 2, False, False)),
        ("odd equality", lambda: check_odd_second(15, 3, 2, False, False)),
        ("odd equality", lambda: check_odd_second(14, 3, 2, True, False)),
        ("odd equality", lambda: check_odd_second(14, 3, 2, False, True)),
        ("fixed dimension", lambda: check_fixed(bad_fixed, bad_fixed, 2, 5)),
        ("early layers", lambda: check_fixed((0, 1, 1, 2, 2, 2, 2), (0, 1, 1, 2, 2, 2, 3), 3, 2)),
        ("fixed maxima", lambda: check_maxima({}, 2, 1)),
        ("second value", lambda: check_second(5, 9, 0)),
        ("second value", lambda: check_second(3, 8, 2)),
        ("ternary size", lambda: check_ternary(260, sa, rb)),
        ("ternary Smith", lambda: check_ternary(261, rb, rb)),
        ("ternary RM", lambda: check_ternary(261, sa, sa)),
        ("carry pairing", lambda: check_pairing(0)),
        ("Hadamard bound", lambda: check_hadamard(2, 5, False)),
        ("Hadamard equality", lambda: check_hadamard(2, 4, False)),
        ("Hadamard equality", lambda: check_hadamard(2, 3, True)),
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
