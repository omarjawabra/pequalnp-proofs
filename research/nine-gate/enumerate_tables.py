"""Numerical cross-check for ResidualOutputs.lean. Expand input symmetries before counting."""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import json

FULL = (1 << 7) - 1
MASK = (1 << 20) - 1
DOMAIN = (1 << 80) - 1
PINS = [sum(1 << (4*r+c) for r in range(5) for c in range(4)
            if r == pin or 5+c == pin) for pin in (0, 1, 2, 3, 5, 6, 7)]
SIGNS = [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


@lru_cache(None)
def pool(mask, p, q):
    size = mask.bit_count() + p + q
    if not size:
        return set(), set()
    if size == 1:
        if mask:
            x = PINS[mask.bit_length()-1] * (DOMAIN // MASK)
        elif p:
            x = (MASK << 40) | (MASK << 60)
        else:
            x = (MASK << 20) | (MASK << 60)
        return {x}, {x ^ DOMAIN}
    plain, signed = set(), set()
    for m, a, b in product(subsets(mask), range(p+1), range(q+1)):
        left, right = (m, a, b), (mask ^ m, p-a, q-b)
        # AND and OR commute. Equal halves still have to be combined.
        if not (m or a or b) or left > right:
            continue
        l, r = pool(*left), pool(*right)
        for target, xs, ys in ((plain,l[0],r[0]), (signed,l[1],r[0]), (signed,l[0],r[1])):
            for x, y in product(xs, ys):
                target.add(x & y)
                target.add(x | y)
    signed.update(x ^ DOMAIN for x in plain)
    return plain, signed


def use_one(x, y):
    x &= MASK
    return (x & (y >> 40)) | ((MASK ^ x) & y)


def use_two(x, y, z):
    x &= MASK
    y = use_one(x, y)
    a, b = MASK ^ x, MASK ^ y
    return (a & b & z) | (a & y & (z >> 20)) | (x & b & (z >> 40)) | (x & y & (z >> 60))


def initial(mask, available):
    """Pick the lowest available pins of each type for a fixed subset size."""
    for side in (15, 112):
        taken = mask & side
        rest = (available ^ mask) & side
        if rest and taken > (rest & -rest):
            return False
    return True


def expand(words):
    # Adjacent transpositions generate S4 on the explicit rows and S3 on
    # the explicit columns. The last row and column are implicit and fixed.
    found = set(words)
    queue = list(found)
    while queue:
        z = queue.pop()
        for mask, shift in ((15,4),(240,4),(3840,4),(0x11111,1),(0x22222,1)):
            delta = (z ^ (z >> shift)) & mask
            other = z ^ delta ^ (delta << shift)
            if other not in found:
                found.add(other)
                queue.append(other)
    return found


def single(p):
    for u in subsets(FULL):
        if not u or not initial(u, FULL):
            continue
        for a, b, _ in SIGNS[:3]:
            for x, y in product(pool(u,0,0)[a], pool(FULL ^ u,p,0)[b]):
                yield use_one(x, y)


def double(p):
    for u in subsets(FULL):
        if not u or not initial(u, FULL):
            continue
        for v in subsets(FULL ^ u):
            if (not v and not p) or not initial(v, FULL ^ u):
                continue
            w = FULL ^ u ^ v
            for a, b, c in SIGNS:
                for x, y, z in product(pool(u,0,0)[a], pool(v,p,0)[b], pool(w,2-p,2)[c]):
                    yield use_two(x, y, z)


def distinct(z):
    return len({(z >> (4*i)) & 15 for i in range(5)}) == 5 and \
        len({(z >> j) & 0x11111 for j in range(4)}) == 4


PERMS = [[sum(((r >> old) & 1) << new for new, old in enumerate(order))
          for r in range(16)] for order in permutations(range(4))]


def canonical(z):
    rows = [(z >> (4*i)) & 15 for i in range(5)]
    return min(sum(r << (4*i) for i, r in enumerate(sorted(perm[row] for row in rows)))
               for perm in PERMS)


if __name__ == '__main__':
    assert len(pool(3,1,0)[1]) == 34 and len(pool(3,2,0)[1]) == 45
    assert pool(0,2,0)[1] == {0, DOMAIN, DOMAIN ^ next(iter(pool(0,1,0)[0]))}
    outputs = set()
    report = {}
    def record(name, words):
        words = expand({x & MASK for x in words})
        pool.cache_clear()
        outputs.update(words)
        selected = {z for z in words if distinct(z)}
        representatives = sorted({canonical(z) for z in selected})
        print(name, len(words), len(selected), len(representatives), flush=True)
        report[name] = dict(tables=len(words), distinct=len(selected), representatives=representatives)
    record('plain', pool(FULL,0,0)[0] | pool(FULL,0,0)[1])
    for p in (2,3):
        record(f'single-{p}', single(p))
    for p in (0,1,2):
        record(f'double-{p}', double(p))
    record('union', outputs)
    Path(__file__).with_name('tables.json').write_text(json.dumps(report, indent=2)+'\n')
