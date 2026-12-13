"""Independent integer scan of A402918. Uses only the standard library."""
from collections import Counter, defaultdict
from pathlib import Path
import json
import hashlib

ROOT = Path(__file__).resolve().parent
LIMIT = 240


def trace(k):
    x = y = step = 0
    dx, dy = 1, 0
    while step < 4 * k:
        length = step % k + 1
        nx, ny = x + length * dx, y + length * dy
        yield x, y, nx, ny
        x, y, dx, dy = nx, ny, -dy, dx
        step += 1
        if (step % k, x, y, dx, dy) == (0, 0, 0, 1, 0):
            return
    raise ArithmeticError(f"no closure at order {k}")


def crossings(edges):
    # Crossing x from right to left adds this signed jump on every spanned row.
    rows = defaultdict(lambda: defaultdict(int))
    for x, y, u, v in edges:
        if x == u:
            for j in range(min(y, v), max(y, v)):
                rows[j][x] += 1 if v > y else -1
    return rows


def rotate(box, turn):
    a, b, c, d = box
    x, y = turn(a, c)
    u, v = turn(b, d)
    return min(x, u), max(x, u), min(y, v), max(y, v)


def copies(box, turn, count):
    for _ in range(count):
        yield box
        box = rotate(box, turn)


def tiles(m, r):
    h = 2*m
    extra = []
    if r == 1:
        turn = lambda x, y: (h+1-y, x-h)
        middle = (0, 2*h+1, -h, h+1)
        wing = (-h, 0, -h, h)
    elif r == 2:
        turn = lambda x, y: (h+1-x, h+2-y)
        middle = (0, h+1, -h, 2*h+2)
        wing = (-h, 0, -h, h)
    else:
        # Undo the translation used in the paper so trace always starts at (0,0).
        turn = lambda x, y: (y-h-2, h+2-x)
        middle = (-h-1, h+1, 1, 2*h+3)
        wing = (-h, h+1, -h, 1)
        if h:
            extra.extend(copies((2, h+1, 2, h+2), turn, 4))
    rounds = 2 if r == 2 else 4
    for s in range(0, h, 2):
        for layer in ((-s, s+1, -s, s), (0, s+1, s, s+2)):
            extra.extend(copies(layer, turn, rounds))
    return [middle, *copies(wing, turn, rounds)], extra


def rectangles(boxes):
    for a, b, c, d in boxes:
        yield b, c, b, d
        yield a, d, a, c


def histogram(k, edges, core, extra):
    actual = crossings(edges)
    model = crossings(rectangles(core+extra))
    base = crossings(rectangles(core))
    hist = Counter()
    for y in actual.keys() | model.keys() | base.keys():
        row, expected, inside = actual[y], model[y], base[y]
        last = None
        winding = support = 0
        for x in sorted(row.keys() | expected.keys() | inside.keys(), reverse=True):
            if row[x] != expected[x]:
                raise ArithmeticError(("winding jump", k, x, y, row[x], expected[x]))
            if winding:
                hist[winding] += last-x
            winding += row[x]
            support += inside[x]
            if winding < 0 or support != int(winding != 0):
                raise ArithmeticError(("support", k, x-1, y, winding, support))
            last = x
        if winding or support:
            raise ArithmeticError(("unbounded row", k, y))
    return hist


def formula(n):
    numer, denom = {
        1: (16*n*n-24*n+11, 3),
        2: (28*n*n-82*n+70, 9),
        0: (16*n*n-56*n+48, 3),
    }[n % 3]
    q, rem = divmod(numer, denom)
    if rem:
        raise ArithmeticError(("non-integral", n))
    return q


def check():
    published_count = 46
    published_sha256 = "1acd1b4f45c6644e6fcddb7c124527c47fb73bb8714662142731668d78b426ad"
    numerator = (0, 1, 2, 8, 54, 34, 72, 41, 20, 16)
    values = [0]
    samples = {}
    for k in range(1, 4*LIMIT//3+2):
        if k % 4 == 0:
            continue
        n = len(values)
        if n > LIMIT:
            break
        m, r = divmod(k, 4)
        edges = list(trace(k))
        if n != 3*m+r or len(edges) != k*(2 if r == 2 else 4):
            raise ArithmeticError(("rank or period", k, n))
        hist = histogram(k, edges, *tiles(m, r))
        value = sum(hist.values())
        values.append(value)
        if value != formula(n):
            raise ArithmeticError(("term", n, k, value))
        coefficient = sum(c*values[n-j] for c, j in ((1, 0), (-3, 3), (3, 6), (-1, 9)) if n >= j)
        if coefficient != (numerator[n] if n < len(numerator) else 0):
            raise ArithmeticError(("generating function", n, coefficient))
        if n <= 6 or n == LIMIT:
            samples[n] = dict(k=k, steps=len(edges), cells=value, max_winding=max(hist),
                              with_multiplicity=sum(w*c for w, c in hist.items()))
    if len(values) != LIMIT+1:
        raise ArithmeticError("incomplete scan")
    prefix = ",".join(map(str, values[1:published_count+1])).encode("ascii")
    if hashlib.sha256(prefix).hexdigest() != published_sha256:
        raise ArithmeticError("First 46 terms differ from OEIS A402918, revision 11")
    result = dict(checked_terms=LIMIT, oeis_revision=11, published_terms=published_count,
                  checked="closure, signed winding jumps, support, closed form, GF convolution",
                  examples=samples, values=values[1:])
    (ROOT / "walk-check.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(f"Verified n = 1..{LIMIT} including {published_count} published terms.")
    print(samples)


if __name__ == "__main__":
    check()
