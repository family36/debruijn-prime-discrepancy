"""Re-encode each JSON certificate in memory and compare the supplied bytes."""
from hashlib import sha256
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "certs"
PRIMES = (547, 757, 1093, 3851, 4561, 797161)
OUTPUT = HERE / "packed"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pack(p):
    raw = (INPUT / f"cert_{p}.json").read_bytes()
    data = json.loads(raw)
    d, t = data["pi"], data["times"]
    m = len(t)
    require(data["p"] == p and len(d) == p and m > 0, "incorrect dimensions")
    inverse = [None] * p
    c = [0]
    for i, x in enumerate(d):
        require(type(x) is int and 0 <= x < p and inverse[x] is None, "invalid pi")
        inverse[x] = i
        c.append((3*c[-1] - 2*x) % p)
    require(c[p] == 0, "offset does not close")
    require(all(type(u) is int and 0 <= u < p-3 for u in t), "invalid times")

    # Enumerate each orbit from the representative specified by the edge order.
    a = [(d[u+1] - c[u]) % p for u in t]
    r = [a[0]] + [(d[u] - c[u+3]) % p for u in t]
    j, e = [None] * p, [None] * p
    for i, x in enumerate(r):
        y, k = x, 0
        while True:
            require(j[y] is None, "overlapping orbits")
            j[y], e[y] = i, k
            y, k = (3*y) % p, k+1
            if y == x:
                break
    require(None not in j, "missing orbit")
    require(all(j[x] <= i for i, x in enumerate(a)), "edge order not rooted")
    require(all(x == pow(3, e[x], p)*r[j[x]] % p for x in range(p)), "orbit error")

    # Each number is three printable ASCII bytes (big-endian radix 94).
    # No separators, BOM, or line endings. The largest prime is below 94^3.
    buf = bytearray()
    for column in (d, inverse, c, t, j, e):
        for x in column:
            require(0 <= x < 94**3, "out of encoding range")
            hi, lo = divmod(x, 94)
            buf.extend((33 + hi//94, 33 + hi%94, 33 + lo))
    require(len(buf) == 3*(5*p + 1 + m), "unexpected packed length")
    return bytes(buf)


if __name__ == "__main__":
    for prime in PRIMES:
        buf = pack(prime)
        require((OUTPUT / f"{prime}.txt").read_bytes() == buf, f"table mismatch at {prime}")
        print(f"p={prime} bytes={len(buf)} packedSHA256={sha256(buf).hexdigest()}")
