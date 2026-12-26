"""Check the 21 words and six raw certificates independently of the packers and Lean."""

import json
from math import isqrt

import numpy as np

from integrity import BASE, check_inputs, require

CERTS = BASE / "certs"


def factor(n):
    result = []
    for f in range(2, isqrt(n) + 1):
        if f * f > n:
            break
        while n % f == 0:
            result.append(f)
            n //= f
    if n > 1:
        result.append(n)
    return result


def word(p, raw):
    n = p**3
    require(raw.dtype.kind in "ui" and raw.shape == (n,) and 0 <= raw.min() and raw.max() < p,
            (p, "malformed word"))
    w = raw.astype(np.int64)
    require((np.bincount(w, minlength=p) == p*p).all(), (p, "counts"))
    extended = np.concatenate((w, w[:2]))
    keys = (p * extended[:-2] + extended[1:-1]) * p + extended[2:]
    require((np.bincount(keys, minlength=n) == 1).all(), (p, "cyclic triples"))

    # Compare every pair at every prefix, including both endpoints.
    # Equal totals make the largest cyclic count difference the prefix range.
    # Here n <= 73^3 and every count lies in [0, 73^2].
    prefix = np.zeros((p, n+1), dtype=np.int32)
    for a in range(p):
        np.cumsum(w == a, dtype=np.int32, out=prefix[a, 1:])
    discrepancy = 0
    for a in range(p):
        for b in range(a):
            gap = prefix[a] - prefix[b]
            discrepancy = max(discrepancy, int(gap.max()) - int(gap.min()))
    require(discrepancy == 3, (p, "discrepancy", discrepancy))
    print(f"word p={p} windows={n} pairs={p*(p-1)//2} prefixes={n+1} D={discrepancy}")
    return n


def unique_object(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate JSON keys")
    return fields


def certificate(p, z):
    require(type(z) is dict and set(z) == {"p", "pi", "times"} and
            type(z["p"]) is int and z["p"] == p, (p, "fields"))
    d, times = z["pi"], z["times"]
    require(type(d) is list and type(times) is list and times and
            all(type(x) is int for row in (d, times) for x in row), (p, "types"))
    require(len(d) == p and set(d) == set(range(p)), (p, "permutation"))
    c = [0]
    for x in d:
        c.append((3*c[-1] - 2*x) % p)
    require(c[-1] == 0, (p, "closure"))
    ell = next(i for i in range(1, 16) if pow(3, i, p) == 1)
    m, rem = divmod(p-1, ell)
    require(rem == 0 and len(times) == m, (p, "edge count"))
    # In F_p^*, x^ell = 1 has precisely the ell powers of 3 as roots.
    # Thus y^ell labels its coset uniquely, with a separate label for 0.
    graph = {0: []}
    ratios = [0, -pow(2, -1, p), -1, -pow(2, -1, p), -pow(3, -1, p)]

    def block(a, x, k):
        return [(a + 2*(a-x)*r) % p for r in ratios[:k]]

    for t in times:
        require(0 <= t <= p-4, (p, "time"))
        x, a = d[t:t+2]
        require(a != x and x != d[t+3], (p, t, "loop"))
        left = block(a, x, 5)
        right = block(x, d[t+3], 2)
        require(left[-2:] == right, (p, t, "pair"))
        require(sorted(left) == sorted(d[t:t+3] + right), (p, t, "multiset"))
        u, v = pow(a-c[t], ell, p), pow(x-c[t+3], ell, p)
        graph.setdefault(u, []).append(v)
        graph.setdefault(v, []).append(u)
    seen, stack = {0}, [0]
    while stack:
        for v in graph[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    require(len(seen) == len(graph) == m+1, (p, "connectivity"))
    print(f"certificate p={p} order={ell} c_p={c[-1]} edges={len(times)} reached={len(seen)}/{m+1}")
    return len(times)


def main():
    check_inputs()
    raw = json.loads((CERTS / "finite.json").read_bytes())
    expected = raw["factors_of_3_pow_i_minus_1"]
    require(len(expected) == 15, "factor table")
    exceptional = set()
    for i in range(1, 16):
        factors = factor(3**i - 1)
        require(factors == expected[i-1], (i, "factorization"))
        exceptional.update(p for p in factors if p > 73)
        print(f"3^{i}-1={3**i-1} factors={factors}")
    cert_files = {f.name for f in CERTS.glob("cert_*.json")}
    require(cert_files == {f"cert_{p}.json" for p in exceptional}, "exceptional coverage")
    primes = [p for p in range(2, 74) if factor(p) == [p]]
    sequences = {f.name for f in (CERTS / "small").glob("seq_*.npy")}
    require(sequences == {f"seq_{p}.npy" for p in primes if p > 3}, "small coverage")
    require(set(raw["words"]) == {"2", "3"}, "digit strings")
    edges = 0
    for p in sorted(exceptional):
        z = json.loads((CERTS / f"cert_{p}.json").read_bytes(), object_pairs_hook=unique_object)
        edges += certificate(p, z)
    windows = 0
    for p in primes:
        if p <= 3:
            w = np.array(list(map(int, raw["words"][str(p)])))
        else:
            w = np.load(CERTS / f"small/seq_{p}.npy", allow_pickle=False)
        windows += word(p, w)
    print(f"PASS {len(primes)} words, {windows} cyclic windows, {len(exceptional)} certificates, {edges} edges")


if __name__ == "__main__":
    main()
