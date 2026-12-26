"""Re-encode the 17 words in memory and compare the supplied bytes."""

import argparse
from hashlib import sha256
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73)


def pack(p):
    name = SOURCE / f"certs/small/seq_{p}.npy"
    n = p**3
    w = np.load(name, allow_pickle=False)
    if w.shape != (n,) or w.dtype.kind not in "iu" or w.min() < 0 or w.max() >= p:
        raise ValueError(f"malformed sequence {name}")
    w = w.astype(np.int64)
    triples = (w * p + np.roll(w, -1)) * p + np.roll(w, -2)
    inv = np.full(n, -1, dtype=np.int64)
    inv[triples] = np.arange(n)
    if inv.min() < 0:
        raise ValueError(f"missing window in {name}")

    # An increase in N_a - N_b requires an occurrence of a. Include t=0.
    pos = [np.flatnonzero(w == a) for a in range(p)]
    v = np.zeros((p, p), dtype=np.int64)
    for a, x in enumerate(pos):
        k = np.arange(1, x.size + 1)
        for b, y in enumerate(pos):
            v[a, b] = max(0, (k - np.searchsorted(y, x, side="right")).max())
    if (v + v.T).max() != 3 or np.diag(v).any():
        raise ValueError(f"invalid prefix widths in {name}")

    # One digit per symbol, one per bound, three per inverse, big-endian.
    digits = np.stack((inv // 94**2, inv // 94 % 94, inv % 94), axis=1)
    data = np.concatenate((w, v.ravel(), digits.ravel()))
    if data.min() < 0 or data.max() >= 94:
        raise ValueError("a value is outside radix 94")
    return (data + 33).astype(np.uint8).tobytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="always enabled")
    parser.add_argument("primes", nargs="*", type=int)
    args = parser.parse_args()
    for prime in args.primes or PRIMES:
        if prime not in PRIMES:
            parser.error(f"unsupported prime {prime}")
        path = HERE / f"packed/word{prime}.txt"
        buf = pack(prime)
        if buf != path.read_bytes():
            raise ValueError(f"data mismatch in {path}")
        print(f"p={prime} packed bytes={len(buf)} SHA256={sha256(buf).hexdigest()}")
