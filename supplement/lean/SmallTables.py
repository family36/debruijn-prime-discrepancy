"""Rebuild the explicit small-word certificates, using Python and NumPy.

    python -B lean/SmallTables.py 2 3 5
    python -B lean/SmallTables.py 7
    python -B lean/SmallTables.py --check 2 3 5 7

The output is Lean source for the explicit instances. No code generation
is required for compilation. All table entries used by the proofs are
checked in Lean by decide +kernel, independent of the generator.
"""

import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent


def read_word(p):
    if p in (2, 3):
        text = json.loads((SOURCE / "certs/finite.json").read_bytes())["words"][str(p)]
        w = list(map(int, text))
    else:
        import numpy as np

        path = SOURCE / f"certs/small/seq_{p}.npy"
        w = np.load(path, allow_pickle=False).tolist()
    if len(w) != p**3 or any(type(x) is not int or not 0 <= x < p for x in w):
        raise ValueError(f"invalid word for p={p}")
    return w


def certificates(p, w):
    n = len(w)
    bits = (n - 1).bit_length()
    inv = heights = 0
    seen = set()
    for i in range(n):
        triple = (w[i] * p + w[(i + 1) % n]) * p + w[(i + 2) % n]
        if triple in seen:
            raise ValueError(f"duplicate window at {i}")
        seen.add(triple)
        inv |= i << (bits * triple)
    for a in range(p):
        for b in range(p):
            delta = [0]
            for x in w:
                delta.append(delta[-1] + (x == a) - (x == b))
            low = min(delta)
            if delta[-1] != 0 or max(delta) - low > 3:
                raise ValueError(f"invalid heights for {a}, {b}")
            for i, d in enumerate(delta[:-1]):
                heights |= (d - low) << (2 * ((a * p + b) * n + i))
    return bits, inv, heights


def instance(p):
    w = read_word(p)
    bits, inv, heights = certificates(p, w)
    text = "".join(map(str, w))
    return f"""-- w = {text}
def w{p} : Word {p} := digits {p} {int(text)}
private def inv{p} : ℕ := {inv:#x}
private def heights{p} : ℕ := {heights:#x}

theorem db{p} : DeBruijn w{p} := of_lookup w{p} {bits} inv{p} (by decide +kernel)
theorem bound{p} : AtMost w{p} 3 := of_height w{p} heights{p} (by decide +kernel)

theorem optimal{p} : Optimal {p} := optimal_of_word (by decide) w{p} db{p} bound{p}
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("primes", type=int, choices=[2, 3, 5, 7], nargs="+")
    args = parser.parse_args()
    for p in args.primes:
        block = instance(p)
        if args.check:
            path = HERE / ("Small.lean" if p <= 5 else f"Small{p}.lean")
            if block not in path.read_text(encoding="utf-8"):
                raise ValueError(f"p={p} does not match {path.name}")
            print(f"p={p} verified word and both tables in {path.name}")
        else:
            import sys

            sys.stdout.buffer.write((block + "\n").encode("utf-8"))
