"""Check the distributed proof inputs, raw witnesses and dependency metadata."""

from hashlib import sha256
from pathlib import Path

BASE = Path(__file__).resolve().parent
PIN = "c6e5921ff67d8d02c8e8c2c44f417c15541892f434be8cae88960d1603f3fbf7"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check_inputs():
    raw = (BASE / "inputs.sha256").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "inputs.sha256")
    paths = set()
    for row in raw.decode("ascii").splitlines():
        digest, name = row.split("  ")
        require(sha256((BASE / name).read_bytes()).hexdigest() == digest, name)
        paths.add(name)
    expected = {"packages.json"}
    for pattern in ("lean/*.lean", "lean/packed/*", "certs/*.json", "certs/small/*.npy"):
        expected.update(p.relative_to(BASE).as_posix() for p in BASE.glob(pattern))
    require(paths == expected and len(paths) == 89, paths ^ expected)
    print(f"Verified {len(paths)} inputs. Manifest SHA256={PIN}", flush=True)


if __name__ == "__main__":
    check_inputs()
