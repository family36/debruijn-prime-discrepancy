"""Check the files in SHA256SUMS from any current directory."""
from hashlib import sha256
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
seen = set()
for line in (root / "SHA256SUMS").read_text(encoding="ascii").splitlines():
    digest, name = line.split("  ", 1)
    if (name in seen or not re.fullmatch(r"[a-zA-Z0-9_./-]+", name)
            or name.startswith("/") or ".." in name.split("/")):
        raise ValueError(name)
    target = (root / name).resolve()
    if not target.is_relative_to(root) or sha256(target.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Checksum mismatch for {name}")
    seen.add(name)
if not seen:
    raise ValueError("Empty manifest")
print(f"PASS {len(seen)} files match SHA256SUMS")
