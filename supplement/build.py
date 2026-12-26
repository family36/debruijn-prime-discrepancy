"""Build the Lean proofs from source into a new directory. No package updates."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import time

from integrity import check_inputs, require
from toolchain import SOURCE, toolchain

TARGETS = ("AllPrimes", "SmallProbe", "GrowthJoined")


def dependencies(targets):
    """Read the one-module import lines used by this fixed set of sources."""
    graph = {}

    def visit(module):
        if module in graph:
            return
        require(re.fullmatch(r"[A-Za-z0-9_]+", module), module)
        source = (SOURCE / f"{module}.lean").read_text(encoding="utf-8")
        imports = re.findall(r"^import (\S+)", source, re.MULTILINE)
        local = {name for name in imports if (SOURCE / f"{name}.lean").is_file()}
        graph[module] = local
        for name in local:
            visit(name)

    for module in targets:
        visit(module)
    return graph


def stamp(version, raw, imports, out):
    """Digest of the source bytes, the local import stamps and the embedded data."""
    h = sha256(version.encode() + raw)
    for dep in sorted(imports):
        h.update((out / f"{dep}.stamp").read_bytes())
    for name in re.findall(r'include_str\s+"([^"]+)"', raw.decode()):
        h.update((SOURCE / name).read_bytes())
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="+", choices=TARGETS)
    parser.add_argument("-j", type=int, choices=[1, 2], default=2)
    parser.add_argument("--out", type=Path, required=True, help="Fresh directory, relative to the current directory")
    opt = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    check_inputs()
    graph = dependencies(opt.targets)
    out = opt.out.resolve()
    if out.exists():
        sys.exit("Build destination exists. Choose a fresh --out directory.")
    out.mkdir(parents=True)
    exe, env, version = toolchain(out)
    (out / "version.txt").write_text(version, encoding="utf-8")

    def compile_module(name):
        start = time.monotonic()
        file = SOURCE / f"{name}.lean"
        obj = out / f"{name}.olean"
        raw = file.read_bytes()
        forbidden = rb"(?m)^\s*(?:axiom|sorry|admit|unsafe|opaque)\b|\bby\s+(?:sorry|admit)\b"
        require(not re.search(forbidden, raw), f"Proof stub or prohibited declaration in {name}")
        tag = stamp(version, raw, graph[name], out)
        proc = subprocess.run([exe, "-j2", "-o", str(obj), "./" + file.name], cwd=SOURCE,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
        (out / f"{name}.log").write_bytes(proc.stdout)
        log = proc.stdout.decode("utf-8")
        if proc.returncode or not obj.is_file() or "sorryAx" in log or "uses 'sorry'" in log:
            print(log[-2000:], flush=True)
            raise RuntimeError(name)
        require(raw == file.read_bytes(), f"Source changed during build of {name}")
        (out / f"{name}.stamp").write_text(tag, encoding="ascii")
        print(f"{name} verified in {time.monotonic() - start:.1f}s", flush=True)

    ready, todo, active = set(), set(graph), {}
    with ThreadPoolExecutor(max_workers=opt.j) as pool:
        while active or todo:
            for name in sorted(todo):
                if len(active) >= opt.j:
                    break
                if graph[name] <= ready:
                    active[pool.submit(compile_module, name)] = name
                    todo.remove(name)
            require(active, "Cyclic import")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for job in finished:
                job.result()
                ready.add(active.pop(job))
    check_inputs()
    print(len(ready), "modules OK")
    for target in opt.targets:
        print((out / f"{target}.log").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
