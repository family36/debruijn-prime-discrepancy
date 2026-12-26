"""Match the raw witnesses to Lean inputs and audit all printed axiom lists."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

from build import dependencies, stamp
from integrity import check_inputs, require
from toolchain import SOURCE

sys.path.insert(0, str(SOURCE))
import PackCert
import SmallTables
import WordPack


STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NO_CHOICE = {"DBGoal.lower_bound", "DBGoal.telescope", "DBGoal.optimal_of_tour",
             "DBJoin.certificate_connected", "DBWidth.pos_next_letter", "DBWidth.lower_swap"}
WORDS = {f"DBWord.optimal{p}" for p in WordPack.PRIMES}
CERTS = {f"DBCert.checked{p}" for p in PackCert.PRIMES}
SUFFIX = "._native.native_decide.ax_1_1"
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE)


def expected(name):
    if name == "DBJoin.to_targets":
        return set()
    if name in NO_CHOICE:
        return STANDARD - {"Classical.choice"}
    if name in CERTS | WORDS:
        # Inside the current namespace, Lean prints the shorter native axiom name.
        native = name.split(".")[-1] + SUFFIX
        standard = STANDARD - {"Classical.choice"} if name in CERTS else STANDARD
        return standard | {native}
    if name == "DBFinite.caseIV":
        return STANDARD | {n + SUFFIX for n in CERTS}
    if name == "DBFinal.all_primes":
        return STANDARD | {n + SUFFIX for n in WORDS | CERTS}
    return STANDARD


def audit_reports(module, source, log):
    probes = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    listings = REPORT.findall(log)
    require("sorryAx" not in log and "uses 'sorry'" not in log, module)
    require(len(probes) == len(listings), (module, "missing or extra axiom report"))
    names = []
    for probe, (name, raw) in zip(probes, listings):
        require(name == probe or name.endswith("." + probe), (module, name, probe))
        entries = [s.strip() for s in raw.split(",")] if raw else []
        found = set(entries)
        require(len(entries) == len(found) and found == expected(name),
                (module, name, "unexpected axioms", found ^ expected(name)))
        names.append(name)
        print(f"{module}: {name} standard={len(found & STANDARD)} native={len(found - STANDARD)}")
    return names


def inspect(out):
    version = (out / "version.txt").read_text(encoding="utf-8")
    require("version 4.36.0," in version, version)
    # Review the full set documented in the reproduction guide. A partial
    # build may cover the main theorem but cannot certify all 93 reports.
    targets = ["AllPrimes", "SmallProbe", "GrowthJoined"]
    graph = dependencies(targets)
    require(len(dependencies(["AllPrimes"])) == 35 and len(graph) == 37,
            "unexpected import graph")
    for suffix in ("log", "stamp", "olean"):
        files = {f.stem for f in out.glob(f"*.{suffix}")}
        require(files == set(graph), (suffix, files ^ set(graph)))
    names = []
    for module in sorted(graph):
        raw = (SOURCE / f"{module}.lean").read_bytes()
        tag = (out / f"{module}.stamp").read_text(encoding="ascii")
        require(stamp(version, raw, graph[module], out) == tag, (module, "input mismatch"))
        require((out / f"{module}.olean").stat().st_size > 0, (module, "empty olean"))
        log = (out / f"{module}.log").read_text(encoding="utf-8")
        names.extend(audit_reports(module, raw.decode("utf-8"), log))
    important = {"DBCoverage.four_cases", "DBJoin.caseIII_optimal", "DBPrefix.sound",
                 "DBWord.windows_sound", "DBWord.sound", "DBCert.optimal_of_check",
                 "DBFinite.caseIV", "DBFinal.all_primes", "DBGoal.lower_bound"}
    important.update(f"DBSmall.optimal{p}" for p in (2, 3, 5, 7))
    important.update(WORDS | CERTS)
    require(important <= set(names), important - set(names))
    require(len(names) == 93 and len(set(names)) == 89, "unexpected number of reports or declarations")
    print(f"PASS {len(graph)} modules, {len(names)} axiom reports ({len(set(names))} distinct names)")
    print("DBFinal.all_primes: propext, Classical.choice, Quot.sound and exactly 17+6 native checks")


def tables():
    for p in (2, 3, 5, 7):
        path = SOURCE / ("Small.lean" if p <= 5 else "Small7.lean")
        block = SmallTables.instance(p).encode("utf-8")
        require(path.read_bytes().count(block) == 1, (path.name, p))
        print(f"embedded p={p} file={path.name} bytes={len(block)} SHA256={sha256(block).hexdigest()}")
    require(len(WORDS) == 17 and len(CERTS) == 6, "unexpected table count")
    for encoder, prefix in ((WordPack, "word"), (PackCert, "")):
        for p in encoder.PRIMES:
            path = SOURCE / f"packed/{prefix}{p}.txt"
            data = encoder.pack(p)
            require(data == path.read_bytes(), path.name)
            print(f"packed p={p} file={path.name} bytes={len(data)} SHA256={sha256(data).hexdigest()}")
    print("PASS 4 embedded instances and 23 packed files reproduced byte for byte")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path, help="Build directory for AllPrimes, SmallProbe and GrowthJoined")
    group.add_argument("--tables-only", action="store_true", help="Compare inputs without Lean logs")
    args = parser.parse_args()
    check_inputs()
    if args.out:
        inspect(args.out.resolve())
    tables()


if __name__ == "__main__":
    main()
