"""Select an installed Lean toolchain and prebuilt dependencies without Lake."""

import json
import os
from pathlib import Path
import shutil
import subprocess

from integrity import BASE, require

SOURCE = BASE / "lean"


def toolchain(build=None):
    path = os.environ.get("LEAN_EXE") or shutil.which("lean")
    require(path, "Set LEAN_EXE to the installed Lean 4.36.0 executable")
    exe = Path(path).absolute()
    native = exe.parent.parent / "toolchains/leanprover--lean4---v4.36.0/bin" / exe.name
    if not os.environ.get("LEAN_EXE") and native.is_file():
        exe = native
    require(exe.is_file(), "Missing Lean executable")
    env = os.environ.copy()
    dirs = []
    if build is not None:
        default = BASE.parent / ".lake/packages"
        pkg = Path(os.environ.get("LEAN_PACKAGES", default)).resolve()
        versions = json.loads((BASE / "packages.json").read_bytes())
        require((pkg / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(),
                "Set LEAN_PACKAGES to the parent of prebuilt mathlib and its dependencies")
        require((pkg / "mathlib/lean-toolchain").read_text().strip() == versions["lean"],
                "Unexpected Mathlib toolchain")
        dirs.append(str(build))
        for name in sorted(versions["packages"]):
            lib = pkg / name / ".lake/build/lib/lean"
            if lib.is_dir():
                dirs.append(str(lib))
        for key in ("TEMP", "TMP", "TMPDIR", "XDG_CACHE_HOME"):
            env[key] = str(build)
    env["LEAN_PATH"] = os.pathsep.join(dirs)
    version = subprocess.check_output([str(exe), "--version"], cwd=SOURCE, env=env).decode().strip()
    require("version 4.36.0," in version, version)
    print(version, flush=True)
    return str(exe), env, version
