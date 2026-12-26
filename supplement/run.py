"""Run the auxiliary Lean programs directly on raw JSON and NPY files."""

import argparse
import subprocess
import sys

from integrity import BASE, check_inputs
from toolchain import SOURCE, toolchain


def main():
    jobs = {"CertCheck": BASE / "certs", "ColumnCheck": BASE / "certs/small"}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checks", nargs="+", choices=jobs)
    args = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    check_inputs()
    exe, env, _ = toolchain()
    for name in args.checks:
        print(name, flush=True)
        subprocess.run([exe, "-j2", "--run", f"./{name}.lean", str(jobs[name])],
                       cwd=SOURCE, env=env, check=True)


if __name__ == "__main__":
    main()
