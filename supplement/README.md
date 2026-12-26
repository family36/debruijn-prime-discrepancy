# Reproducing the discrepancy theorem

The statement is `DBFinal.all_primes` in [AllPrimes.lean](lean/AllPrimes.lean).
[Goal.lean](lean/Goal.lean) defines cyclic windows, counts and the optimum.
Run all commands below from `supplement/` in a fresh copy of this repository.

## 1. Check the witnesses

Use Python 3.11 or later with NumPy. The checks were tested with
CPython 3.13.15 and NumPy 2.5.5 on 64-bit Windows. This part works without Lean.

```text
python -B audit.py
python -B check_evidence.py --tables-only
```

The first command checks the factorizations of $3^i-1$ for $1\le i\le15$,
the 21 words and the six raw certificates. For each word it tests the
cyclic triples and the range of every pairwise count difference over all
prefixes. Equal totals make these ranges sufficient for all cyclic intervals
by Lemma 1. For a certificate it checks the permutation, closure of the
centers, the overlap and multiset conditions at each join, and connectivity.
It labels nonzero cosets by the power map in the field, with a separate
label for zero. It never expands the six large words.

The second command reconstructs the four embedded instances and the 23
printable radix-94 tables in memory. It compares them byte for byte with
the inputs to the Lean proof. Expect both of these final lines.

```text
PASS 21 words, 2013982 cyclic windows, 6 certificates, 62253 edges
PASS 4 embedded instances and 23 packed files reproduced byte for byte
```

## 2. Build the formal proof

Use Lean 4.36.0 and a prebuilt Mathlib v4.36.0 with its dependencies.
[packages.json](packages.json) records the external revisions used.
Set `LEAN_EXE` to the absolute path of the Lean executable if it is
not available as `lean`. Set `LEAN_PACKAGES` to the directory containing
the prebuilt packages. For example, a Lake project with a Mathlib
dependency has a `.lake/packages` directory containing
`mathlib/.lake/build/lib/lean/Mathlib` alongside the other packages.
If unset, `LEAN_PACKAGES` defaults to `.lake/packages` at the repository root.
The scripts check the Lean version and Mathlib toolchain declaration and
trust the supplied prebuilt libraries. They do not fetch or update them.

```text
python -B build.py AllPrimes SmallProbe GrowthJoined --out ../tmp/replay/fresh -j 2
python -B check_evidence.py --out ../tmp/replay/fresh
python -B run.py CertCheck ColumnCheck
```

Require a zero exit code at every step. For another run, choose a new
output directory in both commands that take `--out`. The build refuses
an existing destination. It compiles 35 modules for the theorem, plus
`SmallProbe` and `GrowthJoined`. It records the version, object files,
logs and digests of the local inputs. Inspect `AllPrimes.log` in the
output directory for the statement and its axiom list.

The evidence check matches all printed axiom lists against their expected
contents. Require `PASS 37 modules, 93 axiom reports (89 distinct names)`
as well as the table check above. The last command runs two auxiliary
Lean programs on the six JSON certificates and the 19 NPY words
(2,013,947 windows). The two shortest words are printed in the paper
and checked separately. The auxiliary programs are outside the theorem's
dependency graph.

## 3. Interpret the checks

[inputs.sha256](inputs.sha256) covers 39 Lean sources, 23 packed tables,
19 NPY files, six JSON certificates, [finite.json](certs/finite.json)
and the package metadata. The finite data file contains the two shortest
words and the 15 rows of prime factors. Preserve the exact bytes, including
line endings. [SHA256SUMS](../SHA256SUMS) also covers the checkers and
the documentation.

The proof uses `propext`, `Classical.choice` and `Quot.sound`. Four words
for 2, 3, 5 and 7 use kernel reduction. There are 23 additional computations
by `native_decide` for the 17 words from 11 through 73 and the six
certificates. They require trust in the Lean compiler and runtime.
The general construction, the case split and the soundness arguments
use only the standard axioms. The searches that produced the witnesses
and the Python scripts that pack them are outside the logical argument.
