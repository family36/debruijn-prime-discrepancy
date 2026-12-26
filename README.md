# Minimum Discrepancy of Order-Three de Bruijn Sequences over Prime Alphabets

**Keita Yamamoto** · Preprint v1.0.0 · 26 December 2026 · Not peer reviewed

[Read the PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification guide](supplement/README.md) · [Citation](CITATION.cff)

[Zenodo DOI 10.5281/zenodo.25646503](https://doi.org/10.5281/zenodo.25646503) · [GitHub release v1.0.0](https://github.com/family36/debruijn-prime-discrepancy/releases/tag/v1.0.0)

## In plain words

Write `00010111` around a circle. Read three consecutive digits starting at
each of the eight positions, wrapping around at the end. Every possible
three-digit binary string appears exactly once. How evenly can the two
digits be distributed when we look at stretches of *any* length?

The stretch `000` already has three more zeros than ones. For this circle
the difference never exceeds three in either direction. The same optimum
is possible for every prime number of symbols. A symbol missing from a
stretch counts as zero.

## Results

For every prime $p$, the minimum discrepancy of an order-three de Bruijn
sequence is **$d(p,3)=3$**. A single cyclic word of length $p^3$ contains each
ordered triple exactly once and achieves the bound on every cyclic interval,
including the full circle. A triple of identical symbols proves the matching
lower bound.

The proof joins cycles where both their last two symbols and their accumulated
symbol counts agree, allowing a common offset in the counts. This preserves
a bound on all intervals crossing the joins.

| Prime alphabet size | Proof of the upper bound |
| --- | --- |
| $p\le 73$ | Direct checks of 21 words |
| $p>73$ and the order of $3$ modulo $p$ is at least $16$ | A schedule of joins and an application of the Cauchy–Davenport theorem |
| $p>73$ and the order is below $16$ | Six certificates for $547,757,1093,3851,4561,797161$ |

The theorem addresses order three on prime alphabets. Composite alphabet
sizes and the conjecture for arbitrary orders remain outside its scope.

## Verification

The [paper](paper/main.pdf) gives the construction, the proof of the
interval bound and the conditions sufficient for each finite check.
The accompanying [Lean theorem](supplement/lean/AllPrimes.lean) formalizes
the result using the [cyclic definitions](supplement/lean/Goal.lean).

The general argument, the case split, soundness of the finite checks and
the four instances for $2,3,5,7$ use only the standard Lean axioms.
The remaining 17 words and six certificates use `native_decide`, requiring
trust in the Lean compiler and runtime. An independent Python check reads
the raw words and schedules. It examines 2,013,982 windows and 62,253
certificate edges. For $p=797161$ it verifies connectivity of 61,321 classes
without expanding the word of length $p^3$.

## AI use

Claude assisted with the construction and proof. Codex assisted with
formalization, computational checks, literature review, writing and
internal review. Gemini also assessed an earlier version. These technical
checks do not constitute journal peer review.

## Files and citation

- [Source files](paper/) and [bibliography](paper/refs.bib). With Python 3.11+
  and TeX Live including pdfLaTeX, BibTeX, `newpxtext` and `newpxmath`,
  run `python -B checks/typeset.py` at the repository root to rebuild the PDF.
  The script builds in a fresh directory under `tmp/`. Different TeX versions
  can produce different PDF bytes.
- [Supplement](supplement/README.md). Start here for the raw data, the
  Python checks and the complete Lean 4.36.0 replay.
- [Checksums](SHA256SUMS). Run `python -B checks/checksums.py` before
  rebuilding to check every distributed file except the manifest itself.

**Suggested citation**

Keita Yamamoto. *Minimum Discrepancy of Order-Three de Bruijn Sequences over
Prime Alphabets*. Preprint, v1.0.0, Zenodo, 26 December 2026.
[https://doi.org/10.5281/zenodo.25646503](https://doi.org/10.5281/zenodo.25646503).

[License](LICENSE) · CC BY 4.0 for the paper, documentation and data · MIT for code
