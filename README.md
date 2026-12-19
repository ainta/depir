# Doubly-Efficient PIR with Linear Storage and $n^\varepsilon$ Server Work

**Sunghyeon Jo (QED, Georgia Tech)** · [ORCID 0009-0006-1059-3112](https://orcid.org/0009-0006-1059-3112) · 19 December 2026

We resolve the open question of Henzinger and Ragavan by breaking the square-root barrier for doubly-efficient PIR with linear storage. For every fixed $\varepsilon > 0$, a constant number of noncolluding servers suffices for one-round, perfectly correct, information-theoretically private PIR on an $n$-bit database with **at most $n$ bits stored per server**, $O_\varepsilon(n\,\mathrm{polylog}\,n)$ total preprocessing, $O_\varepsilon(\log n)$ upload, and $O_\varepsilon(n^\varepsilon)$ server/client work and communication. For sufficiently large fixed $s$, the work exponent is below $0.91568 / \sqrt{\log_2 s}$ (with $3{,}557$ servers already below $0.499928$).

## Contents

- **[deliverable/README.md](deliverable/README.md)** — Full reproduction guide and theorem-by-theorem map of all 26 numbered paper results to Lean 4 declarations and computational checks.
- **[deliverable/paper.pdf](deliverable/paper.pdf)** ([paper.tex](deliverable/paper.tex)) — Main 45-page paper.
- **[deliverable/short-proof.pdf](deliverable/short-proof.pdf)** ([short-proof.tex](deliverable/short-proof.tex)) — Self-contained 4-page proof of the arbitrary-$\varepsilon$ linear-storage theorem.
- **[deliverable/lean/](deliverable/lean/)** — 56-module Lean 4 formalization (`DEPIR.Multi.epsilon`, `BitModel.lean`, etc.), compiled with `-DwarningAsError=true` and independently replayed with `leanchecker` across all 56 modules and 240 named theorems/lemmas ([Theorems.txt](deliverable/lean/Theorems.txt), [Audit.txt](deliverable/lean/Audit.txt)).
- **[deliverable/CHECKS.txt](deliverable/CHECKS.txt)** & **[deliverable/run_checks.py](deliverable/run_checks.py)** — Complete Python and C++17 verification suite (rational certificates, full point-basis rank checks, exhaustive decoder & privacy tests).
- **[dist/depir-hexagon-source.zip](dist/depir-hexagon-source.zip)** — pdfLaTeX source-only deposit archive for Hexagon Math (`paper.tex` only).
- **[dist/depir-verification.zip](dist/depir-verification.zip)** — Complete standalone verification archive.

## Quick Verification

```sh
cd deliverable
sha256sum -c SHA256SUMS
python3 run_checks.py --full
cd lean && lake exe cache get && lake env bash verify.sh --replay
```

See [deliverable/README.md](deliverable/README.md) for full details and exact formalization scope.
