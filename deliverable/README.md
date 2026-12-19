# Doubly-Efficient PIR with Linear Storage and $n^\varepsilon$ Server Work

**Sunghyeon Jo (QED, Georgia Tech)** · [ORCID 0009-0006-1059-3112](https://orcid.org/0009-0006-1059-3112) · 19 December 2026

[Paper](paper.pdf) · [Four-page proof](short-proof.pdf) · [Paper source](paper.tex) · [Short proof source](short-proof.tex) · [Hexagon metadata](SUBMISSION.md) · [Machine-readable metadata](metadata.json)

For each fixed positive ε, a constant number of servers suffices for perfectly correct one-round PIR with perfect privacy against any one server. Each server stores at most n bits. The raw protocol has logarithmic upload and $O_\varepsilon(n^\varepsilon)$ total online work and communication. The distinguishing feature is linear storage. The number of servers depends on ε.

**What Lean establishes.** Start with [Epsilon.lean](lean/Epsilon.lean) and [BitModel.lean](lean/BitModel.lean). For every real ε > 0, `DEPIR.Multi.epsilon` fixes the server count and constants before quantifying over all lengths n ≥ 1. It proves the bit-probe and communication guarantees. The algorithms for constructing and decoding the tables, RAM time, sharper asymptotic constant, numerical examples and optional short replies have the separate checks identified below. The formal proofs use classical choice.

## Reproduce the results

The following commands start in the directory containing this README. The Lean package pins Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and the transitive revisions in [lake-manifest.json](lean/lake-manifest.json). Use Elan, Git, Bash and Python 3.10 or newer. The dependency cache requires several GiB.

```sh
cd lean
lake exe cache get
lake env bash verify.sh
lake env bash verify.sh --replay
cd ..
```

The two verification commands each use a fresh directory. The second repeats compilation and then runs `leanchecker -v` on every project module. It is sufficient by itself for a complete rerun. With the same dependencies already compiled and on `LEAN_PATH` and the pinned toolchain on `PATH`, the equivalent commands inside `lean/` are `bash verify.sh` and `bash verify.sh --replay`.

* [verify.sh](lean/verify.sh) compiles all **56 modules** with `-DwarningAsError=true`. [audit.py](lean/audit.py) compares the source set with the ordered Lake roots, checks input hashes and verifies exact replay coverage. This includes `Audit`, `Consequences`, `AllLengths` and `Epsilon`. The replay checks the project modules using the installed dependencies.
* [Theorems.txt](lean/Theorems.txt) contains Lean's types and transitive axiom lists for all **240** named source theorems and lemmas. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Audit.lean](lean/Audit.lean) prints a selection. [Audit.txt](lean/Audit.txt) is the full run with kernel replay. [Verify.txt](lean/Verify.txt) records the separate plain run. Replay order can vary.
* To verify the packaged files before building, run `sha256sum -c SHA256SUMS`. The manifest covers all packaged files except itself.

## Paper results and exact Lean declarations

Each row corresponds to one numbered result in [paper.tex](paper.tex). **Full** means the stated mathematical result is proved in the specified finite model. **Part** identifies only the checked implications. **Written** indicates there is no corresponding end-to-end Lean declaration. All declaration names below are fully qualified. Search [Theorems.txt](lean/Theorems.txt) for a name to see the printed statement and its source module.

| Paper result | Status | Exact declarations and scope |
|---|---|---|
| Theorem 1.1 · Linear storage | Part | `DEPIR.Multi.epsilon` proves all-length bit probes, per-server storage, one-server privacy, correctness, tape, upload and total communication. Preprocessing, online time and the leading constant use the paper. |
| Theorem 1.2 · Numerical examples | Part | `DEPIR.Example14.concrete` proves the 16,383-label multiplicative block for the 16,384-server 0.4999 row. `DEPIR.Sharding.storage` and `DEPIR.Alternating.mixed_minor` are separate ingredients. Numerical ranks, exponents and the complete physical-server wrapper are separate. |
| Theorem 1.3 · Optional compression | Written | Section 8 and the product and interpolation tests. |
| Lemma 2.1 · Exact truncation | Part | `DEPIR.truncate`, `DEPIR.decode` and `DEPIR.Cycle.recovered_correct` cover the Boolean correction and line expansion. General marker degrees use the written argument. |
| Lemma 3.1 · Two factors | Part | `DEPIR.Cycle.split_support`, `DEPIR.Cycle.local_cost`, `DEPIR.Cycle.decode_orders`, `DEPIR.two_budgets` and `DEPIR.Cycle.two_factor_bound` check support and budget implications under the stated algebraic hypotheses. |
| Lemma 4.1 · Interpolation | Part | `DEPIR.Cycle.information_set` proves existence. `DEPIR.Unranking.update`, `DEPIR.Unranking.sum_child` and `DEPIR.Unranking.next_row` prove the counting recurrence and one selection step. The implementation and time analysis are written. |
| Proposition 4.2 · Bit packing and sharding | Part | `DEPIR.Sharding.storage` proves the per-server inequality from the packing hypotheses. `DEPIR.Sharding.prefix_query`, `DEPIR.Sharding.joint` and `DEPIR.Sharding.views` cover prefixes and the joint single-server view. The direct layout in Section 9 uses different groups. |
| Lemma 5.1 · Simultaneous error limits | Part | `DEPIR.Stage.joint` and `DEPIR.Stage.common_space` give finite dimension and annihilation bounds. `DEPIR.Downset.interpolate` proves the restricted tensor inverse given triangular factors. The efficient grouped algorithm is written. |
| Lemma 5.2 · Staged truncation | Part | `DEPIR.Stage.decode` and `DEPIR.Stage.capped` give the contraction identity with support and annihilation hypotheses. The running time is written. |
| Lemma 6.1 · Cyclic carries | Written | The alternate finite argument in Lemma 9.5 uses `DEPIR.Binary.cyclic_id` and `DEPIR.Binary.monomial_separation`. It keeps the extra digit. |
| Lemma 6.2 · Sparse formula | Part | `DEPIR.Binary.sparse_moments`, `DEPIR.Binary.entry_drop` and `DEPIR.Binary.finite_filter` give the finite fourth-moment version. The exponential tail estimate is written. |
| Corollary 6.3 · Growing server counts | Written | Uniform algorithmic estimates in Section 6.3. |
| Proposition 7.1 · Storage tradeoff | Written | Section 7.4 and `check_tradeoff.py`. |
| Lemma 8.1 · Product protocol | Written | Sections 8.1–8.3 and the small-instance tests in `test_product.py`. |
| Lemma 8.2 · Boolean product formula | Written | Section 8.2 gives the interpolation and ordered composition argument. |
| Theorem 9.1 · Single scale | Full | `DEPIR.Single.bit_protocol`, with `DEPIR.Single.arbitrary` for reciprocal exponents, in [BitTheorem.lean](lean/BitTheorem.lean). |
| Theorem 9.2 · Dyadic scales | Full | `DEPIR.Multi.bit_protocol`, `DEPIR.Multi.scale_probe` and `DEPIR.Multi.arbitrary` in [MultiBit.lean](lean/MultiBit.lean). |
| Corollary 9.3 · All positive lengths | Full | `DEPIR.Multi.parameters`, `DEPIR.BitScheme.full_good` and `DEPIR.Multi.all_lengths` in [AllLengths.lean](lean/AllLengths.lean). |
| Corollary 9.4 · Real exponents and total communication | Full | `DEPIR.Multi.upload_power`, `DEPIR.Multi.real_bound` and `DEPIR.Multi.epsilon` in [Epsilon.lean](lean/Epsilon.lean). |
| Lemma 9.5 · Finite subfield filter | Full | `DEPIR.Binary.finite_filter` in [FilterWitness.lean](lean/FilterWitness.lean) combines moment matching, the rank bound and strict weight drop. |
| Lemma A.1 · Mean costs | Written | Appendix A.2. |
| Lemma A.2 · Interpolation of clipped counts | Written | Appendix A.3 and `check_lifts.py`. |
| Lemma A.3 · Derivative cost | Written | Appendix A.3 and `check_lifts.py`. |
| Lemma B.1 · Alternating encoding | Part | `DEPIR.Downset.interpolate` covers the triangular interpolation step only. The alternating construction and rate are written. |
| Lemma B.2 · Marker cutoff | Part | `DEPIR.Alternating.mixed_minor` assumes `DEPIR.Alternating.MinorCap` and covers the mixed determinant. The grouping argument and minor-degree certificates are separate. |
| Theorem C.1 · Asymptotic constant | Part | `DEPIR.Alternating.distinct_pairs` and `DEPIR.Alternating.dual` prove the finite determinant and charging implications. The limit and numerical bound use Appendix C, `check_constant.py` and `check_integral.py`. |

### Reading the four-page proof alongside Lean

Page 1 uses `DEPIR.privacy`, `DEPIR.hermite` and `DEPIR.GridRule.block`. Page 2 uses `DEPIR.Binary.finite_filter`. Page 3 uses `DEPIR.Binary.fourth_rank`, `DEPIR.Single.forms`, `DEPIR.Single.payload` and `DEPIR.Single.coeff_correct`. Page 4 uses `DEPIR.Single.probe_power`, `DEPIR.Single.protocol`, `DEPIR.Single.choose_m`, `DEPIR.Single.fits`, `DEPIR.Single.packed` and `DEPIR.Single.bit_protocol`. The formal dimension estimate is more conservative. The four-page algorithmic cost argument is on paper.

### Non-vacuity and model boundary

[BitModel.lean](lean/BitModel.lean) fixes the storage map before the database, target and tape are supplied. The decoder receives the target, tape and answers restricted to the read sets. It has no other database input. One tape and one query use the same finite type. The privacy permutation can depend on the server and the two indices. This is single-server privacy. The model allows the client to learn other database bits.

[Consequences.lean](lean/Consequences.lean) proves `DEPIR.BitScheme.Good.fair`, `DEPIR.BitScheme.Good.nonempty_tapes`, `DEPIR.BitScheme.Good.view_count`, `DEPIR.BitScheme.Good.store_injective`, `DEPIR.BitScheme.Good.storage_bounds`, `DEPIR.BitScheme.Good.read_somewhere` and `DEPIR.BitScheme.Good.total_bound`. These cover fair tapes, equality of observation counts, injectivity and total capacity, a read on every retrieval and a worst-case sum over arbitrary messages. At n = 1 an empty tape has exactly one possible value. The small-length fallback returns the entire database. [ExampleWitness.lean](lean/ExampleWitness.lean) supplies the concrete field and a nonempty multiplicative payload.

## Finite checks and PDF build

Use Python 3.10+ with assertions enabled. The full run also uses a C++17 compiler selected by `CXX` or `c++`. [CHECKS.txt](CHECKS.txt) contains the complete output.

```sh
python3 -B demo.py
python3 -B run_checks.py --full
```

The Python-only run omits `--full`. It includes small retrievals, interpolation and packing, negative controls for truncation, finite product and compression tests, and rational certificates. The full run includes the expanded rank computations and ten direct point-basis matrices. The product tests use small parameters. The extension-field interpolation test assumes an exact product evaluator. These tests do not implement the complete asymptotic short-reply protocol.

Use pdfLaTeX with Latin Modern, AMS, mathtools, booktabs, microtype, fancyhdr, xcolor, geometry and hyperref. Rebuild in a temporary directory to keep generated files outside this tree.

```sh
out=$(mktemp -d)
export TZ=UTC SOURCE_DATE_EPOCH=1797638400
for doc in paper short-proof; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out" "$doc.tex" || exit 1
  done
done
```

The [Hexagon deposit](SUBMISSION.md) uses only `paper.tex` with its inline bibliography. The separate verification archive contains this entire directory.

## AI assistance

OpenAI Codex generated much of the mathematics, text, Lean formalization and verification code under the author's direction and assisted with the proof audit. The author supplied the comparison of the November 9 and December 19 versions of Henzinger and Ragavan. The manuscript is a preprint. Finite tests and AI review do not constitute independent peer review.
