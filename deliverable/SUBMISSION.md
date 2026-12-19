# Hexagon Math deposit

[Submission guidance](https://hexagonmath.org/about) · [Deposit](https://hexagonmath.org/submit)

Use **depir-hexagon-source.zip** for the deposit. Its only file is `paper.tex` at the root, including the bibliography. It compiles with pdfLaTeX. The PDF, short proof, Lean and executable checks are distributed separately in **depir-verification.zip**. Link the public version of that package after publication of the repository.

## Title

```text
Doubly-Efficient PIR with Linear Storage and $n^\varepsilon$ Server Work
```

## Human contributor

Sunghyeon Jo (QED, Georgia Tech)  
[ORCID 0009-0006-1059-3112](https://orcid.org/0009-0006-1059-3112)

## Abstract

```text
We resolve the open question of Henzinger and Ragavan by breaking the square-root barrier for doubly-efficient PIR with linear storage. In fact, we obtain $O(n^\varepsilon)$ server work for every constant $\varepsilon > 0$ using a constant number of servers.
The number of servers can depend on $\varepsilon$. For an arbitrary $n$-bit database, each server stores at most $n$ bits after $O_\varepsilon(n\,\mathrm{polylog}\, n)$ total preprocessing. The protocol uses one round, always recovers the requested bit, and gives perfect information-theoretic privacy against any one server. The client uploads $O_\varepsilon(\log n)$ bits. The servers return the bits they read. Total communication and client time are $O_\varepsilon(n^\varepsilon)$.

For every sufficiently large fixed server count $s$, the work exponent is below $0.91568/\sqrt{\log_2 s}$. Already $3{,}557$ servers suffice for an exponent below $0.499928$. We approximate Hasse derivatives by sparse sums of translations. A high-rate code forces the expensive terms to cancel exactly. A Lean 4 formalization proves the bit-probe and communication bounds with $2^{O(1/\varepsilon^2)}$ servers. The algorithms, time bounds and sharper constants are proved on paper.
```

## AI assistance

OpenAI Codex generated much of the mathematics, text, Lean formalization and verification code under the author's direction. It also assisted with the proof audit. The author supplied the comparison of the two Henzinger–Ragavan revisions. The Lean checks cover the formal statements identified in Section 9. They do not establish the running times or the sharper numerical exponents.

## At deposit

The submitting contributor signs in with ORCID, confirms the contributor details, reviews the generated PDF, answers the authorship and AI questions, and chooses the distribution license. No license is preselected here. The record is a preprint. Repository moderation does not certify the mathematics.
