# Sources and status

MercuryOM · [Overview](README.md)

## Which conjecture?

Sándor P. Fekete, Phillip Keldenich and Michael Perk, *Exact Algorithms for Minimum Dilation Triangulation*.

| Version | Definition and comparison |
|---|---|
| [Journal of Computational Geometry 17(2), 1–45 (2026)](https://doi.org/10.20382/jocg.v17i2a1) | Section 2, pp. 4–5. [Conjecture 7.3 and Section 8, p. 26](https://jocg.org/index.php/jocg/article/download/5783/4087#page=26). |
| [arXiv:2502.18189v1 (25 February 2025)](https://arxiv.org/abs/2502.18189v1) | Section 2, p. 4. [Conjecture 8, p. 27](https://arxiv.org/pdf/2502.18189v1#page=27). The [conclusion on p. 16](https://arxiv.org/pdf/2502.18189v1#page=16) identifies the general point-set comparison. |

Both versions use the same conjecture wording. We take the proposed correspondence to mean equality of the worst-case optimum over general point sets and the asymptotic optimum for regular polygons. The text leaves the limiting operation implicit. The [proof](proof.md) rules out even equality with the upper limit, and also treats a size-asymptotic reading of the general worst case. The accompanying decimal prediction is a separate issue. None of the authors' finite optimization results is used as a premise.

## Origin of these materials

* The [coordinate file](input/Z.csv) preserves the exact integer data and row order of MercuryOM's earlier 36-site construction. It arose from varying point locations and examining short routes. Only the coordinates are needed here. The exclusion proof needs neither an optimal graph nor a characterization of equality.
* The circle constructions develop the triangle and fan approach of the earlier regular-polygon work in [plane-spanner-bounds](https://github.com/MercuryOM/plane-spanner-bounds). The new layouts nest gaps in the fans. Candidate positions were explored numerically. The [14-mark](input/cut1.json), [22-mark](input/circle.json) and [tolerance](input/tail.json) data and the [finite layouts](input/layouts.txt) and [replacements](input/exceptions-all.txt) are checked as fixed integer inputs.
* A separate internal implementation produced the [exclusion instructions](trace.txt) and the checks used here. Search choices and numerical predictions carry no proof obligation once the instructions and layouts pass the stated tests. The accompanying proofs explain why the tests suffice. The earlier repository and its review history are unnecessary for replay.

## Authorship and review

Attribution is **MercuryOM**. OpenAI Codex assisted with mathematical exploration, construction and proof development, programming, internal review, reproduction and English exposition. Computational cross-checks used shared input data. The separate Lean proof establishes the asymptotic separation. No external peer review or priority claim is represented. Earlier review statements and publication identifiers do not extend to this draft. This supplement adds no license.
