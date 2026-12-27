# Regular polygons are not extremal for minimum-dilation triangulations

**MercuryOM · v1.1 · Lean 4 proof**

The new proof separates regular polygons from the worst case using a 35-point witness. The limiting upper bound 1.44529 for regular polygons is below the witness value, which exceeds 1.44530. The separation holds for n ≥ 2,000,000. This is a counterexample to JoCG Conjecture 7.3, not an exact worst-case dilation formula. See Result.lean.

## Formal verification

[Proof directory](Lean-v1.1/) · 33 Lean files. The Lean sources match the audited snapshot byte for byte. The Windows build helper defaults to a local package directory. For replay use Windows, elan with the pinned toolchain, Python 3 with assertions enabled, and PowerShell from this directory:

    cd Lean-v1.1
    lake update
    lake exe cache get
    $env:A3_PACKAGES = (Resolve-Path .lake/packages).Path
    python -X utf8 -B audit.py

The project audit rebuilt local modules against cached mathlib, examined theorem statements and axiom dependencies, and replayed exports with leanchecker, con-leche and con-ron. Only the standard axioms propext, Classical.choice and Quot.sound were allowed. The bundled driver does not necessarily run every independent check. The audit does not establish novelty or constitute peer review.

AI systems assisted research, proof writing, implementation and checking. Original work © MercuryOM. All rights reserved. Third-party dependencies retain their own terms.

---

## Historical notes for the previous release

The status, scripts and checksums described below refer to the earlier version only.

Regular polygons are not extremal for minimum-dilation triangulations

**MercuryOM · Research preprint and Lean 4 sources · 26 December 2026**

We refute [Conjecture 7.3 of Fekete, Keldenich and Perk](https://doi.org/10.20382/jocg.v17i2a1) ([preprint, Conjecture 8](https://arxiv.org/pdf/2502.18189#page=27)). The conjecture identifies the worst minimum dilation over planar point sets with the asymptotic value for regular polygons.

**The gap.** For every regular polygon with at least ten billion vertices, there is a triangulation with dilation at most 1.4452. For every size from 36 onwards, there exists a planar point set in general position whose minimum dilation is at least 1.44532592241. This separates even the upper limit for regular polygons from the lower limit of the worst values by size. The exact general constant remains open.

## Reading and checking the result

* [English argument](paper/proof.md) and [exact checks](paper/reproduce.md). The stronger finite-size comparisons in [extensions](paper/extensions.md) are separate computer-assisted results.
* [Lean proof](A3-Lean/Result.lean) and [mathematical guide in Chinese](A3-Lean/证明稿.md). The formalization uses its own rounding and certificate arguments and proves the asymptotic refutation with the bounds above.
* [Separate statement](specification/Question.lean) and [bridge](specification/Bridge.lean). The theorem Paper.answer checks two conventions for collinear inputs. These additional files are separate from the original 35-module build.

From paper/ run python -I -B -S replay.py. From A3-Lean/ run python -B -X utf8 countercheck.py. For a full Windows rebuild with the [pinned dependencies](A3-Lean/dependencies.json), set A3_LEAN_BIN and A3_PACKAGES as in the [instructions](A3-Lean/README.md), then run python -B -X utf8 audit.py. This source distribution omits the large generated proof.ndjson. The rebuild generates it. To check the additional specification, use the same Lean environment with the fresh build directory and compiled Mathlib packages on LEAN_PATH. From specification/ copy Question.lean, Compare.lean and Bridge.lean into that directory and compile them there in that order with lean -o NAME.olean NAME.lean.

## Research status

This manuscript has not undergone external peer review. OpenAI GPT models through Codex contributed substantially to the mathematics, computational checks, formalization, internal review and writing. Gemini Helium Medium assisted with arithmetic lemmas. Local checks reused the Lean toolchain and compiled Mathlib dependencies. See [verification notes](A3-Lean/验收记录.md). All rights reserved for original contributions.
