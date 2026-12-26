# Regular polygons do not give the worst minimum dilation

**MercuryOM** · Geometric argument and extensions · Computer-assisted research draft

How small can the largest detour be if we may triangulate a set of sites any way we like? Fekete, Keldenich and Perk conjectured that regular polygons approach the worst case over all point sets. The comparison below gives a strict gap, even if we take an upper limit.

Let $m(P)$ be the smallest possible maximum ratio of shortest-path length to direct distance on a triangulation of $P$. Only input vertices are allowed. Write $r_n$ for the value on a regular $n$-gon and $W$ for the supremum over all finite planar inputs with at least three sites.

$$
\boxed{\limsup_{n\to\infty}r_n\le1.445200
<1.445325922419711586706166<m(Z)\le W.}
$$

**Read the [short proof](proof.md) first.** It addresses [JoCG Conjecture 7.3 and preprint Conjecture 8](sources.md). Three steps suffice.

1. On [36 integer sites](input/Z.csv), including 12 interior sites, a [tree of exclusions](trace.txt) rules out every plane graph at the displayed lower threshold.
2. A [14-mark circle layout](input/cut1.json) supplies routes for a continuum of query pairs. Integer inequalities cover the whole domain.
3. Move the marks to polygon vertices while preserving cyclic order and keeping every original query vertex fixed. The resulting bound is $r_n<1.445200+45/n$. It already separates every $n\ge360000$ from $Z$.

From this directory, run the two certificate checks with standard Python 3.10 or later.

~~~sh
python -I -B -S replay.py
~~~

The transfer is a mathematical argument in Section 5 of the proof. The main comparison needs no enumeration of polygon sizes.

## Further results

| Result | Additional evidence |
|---|---|
| $\limsup r_n\le1.445060$ | A [22-mark construction](extensions.md) and the same transfer |
| $\sup_{n\ge3}r_n\le1.445100$ | A [displacement allowance and finite verification](extensions.md) covering complementary size ranges |

See [how to reproduce the checks](reproduce.md), the [file digests](SHA256SUMS) and [sources and AI disclosure](sources.md). The directory is self-contained.

The exact general constant remains open. The separation leaves open the worst case in convex position and whether the general value starts with the digits 1.44. This draft has received internal computational checks only. The asymptotic refutation has a separate [Lean proof](../A3-Lean/Result.lean). The stronger estimates in the extensions are not claimed as formalized. There has been no external peer review.
