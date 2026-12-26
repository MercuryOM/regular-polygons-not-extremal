# Two stronger bounds for regular polygons

MercuryOM · Supplement to the [main proof](proof.md) · [Reproduction](reproduce.md)

We retain the notation and geometry of Sections 1, 3–5 of the main proof. In particular $r_n$ minimizes dilation on the vertices of a regular $n$-gon. Both results below strengthen the comparison with the 36 sites. The 14-mark proof stands on its own.

## A. A smaller asymptotic bound

**Claim A.** $\limsup_{n\to\infty}r_n\le1.445060$.

Use [the 22-mark layout](input/circle.json) with triangle $(0,10,18)$ and zero displacement charges. Its smallest gap is $1000/10^{10}$ turns. The same topology test, nine routes, short-arc cutoff $0.45$ and continuous triangle calculation in [continuous.py](continuous.py) work with the new target. The 231 sector pairs require 998 splits, ending in 198 short rectangles and 1,031 rectangles covered by pairs of triangles. Section 5 gives

$$
r_n\le1.445060+\frac{22\pi}{0.98n}.
$$

This proves Claim A without testing any particular polygon size.

## B. A bound for every size

**Claim B.** $\sup_{n\ge3}r_n\le1.445100$.

Claim A alone controls an upper limit. For a uniform inequality we pay for rounding within each route on the tail and construct graphs directly on the remaining polygons.

### B1. The tail, starting at 714286

Use [the displacement certificate](input/tail.json), with the same marks, triangle and hubs and a displacement allowance $\eta=7000/10^{10}$ turns. Before computing the shortest prices in $H$, charge each individual middle step an extra $J(2\eta)$, rounded up. For each route charge both exits an extra $J(\eta)$ each, again rounded up. These charges dominate the changes proved in Section 5. They are constants in the interpolation, so the curvature bounds stay valid. The short-arc test needs no charge.

With these prices, the target $1.445100$ passes after 453 splits with 198 short and 486 route rectangles. For $n\ge714286$ we have $1/(2n)\le\eta$, since $714285\cdot14000<10^{10}\le714286\cdot14000$. The certificate already includes the rounding cost. Some gaps are smaller than $\eta$, so retaining the spokes at merged marks is essential.

### B2. Direct constructions for 3 through 714285

The [layout file](input/layouts.txt) starts with the number of layouts, six. Each layout has three lines. They give $m,a,b$ for triangle $(0,a,b)$, then $m+1$ cut integers in units of $10^{-10}$ turns, then $m$ hub indices. Layouts are numbered from zero. Normally we use layout 0, rounding its positions $x_i$ to $X_i=\lfloor nx_i+1/2\rfloor$. The [override file](input/exceptions-all.txt) specifies 3,732 replacements after its count line. Each row gives $n$, the layout number and the full list $X_0,\ldots,X_m$ in **vertex indices**. These integers replace the default positions directly. No size is skipped.

[Preprocessing](finite_input.py) checks each abstract layout by the order test in Section 3, validates the replacements and supplies the hub lists and mark chords to the [finite checker](finite.cpp). For each size the checker requires

$$
0=X_0\le\cdots\le X_m=n,\qquad 20(X_{i+1}-X_i)\le9n.
$$

Use the polygon boundary, the triangle and every spoke from an integer in $[X_i,X_{i+1}]$ to $X_{f_i}$, with indices reduced modulo $n$. Include endpoint spokes even in zero-width sectors. To see planarity, put the internal integer vertices in order inside their abstract open sectors, then identify equal cut positions in cyclic order. Any four distinct alternating endpoints after identification would have alternated before. This argument permits arbitrary ordered replacements.

Keep distinct abstract indices even when marks coincide. A step whose endpoints coincide can be realized at zero cost. In the mark graph, use the chord upper prices below and the arc upper prices between neighboring marks. Symmetric Floyd–Warshall updates produce a price matrix. The initial missing-edge cost $8K'$ exceeds even a full boundary traversal, whose scaled cost is at most $\lceil K'\pi\rceil+m$. Thus no final shortest price relies on a missing edge.

### B3. Bounds on prices

Use $K'=10^{12}$ units per length. The preprocessor takes 500,001 samples of $D$ on $[0,1/2]$ spaced by $10^{-6}$ turns. For each, the main proof's integer bounds verify that the stored integer $l_j$ satisfies $l_j\le K'D(j/10^6)\le l_j+2$. Reflect an argument to this half-turn, linearly interpolate the two neighboring lower samples and take the floor. By concavity this gives a lower bound. The interpolation estimate of Section 4 bounds its shortfall by

$$
2+K'\pi^2(10^{-6})^2/8+1<5
$$

units, including the final floor. Add five for chord upper prices. At the half-turn the extra array entry has coefficient zero. For an arc of $x$ vertex steps use $\lceil3141592653590\,x/n\rceil$ since the integer constant is $\lceil K'\pi\rceil$.

### B4. Testing integer query rectangles

Use the same short-arc and same-sector rules as before. For each remaining rectangle split along the same diagonal. At each corner form the nine differences of route upper prices and $\lfloor14451\,D_{\rm low}/10000\rfloor$, where $D_{\rm low}$ is the scaled integer chord lower bound. Include the curvature allowance $\lceil5K'd^2/(4n^2)\rceil$ for each spoke along an axis of width $d$ vertex steps. For $d=0$ or $1$ take zero instead. Every integer query on that axis is then an endpoint, so all vertices with positive barycentric weight have the same coordinate and zero variance along it.

One row nonpositive at every corner suffices. Otherwise, on each triangle `certified` first tries a single row and then two rows $A,B$ of three differences each. It seeks a common $\lambda>0$ such that

$$
A_k+\lambda B_k\le0\quad(k=1,2,3).
$$

If $A_k>0$ we need $B_k<0$ and $\lambda\ge A_k/(-B_k)$. If $B_k>0$ we need $A_k\le0$ and $\lambda\le(-A_k)/B_k$. The remaining coordinates impose no restriction. Both rows have a positive entry if the single-row test failed, so the maximum lower bound is positive and the minimum upper bound finite for any admissible pair. Cross multiplication compares them exactly. At each query the same inequality then holds for the barycentric averages. At least one route has nonpositive average and therefore fits the budget. The construction never needs to mix paths.

If either triangle is inconclusive, subdivide the longer integer interval $[a,b]$ into $[a,z]$ and $[z+1,b]$ for $z=\lfloor(a+b)/2\rfloor$. The union contains every lattice point. Failure on a singleton fails that size. Degenerate triangles obey the same convex-combination bound.

### B5. Arithmetic and coverage

For $n\le714285$, the cut-rounding numerator is below $7.2\cdot10^{15}$, the interpolation numerator is at most $714285K'$ and the arc numerator is below $2.25\cdot10^{18}$. Target products are at most $14451K'$ and matrix sums at most $16K'$. These fit signed 64-bit integers. The curvature numerator starts with a signed 128-bit factor and stays below $3\cdot10^{24}$. Even allowing $8K'$ for a middle step, two full-circle exits and two full-width allowances, each absolute row entry is below $20K'$. The comparison products are below $10^{27}$ and fit signed 128-bit integers. Vertex sums, short-arc tests and array indices fit signed 32-bit integers. Each worker records a separate status per size. The final pass checks for failures, the total count and use of all overrides.

The run checked all 714,283 sizes. It visited 601,529,332 rectangles, accepted 133,202,199 via the two triangle tests after the common-corner test, and encountered 1,376,837 collapsed sectors. No size was unresolved. Together with B1 this proves Claim B. Consequently

$$
W-\sup_{n\ge3}r_n>0.000225922419711586706166.
$$

This does not establish whether any finite regular polygon attains the regular supremum.
