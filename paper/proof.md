# Regular polygons fall short of the worst case

MercuryOM · Computer-assisted proof · [Overview](README.md) · [Reproduction](reproduce.md)

## 1. The claim and the comparison

For a finite set $P$ of at least three distinct planar sites, take a triangulation to be an inclusion-maximal crossing-free straight-line graph on $P$. Edges have Euclidean length. Write

$$
m(P)=\min_T\max_{u,v\in P,\ u\ne v}\frac{d_T(u,v)}{|u-v|},
\qquad W=\sup_P m(P),\qquad r_n=m(R_n),
$$

where $d_T$ is shortest-path length and $R_n$ consists of the vertices of a regular $n$-gon. No extra vertices are available. All examples used here have no collinear triple. On these inputs the minimum is unchanged if we allow any connected plane straight-line graph. Indeed, add permissible edges until maximality. The graph stays on the same sites, this process terminates and no distance increases. Conversely every triangulation is eligible.

Fekete, Keldenich and Perk conjectured that the asymptotic value for regular polygons equals the worst case for general point sets. See [the two versions](sources.md). The following strict separation rules out equality even with the upper limit in place of a limit.

**Theorem.** For the [36 sites](input/Z.csv) denoted by $Z$,

$$
\limsup_{n\to\infty}r_n\ \le\ 1.445200
\ <\ L=1.445325922419711586706166\ <\ m(Z)\ \le\ W .
$$

All stated decimal thresholds are exact rationals. We need a lower bound against **every** plane graph on just one input. On the other side, **one** graph per large regular polygon must serve every pair of vertices. To build these graphs, we first design routes on a circle and then move their junctions onto the input vertices. The argument ends in Section 5. Neither the [stronger bounds](extensions.md) nor any finite sweep over polygon sizes enters it.

## 2. A lower bound from 36 sites

### Integer relaxation

Number the rows of the coordinate file from zero. The checker [lower_check.py](lower_check.py) verifies distinctness and all 7,140 triples. The smallest absolute doubled triangle area is 4895611739765346625738458. Testing which lines through two sites leave every other site on the same side gives 24 hull edges and 12 interior sites.

Index all 630 unordered pairs lexicographically, starting at zero. An index can denote an edge or a demand for a short path. For edges $ab,cd$ put $u=b-a$, $v=d-c$, $z=c-a$ and $D=\det(u,v)$. Solving $a+su=c+tv$ gives $s=\det(z,v)/D$ and $t=\det(z,u)/D$ when $D\ne0$. A conflict requires both parameters strictly between zero and one. Parallel edges cannot cross properly. Comparing numerator and denominator with their signs gives exactly 57,348 conflicting pairs. Write $C_e$ for the set of edges conflicting with $e$.

Let $A=10^{15}$ and assign each pair $e$ a weight and a budget

$$
w_e=\lfloor A|e|\rfloor,\qquad B_e=\lfloor L(w_e+1)\rfloor.
$$

The checker uses integer square roots of $A^2|e|^2$ and checks the two bounding squares. If a graph had dilation at most $L$, every demand $t$ would have a path $Q$ satisfying

$$
\sum_{e\in Q}w_e\le A\sum_{e\in Q}|e|\le AL|t|<L(w_t+1).
$$

Thus the integer sum would be at most $B_t$. It suffices to refute this relaxed requirement.

### How to read the exclusion tree

The current set $G$ of allowed edges starts complete. It may contain crossings. Its plane subgraphs are the candidates still to exclude. Write $\mathrm{bad}(G,t)$ if even in $G$ no path for demand $t$ costs at most $B_t$. The function `over` runs Dijkstra's algorithm using $w$. Since all weights are positive, it can discard every prefix over budget. It accepts a contradiction only if the queue empties without reaching the target.

The [certificate](trace.txt) contains only instructions and pair indices. For each instruction the checker rebuilds the relevant graph and tests the indicated claim.

| Instruction | Required check | What remains to prove |
|---|---|---|
| `X t` | $\mathrm{bad}(G,t)$ | Nothing. Every subgraph fails the same demand. |
| `D e t` | $e\in G$ and $\mathrm{bad}(G\setminus C_e,t)$ | Continue with $G\setminus\{e\}$. Every plane graph that uses $e$ avoids all of $C_e$ and has just been excluded. |
| `S e` | $e\in G$ and $G\cap C_e\ne\varnothing$ | Prove both $G\setminus C_e$ and $G\setminus\{e\}$ impossible, in that order. |

For the split, a plane graph containing $e$ belongs to the first child. A graph omitting $e$ belongs to the second. Overlap is harmless. A stack processes this preorder tree and must be empty exactly when the file ends. No distance supplied by a search program is trusted.

The replay verifies 42,437 deletions, 456 splits and 457 terminal contradictions, with at most 128 splits on a branch. Induction from the leaves excludes every candidate at the root. There are finitely many graphs on $Z$, so the attained minimum satisfies **$m(Z)>L$**.

## 3. Routes on the circle

Use a circle of diameter one and measure positions in turns. For $0\le s\le1$, put

$$
J(s)=\pi s,\qquad D(s)=\sin(\pi s).
$$

These are the length along an arc of $s$ turns and the straight distance between its ends. We use the [14-mark layout](input/cut1.json). Divide `cuts` by $M=10^{10}$ to obtain $0=x_0<\cdots<x_m=1$, with $m=14$. Mark $m$ is mark 0. The three chords linking marks 0, 6 and 10 form a triangle. Include the circumference. In each closed sector $[x_i,x_{i+1}]$ connect every position directly to the mark $f_i$ specified by `fans`.

| Sectors in order | Hub indices in the same order |
|---|---|
| 0 through 5 | 0, 4, 3, 4, 0, 6 |
| 6 through 9 | 6, 8, 6, 10 |
| 10 through 13 | 10, 0, 12, 0 |

For example, the fan at 0 leaves a gap between sectors 0 and 4. Mark 4 serves the two sides of this gap and mark 3 serves the middle. This nesting allows shortcuts in opposite directions. Both adjacent fans serve a shared sector endpoint. Routes use finitely many arcs and chords and may change chords only at endpoints.

**Why the chords do not cross.** Two chords with four distinct endpoints cross properly exactly when their endpoints alternate in circular order. The line through one chord separates the two open arcs that it cuts off. To test the order, `topology` in [continuous.py](continuous.py) labels mark $i$ by $3i$ and inserts two representatives $3i+1,3i+2$ into each open sector, cyclically. The ordered points $(k,k^2)$ are in convex position, with orientation determinant $(b-a)(c-a)(c-b)$ for indices $a,b,c$. The checker tests the triangle, all spokes from the representatives and both sector ends, and the auxiliary boundary edges. Any crossing of two actual chords would involve at most two interior positions per sector. Replacing those positions by representatives in order preserves alternation. The finite test therefore suffices.

**Nine route choices.** On the marks alone retain the triangle, all endpoint spokes and the arcs between consecutive marks. Using upper bounds for each cost, `matrix` computes a table $H$ of shortest costs by Dijkstra from every mark. Each entry pays for an actual walk. A simple path with at most $m-1$ steps suffices. For a position $x$ in sector $i$, the three exits lead to marks $i,i+1,f_i$ at respective costs

$$
J(x-x_i),\quad J(x_{i+1}-x),\quad D(|x-x_{f_i}|).
$$

For each pair of exits, pay both exit costs and the corresponding entry of $H$. It suffices for any one of these nine prices to fit the budget. The edges available to all pairs are fixed in advance.

**Short arcs.** Set $g=0.45$ and $\tau=1.445200$. By concavity of $D$ and $D(0)=0$, $J(s)/D(s)$ is nondecreasing for $0<s\le1/2$. The checker proves $J(g)<\tau D(g)$ and $D(g)>0.98$. A shorter arc of at most $g$ turns thus suffices by itself. This covers every same-sector pair, since all widths are at most $g$. It also covers nearby points across the seam at 0. For all remaining pairs the straight distance exceeds $0.98$.

## 4. Certifying every pair of positions

Here is the continuous calculation in `verify`. It covers real positions, including those between all the integer grid coordinates used to describe the layout.

### A triangle bound for each route

For each $i<j$ start with the product of the two closed sectors. For a current rectangle $[a,b]\times[c,d]$, we have $b\le c$. If $d-a\le g$ or $c-b\ge1-g$, the entire rectangle is short. Otherwise split it along the diagonal from $(a,c)$ to $(b,d)$ into two closed triangles.

On either triangle write $(x,y)$ as a convex combination of its three vertices with weights $\lambda_v$. For route $r$, let $F_r$ be its price minus $\tau D(y-x)$. The middle price is constant and arc exits are affine. Concavity gives

$$
-\tau D(y-x)\le\sum_v\lambda_v[-\tau D(y_v-x_v)] .
$$

A spoke exit has cost $p(x)=D(|x-x_f|)$. Its hub is a mark outside the open sector, so the absolute value has a fixed affine expression there and up to the endpoints. Hence $|p''|\le\pi^2$. Expand around the weighted mean $x$. The first-order terms cancel, giving

$$
p(x)-\sum_v\lambda_v p(x_v)
\le \frac{\pi^2}{2}\sum_v\lambda_v(x_v-x)^2
\le \frac{\pi^2}{8}(b-a)^2
\le \frac54(b-a)^2.
$$

The variance about the mean is at most the mean squared distance from the interval midpoint. Apply the same argument to a spoke at $y$, with width $d-c$.

At each vertex, take upper prices for the exits and middle, subtract the target times a **lower** bound on straight distance, and add the width allowance for each spoke used by that route. Let $q_{rv}$ be the resulting integer upper bound in common scaled units. Then $F_r$ in those units is at most $\sum_v\lambda_v q_{rv}$. The route chosen may vary across a triangle.

### Ruling out simultaneous failure

If all routes exceeded the budget somewhere, the corresponding barycentric weights would satisfy all nine inequalities

$$
\sum_v\lambda_v q_{rv}\ge0 .
$$

The function `no_common_point` clips the closed barycentric triangle by these closed half-planes. It represents weights by nonnegative integer triples up to positive scaling. On a polygon edge with endpoint triples $u,v$ and opposite signed evaluations $h_u,h_v$, the new intersection is represented by $|h_v|u+|h_u|v$. This is a positive combination on the edge with evaluation zero. Removing a common factor preserves it. Points of zero evaluation are kept, even for a segment or a singleton. Empty intersection proves coverage.

If either triangle remains inconclusive, bisect the longer side of the original rectangle at an integer grid coordinate, sharing the dividing line. If neither side exceeds one grid unit and the test still fails, the checker raises an error. It never substitutes a sample for an unresolved rectangle. Starting from 91 sector pairs, the replay makes 366 splits and verifies 71 short rectangles and 386 pairs of triangles. The 457 leaves account for every root and split.

### Integer enclosures

All lengths in this check are scaled by $K=10^{18}$. The tangent addition formula gives $\pi/4=\arctan(1/2)+\arctan(1/3)$. The alternating sums with 36 and 37 terms bound each arctangent from below and above. Rational comparisons give

$$
P=3141592653589793238<K\pi<P+1.
$$

For $j$ grid units the arc upper bound is $\lceil(P+1)j/M\rceil$. To enclose a chord, reflect to the half-turn and use the angle $z=\lfloor P\min(j,M-j)/M\rfloor/K$. Its downward error is less than $2/K$. The sine terms decrease in absolute value on this range. Starting with $z$, bound successive absolute terms by multiplying by $z^2/((2k)(2k+1))$ for $k=1,\ldots,14$, rounding outward after each multiplication in scaled units. Subtract upper magnitudes in a lower sum and lower magnitudes in an upper sum. Stop the lower sum at degree 27 and the upper at degree 29. Sine is nondecreasing and 1-Lipschitz on the reflected interval, so adding two units to the upper sum accounts for the angle error. Intersect with $[0,K]$.

The width allowances are rounded up. The target is `ppm` divided by $10^6$. Cross multiplication uses unbounded integers. Together these checks prove that every distinct pair has a route priced at most $\tau$ times its straight distance.

## 5. Transfer to the original vertices

For $R_n$ use the periodic lift

$$
q(x)=\frac{\lfloor nx+1/2\rfloor}{n},\qquad \eta=\frac{1}{2n}.
$$

This map is nondecreasing, satisfies $q(x+1)=q(x)+1$, moves any position by at most $\eta$ turns and fixes every input vertex. Map both ends of every triangle edge and every spoke by $q$, reduce modulo one and add the polygon boundary. Delete loops and duplicates. The resulting graph is finite. If several marks merge, keep the images of **all** incident spokes, including both endpoint spokes of a collapsed sector.

Four distinct alternating image endpoints would have alternating preimages by monotonicity and periodicity. This would give an original crossing. The polygon boundary crosses no chord. Thus all routes below use one plane straight-line graph on precisely the input vertices.

For an arc step from $u$ to $v$ with $u\le v$, the corresponding boundary walk costs at most

$$
\pi(q(v)-q(u))\le\pi(v-u)+2\pi\eta .
$$

This uses chord length at most arc length on every boundary edge. The lift also handles a step across the seam. Reverse steps obey the same bound. For a chord the triangle inequality gives the same additive increase, since each endpoint moves by Euclidean distance at most $\pi\eta$. With one endpoint fixed, either increase is at most $\pi\eta$.

Now choose a continuous route for each pair at its **original** positions. Both query points stay fixed, so the denominator never changes. Short pairs follow the boundary without extra cost over their short arc. For the others, the two exits and at most $m-1$ middle steps add at most $2m\pi\eta$. Dividing by the original distance, then completing the graph to a triangulation, gives

$$
r_n\le1.445200+\frac{14\pi}{0.98n}<1.445200+\frac{45}{n}.
$$

In particular $n\ge360000$ gives $r_n<1.445325<L$. Taking the upper limit and applying Section 2 proves the theorem. No convergence assumption is needed.

**If the general worst case is also taken asymptotically.** For each $N>36$ add $N-36$ sites farther than $L\,\mathrm{diam}(Z)$ from every old site, avoiding the finitely many lines through earlier pairs at each step. A path between old sites meeting its budget at stretch $L$ cannot visit a new site. Restricting a purported solution to the old sites would contradict Section 2. Thus even the lower limit of the size-$N$ general suprema is at least $L$, still strictly above the regular upper limit.

The example has interior sites. This comparison leaves the worst case for convex point sets open, as well as the exact general constant and the numerical value of the regular upper limit.
