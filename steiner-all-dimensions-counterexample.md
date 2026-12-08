# Periodic counterexamples to the rectilinear Steiner ratio conjecture in every dimension at least three

Ruiqi Wang · Xi’an Jiaotong-Liverpool University, Suzhou, China

Write $M(S)$ for the terminal minimum spanning tree length in the Manhattan metric and $W(S)$ for the rectilinear Steiner minimum tree length. This note extends the [original 37-terminal example](https://doi.org/10.5281/zenodo.24970079).

**Theorem.** For every integer $d\ge3$ and $N\ge1$ there is an integer terminal set $S\subset\mathbb R^d$ with $(4d-6)N+1$ terminals such that
```text
M(S) = (12d−14)N,    W(S) = (6d−5)N+1.
```
In three dimensions, the exact reciprocal ratio is $22N/(13N+1)$ and tends to $22/13$. In four dimensions, $N=3$ gives 31 terminals, $M=102$, and $W=58$, with $102/58>7/4$. In all $d\ge3$ the infimum of $W/M$ is at most $(6d-5)/(12d-14)<d/(2d-1)$. No global exact value, minimum counterexample size, or priority claim is made.

## Construction

Write a point as $(x,v)$, where $v$ is transverse to the $x$-axis. Set $K=2(d-1)$ and let $(u_i)$ be the periodic sequence of length $K$ given by $(e_1,-e_1,e_2,-e_2,\ldots,e_{d-1},-e_{d-1})$ in the transverse coordinates. In module $j=0,\ldots,N-1$ let $a=u_j$, $b=u_{j+1}$ and $c=u_{j+2}$; at each axial station put these terminal offsets:

| Station | Offsets |
| ---: | --- |
| $4j$ | $2u$ for each signed direction $u\notin\{a,b\}$ |
| $4j+1$ | $a$ |
| $4j+2$ | $2b$, and $b+u$ for each signed direction $u\notin\{a,b,c\}$ |
| $4j+3$ | $c$ |

Add $(-1,u_1)$. All tips at even stations have transverse norm two: one of $a,c$ equals $-b$, and the mixed offsets use directions on distinct axes. There are $K-2$ tips at each even station and one at each odd station, so all $(2K-2)N+1$ terminals are distinct.

Use the axial spine from $-1$ to $4N-1$. The odd stations add $2N+1$ unit arms. At $4j$ take $K-2$ straight arms of length two. At $4j+2$ go one unit from the spine along $b$, then put one unit edge from $b$ to each of the $K-2$ tips. At that station these edges meet only at their common junction, apart from the first edge meeting the spine. The blocks attach at distinct axial stations and meet the spine only at their own gates. The tree length is $4N+(2N+1)+2(K-2)N+(K-1)N=(3K+1)N+1$.

## Exact terminal MST

All terminals have even checkerboard parity, so all distinct pair distances are even. A length-two pair has axial separation at most two. In one slice, first-even tips have pairwise distance four; second-even tips form a length-two clique because they all equal $b$ plus distinct unit signed directions. Adjacent slices have distances four: the odd tip's signed direction is absent from the support of each even offset. The neighboring odd labels are $b,a$ around $4j$ and $a,c$ around $4j+2$, omitting the unrepresented neighbor at the end. At axial separation two, length two requires identical transverse offsets. Consecutive odd labels differ, since they alternate $a,c$ and $c,u_{j+1}$. Consecutive even slices have no identical offsets: a mixed offset is not a doubled direction, and the doubled direction $2b$ is excluded at both neighboring first-even slices.

Thus the length-two graph consists of $N$ cliques of $K-2$ vertices and isolated tips. Edges of length four connect consecutive slices completely, so Kruskal uses $(K-3)N$ edges of length two and $(K+1)N$ of length four. Hence $M=(6K-2)N$.

## Exact Steiner optimum

For any rectilinear tree of length $L$ and any two terminals $p,q$, a walk from $p$ to $q$ traverses their tree path once and every other edge twice. List the terminals in order of first visit and shortcut in the ambient metric. The resulting terminal spanning path has length no greater than the walk. Therefore $M\le2L-\|p-q\|_1$.

Choose $p=(-1,u_1)$. If the last odd terminal's direction $c$ differs from $u_1$, that terminal is at distance $4N+2$ from $p$. Otherwise take any tip at $4N-2$: its offset has norm two and omits signed direction $c=u_1$, so its transverse distance from $u_1$ is three and its axial distance from $p$ is $4N-1$. In either case $W\ge(M+4N+2)/2=(3K+1)N+1$, matching the constructed tree. This proves the theorem. The finite examples beat $d/(2d-1)$ whenever $(2d-5)N>2d-1$.

## Verification and context

Run `node verify_steiner_all_dimensions.js 4 3` with Node.js. The checker reconstructs the unit-edge host, checks it is a tree spanning all terminals, computes the metric MST independently by Prim's algorithm, and exhibits a terminal pair certifying the Steiner optimum. The proof above covers all parameters; the script is for finite replay.

The proposed general ratio appears in [Graham and Hwang (1976), pp. 180–181](https://mathweb.ucsd.edu/~ronspubs/76_10_steiner_trees.pdf#page=4) and as [Conjecture 4.3.2 in Cieslik's report](https://math-inf.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/boldt/pdf-dateien/cieslik-steiner-ratio.pdf#page=41). For earlier chained configurations, see [Kahng and Robins (1992), §III and Fig. 4](https://www.cs.virginia.edu/~robins/papers/On_Performance_Bounds_for_a_Class_of_Rectilinear_Steiner_Tree_Heuristics.pdf#page=3). The planar $2/3$ theorem is unaffected. This note and its checker were prepared with AI assistance.

**Rights notice.** All rights reserved. These files are publicly available for download and citation only. No Creative Commons or other reuse license is granted.
