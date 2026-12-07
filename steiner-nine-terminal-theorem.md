# A certificate for the nine-terminal rectilinear Steiner bound

**Theorem.** For every set of at most nine points in the three-dimensional rectilinear metric, the terminal minimum spanning tree length is at most five thirds of the Steiner minimum tree length.

Download and extract the [exact certificate archive](nine-terminal-steiner-certificate.zip), then run `python3 -I verify_nine.py` on Python 3.10 or newer, with assertions enabled. The replay uses two separate exact implementations (exhaustive binary vertex assignments and a rooted-tree dynamic program), standard-library Python, and no optimization software, external data, or internet. An additional independently implemented checker is available as `python3 -I independent_audit.py certificates complete`. A complete successful run of the main checker ends with `NINE VERIFIED: ALL SIX SEVEN-JUNCTION BINARY CORE CLASSES`. The method can be checked without trusting the procedure that proposed the rational witnesses.

## Context

[Graham and Hwang, *A Remark on Steiner Minimal Trees* (1976), p. 180](https://mathweb.ucsd.edu/~ronspubs/76_10_steiner_trees.pdf#page=4) proposed the reciprocal bound $d/(2d-1)$ for general finite sets in the $d$-dimensional rectilinear metric. The result here establishes its three-dimensional value $3/5$ in the convention SMT/MST when the number of terminals is at most nine. It does not settle the unrestricted conjecture in three dimensions.

## Abstract binary reduction

The cases of zero or one distinct terminal are immediate. Otherwise, start with any finite rectilinear tree connecting the terminals. Treat each original terminal as a labelled pendant copy at its original position, connected with an extra edge of length zero. Pad to nine labels, using more coincident copies if needed. Delete unlabelled tips and suppress unlabelled vertices of degree two. An edge created by suppression can be evaluated by the Manhattan distance between its endpoints, which is at most the original path length by the triangle inequality. Refine any vertex of degree greater than three into a tree of colocated degree-three vertices with zero internal lengths, distributing its incident edges among the new vertices. This does not increase length. The result has exactly nine labelled leaves, all seven nonterminal vertices have degree three, and its nonterminal core is a tree on seven vertices with maximum degree at most three. For each such core, the number of leaves attached at a vertex is three minus its degree in the core. Repeated terminal locations do not change the MST value: contract zero-distance copies for one direction and join them with zero edges for the other.

The catalogue enumerates all six-edge simple graphs on seven vertices and keeps exactly the connected graphs with maximum degree at most three. A rooted tree is encoded recursively by the sorted multiset of its child strings, with delimiters. Minimizing the string over all choices of root gives an unrooted identifier that matches exactly on isomorphic trees. The check proves that the certificate list covers each of the six unrooted core classes exactly once. No geometric restrictions on the directions of edges, or assumptions that the input tree is optimal, enter the certificate. For a direct enumeration, if the core has $b$ trivalent vertices then it has $b+2$ leaves and $5-2b$ bivalent vertices, so $b$ is 0, 1 or 2. With none it is a path. With one, the three positive arm lengths sum to six, giving $(1,1,4)$, $(1,2,3)$ and $(2,2,2)$. With two, there is exactly one bivalent vertex. Suppress it to obtain two adjacent trivalent vertices each with two leaves, then reinsert it on either the central edge or an outer edge. These are the six distinct shapes.

## Endpoint pairs and coarea

Consider any realization of one such topology $T$ with edge lengths equal to endpoint Manhattan distances. For each nonconstant coordinate, take a terminal attaining its minimum and one attaining its maximum. Reflect the coordinate, if necessary, to order those two labels canonically. Every cut at a positive gap between successive distinct terminal levels then separates the two labels in that direction. A constant coordinate has no such cut, so any pair may be used. Permute the coordinates as needed to order the three pairs. There are $\binom{36+3-1}{3}=8436$ unordered multisets, including repeated pairs. The verifier expands the recorded representatives using only genuine automorphisms obtained by permuting leaves attached to a common hub. It checks that the expanded sets equal the full family of pair multisets. Reversing the orientation of a pair under such a relabeling can be absorbed by a coordinate reflection. As an independent checksum, if a core has $c$ cherries (two leaves at the same hub), an element swapping $p$ cherries fixes $f=\binom{9-2p}{2}+p$ terminal pairs. Its other $(36-f)/2$ pair-orbits have size two. It therefore fixes $\binom{f+2}{3}+f(36-f)/2$ pair multisets of size three: use only fixed pairs, or a whole two-orbit plus one fixed pair. Averaging over the $2^c$ cherry switches gives 1,304, 2,080 and 3,325 pair-multiset orbits for $c=4,3,2$ respectively. The six shapes have 12,173 such roots in total.

For a root family, each binary comparison of terminal coordinates selects its appropriate child (ties satisfy both weak inequalities). If the coordinate of $i$ is at most that of $j$, every lower shore containing $j$ contains $i$. The two comparison outcomes exhaust all possibilities. The verifier checks both children and every allowable cut, so every real realization admits a certified leaf with all its positive-gap cuts intact.

Let $p_T(S)$ denote the least possible number of edges crossing a binary coloring of the vertices of $T$ with the fixed terminal shore $S$. For each positive coordinate gap of width $g$, integration of threshold crossings charges the actual embedded tree at least $g p_T(S)$. Terminal-to-terminal Manhattan distances are exactly the sum of these weighted split distance contributions. Coordinate portions outside the terminal ranges, if any, can only add to the tree length.

At every accepting leaf the checker has a single nonnegative rational edge vector $y$ on the complete graph of the nine labels, of total mass eight, with every induced set of $s$ labels carrying at most $s-1$ mass on its internal edges. With any nonnegative terminal edge weights, $y$ costs at least the weight of the terminal MST: at each weight threshold $t$, the graph of edges of weight at most $t$ has $c(t)$ components. The rank inequalities bound the mass on these edges by $9-c(t)$. Therefore at least $c(t)-1$ mass lies on edges of weight greater than $t$, and Kruskal's MST uses exactly $c(t)-1$ such edges. Integrating the inequality over thresholds proves the cost comparison without needing any unverified polytope statement.

The same row $y$ for all three axes satisfies $3y(\delta S)\le 5p_T(S)$ at every allowed shore, by exact integer checks. Multiply by each gap width and sum. The result is
\[
 3\,\mathrm{MST}\le 3\sum_e y_e d_e
 \le 5\sum_{\text{coordinate gaps}}g\,p_T(S)
 \le 5\,\mathrm{length}(T).
\]
Apply it to a binary refinement of an actual SMT (or take the infimum over connecting trees). The finite replay certifies the continuous coordinate problem, not merely a finite sample of coordinates.

## Sharpness within the stated cardinality range

The six terminals $\{\pm e_1,\pm e_2,\pm e_3\}$ have pairwise Manhattan distance two, so their terminal MST has length ten. The six unit segments to the origin give a Steiner tree of length six, and six is a lower bound: the sum of the spans on the three coordinates is six, and every connected tree must pay at least each coordinate span in that coordinate. Thus the factor $5/3$ cannot be reduced even for at most nine terminals.

This is an AI-assisted research certificate. It does not claim peer review, priority, or the bound for more than nine terminals.

The six certificates use 12,173 endpoint-pair orbit roots, 11,989 rational witness rows, and 14,091 comparison branches, finishing in 26,264 certified subfamilies. The included transcripts are exact successful replays.
