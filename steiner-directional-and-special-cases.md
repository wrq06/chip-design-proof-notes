# Three-dimensional rectilinear Steiner ratio: a directional counterexample and two positive cases

**Research note; not peer reviewed.** This note continues [the earlier cut-rounding note](steiner-cut-rounding.md). It disproves a proposed directional strengthening and proves several restricted positive results. The general three-dimensional inequality MST ≤ (5/3) SMT is not settled here. AI-assisted research; no priority claim.

Here MST is the minimum spanning tree on the terminals with Manhattan edge lengths. SMT is the minimum total length of a rectilinear connecting tree, which may use additional vertices. Write W_x, W_y, W_z for the directional lengths of an embedded tree.

## 1. A directional strengthening fails even if we choose the best optimal tree

Take six base terminal locations in this order:

    (2,1,1), (5,-1,0), (3,0,-1), (6,1,1), (4,2,0), (0,0,0).

Scale the coordinates by (4,5,5). Then the terminal MST is 87, whereas **every** ordinary optimal Steiner tree has directional budget W_x + 2W_y + 2W_z = 86.

Indeed the cheapest terminal edge has cost 16 (03), the next cost 17 (25), and all others cost at least 18. The edges 03,25,04,05,12 form a spanning tree with costs 16,17,18,18,18. This proves optimality without a tie-breaking assumption.

For unscaled coordinates there is a tree with directional lengths (9,3,2). Use auxiliary points numbered 6 to 9, respectively (3,0,0), (4,0,0), (4,1,0), (4,1,1), and edges 65,62,67,71,78,84,89,93,90. For 71 use the shortest bend via (5,0,0). Give the unscaled coordinate lengths weights (a,5,5). The exact Steiner optima at a=3,4,5 are 52,61,70, as independently reproducible below. For any length-optimal tree at a=4, let X be its unscaled x-length and B its (unscaled) sum of y- and z-lengths. Then 4X+5B=61. The same tree evaluated at 3 and 5 gives 3X+5B≥52 and 5X+5B≥70. Thus X=9, B=5. In the scaled metric this gives W_x=36, W_y+W_z=25 and the claimed budget 86. The ordinary ratio is 87/61, below 5/3.

**Exact replay.** Work on the Cartesian product of the distinct terminal coordinate values. Restriction to this grid does not increase the optimum; see also [Du and Hwang's grid reduction](https://epubs.siam.org/doi/10.1137/0221059). For completeness: clamp to the terminal coordinate ranges and, in each coordinate gap, round all vertices in that gap to its two boundary levels with a common uniformly chosen threshold within the gap. This fixes terminals, is order-preserving, and preserves expected length in each coordinate. Some outcome therefore has no larger length; join rounded vertices rectilinearly and discard cycles. On the resulting grid, use the usual terminal-subset dynamic program: split at a common branch vertex and then propagate by shortest path distances. The following code uses just integer arithmetic.

```python
from itertools import product
p = [(2,1,1),(5,-1,0),(3,0,-1),(6,1,1),(4,2,0),(0,0,0)]
v = list(product(*(sorted({q[j] for q in p}) for j in range(3))))
def steiner(a):
    def dist(x, y):
        return sum(w * abs(s-t) for w,s,t in zip((a,5,5),x,y))
    d = [[dist(x,y) for y in v] for x in v]
    dp = {}
    for m in range(1, 1 << len(p)):
        if m & (m-1) == 0:
            dp[m] = d[v.index(p[m.bit_length()-1])]
            continue
        z = [10**9] * len(v)
        s = (m-1) & m
        while s:
            t = m ^ s
            if s < t:
                z = [min(x,y+w) for x,y,w in zip(z,dp[s],dp[t])]
            s = (s-1) & m
        dp[m] = [min(x+y for x,y in zip(row,z)) for row in d]
    return min(dp[(1 << len(p))-1])
assert len(v) == 72
assert [steiner(a) for a in (3,4,5)] == [52,61,70]
```

## 2. Equal root-to-terminal lengths imply the conjectured bound

Let T be a finite rectilinear tree in dimension d≥2, of length W, rooted at c. Suppose every terminal is at the same **tree distance** R from c; the path need not be a shortest path in the ambient space. Then MST ≤ (2−1/d)W, with no restriction on terminal count.

Prune nonterminal leaves. Lift each vertex to 2d nonnegative coordinates, one for cumulative movement along each signed coordinate direction on its path from c. These coordinates are nondecreasing along root paths. Their sum is tree depth; taking the signed difference of each opposing pair and adding c recovers the original point and is nonexpanding in the Manhattan metric.

Fix one lifted coordinate j. Let W_j be the total increase of coordinate j along tree edges and M_j its maximum at a terminal. Order terminals by nonincreasing lifted coordinate j. Attach each terminal u after the first to an earlier v with deepest common ancestor (break geometric depth ties by combinatorial depth). Let w denote their common ancestor. Every descendant terminal cluster is connected inside the resulting terminal tree: its first terminal may attach outside, but every later terminal can attach to someone earlier inside, which wins over every outside choice. In particular a tree edge with m terminals below it appears in exactly m−1 common-ancestor paths. Summing edge increments gives:

    sum over attachments of depth(w) = nR − W,
    sum over attachments of lifted coordinate j at w = sum over all terminals of coordinate j − W_j.

For an attachment u→v, the sum of componentwise overlaps (coordinate minima) is at least depth(w) plus the increase of coordinate j from w to u, since u was ordered after v. The lifted distance is 2R minus twice that overlap. The coordinate j at the first terminal is M_j. Summing proves MST ≤ 2W − 2R − 2(W_j − M_j). There are 2d coordinates, their W_j sum to W, and each M_j≤R. The best of these bounds is therefore at most (2−1/d)W. For d=3 this is 5/3. The equal-intrinsic-depth condition is essential to this proof as written.

## 3. Two matched layers have the stronger 3/2 bound

For a nonempty finite planar set A and H>0, put P=A×{0,H}. Then

    MST(P) ≤ (3/2) SMT(P) − H/2.

Use a Steiner optimum on the terminal coordinate grid, justified by rounding as above. Its vertical edges cost H. If a vertical edge separated no paired copies (a,0),(a,H), deleting it splits the tree into two components each having a terminal set invariant under exchanging the two layers. Reflect either component across the midplane. The former endpoints of the deleted edge now coincide, producing a connected network spanning every terminal, shorter by at least H. Contradiction.

Thus each vertical edge can be moved, at equal cost, to the column of some pair it separates: delete the original edge and link the paired terminals in the two components. Iterating for edges not already in terminal columns yields an optimum with vertical edges only between true terminals. Cutting the k≥1 vertical edges leaves planar horizontal components. Each can be replaced by a minimum spanning tree on its original terminals at at most 3/2 its length, by [Hwang's planar rectilinear Steiner-ratio theorem](https://epubs.siam.org/doi/10.1137/0130013). Restoring the k vertical edges gives MST≤(3/2)(SMT−kH)+kH≤(3/2)SMT−H/2.

The additive inequality is tight: let A be the four unit axis tips in the plane and H>8. A network with one vertical edge costs 8+H<2H, so an optimum must use exactly one vertical edge; each layer costs at least 4. The terminal MST has weight 12+H, since each layer must first join its four terminals by three edges of length 2. This case does not cover unmatched or arbitrarily placed layers.

## 4. A complete elimination when each full component has at most two branch vertices

Split a rectilinear Steiner optimum at any original terminal that is not a leaf. It suffices to prove the desired bound separately on each resulting component: their local terminal trees connect through the split terminals. We show that the bound holds whenever each component has at most two nonterminal branch vertices after suppressing bends of degree two.

At a branch vertex, the signed coordinate supports of the displacements of its incident arcs are disjoint. Indeed, an arc with no junction in its interior can be taken to be a shortest path between its endpoints. If two incident displacements share a signed coordinate, both arcs can be rerouted to share a positive initial segment in that direction, strictly shortening the union. Consequently degree is at most six, and degree six forces six pure axial spokes. One hub therefore has at most six terminal leaves, covered by the [small-cardinality bound](steiner-bounded-cardinality.md). For two hubs, the same bound covers up to eight leaves; since each hub has at most five leaves, only nine and ten remain.

In the nine-leaf case let hubs A and B have five and four leaves, respectively. The hub edge is axial and has length h. Let p and q be the respective shortest leaf-arm lengths, and express the sum of all arm lengths as S=5p+4q+u, so W=S+h. Since A uses all six signed directions and B has degree five, at least two distinct pairs of leaves use the same pure lateral direction, one from each hub. To see this, B has only five signed directions left after its central edge; four leaf arms can therefore include at most one non-axial arm, and at most one of its pure arms is not lateral. Connect each group by a star centered at its shortest leaf and choose the cheaper of these two bridges. Across the two disjoint pairs, the total leaf-arm excesses above p and q are at most u. The triangle inequality then gives the terminal spanning tree bound

    M ≤ W+3p+2q+|p−q|+u/2.

For p≥q this is ≤5W/3 unless 2p>5q+2h+u/2; in that regime use the global star centered at the shortest B leaf, of cost ≤S+7q+5h. Its cost is ≤5W/3 because 13q+10h≤10p+2u. For q≥p the two-star construction is enough unless q>4p+2h+u/2; use the global star at the shortest A leaf, of cost ≤S+7p+4h, and 11p+7h≤8q+2u follows.

With ten leaves there are five per hub, both hubs have degree six, and there are four distinct matching lateral bridges. Now S=5p+5q+u and the local stars give M≤W+3p+3q+|p−q|+u/4. By symmetry take p≥q. This is ≤5W/3 unless 2p>4q+2h+5u/4; then the global star at the shortest B leaf has cost ≤S+8q+5h, sufficient since 14q+10h≤10p+2u. This completes the two-hub class; it does not address arbitrary unequal arms at three or more branch vertices.

## Companion certificate: three junctions and nine terminals

A [separate note](steiner-three-hub-certificates.md) checks all three-junction, nine-terminal full Steiner trees using [replayable integer certificates](steiner-three-hub-certificates.zip). The structural reduction gives 4,058 maximal signed configurations; the archived certificate uses 2,398 representatives after residual symmetry in one family. Both the archived verifier and an unquotiented full sweep were independently run. This rules out all strict nine-terminal counterexamples with at most three junctions; it does not prove the nine-terminal case without that restriction.

## What remains open

The failure in Section 1 rules out proving the general three-dimensional 5/3 bound by applying the stated directional bound separately along each axis, even with optimal topology selection. Sections 2–4 allow arbitrarily many terminals but require, respectively, an equal-depth tree, matched layers, or a Steiner optimum that splits at terminals into components with at most two branch vertices. These conditions do not hold for general three-dimensional instances.