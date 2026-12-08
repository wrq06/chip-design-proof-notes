# Three-dimensional rectilinear Steiner ratio: 8 December 2026 checkpoint

Scope: these results do not settle the unrestricted MST ≤ (5/3) SMT conjecture. The [nine-terminal certificate](steiner-nine-terminal-theorem.md) is unchanged. Bounds relative to a stated reference tree are not automatically bounds relative to an unknown optimum.

## 1. Single-axis routing with no repeated edges

Fix any axis in any optimal rectilinear tree. All physical edges parallel to that axis can be partitioned among paths joining true terminals, monotone in the chosen coordinate, with no transverse edge used by two such paths. This is an application of classical cut/flow duality for rectilinear length (see [Cabot, Francis and Stary](https://doi.org/10.1080/05695557008974743)); no priority claim is made.

Subdivide at terminals, junctions and bends. Orient every axial edge positively and give it one unit of flow. In each transverse plane let b(v) be the axial indegree minus outdegree at v. For a set S of vertices containing no terminal in a plane, let k count its transverse cut edges. Moving S by a small signed displacement t axially keeps internal lengths, changes normal boundary lengths by t times the sum of b(v) over S, and costs at most k|t| to reconnect transverse cut edges. Since either sign is feasible and the union can only be shorter, optimality implies |sum b(v)| ≤ k.

Solve for a signed transverse flow of capacity one and divergence b(v) at hidden vertices. Temporarily contract true terminals into one reservoir with the residual divergence; for a plane without terminals the whole-component cut forces total divergence zero. The inequalities just proved, using complements for cuts containing the reservoir, are precisely integral-flow feasibility. Expand the reservoir and pair incoming and outgoing units at each hidden vertex. Paths start and stop at true terminals; there is no cycle in the underlying tree. Discard any path with no axial edge. Flow values on cuts with no terminal on one side are forced, since divergence summed on that side equals the flow through its cut.

The three axis families are not automatically a connected terminal graph. For hubs (0,0,0), (1,0,0) take terminal triples {(-1,0,0),(0,-1,0),(0,0,-1)} and {(2,0,0),(1,1,0),(1,0,1)}. Host length 7 equals the sum of coordinate spans. Within each triple all distances are 2; between triples all are 3. The exact MST is 11. Fixing the three opposite-axis pairs costs 9 and leaves three components requiring at least 4 more, above the 35/3 budget. This rules out freezing those pairs, not flexible axis routing.

## 2. Comb theorem with interval exposure

Let a spine of length L have real terminals at its two ends. Other terminals have gate arclengths x_i and displacement norms r_i from their gates. Set R = sum r_i. Group displacement vectors with compatible coordinate signs and a coordinatewise magnitude ordering in each group. Let W_g be the union length of [x_i−r_i,x_i+r_i] clipped to [0,L] for members of group g. Then

> MST ≤ min(L + 2R, L + R + (sum W_g)/2).

In particular, four groups suffice for 5/3. A bent rectilinear spine may use all six signed axis directions if each tooth is transverse to its own straight segment and its interval lies within that segment: at almost every station at most four groups contribute. More generally when R>2L, exposure ≤4(L+R)/3 suffices.

For the proof, order terminals by station with anchors first and last. Connect each nonfirst terminal to its nearest predecessor. Write its link length d_i^−, savings s_i^−=max(0,2r_i−d_i^−), and A_i=max over j≤i of x_j−r_j. The triangle inequality yields d_i^−−2r_i≤x_i−r_i−A_(i−1), so positive excess sums to at most L by telescoping the increments of A. The tree costs at most L+2R−sum s_i^−. Reverse the order for the successor tree with savings s_i^+. Within a group the surviving nonempty intervals [x_i−r_i+s_i^−,x_i+r_i−s_i^+] are inside [0,L] by the anchors and have disjoint interiors: for i<j the distance is at most x_j−x_i+|r_i−r_j|, so the savings at the larger radius suffice to remove any overlap. Summing their signed lengths gives at most W_g (negative lengths help). Average the two tree bounds to obtain the result.

## 3. Degree-four branching cores with arbitrary radii

Let a core tree of length H have maximum degree four. At each vertex v there are two distinct true terminals v±a_v e, along a common unit axis e, with all true marks distinct. Set A=sum a_v. The terminal MST is at most 5(H+2A)/3 for arbitrary positive radii. No assumption of monotonic radii or planar core is needed. The comparison cost is the stated additive host cost, and both real tips must be present at each vertex.

Build a spanning tree on the positive tips, then attach the negative tips by rungs of total length 2A. Keep equal-radius edges. Assign each other edge to its higher-radius endpoint; these disjoint edge groups are descending fans. Replace each fan by a tree on the same positive-tip vertices, preserving connectivity and edge count. An edge between two child tips costs at most the sum of their original spoke lengths plus their absolute radius difference; for the center its spoke length is zero.

For a fan at radius a, let d be its lower-neighbor count, h its higher-neighbor count, and r_0≤...≤r_(d−1) the lower radii. The center is vertex d and ij denotes {i,j}. Below are triples of replacement trees. The summed degree of each child is ≤5, so the average horizontal bill is ≤5/3 of the old spoke sum. The summed radius-cut counts dotted with successive radius gaps and divided by three give a vertical bill b; select the cheapest tree.

| d | Summed cut counts | Witness trees |
|---|---|---|
| 2 | (4,3) | 01 02 / 01 12 / 01 12 |
| 2 | (3,4) | 01 12 / 01 12 / 02 12 |
| 3 | (4,3,4) | 01 02 23 / 01 12 23 / 01 13 23 |
| 3 | (5,4,3) | 01 02 03 / 01 12 23 / 01 12 23 |
| 4 | (5,4,3,4) | 01 02 03 34 / 01 12 23 34 / 01 12 24 34 |

We need 9(4a/3−b)+sum r_i ≥ ha; these transfers cancel when summed over unequal edges. For d=0, use b=0; for d=1, b=a−r_0. For d=2 take the better triple: the left side is 13r_0+r_1+3 max(r_1−r_0,a−r_1), at least 2a by splitting at r_1=a/2. For d=3 if r_1+r_2≥a the first triple leaves nonnegative slack; otherwise the second gives left side 3a−2(r_1+r_2)+16r_0≥a. For d=4 the left side is 16r_0−2r_1−2r_2+4r_3≥0. In each case h≤4−d. The positive tree therefore costs at most 5H/3+4A/3, and adding the rungs finishes the bound.

## 4. Multiple attachments sharing one old edge

Fix connected true-terminal trees for disjoint modules. Remove the old edge ef once, contract each module, and retain e,f as singletons. Each permitted quotient edge is weighted by the minimum distance between true vertices of its two components; omit ef when requiring replacement. Quotient MST gives the exact added cost among completions retaining the fixed local trees. A quotient tree lifts along its realizing pairs, while every completion projects to a connected graph.

More explicitly, for gates p_i ordered on a monotone e–f route, let A_i be the set of selectable true-tip offsets from p_i. Linking successive components independently yields the upper bound d(e,f)+dist(0,A_1)+sum dist(A_i,A_(i+1))+dist(A_k,0). Use closest offsets for each pair and telescope the gate distances. For repeated height sets {u,2u}, {2u,3u}, {3u,u}, successive offset sets intersect even though the whole sequence has no common offset. Over full triples, the seam above d(e,f) is at most 2u regardless of module count. An ordered path forced to use one tip per module changes height by at least u per triple. This compares stitching methods, not unrestricted MSTs.

The outstanding step is to coordinate different axes on arbitrary branching optimal hosts and prove a connected terminal network within the 5/3 budget.
