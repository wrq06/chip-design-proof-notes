# Three-dimensional rectilinear Steiner ratio for at most eight terminals

Let (P) be a set of at most eight points in `ℝ³` with the Manhattan metric. Then `MST(P) ≤ (5/3) SMT(P)`. The constant is sharp for this cardinality range: the six signed unit axes have all pairwise distances 2 and a common center giving a Steiner tree of length 6, while the sum of the coordinate spans lower-bounds every tree by 6.

This is a restricted result toward [Graham and Hwang's general 1976 rectilinear ratio question](https://mathweb.ucsd.edu/~ronspubs/76_10_steiner_trees.pdf#page=4). It does not assert the inequality at arbitrary terminal counts. Related to multilayer rectilinear interconnect as a geometric length problem, not to process design rules, timing, or congestion.

## Diameter reduction

Take any embedded rectilinear tree spanning (P) of length (W), pruning nonterminal leaves. Its intrinsic diameter (D) is attained at some pair of terminals (including a degenerate endpoint if there is only one point). If (D\ge W/3), traverse its diameter path once and all other branches twice. Ordering terminals by first visit and shortcutting by the ambient metric gives a spanning path of length at most (2W-D\le 5W/3). No new Steiner points are used by this path.

Otherwise the intrinsic midpoint (c) of a diameter path is within intrinsic distance (D/2<W/6) of every terminal: if a terminal's projection to the path is at distance (u) from the first endpoint and height (h) off the path, then (h\le\min(u,D-u)), so its distance to (c) is (h+|u-D/2|\le D/2). Set (R=W/6). All ambient radii (r_v=\lVert v-c\rVert_1) are at most (R). If there are at most six terminals, an arbitrary terminal star costs at most (2R(6-1)=10R), done.

## Six signed bins and maximum assignment

Write the displacement from (c) as the six nonnegative signed-axis entries (p_{v,j}) ((+/-) for each of three axes). Then (r_v=\sum_jp_{v,j}), and
$$
\lVert u-v\rVert_1=\sum_j |p_{u,j}-p_{v,j}|
=r_u+r_v-2\sum_j\min(p_{u,j},p_{v,j}).
$$
Among all assignments of the six bins to six distinct terminals (v_j), choose one maximizing (\sum_jp_{v_j,j}). For any unmatched (u), (p_{u,j}\le p_{v_j,j}) for every (j): replacing just (v_j) by (u) would otherwise increase the objective.

With seven terminals, join all six (v_j) to the unmatched (u). The six star edges cost at most
$$
\sum_j(r_{v_j}+r_u-2p_{u,j})=\sum_jr_{v_j}+4r_u\le 10R.
$$

## Eight terminals

Name the two unmatched terminals (u,v), with radii (a\le b), and put (\Delta=b-a). Write (x_j=p_{u,j}-p_{v,j}), so (\sum_jx_j=-\Delta). Join (u,v) to one another, at cost (\sum_j|x_j|). Attach each matched terminal (v_j) to whichever of the two centers gives the smaller upper estimate. The cost to attach (v_j) is at most
$$
r_{v_j}+\min(a-2p_{u,j},b-2p_{v,j})
=r_{v_j}+\frac{a+b}{2}-p_{u,j}-p_{v,j}-|x_j+\Delta/2|.
$$
Summing all seven edges gives a tree of cost at most
$$
6R+2(a+b)+\sum_j(|x_j|-|x_j+\Delta/2|).
$$
Every summand in the last sum is at most (\Delta/2). If some (x_j\ge0), that term is exactly (-\Delta/2), so the sum is at most (2\Delta). Otherwise (\sum_j|x_j|=\Delta), while (\sum_j|x_j+\Delta/2|\ge|-\Delta+3\Delta|=2\Delta). Thus the same bound (2\Delta) holds. The entire cost is at most (6R+2(a+b)+2\Delta=6R+4b\le10R=5W/3).

The argument applies to every spanning rectilinear tree (W); take the infimum. It also extends to any instance whose optimal rectilinear tree decomposes along original terminals into subtrees touching at most eight terminals each: the union of local terminal MSTs connects the original terminal set.

## A sharp limitation of the radius-only method

The six unit axes and the three face centers `(1,1,1)/3, (1,-1,-1)/3, (-1,1,-1)/3` lie in the unit `ℓ1` ball, but their terminal MST has length (32/3>10). All distinct pairs are separated by at least (4/3), and the edges of length (4/3) are connected, giving the exact cost. Thus a nine-terminal proof cannot replace the intrinsic tree assumptions by membership in a ball of radius (W/6) alone. This configuration is not a counterexample to the conjecture.

## Same argument in higher dimension

For each integer dimension `d≥2`, it proves the conjectured bound `MST≤(2−1/d) SMT` for at most `2d+2` terminals. Set `M=2d` signed bins. The large-diameter shortcut applies when `D≥W/d`; otherwise each radius is at most `R=W/M`. At most `M` terminals are handled by a star of cost at most `2(M−1)R`. One unmatched center gives the bound `MR+(M−2)r_u≤2(M−1)R`. With two unmatched centers the corresponding double-star bound is
$$
MR+(M/2-1)(a+b)+\sum_j(|x_j|-|x_j+\Delta/2|).
$$
If some (x_j\ge0), the sum is at most `(M/2−1)Δ` by one negative summand and (M-1) upper bounds. Otherwise the triangle inequality bounds the sum by `(2−M/2)Δ≤(M/2−1)Δ`. Total cost is at most `MR+(M−2)b≤2(M−1)R`. The signed coordinate vertices realize equality within this cardinality range. The all-cardinalities conjecture is not claimed.

## Verification

`SteinerRadius.lean` checks the full three-dimensional small-radius stage for seven and eight terminals: the signed-axis metric identities, existence of a maximum assignment and its dominance, and a spanning parent-pointer tree of total length at most `10R`. The tree-center/diameter traversal reduction above is a written mathematical proof, not currently encoded in this Lean file. The higher-dimensional observation is also written above. From a mathlib v4.19.0 checkout with its compiled dependencies and Lean v4.19.0 on your PATH, run `bash /absolute/path/to/this/directory/check_steiner.sh`. The script also checks the nine-point radius-method obstruction in integer arithmetic.

For literature context, see Cieslik's [Conjecture 4.3.2](https://math-inf.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/boldt/pdf-dateien/cieslik-steiner-ratio.pdf#page=41). The planar case is known without a cardinality restriction. This note does not assert priority.
