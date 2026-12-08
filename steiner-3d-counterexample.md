# A counterexample to the three-dimensional rectilinear Steiner ratio conjecture

**Theorem.** In three-dimensional Manhattan space there exists a set of 37 terminals with a terminal minimum spanning tree (MST) of length 132 and a rectilinear Steiner tree of length 79. Thus its Steiner minimum tree (SMT) satisfies SMT/MST ≤ 79/132 < 3/5. The construction yields the stronger asymptotic upper bound 13/22 on the infimum of SMT/MST. No exact value, minimum counterexample size, or claim of priority is asserted.

## Coordinates and feasible host

Identify a point by its axial coordinate x and its transverse offset in the yz-plane. Cycle through the signed unit vectors (+y, −y, +z, −z). For j = 0,…,N−1, call the four cyclic directions starting at index j modulo four a, b, c, h. Put the following terminals in module j:

| Axial coordinate | Transverse offsets |
|---:|---|
| 4j | 2c, 2h |
| 4j+1 | a |
| 4j+2 | 2b, b+h |
| 4j+3 | c |

Add the terminal at (−1,−1,0). These are 6N+1 distinct points. Take the x-axis spine from −1 to 4N−1, costing 4N. At each odd station (including −1), add its unit transverse arm, costing 2N+1. At each 4j add the two length-two arms, costing 4N total. At each 4j+2 go one unit along b, then branch along b and h to the two terminals, costing 3N total. All transverse blocks are trees at distinct slices and meet the spine only at their gates. This gives a connected rectilinear tree of length 13N+1.

## Exact terminal MST

All terminals have the same checkerboard parity, so nonzero Manhattan distances are even. A distance-two pair can only have axial separation 0, 1, or 2. In one slice, the only pairs of distance two are the two tips at each 4j+2: the tips at 4j have transverse distance four. For adjacent slices, the odd station has a signed direction absent from the even station's transverse support. The odd directions adjacent to 4j are b and a, while those adjacent to 4j+2 are a and c. The distance across any such adjacency is therefore four. This includes the initial station; at the far boundary only the existing neighbor matters. For separation two, transverse offsets must be identical: successive odd-slice labels differ, and consecutive even-slice sets are {2c,2h}, {2b,b+h}, {2h,2a}, with neighboring sets disjoint.

Consequently there are exactly N disjoint length-two pairs. Length-four edges between consecutive slices already connect all points. Kruskal therefore uses N length-two edges and 5N length-four edges, for an exact MST length of 22N. Taking N=6 gives 3·132=396>395=5·79. Taking N to infinity yields inf SMT/MST ≤ 13/22. The upper bound uses explicit feasible trees and requires no claim that they are optimal.

## Verification and context

Run the companion JavaScript verifier using Node.js. It reconstructs the host and terminal coordinates, checks unit length, connectedness and acyclicity of the host, and computes the exact Kruskal cost. No dependencies are required.

The conjectural ratio d/(2d−1) for the rectilinear metric appears in [Graham and Hwang (1976), pp. 180–181](https://mathweb.ucsd.edu/~ronspubs/76_10_steiner_trees.pdf#page=4) and as Conjecture 4.3.2 in [Cieslik, The Steiner Ratio](https://math-inf.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/boldt/pdf-dateien/cieslik-steiner-ratio.pdf#page=41). For related earlier chained configurations approaching 5/3 in the reciprocal convention, see [Kahng and Robins (1992), §III and Fig. 4](https://www.cs.virginia.edu/~robins/papers/On_Performance_Bounds_for_a_Class_of_Rectilinear_Steiner_Tree_Heuristics.pdf#page=3). The planar 2/3 theorem is unaffected. This note and its check were prepared with AI assistance.

**Rights notice.** All rights reserved. Public access to this note and its accompanying verification file does not grant a reuse license. No Creative Commons license is granted for these files.
