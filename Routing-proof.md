# Two-pin rectilinear routing transfers

In a rectangle with pins (P=(a,0)), (Q=(b,H)) where (0\le a\le b\le W), join these and two boundary ports ((0,u),(W,v)) for (0\le u,v\le H). Put (D=b-a). Then the optimal union length is
$$
 W+H+\min(D,\max(0,u-v)).
$$

For the reduction to three full quartet topologies, attach zero-length leaves to any labeled terminal that is not already a leaf. Prune unnecessary unlabeled leaves, suppress degree-two vertices (their incident path costs at least Manhattan distance), and split higher degree junctions at zero length into trivalent junctions. This gives one of the three quartet topologies without increasing its abstract metric cost. Conversely any metric quartet can be drawn by minimizing Manhattan paths between its vertices, and taking their union and discarding cycles costs no more. This standard geometric reduction is used on paper; Lean checks the real-valued abstract minimum and the claims below.

For any ordered rectangle (u\le U, v\le V) of port heights, the positive Monge defect of the cost is at most (\min(D,\max(0,H-D))), and this bound is attainable. Thus the transfer is Monge exactly when (D=0) or (D\ge H).

It nevertheless admits a linear-time min-plus update over two sorted port lists. Given incoming costs (f(u)), the outgoing cost at (v), after subtracting (W+H), is
$$
 \min\left(D+\min_u f(u),\quad \min_{u\le v} f(u),\quad \min_{u>v}(f(u)+u)-v\right).
$$
This follows by commuting the minimizations over the cap and the hinge, then splitting at (u=v). Prefix/suffix minima and a merge of the sorted lists suffice. This update is not presently Lean-checked, and does not settle complexity for arbitrary sparse narrow strips.

The same Lean file checks the closed form for arbitrary finite serial composition of such transfer penalties. Write a single penalty as `clip(p,u−v)+clip(q,v−u)`, with `clip(c,r)=min(c,max(0,r))`. The composed penalty has the componentwise minima of the individual nonnegative caps. For the lower bound apply the clipped triangle inequality in each direction. For the upper bound put the entire change between ports at the block with minimum cap in its direction; all other transitions stay level. This applies to a strip with successively separated two-pin blocks: when each pin-free gap is wider than the strip height, the cited narrow-strip single-crossing property justifies cutting and gluing optimal blocks. The geometric single-crossing property is a literature input, not part of the Lean proof.

For the four-terminal wire-length formula, [Construction of All Rectilinear Steiner Minimum Trees on the Hanan Grid and Its Applications to VLSI Design](https://eecs.wsu.edu/~daehyun/pubs/2020/2020tcad.pdf), p. 2, already gives the relevant position class (up to coordinate symmetry) and its two length vectors; the formula here is that special case. The scope of these notes is the formalized formula, its Monge defect and serial transfer.
