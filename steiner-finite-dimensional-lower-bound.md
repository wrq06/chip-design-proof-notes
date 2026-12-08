# A uniform Steiner-ratio gap above one half in finite-dimensional normed spaces

Ruiqi Wang · Xi’an Jiaotong-Liverpool University, Suzhou, China

For a finite set of at least two distinct terminals S in a real normed space X, let M(S) be the length of a terminal minimum spanning tree and W(S) the infimum of the lengths of finite Steiner trees joining S (with norm lengths). Let ρ(X) be the infimum of W(S)/M(S).

**Theorem.** In every real d-dimensional normed space, d ≥ 1,
```text
ρ(X) ≥ 1 / [2 − 1/(4 · 5^d · ln(4 · 5^d))] > 1/2.
```
For three-dimensional Manhattan space the argument gives
```text
1 / [2 − 2/(45 ln 45)] ≤ ρ(ℓ₁³) ≤ 13/22.
```
The left endpoint is approximately 0.50294. It is not claimed to be sharp. The upper endpoint is from the [periodic counterexample family](https://doi.org/10.5281/zenodo.24971473).

## 1. A counter for tree distance and ambient distance

Fix any finite tree T spanning S whose edges carry their norm lengths, and let W be its length. Subdivide at the terminals and contract zero-length edges. Regard T as a real tree with a map to X given by constant-speed linear interpolation on each edge. This map does not increase distances; its injectivity is not required. Terminals may be internal vertices. Let h(x) be the intrinsic distance from x to the nearest terminal, H its maximum, and root T at a maximizer. Write U for the total length of edge portions on which h increases away from that root. The function h is piecewise affine of slope +1 or −1 along each edge: any path from the interior of an edge to a terminal exits through an endpoint, and each endpoint yields one affine candidate.

For a regular level t between 0 and H, let a(t) and k(t) count the components of Q(t) = {h ≤ t} and {h > t}, respectively. Set a(t) = 1 for t ≥ H. The incidence of these low and high components is a tree: each regular crossing gives one edge, connectivity follows from T, and a cycle would produce a cycle in T. There are a(t)+k(t)−1 crossings. Exactly k(t)−1 crossings are increasing away from the root, one entrance into each high component other than the root component. Indeed a connected subtree has a unique entry toward it from the root. Counting edge lengths by level therefore gives
```text
W = ∫₀ᴴ (a(t)+k(t)−1) dt,   U = ∫₀ᴴ (k(t)−1) dt,   ∫₀ᴴ a(t) dt = W−U.
```
Let c_T(q) and c_X(q) count terminal components when pairs of distance at most q are joined, using tree and norm distances respectively. The intrinsic balls of radius t intersect precisely when their centers are at distance at most 2t. Thus c_T(2t)=a(t). Kruskal’s algorithm expresses MST length as the integral of component count minus one (cf. the discrete-sum version in [Chazelle, Rubinfeld and Trevisan, Claim 5](https://www.cs.princeton.edu/courses/archive/spr04/cos598B/bib/ChazelleRT-mst.pdf#page=8)). If M_T denotes the intrinsic terminal MST length, M the ambient one, and J=M_T−M, then
```text
2W − M_T = 2H + 2U,    J = ∫₀^∞ (c_T(q)−c_X(q)) dq ≥ 0.
```

## 2. Independent shortcuts at a fixed scale

Suppose the norm unit ball is covered by K sets of diameter at most 2−η, with K ≥ 2 and 0 < η ≤ 1. Assign each point to one of its covering sets. Choose λ>K, and consider regular t∈(0,H) with λt regular if below H. Call a component of Q(t) marked when it has exactly one boundary crossing, its portal. Every low component has at least one crossing; the sum of its number of crossings minus one over all low components is k(t)−1. Thus there are at least a(t)−(k(t)−1) marks.

Work inside Q(λt). Every component of Q(t) is contained in one of its components. Contract all the low components and delete the contracted vertices corresponding to components with more than one portal. A contracted low component in Q(λt) has exactly its full portal degree, since a short segment beyond each portal remains below λt. Each deletion increases the component count by at most its degree minus one (and later deletions can only reduce degrees). There are therefore at most a(λt)+k(t)−1 remaining trees. The marks in them are leaves, with isolated marks allowed.

In each remaining tree, root at an unmarked point or subdivide an edge to make an unmarked root. Refine high-degree vertices into binary trees by zero-length edges for this combinatorial step. Until at most K marks remain, take a deepest vertex whose subtree has at least K+1 ungrouped marks. Its two children have at most K each, so the group has K+1 to 2K marks; remove all those marks from further consideration. Paths joining a pair drawn from each such group are edge-disjoint: the path stays below its group root, and no later pair can enter the corresponding descendant subtree from outside, since all marks there have been removed. A cycle-free tree path cannot enter and leave that same subtree through its single attaching edge. Discarding at most K marks per remaining tree gives at least
```text
P(t) ≥ [a(t)−K a(λt)−(K+1)(k(t)−1)]/(2K)
```
groups, with the inequality still valid when its right hand side is negative.

At the portal of each marked component choose a nearest terminal. The tail from portal to that terminal has intrinsic length t and along it h decreases at unit speed, by the triangle inequality and the equality h=t at the portal. Since the global root is outside the marked component, the tail is directed away from the root and contributes zero increasing length. For a terminal p and portal v, the displacement (p−v)/t in X lies in the unit ball. Each group contains two tails whose normalized displacements belong to the same covering set. If their portals are v,w, the ambient chord between the terminals has length at most the length of the portal-to-portal path plus (2−η)t. The entire intrinsic path has those two tails of length t; thus the ambient chord saves at least ηt.

Expand the paired paths back into T. They are still edge-disjoint since different marked components have disjoint tails and contracted multiportal components were removed. All portions outside the two tails have heights in [t,λt]: they cannot traverse another pendant low component or enter a deleted one. Let U_[t,λt] be the outward-increasing length at heights in this band. The sum of the increasing lengths U(P) over the paired paths is at most U_[t,λt].

## 3. Charging savings without double counting

For a paired path P with least common ancestor v in the globally rooted T, its length is 2h(v)+2U(P): each rooted half-path ends at height zero and has absolute slope one. The intrinsic threshold for its endpoints to lie in the same component is u(P)=2 max_P h, because the unique path must be contained in Q(q/2). In particular the ambient chord is no longer than u(P)−ηt+2U(P). For every q in [u(P)−max(0,ηt−2U(P)), u(P)), the chord joins distinct intrinsic components. These intervals lie in [(2−η)t,2λt], since the paths extend across distinct low components inside Q(λt).

At any q the active paths, after contracting the Q(q/2) components, remain nonempty and edge-disjoint in a tree. The links between their respective endpoint components are independent: a cycle of added links would give a nonempty closed walk in this quotient tree traversing each used path edge exactly once, impossible. The ambient threshold graph includes the intrinsic graph and all active links, so c_T(q)−c_X(q) is at least the active count. Integrating at fixed t gives
```text
∫_{(2−η)t}^{2λt} (c_T−c_X) dq ≥ η t P(t) − 2U_[t,λt].
```
Integrate in dt/t over (0,H). For each q the range of log t on the left has width at most L=ln(2λ/(2−η)), and each increasing edge portion is charged over log-width at most ln λ. Using ∫₀ᴴ a(λt)dt=(W−U)/λ+H(1−1/λ), we obtain
```text
LJ ≥ η[(1−K/λ)W − (K−K/λ)H − (K+2−K/λ)U]/(2K) − 2(ln λ)U.
```
The negative H coefficient has magnitude at most η/2 < 2L. The U coefficient beyond 2ln λ has magnitude at most η, while 2ln(2/(2−η)) ≥ η. Adding 2LH+2LU thus yields
```text
2W−M ≥ ε W,    ε = η(1−K/λ)/(2K ln(2λ/(2−η))).
```
Consequently M ≤ (2−ε)W. Since this holds for every finite spanning tree, it holds for the Steiner infimum.

## 4. The covers and constants

In d dimensions choose a maximal subset of the unit ball with distances strictly greater than 1/2. The open radius-1/4 balls about these points are disjoint and lie within the radius-5/4 ball. Comparing volumes shows that at most 5^d points can be chosen, and maximality implies a cover by radius-1/2 balls. Their diameter is at most 1. Take K=5^d, η=1 and λ=2K to obtain ε=1/(4K ln(4K)).

In ℓ₁³ partition the unit ball by a signed coordinate of maximum absolute value, resolving ties consistently. If x,y are in the same cell, that coordinate cancels at least twice the smaller of the two magnitudes on it. Each magnitude there is at least one third of the corresponding norm. Thus the cell diameter is at most max(‖x‖₁,‖y‖₁)+(1/3)min(‖x‖₁,‖y‖₁) ≤ 4/3. Here K=6, η=2/3. Taking λ=30 gives ε=2/(45 ln 45).

## Context and scope

The assertion of a strict uniform gap above one half in each fixed dimension is formulated as [Conjecture 4.11.4 in Dietmar Cieslik’s report](https://math-inf.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/boldt/pdf-dateien/cieslik-steiner-ratio.pdf#page=61). The report describes the Albrecht–Cieslik estimate 0.5212 for three-dimensional ℓₚ spaces with additional conjectural assumptions (Theorem 4.10.3). The proof above uses neither such assumption. No claim of historical priority or optimal constants is made. This is an analytic argument, with no computational assumption. Prepared with AI assistance.

**Rights notice.** All rights reserved. This document is publicly available for download and citation only. No Creative Commons or other reuse license is granted.
