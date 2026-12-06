# A computer-assisted bound for the three-junction, nine-terminal rectilinear case

This is a restricted result about ordinary Manhattan lengths in three dimensions. It does **not** prove the inequality for unrestricted nine-terminal sets or for unrestricted terminal counts. Research note, not peer reviewed; AI-assisted; no priority claim.

## Statement

Let (P) be nine terminals in (ℓ_1^3). Suppose a rectilinear Steiner minimum tree for (P) has at most three nonterminal junctions after suppressing degree-two bends. Then

```text
MST(P) ≤ (5/3) SMT(P).
```

The new part here is the case of three junctions and every terminal a leaf. The cases of at most two junctions are addressed in [the accompanying note](steiner-directional-and-special-cases.md). If an original terminal is internal to an optimum, prune and split the tree there. The resulting smaller terminal sets each have at most eight terminals, to which [the small-cardinality result](steiner-bounded-cardinality.md) applies. The replacements connect through original terminals. In particular, any strict nine-terminal counterexample would require at least four nonterminal junctions in every optimum.

## Finite reduction

After suppressing degree-two vertices, a Steiner arc between adjacent junctions or terminals can be taken to be a Manhattan geodesic. At each junction, no two incident displacements can share the same *outgoing signed coordinate*: otherwise reroute them along a shared positive initial segment, strictly shortening their union. Thus the degree is at most six.

The three junctions form a path, and the sum of their degrees is 13. Up to reversing the path, the possible triples of terminal leaves attached to its junctions are:

| Terminal leaves along the path | Maximal sign patterns | Patterns required in the archived check |
| --- | ---: | ---: |
| 5–2–2 | 47 | 47 |
| 3–4–2 | 112 | 112 |
| 5–1–3 | 100 | 100 |
| 4–3–2 | 360 | 360 |
| 4–1–4 | 435 | 435 |
| 4–2–3 | 960 | 960 |
| 3–3–3 | 2,044 | 384 |
| **Total** | **4,058** | **2,398** |

For each axis, reflect it if needed to normalize the two oriented consecutive core displacements to 00, +0, 0+, or ++. Two nonzero opposite signs are impossible: they would use the same outgoing sign at the middle junction. Permute axes to sort these three axis types. Then partition available signed slots among the incident unlabeled leaf arcs without giving the same arc both signs of an axis. It suffices to fill maximal compatible sets of slots: for a hub with at least two leaf arcs, a vacant slot may always be added to an arc other than the at most one using the opposite slot; for a hub with one leaf arc, choose one sign from each free opposing pair. Extra coordinates may be assigned length zero. In the 3–3–3 case, conjugating path reversal with reflections on active axes, as well as permuting equal axis types and freely reflecting unused axes, gives the additional reduction; the verifier enumerates the resulting orbit representatives.

## What the exact certificates establish

A regular coordinate threshold labels the twelve vertices as below or above it. Each geodesic arc crosses it once if the two labels disagree, and not at all if they agree. Every realized labeling is included in the threshold lists constructed from the signed arc supports; these lists may also include additional labelings. Sum their crossing counts by integration over each coordinate to obtain tree length.

A certificate branches on the relative order of two specified vertex coordinates in one axis, checking both weak orders, which jointly cover every embedding. At each final branch it gives a rational vector (x) on the 36 potential terminal edges. The verifier checks:

1. All components are nonnegative, they sum to eight, and the weight of edges within any nonempty proper terminal subset (S) is at most (|S|-1). Thus (x) lies in the spanning-tree polytope, by the standard graphic matroid polytope characterization.
2. For **every** remaining threshold labeling with (c) crossing network arcs, the (x)-weight of the cut on terminals is at most (5c/3).

Integrating (2) bounds the expected length of a terminal spanning tree represented by (x), hence also the terminal MST, by (5/3) of the original tree length. The final verification uses integers only. A floating-point LP was used to *propose* witnesses, not to accept an inequality or to establish that the branches cover all layouts. There is no sampling of arc lengths.

## Reproduce

Unpack `steiner-three-hub-certificates.zip`. With Python 3.10 or newer, run:

```sh
for family in 522 342 513 432 414 423 333; do
  python3 -I verify.py "$family" < "certificates/$family.b64" || exit 1
done
```

Use ordinary Python assertions; do not run with the `-O` flag. The verifier reconstructs every enumerated signed skeleton, checks both children of every comparison, and verifies the cuts and rank inequalities using exact integer arithmetic. It imports only Python standard-library modules.
