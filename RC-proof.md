# Exact moment collisions in positive RC ladders

For positive weights (p_i) summing to one and distinct time constants (x_i>0), use the transfer (H(s)=\sum_i p_i/(1+s x_i)). Its step response to a unit step is (F(t)=1-\sum_i p_i e^{-t/x_i}), and its kth impulse-response moment is (k!\sum_i p_i x_i^k) for integer (k\ge0). This follows by integrating each exponential impulse, or by differentiating the transfer at zero.

## A fixed pair of moment values

Let (0<a\le1/2), (b=(3-a)/(1-a)), (p=(b-1)/(b-a)). Direct substitution gives (pa+(1-p)b=1) and (pa^2+(1-p)b^2=3): raw moments are 1 and 6. Both weights are positive. Let the slow comparison use (a=1/2), so (b=5) and (p=8/9). The fast branch has (p\ge2/3); its exponential tail is less than (1/2) at (2a), while the slow response has tail above (1/2) through time (1/4). Continuity and strict monotonicity yield the unique half crossings, and taking (a) arbitrarily small proves any desired ratio. The two supplied real-arithmetic proofs of the tail bounds and intermediate-value step are in `TwoPole.lean`.

A source resistor of resistance 1 feeds the observed node. At that node connect a grounded capacitor (C_1=ab/z) and a branch consisting of (R_2=z/C_2) in series with a grounded (C_2=(z-a)(b-z)/z), where (z=pb+(1-p)a). These components are positive because (a<z<b). The load admittance is (s C_1+s C_2/(1+s z)); the voltage divider gives (H(s)=(1+sz)/[(1+sa)(1+sb)]) by the Lean-checked cross multiplication.

## Any fixed finite number of moments

Fix (m\ge1) and desired ratio (L>0). Take distinct nodes (x_0=\varepsilon<1, x_1=1, x_i=(i-1)M) for (2\le i\le m+1). Barycentric weights (w_i=1/\prod_{j\ne i}(x_i-x_j)) annihilate each (x^k) for (0\le k\le m): interpolate (x^k) at all (m+2) nodes and compare its zero coefficient of degree (m+1). This interpolation identity is checked in `MomentMatching.lean`. The signs alternate, and the positive and negative totals have equal absolute value. Splitting them gives two probability measures with exactly identical moments through order (m).

For fixed (\varepsilon), (|w_0|=\Theta(M^{-m})), while each (|w_i|) for (i\ge2) is (O(M^{-(m+1)})), by the factors in the displayed product. Choose large enough (M) for the mixture containing (x_0) to put more than (3/4) there. Its 50% time is less than (\varepsilon\log 3). Every node in the other mixture is at least 1, so its time is at least (\log 2). Select (0<\varepsilon<\min(1,\log 2/(L\log 3))) first, then select (M). All chosen nodes and weights can be rational.

### Positive physical realization, and sharp order

At distinct negative poles of (H) all residues are positive. Between consecutive poles (H) strictly decreases from positive infinity to negative infinity, so its (n-1) zeros are simple, negative, and interlaced with the (n) poles. For (Y=1/H-1), each residue at a zero (-d_j) of (H) equals (1/H'(-d_j)<0). The linear term of (Y) at infinity is (Cs) with (C=(\sum p_i/x_i)^{-1}>0). Since (Y(0)=0), the partial fractions give exactly (Y=Cs+\sum_j b_j s/(s+d_j)), with (b_j=-1/[d_j H'(-d_j)]>0). This gives a grounded tap capacitor and one positive series-(RC) arm per term. A unit source resistor yields the desired (H).

An unbranched ladder can also be obtained: write (G=Y-Cs), (B=\sum b_j), (D=B-G=\sum b_jd_j/(s+d_j)). Extract a shunt (C) followed by series resistance (1/B). The remaining admittance is (B^2/D-B), which has the same form by the preceding pole/zero argument with one fewer finite pole. Iterate to a pure capacitor. This extraction uses rational arithmetic when the transfer coefficients are rational.

The two mixtures have a total of exactly (m+2) nodes and use at most (\lceil(m+2)/2\rceil) capacitors each. This total order is optimal among any distinct strictly proper rational transfers of orders (n_1,n_2) with finite DC value: the numerator of their difference after cross multiplication has degree at most (n_1+n_2-1), but matching moments through (m) forces a zero of order at least (m+1) at zero, so (n_1+n_2\ge m+2).

This is a worst-case nonidentifiability result from a fixed number of moments. The common moment vector in the all-order construction as presented here may depend on the desired ratio. It does not rule out useful error bounds with additional model information.

## Sharp two-moment criterion

In the class of finite positive exponential mixtures above, let (a=M_1) and (b=M_2/2) for feasible normalized data. There is a strictly positive lower bound on the 50% time shared by all mixtures with these moments **if and only if** (b<2a^2), i.e. (M_2<4M_1^2). This is a stronger, data-dependent statement than an arbitrarily bad worst case. For (b<2a^2) a certified lower floor is ((2a^2-b)^2/[16a(2a^2+b)]). For (b\ge2a^2), including equality, any positive candidate floor is violated by some positive two-pole response with those very moments. See `MomentThreshold.lean` for the inequalities, including the endpoint. Together with the positive two-capacitor realization, this is also an obstruction for grounded RC taps; the positive direction applies to positive exponential mixtures, not to arbitrary outputs of all RC trees.
