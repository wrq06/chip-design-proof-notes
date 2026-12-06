# Rectilinear Steiner ratio in 3D: partial results and exact checks

**Research note, not peer reviewed.** We record a six-terminal obstruction to integral cut rounding, its exact fractional repair, a one-gap theorem, and an exhaustive finite-grid check. None settles the general inequality `MST ≤ (5/3) SMT`. AI-assisted work; no priority claim.

## The cut-rounding question

Let τ be a tree whose leaves are the terminals. An edge of τ induces a terminal split. For a terminal subset S write pτ(S) for the minimum number of disagreeing edges in a binary labeling of τ that is 1 on S and 0 on the other leaves. If the terminals are ordered by an x-coordinate, each gap gives a prefix S. Its minimum contribution to the x-variation on τ is the gap width times pτ(S).

For a spanning tree T on just the terminals, write λT(S) for the number of edges crossing S. A strong directional rounding strategy would demand both:

1. λT(S) ≤ pτ(S) for every x-prefix S;
2. λT(S) ≤ 2 for every split induced by an edge of τ.

The second requirement includes all edges, even those that might contribute zero transverse length in a particular geometric realization. These requirements are stronger than an inequality about total geometric length.

## Integral obstruction

Use the six leaves 0 through 5. Three cherries A={0,1}, B={2,3}, C={4,5} are joined at one central vertex. Give the leaves the x-order **0, 1, 2, 4, 3, 5**.

| Prefix | pτ |
| :-- | --: |
| {0} | 1 |
| {0,1} | 1 |
| {0,1,2} | 2 |
| {0,1,2,4} | 2 |
| {0,1,2,3,4} | 1 |

For the middle two rows, a single disagreeing edge is impossible: neither prefix is an edge split of τ. Two are attainable. For {0,1,2}, mark the A junction and leaves 0,1,2 as 1 and the rest as 0. For {0,1,2,4}, mark the A junction, central vertex, B and C junctions, and leaves 0,1,2,4 as 1; the only disagreements are then at leaves 3 and 5. The other three rows are edge splits.

Suppose a spanning tree meets both conditions. Every singleton is an edge split of τ, so the spanning tree has maximum degree two. It is a path, and the first and last prefix budgets force endpoints 0 and 5. Each cherry must occur consecutively: two nonconsecutive vertices in one cherry contribute at least three crossing path edges (no cherry contains both endpoints). The path therefore starts 0,1 and ends 4,5. Its two possible middle orders both fail: 2,3 makes {0,1,2,4} cross three edges; 3,2 makes {0,1,2} cross three.

## An exact fractional repair

Give each of these terminal trees probability 1/2. Here 01 means the edge {0,1}.

| Tree | Edges | Loads on the five prefixes in table order |
| :-- | :-- | :-- |
| T₁ | 01, 12, 23, 24, 35 | (1,1,2,1,1) |
| T₂ | 01, 14, 23, 34, 45 | (1,1,2,3,1) |
| Mean | | (1,1,2,2,1) |

The mean singleton loads in order 0,…,5 are (1,2,2,2,2,1), and the mean loads on A, B, C are (1,2,2). These are all the edge splits of τ. Thus the fractional version satisfies every budget exactly or with slack, although the integral version is infeasible.

Why the average is relevant: when a length is a nonnegative weighted sum of cut loads, the expected length satisfies the same weighted bound. At least one tree in the support then satisfies the *total length* bound, even though no individual tree has to meet each cut budget.

## Scope

The example rules out a simultaneous **single-tree, per-cut** guarantee. It does not rule out fractional rounding in general, nor does it decide the unrestricted geometric problem. The natural follow-up is to test fractional feasibility for larger trees and ordered chains of coordinate cuts. The separate [bounded-cardinality note](steiner-bounded-cardinality.md) gives the sharp small-terminal result.

## Exact replay

The following Python 3 script uses only the standard library. It computes the binary cut budgets by enumerating internal labels, then checks all 1,296 terminal trees using Prüfer words.

```python
from itertools import product

V = set(range(6))
prefixes = [{0}, {0,1}, {0,1,2}, {0,1,2,4}, {0,1,2,3,4}]
cherries = [{0,1}, {2,3}, {4,5}]
splits = [{i} for i in range(6)] + cherries
skeleton = [(i, 6 + i//2) for i in range(6)] + [(i, 9) for i in range(6, 9)]

def load(edges, cut):
    return sum((a in cut) != (b in cut) for a,b in edges)

def prufer(word):
    left = V.copy()
    out = []
    for i, a in enumerate(word):
        b = min(left.difference(word[i:]))
        out.append((a,b))
        left.remove(b)
    return out + [tuple(sorted(left))]

p = [min(load(skeleton, cut | {6+i for i in range(4) if mask >> i & 1})
         for mask in range(16)) for cut in prefixes]
assert p == [1,1,2,2,1]
cuts, caps = prefixes + splits, p + [2]*9
trees = [prufer(word) for word in product(range(6), repeat=4)]
assert len(trees) == 1296
assert not any(all(load(T,cut) <= cap for cut,cap in zip(cuts,caps)) for T in trees)
T1 = [(0,1),(1,2),(2,3),(2,4),(3,5)]
T2 = [(0,1),(1,4),(2,3),(3,4),(4,5)]
assert all(any(set(T) == set(map(lambda e: tuple(sorted(e)), U)) for U in trees)
           for T in [T1,T2])
assert all(load(T1,cut)+load(T2,cut) <= 2*cap for cut,cap in zip(cuts,caps))
print("1,296 trees checked: no integral solution; fractional pair verified.")
```

## A one-gap saving (proved)

Let T be a rectilinear tree spanning the terminals P, total length W. For a terminal-free coordinate gap I=(a,b), let L=b-a and V be the sum, over tree edges, of the length of the axial projection inside I (subdivide at bends). Then MST(P) ≤ 2W−2V+Lp ≤ 2W−V, where p is the minimum number of binary cut edges extending the given terminal sides on a rooted binary refinement of T. Refine freely by zero-length copies and move internal terminals to zero-length pendant leaves. Thresholding actual coordinates shows Lp≤V by integration.

Binary ordering lemma: For each minimizing root color c there is a child-order-compatible leaf list starting in c with ≤p changes. At each child j let A_j be its optimal colors, p_j its unrestricted optimum. With prescribed parent color c the child including its incident edge costs p_j + 1[c not in A_j], by integrality and flipping an incident edge if needed. Hence intersecting A_j give their intersection at parent, cost p1+p2; otherwise parent has both colors, cost p1+p2+1. In the latter case concatenate child lists, the one supporting c first; at most one join change. In the former case start both lists with c. If either ends with c put that list first. Otherwise both end in the opposite color; reverse the second list. Neither join costs a change. Leaf induction proves the lemma.

The terminal path in this order is a spanning tree. Successive tree paths use each edge at most twice because the descendant leaves are an interval. For axial cost inside I actual terminal distances pay exactly L times the number of changes, ≤Lp. For all other coordinate variation use the twice-traversal upper bound, which gives 2(W−V). If there are only two coordinate levels and T stays within the slab then V=Wx. Even for non-slab-contained trees, all terminal variation along the axis is in the gap, so MST≤Lp+2(Wy+Wz)≤Wx+2(Wy+Wz). A gap with V≥W/3 in an optimum tree certifies 5/3. No assertion of novelty or all-point proof.

## Equally spaced 3 × 3 × 3 grid (exhaustive check)

The check covers every nonempty terminal subset of {0,1,2}³. With ordinary Manhattan costs there are 2,852,287 nonempty symmetry orbits. The largest ratio is 10/6 and the unique equality orbit is the six signed unit coordinate vectors about the cube center. With Steiner edge weights (1,2,2) and the terminal MST still measured in unweighted Manhattan distance, there are 8,481,887 symmetry orbits and the maximum ratio is 1. Neither result covers arbitrary coordinate spacings.

For the Steiner denominator, first clamp the network to the cube. Round each coordinate with the same uniform offset per axis, by applying the floor after adding that offset; this fixes all terminals and preserves expected axial length. Thus some rounding yields no greater total weighted cost. Subdivision into grid edges and cycle removal give a grid tree. For each connected vertex set U, its induced grid spanning tree costs |U|−1 in ordinary costs; for the (1,2,2) costs the optimum is 2(|U|−1)−eₓ(U) because the x-edges are a forest. Minimizing over connected supersets gives the exact denominator. The numerator is computed by integer Kruskal component counts, independently of the Steiner calculation. Symmetries are only used to compare final values.

Save the following as `grid3.cpp`, compile with `g++ -O3 -std=c++20 grid3.cpp -o grid3`, then run `./grid3` and `./grid3 --directional`. The main tables have 2²⁷ entries; allow around 150 MiB of working storage and several seconds or more, depending on hardware.

```cpp
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
// Exact exhaustive analysis of all subsets of {0,1,2}^3. Terminal-MST
// computed by Kruskal component counts; min connected-superset cardinality
// by a downward min-zeta transform.
using U=uint32_t;
constexpr int N=27; constexpr U NN=1u<<N,F=NN-1;
U plusmask[3],minusmask[3],tb[48][3][512];
inline U ext(U b) {
 return b|((b&plusmask[0])<<1)|((b&minusmask[0])>>1)|
 ((b&plusmask[1])<<3)|((b&minusmask[1])>>3)|
 ((b&plusmask[2])<<9)|((b&minusmask[2])>>9);
}
inline U flood(U P,int d){
 U b=P&-P,old;
 do{old=b; U s=b;for(int k=0;k<d;k++)s=ext(s);b=s&P;}while(b!=old);
 return b;
}
int mst(U P){
 if(!P)return 0;
 int ans=std::popcount(P)-1;
 for(int d=1;d<6;d++){int c=0;U r=P;while(r){U b=flood(r,d);r^=b;++c;}
  if(c==1)break;
  ans+=c-1;
 }
 return ans;
}
void setup(){
 for(int v=0;v<N;v++){int a[3]={v%3,v/3%3,v/9};
  for(int j=0;j<3;j++){if(a[j]<2)plusmask[j]|=1u<<v;if(a[j]>0)minusmask[j]|=1u<<v;}}
 std::array<int,3> perm={0,1,2};int g=0;
 do{for(int flips=0;flips<8;flips++,g++){for(int block=0;block<3;block++)for(int b=0;b<9;b++){
   int v=9*block+b,a[3]={v%3,v/3%3,v/9};
   int q=0;for(int j=2;j>=0;j--){int k=a[perm[j]];q=3*q+((flips>>j&1)?2-k:k);}
   for(int s=0;s<512;s++)if(s>>b&1)tb[g][block][s]|=1u<<q;
  }} }while(std::next_permutation(perm.begin(),perm.end()));
}
int main(int argc,char**argv){
 bool dir=argc>1;
 setup();
 std::vector<uint8_t> best(NN,255);
 std::vector<U> seen(NN/32);
 best[0]=0;
 for(U S=1;S<NN;S++)if(flood(S,1)==S)best[S]= dir ? 2*(std::popcount(S)-1)-std::popcount(S&((S&plusmask[0])<<1)) : std::popcount(S)-1;
 fprintf(stderr,"completed connectivity sweep\n");
 for(unsigned k=0;k<N;k++){unsigned step=1u<<k;for(unsigned i=0;i<NN;i+=2*step)for(unsigned j=i;j<i+step;j++)
    best[j]=std::min(best[j],best[j+step]);}
 fprintf(stderr,"completed min-superset pass\n");
 int64_t count=0; int maxnum=0,maxden=1;U witness=0;uint64_t eq=0;
 int maxn[28]{},maxd[28]{};std::fill(maxd,maxd+28,1);U wit[28]{};
 for(U S=1;S<NN;S++){
  if(seen[S>>5]&(1u<<(S&31)))continue;
  for(int g=0;g<(dir?16:48);g++){U s=tb[g][0][S&511]|tb[g][1][(S>>9)&511]|tb[g][2][S>>18];seen[s>>5]|=1u<<(s&31);}
  ++count;
  int a=mst(S),b=best[S],k=std::popcount(S);if(!b)continue;
  if(a*maxden>b*maxnum)maxnum=a,maxden=b,witness=S;
  if(a*maxd[k]>b*maxn[k])maxn[k]=a,maxd[k]=b,wit[k]=S;
  if(dir?a==b:3*a==5*b)eq++;
  if(dir?a>b:3*a>5*b)printf("COUNTEREXAMPLE %u %d/%d\n",S,a,b);
 }
 printf("nonempty cube-symmetry orbits: %lld\nmaximum: %d/%d at %u\nequality orbit count: %llu\n",(long long)count,maxnum,maxden,witness,(unsigned long long)eq);
 for(int k=2;k<=27;k++)printf("%d %d/%d mask %u\n",k,maxn[k],maxd[k],wit[k]);
}
```
