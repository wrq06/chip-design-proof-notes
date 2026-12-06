"""Integer checks for the nine-point counterexample to the radius-only method."""
from itertools import combinations

# Coordinates multiplied by three.
points = [(3,0,0), (-3,0,0), (0,3,0), (0,-3,0), (0,0,3), (0,0,-3),
          (1,1,1), (1,-1,-1), (-1,1,-1)]
assert all(sum(map(abs, x)) == 3 for x in points)
D = { (i,j):sum(abs(a-b) for a,b in zip(points[i], points[j]))
      for i,j in combinations(range(len(points)), 2) }
assert min(D.values()) == 4
groups = list(range(len(points)))
for (i,j), weight in D.items():
    if weight == 4:
        s, t = groups[i], groups[j]
        groups = [s if x==t else x for x in groups]
assert len(set(groups)) == 1
print('All radii 1; the connected 4/3-edge graph has MST length 32/3, above 10.')
