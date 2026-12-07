# Three-dimensional rectilinear Steiner problem: 2026-12-07 checkpoint

**Main result:** The [nine-terminal theorem](steiner-nine-terminal-theorem.md) and its independently replayed certificate are published separately in this same batch. The archive below preserves the accompanying partial proofs and structural tools.

The [reproducible checkpoint archive](steiner-2026-12-07-checkpoint.zip) contains the proof index, standalone arguments, integer checkers, certificate data, and a SHA-256 inventory. Start with `steiner-2026-12-07-progress.md` inside the archive.

- **Five-junction topology results:** all eight placements with degree sequence (5,3,3,3,3), plus a star, seven forks and five paths with degree sequence (4,4,3,3,3). The large finite cases have portable integer-only certificate replay.
- **Split-conflict results:** all 17 possible five-cut conflict graphs, completing the case of six to nine terminal labels with at most five cuts in each component. Also covers 32 of the 81 six-cut types, including all six tree types, but not the general six-cut or larger cases. The proofs use shared terminal endpoints to handle arbitrary attachments between the proved blocks.
- **Proof methods:** exact five-port reattachment with reoptimized exterior branches, an independent ordering lemma for the shared endpoint sample, and sufficient inequalities for elongated cores with unequal near-axis arms, plus a bound for arbitrary path cores with up to six repeated arm directions and arm-length spread at most 37/31.

These are partial results. They do not prove the bound for every set of nine terminals or establish the general three-dimensional ratio. Research notes, not peer reviewed; AI-assisted; no priority claim.
