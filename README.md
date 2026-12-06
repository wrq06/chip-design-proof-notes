# Chip design: four mathematical results with Lean checks

Research notes, not peer-reviewed. These results concern explicitly defined models; they do not claim to settle their broader open problems or to establish publication priority.

## 1. RC interconnect: low moments do not determine threshold delay

Even two positive, two-capacitor RC ladders can have the exact same first two output impulse moments (1 and 6 in normalized units) while the ratio of their true 50%-step times is arbitrarily large. A sample pair has a 29.63× ratio. This statement concerns an observed tap, an ideal step, and unrestricted positive component values; it does not quantify error for a particular process or tool. See [the proof, including the arbitrary-moment extension](RC-proof.md), [TwoPole.lean](TwoPole.lean), and [the numeric example](demo.py).

A separate [Lean theorem](MomentThreshold.lean) gives the sharp criterion for a positive shared delay floor among positive exponential mixtures: it exists exactly when `M₂ < 4 M₁²`. Lean also checks the two-pole existence and ratio theorem, the passive two-capacitor component algebra, and the all-orders barycentric identity. The general positive RC realization and resulting sharp state-count construction are proved on paper in the note, not fully formalized. Earlier work already documented arbitrary Elmore error and studied additional moments: [Gupta et al., DAC 1995](https://www.cecs.uci.edu/~papers/compendium94-03/papers/1995/dac95/pdffiles/21_2.pdf), [Alpert et al., ISPD 2000](https://www.cecs.uci.edu/~papers/compendium94-03/papers/2000/ispd00/pdffiles/3_5.pdf).

## 2. Manhattan routing: exact two-pin transfer

For ports at the boundaries of a strip and two pinned terminals at opposite heights, Lean verifies the minimum over the three quartet topologies and gives the exact Monge defect. There is a linear-time transfer update even in the non-Monge cases. [Proof and scope](Routing-proof.md) · [Lean](TwoPinTransfer.lean). This does not solve the general narrow-strip question of [Alkema and de Berg, SoCG 2021](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2021.9).

## 3. Reversible logic synthesis: borrowed workspace at depth three

For a circuit of up to three disjoint CNOT layers, every gate touching a borrowed bit (unknown initially, restored finally) can be deleted without changing its specified action. This remains true if the specification uses initially zero and finally reset clean ancillas. On the three-wire nearest-neighbor line a remote CNOT is impossible in three layers and is attainable in four (the standard bridge). The proof makes no claim about arbitrary gate models, all-to-all depth four, or asymptotic advantages. [Core](BorrowedCNOT.lean) · [Mixed clean/borrowed](MixedWorkspace.lean) · [Line optimality](LineOptimality.lean). See [Qin et al., §7](https://arxiv.org/abs/2611.40889) for context and [QPL 2022 Fig. 1b](https://cgi.cse.unsw.edu.au/~eptcs/paper.cgi?QPL2022.18.pdf) for the known bridge circuit.

## 4. RF synthesis: five components forced by three samples

For a passive transformerless lumped one-port, three samples at normalized angular frequencies 1/2, 1 and 2, with impedance values r+1.5j, r and r−1.5j for 0<r<1/6, force at least one resistor, two inductors and two capacitors regardless of topology. A series resistor and two parallel LC tanks attain the bound. [Lean checks the lower bound from Kirchhoff and component equations and verifies the upper impedance](ThreeSample.lean). This is finite-data synthesis, not a solution to general minimum RLC realization. See [Bott and Duffin](https://doi.org/10.1063/1.1698532) and [Hughes, Theorem 8](https://arxiv.org/abs/1804.01489) for related full-model context.

## Reproduce

Use Lean 4.19.0 and mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b) for the RC and routing files. From an existing mathlib checkout with cache installed, run `bash /absolute/path/to/this/repository/check.sh`. The CNOT files only need Lean Std. Run `python3 demo.py` for the RC example.
