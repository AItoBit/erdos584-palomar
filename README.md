# Erdős 584: the unrestricted first clause is false

This package proves the negation of the literal proposition from [Formal Conjectures PR #7134](https://github.com/google-deepmind/formal-conjectures/pull/7134): no universal positive constant forces that many edges in an **internally** strongly six-cycle-connected subgraph when the density has no lower floor.

For a prime p, take points (x,y) and nonvertical lines (a,b) over the field ZMod p, with incidence y = ax + b. There are 2p² vertices. Sending (x,a,b) to the corresponding edge is injective, giving at least p³ edges. A four-cycle would supply two distinct common points on two distinct lines, which is impossible. If a strongly six-cycle-connected subgraph had two edges, its cycle condition would produce a cycle. Two successive edges of that cycle then force a four-cycle, a contradiction.

With n = 2p² and actual density δ = |E|/n², we have δ ≥ 1/(4p). Thus c δ³ n² ≥ c p / 16, exceeding 1 for arbitrarily large primes. This says nothing about the fixed-density or density-restricted problem, or about the second clause.

`Challenge.lean` carries the exact proposition and the shared definitions. `Solution.lean` reproduces them and supplies the proof. Its imports use only Mathlib. Projective-plane version of the obstruction: [review by veljjanoski](https://github.com/google-deepmind/formal-conjectures/pull/7134#pullrequestreview-5582958658).

## Reproducing the checks

Run `lake exe cache get`, then `lake --wfail build Solution` and
`lake build Challenge`. The Challenge warning is intentional. Run the
official Palomar mechanical preflight on the exact public commit before
intake. The local cloud host did not support Comparator's nested sandbox;
the pinned local Lean build, axiom audit, and successful separate proof
export replays by Lean, NanoDa, and con-ron do not replace Palomar's preflight.
