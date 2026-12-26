# Source notes

The mathematical target and the numbering of the sections come from the private working note
*A proposed four-thirds bound for the graphic subtour LP*, dated 26 December 2026.
The manuscript is separate from this source distribution.

The symmetric matrix convention in `Gap/Common.lean` follows the organization of
[Mehrdad Sohrabi's Metric-TSP project](https://github.com/Mehrdad-Sohrabi/Metric-TSP/blob/main/Lean/Reservations/Ratio/ExplicitClaim.lean).
The graphic relaxation uses support in the host and cut lower bounds. It has no degree
equalities. A tour is an integral connected even multigraph. The metric approximation
theorem is not used as an assumption.

The `GraphicTSP` directory contains selected sources from Rares-Darius Buhai,
David Steurer and Ola Svensson, [A (4/3 − ε)-approximation for graphic TSP](https://github.com/epfl-thl2/graph-tsp-lean/tree/985ec2aad844e6b41a39bfee8ccf5b7095d03243),
commit 985ec2aad844e6b41a39bfee8ccf5b7095d03243. Their Apache License 2.0
is reproduced in `LICENSE-BSS`. This copy omits the algorithmic complexity
layer. The following files have been modified.

- `GraphicTSP/Model.lean` supplies mathematical imports only.
- `GraphicTSP/Found/Encodings.lean` retains the multigraph prerequisites.
- `GraphicTSP/Found/Spec.lean` retains the parity-related specifications.

The extracted sources include the proof of `GraphicTSP.twoThirdsSpec` and
its matching dependencies. The new code in `Gap/Distribution.lean` and
`Gap/Parity.lean` converts the signed-weight theorem to simultaneous
marginals. No inference from an approximation guarantee against the
optimum tour to a guarantee against the subtour LP is used.
